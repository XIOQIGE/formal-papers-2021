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

/-!
# Chan's Batch Orthogonal Range-Emptiness (`main.tex:402`)

Formalizes Chan's (1996) coordinate-compression batch orthogonal range-emptiness subroutine
used in Algorithm 1 (`main.tex:402`): given `m` points `Q` and `r` axis-aligned box queries
whose boundaries are point coordinates (or `±∞`), answers all `r` emptiness queries in
`O(m log(r + 2) + (r + 1)^3)` comparison queries and RAM steps.

## Main definitions

- `CompBound`: one-sided coordinate bound referenced by a point index, with strictness flag.
- `CompBoxQuery`: orthogonal range-emptiness query with optional color filter.
- `CompBoxQuery.contains`: geometric membership predicate.
- `batchRangeEmptinessM`: Chan's batch orthogonal range-emptiness algorithm.

## Main results

- `batchRangeEmptinessM_length`
- `batchRangeEmptinessM_spec`
- `batchRangeEmptinessM_countQueries_le`
-/

public section

namespace Papers.arxiv_2106_05638

open Cslib Cslib.Query

/-- One-sided coordinate bound referenced by a point index in `Fin n`, with strictness flag. -/
@[ext] structure CompBound (n : ℕ) where
  /-- Point index whose coordinate defines the boundary. -/
  idx : Fin n
  /-- Whether the inequality is strict (`true` for `<`, `false` for `≤`). -/
  strict : Bool
  deriving DecidableEq

/-- An orthogonal range-emptiness query specified purely by point-index boundaries (with
`none` representing `±∞`) and an optional color filter. -/
@[ext] structure CompBoxQuery (n : ℕ) where
  /-- Optional color constraint (`none` matches both colors). -/
  color : Option Color
  /-- Optional lower `x`-bound. -/
  xLo : Option (CompBound n)
  /-- Optional upper `x`-bound. -/
  xHi : Option (CompBound n)
  /-- Optional lower `y`-bound. -/
  yLo : Option (CompBound n)
  /-- Optional upper `y`-bound. -/
  yHi : Option (CompBound n)
  deriving DecidableEq

/-- Predicate stating that point `σ i` lies in the orthogonal box query `q`. -/
@[expose] def CompBoxQuery.contains {n : ℕ} (σ : Fin n → ColoredPoint)
    (q : CompBoxQuery n) (i : Fin n) : Prop :=
  (∀ c, q.color = some c → (σ i).color = c) ∧
  (∀ b, q.xLo = some b →
    if b.strict then (σ b.idx).x < (σ i).x else (σ b.idx).x ≤ (σ i).x) ∧
  (∀ b, q.xHi = some b →
    if b.strict then (σ i).x < (σ b.idx).x else (σ i).x ≤ (σ b.idx).x) ∧
  (∀ b, q.yLo = some b →
    if b.strict then (σ b.idx).y < (σ i).y else (σ b.idx).y ≤ (σ i).y) ∧
  (∀ b, q.yHi = some b →
    if b.strict then (σ i).y < (σ b.idx).y else (σ i).y ≤ (σ b.idx).y)

private def collectAxisBounds {n : ℕ} (ax : Axis) : List (CompBoxQuery n) → List (Fin n)
  | [] => []
  | q :: qs =>
      let rest := collectAxisBounds ax qs
      let (lo, hi) := match ax with
        | .x => (q.xLo, q.xHi)
        | .y => (q.yLo, q.yHi)
      let rest1 := match hi with | none => rest | some b => b.idx :: rest
      match lo with | none => rest1 | some b => b.idx :: rest1

private theorem collectAxisBounds_length_le {n : ℕ} (ax : Axis) (qs : List (CompBoxQuery n)) :
    (collectAxisBounds ax qs).length ≤ 2 * qs.length := by
  induction qs with
  | nil => simp [collectAxisBounds]
  | cons q qs ih =>
    simp only [collectAxisBounds, List.length_cons]
    cases ax <;> cases q.xLo <;> cases q.xHi <;> cases q.yLo <;> cases q.yHi <;>
      simp only [List.length_cons] <;> omega

private theorem collectAxisBounds_mem_xLo {n : ℕ} {qs : List (CompBoxQuery n)}
    {q : CompBoxQuery n} {b : CompBound n} (hq : q ∈ qs) (hb : q.xLo = some b) :
    b.idx ∈ collectAxisBounds .x qs := by
  induction qs with
  | nil => cases hq
  | cons q' qs' ih =>
    rcases List.mem_cons.mp hq with rfl | hq'
    · simp [collectAxisBounds, hb]
    · simp only [collectAxisBounds]
      cases q'.xLo <;> cases q'.xHi <;> simp [ih hq']

private theorem collectAxisBounds_mem_xHi {n : ℕ} {qs : List (CompBoxQuery n)}
    {q : CompBoxQuery n} {b : CompBound n} (hq : q ∈ qs) (hb : q.xHi = some b) :
    b.idx ∈ collectAxisBounds .x qs := by
  induction qs with
  | nil => cases hq
  | cons q' qs' ih =>
    rcases List.mem_cons.mp hq with rfl | hq'
    · simp only [collectAxisBounds, hb]
      cases q.xLo <;> simp
    · simp only [collectAxisBounds]
      cases q'.xLo <;> cases q'.xHi <;> simp [ih hq']

private theorem collectAxisBounds_mem_yLo {n : ℕ} {qs : List (CompBoxQuery n)}
    {q : CompBoxQuery n} {b : CompBound n} (hq : q ∈ qs) (hb : q.yLo = some b) :
    b.idx ∈ collectAxisBounds .y qs := by
  induction qs with
  | nil => cases hq
  | cons q' qs' ih =>
    rcases List.mem_cons.mp hq with rfl | hq'
    · simp [collectAxisBounds, hb]
    · simp only [collectAxisBounds]
      cases q'.yLo <;> cases q'.yHi <;> simp [ih hq']

private theorem collectAxisBounds_mem_yHi {n : ℕ} {qs : List (CompBoxQuery n)}
    {q : CompBoxQuery n} {b : CompBound n} (hq : q ∈ qs) (hb : q.yHi = some b) :
    b.idx ∈ collectAxisBounds .y qs := by
  induction qs with
  | nil => cases hq
  | cons q' qs' ih =>
    rcases List.mem_cons.mp hq with rfl | hq'
    · simp only [collectAxisBounds, hb]
      cases q.yLo <;> simp
    · simp only [collectAxisBounds]
      cases q'.yLo <;> cases q'.yHi <;> simp [ih hq']

private def insertPointsGridM {n : ℕ} (colors : Fin n → Color)
    (xArr yArr : Array (Fin n)) :
    List (Fin n) → FreeM (CompOp n) (Finset (Color × ℕ × ℕ))
  | [] => pure ∅
  | p :: ps => do
      let xs ← slotAxisM .x xArr p
      let ys ← slotAxisM .y yArr p
      let _ ← tickM
      let rest ← insertPointsGridM colors xArr yArr ps
      pure (insert (colors p, xs, ys) rest)

private theorem insertPointsGridM_spec {n : ℕ} (σ : Fin n → ColoredPoint)
    (xArr yArr : Array (Fin n)) (ps : List (Fin n)) :
    ∀ t, t ∈ (insertPointsGridM (fun i ↦ (σ i).color) xArr yArr ps).eval (compOracle σ) ↔
      ∃ p ∈ ps, t = ((σ p).color, (slotAxisM .x xArr p).eval (compOracle σ),
        (slotAxisM .y yArr p).eval (compOracle σ)) := by
  induction ps with
  | nil => intro t; simp [insertPointsGridM]
  | cons p ps ih =>
    intro t
    simp only [insertPointsGridM, FreeM.eval_bind, FreeM.eval_pure,
      Finset.mem_insert, ih, List.mem_cons, exists_eq_or_imp]

private theorem insertPointsGridM_countQueries_le {n : ℕ} (colors : Fin n → Color)
    (σ : Fin n → ColoredPoint) (xArr yArr : Array (Fin n)) (ps : List (Fin n)) :
    (insertPointsGridM colors xArr yArr ps).countQueries (compOracle σ) ≤
      ps.length * (2 * (Nat.log 2 xArr.size + 1) + 2 * (Nat.log 2 yArr.size + 1) + 1) := by
  induction ps with
  | nil => simp [insertPointsGridM]
  | cons p ps ih =>
    simp only [insertPointsGridM, FreeM.countQueries_bind, countQueries_tickM,
      FreeM.countQueries_pure, add_zero, List.length_cons]
    have hx := slotAxisM_countQueries_le .x σ xArr p
    have hy := slotAxisM_countQueries_le .y σ yArr p
    have hmul : (ps.length + 1) *
        (2 * (Nat.log 2 xArr.size + 1) + 2 * (Nat.log 2 yArr.size + 1) + 1) =
        ps.length * (2 * (Nat.log 2 xArr.size + 1) + 2 * (Nat.log 2 yArr.size + 1) + 1) +
        (2 * (Nat.log 2 xArr.size + 1) + 2 * (Nat.log 2 yArr.size + 1) + 1) := by
      ring
    omega

private def lowerSlotM {n : ℕ} (ax : Axis) (arr : Array (Fin n)) :
    Option (CompBound n) → FreeM (CompOp n) ℕ
  | none => pure 0
  | some b => do
      let k ← lowerBoundLtAxisM ax arr b.idx
      pure (if b.strict then 2 * k + 2 else 2 * k + 1)

private def upperSlotM {n : ℕ} (ax : Axis) (arr : Array (Fin n)) :
    Option (CompBound n) → FreeM (CompOp n) ℕ
  | none => pure (2 * arr.size)
  | some b => do
      let k ← lowerBoundLtAxisM ax arr b.idx
      pure (if b.strict then 2 * k else 2 * k + 1)

private def scanGrid (grid : Finset (Color × ℕ × ℕ)) (cOpt : Option Color)
    (xL xH yL yH : ℕ) : Bool :=
  match cOpt with
  | some c =>
      decide (∃ x ∈ Finset.Icc xL xH, ∃ y ∈ Finset.Icc yL yH, (c, x, y) ∈ grid)
  | none =>
      decide (∃ x ∈ Finset.Icc xL xH, ∃ y ∈ Finset.Icc yL yH,
        (Color.red, x, y) ∈ grid ∨ (Color.blue, x, y) ∈ grid)

private def answerQueriesGridM {n : ℕ} (xArr yArr : Array (Fin n))
    (grid : Finset (Color × ℕ × ℕ)) :
    List (CompBoxQuery n) → FreeM (CompOp n) (List Bool)
  | [] => pure []
  | q :: qs => do
      let xL ← lowerSlotM .x xArr q.xLo
      let xH ← upperSlotM .x xArr q.xHi
      let yL ← lowerSlotM .y yArr q.yLo
      let yH ← upperSlotM .y yArr q.yHi
      let _ ← tickN ((2 * xArr.size + 1) * (2 * yArr.size + 1))
      let ans := scanGrid grid q.color xL xH yL yH
      let rest ← answerQueriesGridM xArr yArr grid qs
      pure (ans :: rest)

private theorem answerQueriesGridM_length {n : ℕ} (σ : Fin n → ColoredPoint)
    (xArr yArr : Array (Fin n)) (grid : Finset (Color × ℕ × ℕ))
    (qs : List (CompBoxQuery n)) :
    ((answerQueriesGridM xArr yArr grid qs).eval (compOracle σ)).length = qs.length := by
  induction qs with
  | nil => simp [answerQueriesGridM]
  | cons q qs ih => simp [answerQueriesGridM, ih]

/-- Chan's (1996) batch orthogonal range-emptiness algorithm (`main.tex:402`):
answers a batch of `r` orthogonal box queries on a point subset `Q` of size `m` in
`O(m log(r + 2) + (r + 1)^3)` comparisons and RAM steps. -/
def batchRangeEmptinessM {n : ℕ} (colors : Fin n → Color)
    (Q : List (Fin n)) (queries : List (CompBoxQuery n)) :
    FreeM (CompOp n) (List Bool) := do
  let xSorted ← sortAxisM .x (collectAxisBounds .x queries)
  let xDedup ← dedupSortedAxisM .x xSorted
  let ySorted ← sortAxisM .y (collectAxisBounds .y queries)
  let yDedup ← dedupSortedAxisM .y ySorted
  let xArr := xDedup.toArray
  let yArr := yDedup.toArray
  let grid ← insertPointsGridM colors xArr yArr Q
  answerQueriesGridM xArr yArr grid queries

private theorem lowerBoundLt_eq_coord {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint)
    (arr : Array (Fin n)) (b : Fin n)
    (hstrict : ∀ i j (hi : i < arr.size) (hj : j < arr.size),
      i < j → (σ arr[i]).coord ax < (σ arr[j]).coord ax)
    (hex : ∃ j, ∃ hj : j < arr.size, (σ arr[j]).coord ax = (σ b).coord ax) :
    let k := (lowerBoundLtAxisM ax arr b).eval (compOracle σ)
    ∃ hk : k < arr.size, (σ arr[k]).coord ax = (σ b).coord ax := by
  have hsorted : ∀ i j (hi : i < arr.size) (hj : j < arr.size),
      i ≤ j → (σ arr[i]).coord ax ≤ (σ arr[j]).coord ax := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hstrict i j hi hj hlt)
  obtain ⟨_, hlt, hge⟩ := lowerBoundLtAxisM_spec ax σ arr b hsorted
  set k := (lowerBoundLtAxisM ax arr b).eval (compOracle σ)
  obtain ⟨j, hj, hjeq⟩ := hex
  have hkj : k ≤ j := by
    by_contra h
    have h1 := (hlt j (lt_of_not_ge h)).2
    linarith
  have hk_lt : k < arr.size := lt_of_le_of_lt hkj hj
  refine ⟨hk_lt, le_antisymm ?_ (hge k hk_lt le_rfl)⟩
  rw [← hjeq]
  exact hsorted k j hk_lt hj hkj

/-- `batchRangeEmptinessM` returns one boolean answer per query. -/
theorem batchRangeEmptinessM_length {n : ℕ} (colors : Fin n → Color)
    (σ : Fin n → ColoredPoint) (Q : List (Fin n)) (queries : List (CompBoxQuery n)) :
    ((batchRangeEmptinessM colors Q queries).eval (compOracle σ)).length = queries.length := by
  simp only [batchRangeEmptinessM, FreeM.eval_bind]
  exact answerQueriesGridM_length σ _ _ _ queries

/-- Correctness of Chan's batch orthogonal range-emptiness: entry `j` is `true` iff some
point `p ∈ Q` lies in `queries[j]`. -/
theorem batchRangeEmptinessM_spec {n : ℕ} (σ : Fin n → ColoredPoint)
    (Q : List (Fin n)) (queries : List (CompBoxQuery n)) :
    let res := (batchRangeEmptinessM (fun i ↦ (σ i).color) Q queries).eval (compOracle σ)
    ∀ j (hj : j < queries.length),
      res[j]'(by rw [batchRangeEmptinessM_length]; exact hj) = true ↔
        ∃ p ∈ Q, queries[j].contains σ p := by
  simp only [batchRangeEmptinessM, FreeM.eval_bind]
  set xSorted := (sortAxisM .x (collectAxisBounds .x queries)).eval (compOracle σ)
  set xDedup := (dedupSortedAxisM .x xSorted).eval (compOracle σ)
  set ySorted := (sortAxisM .y (collectAxisBounds .y queries)).eval (compOracle σ)
  set yDedup := (dedupSortedAxisM .y ySorted).eval (compOracle σ)
  set xArr := xDedup.toArray
  set yArr := yDedup.toArray
  set grid := (insertPointsGridM (fun i ↦ (σ i).color) xArr yArr Q).eval (compOracle σ)
  have hxStrict : ∀ i j (hi : i < xArr.size) (hj : j < xArr.size),
      i < j → (σ xArr[i]).coord .x < (σ xArr[j]).coord .x := by
    have hpw := dedupSortedAxisM_sorted_lt .x σ
      (sortAxisM_sorted .x σ (collectAxisBounds .x queries))
    intro i j hi hj hij
    exact List.pairwise_iff_getElem.mp hpw i j hi hj hij
  have hyStrict : ∀ i j (hi : i < yArr.size) (hj : j < yArr.size),
      i < j → (σ yArr[i]).coord .y < (σ yArr[j]).coord .y := by
    have hpw := dedupSortedAxisM_sorted_lt .y σ
      (sortAxisM_sorted .y σ (collectAxisBounds .y queries))
    intro i j hi hj hij
    exact List.pairwise_iff_getElem.mp hpw i j hi hj hij
  have hxCoord : ∀ q ∈ queries, ∀ b, (q.xLo = some b ∨ q.xHi = some b) →
      ∃ j, ∃ hj : j < xArr.size, (σ xArr[j]).coord .x = (σ b.idx).coord .x := by
    intro q hq b hb
    have hmem_col : b.idx ∈ collectAxisBounds .x queries := by
      rcases hb with h | h
      · exact collectAxisBounds_mem_xLo hq h
      · exact collectAxisBounds_mem_xHi hq h
    have hmem_s : b.idx ∈ xSorted := (sortAxisM_perm .x σ _).mem_iff.mpr hmem_col
    obtain ⟨w, hw, hweq⟩ := dedupSortedAxisM_coord_mem .x σ
      (sortAxisM_sorted .x σ (collectAxisBounds .x queries)) b.idx hmem_s
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    exact ⟨j, hj, hweq⟩
  have hyCoord : ∀ q ∈ queries, ∀ b, (q.yLo = some b ∨ q.yHi = some b) →
      ∃ j, ∃ hj : j < yArr.size, (σ yArr[j]).coord .y = (σ b.idx).coord .y := by
    intro q hq b hb
    have hmem_col : b.idx ∈ collectAxisBounds .y queries := by
      rcases hb with h | h
      · exact collectAxisBounds_mem_yLo hq h
      · exact collectAxisBounds_mem_yHi hq h
    have hmem_s : b.idx ∈ ySorted := (sortAxisM_perm .y σ _).mem_iff.mpr hmem_col
    obtain ⟨w, hw, hweq⟩ := dedupSortedAxisM_coord_mem .y σ
      (sortAxisM_sorted .y σ (collectAxisBounds .y queries)) b.idx hmem_s
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
    exact ⟨j, hj, hweq⟩
  suffices hgen : ∀ (qs : List (CompBoxQuery n)), (∀ q ∈ qs, q ∈ queries) →
      ∀ j (hj : j < qs.length),
        ((answerQueriesGridM xArr yArr grid qs).eval (compOracle σ))[j]'(by
          rw [answerQueriesGridM_length]; exact hj) = true ↔
        ∃ p ∈ Q, qs[j].contains σ p by
    exact hgen queries (fun _ h ↦ h)
  intro qs hqs
  induction qs with
  | nil => intro j hj; cases hj
  | cons q qs ih =>
    intro j hj
    cases j with
    | zero =>
      simp only [answerQueriesGridM, FreeM.eval_bind, FreeM.eval_pure, List.getElem_cons_zero]
      have hq_mem : q ∈ queries := hqs q List.mem_cons_self
      set xL := (lowerSlotM .x xArr q.xLo).eval (compOracle σ)
      set xH := (upperSlotM .x xArr q.xHi).eval (compOracle σ)
      set yL := (lowerSlotM .y yArr q.yLo).eval (compOracle σ)
      set yH := (upperSlotM .y yArr q.yHi).eval (compOracle σ)
      have hpoint_iff : ∀ p : Fin n,
          (xL ≤ (slotAxisM .x xArr p).eval (compOracle σ) ∧
           (slotAxisM .x xArr p).eval (compOracle σ) ≤ xH ∧
           yL ≤ (slotAxisM .y yArr p).eval (compOracle σ) ∧
           (slotAxisM .y yArr p).eval (compOracle σ) ≤ yH) ↔
          ((∀ b, q.xLo = some b →
              if b.strict then (σ b.idx).x < (σ p).x else (σ b.idx).x ≤ (σ p).x) ∧
           (∀ b, q.xHi = some b →
              if b.strict then (σ p).x < (σ b.idx).x else (σ p).x ≤ (σ b.idx).x) ∧
           (∀ b, q.yLo = some b →
              if b.strict then (σ b.idx).y < (σ p).y else (σ b.idx).y ≤ (σ p).y) ∧
           (∀ b, q.yHi = some b →
              if b.strict then (σ p).y < (σ b.idx).y else (σ p).y ≤ (σ b.idx).y)) := by
        intro p
        obtain ⟨hx_le2, hx_ord⟩ := slotAxisM_spec .x σ xArr p hxStrict
        obtain ⟨hy_le2, hy_ord⟩ := slotAxisM_spec .y σ yArr p hyStrict
        have h1 : xL ≤ (slotAxisM .x xArr p).eval (compOracle σ) ↔
            ∀ b, q.xLo = some b →
              if b.strict then (σ b.idx).x < (σ p).x else (σ b.idx).x ≤ (σ p).x := by
          cases hopt : q.xLo with
          | none => simp [xL, lowerSlotM, hopt]
          | some b =>
            obtain ⟨hk, hkeq⟩ := lowerBoundLt_eq_coord .x σ xArr b.idx hxStrict
              (hxCoord q hq_mem b (Or.inl hopt))
            have hord := hx_ord _ hk
            simp only [ColoredPoint.coord_x] at hkeq hord
            simp only [xL, lowerSlotM, hopt, FreeM.eval_bind, FreeM.eval_pure, Option.some.injEq,
              forall_eq']
            cases b.strict with
            | true =>
              simp only [↓reduceIte, ← hkeq]
              rw [hord.1]
              omega
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, ← hkeq]
              exact hord.2.1.symm
        have h2 : (slotAxisM .x xArr p).eval (compOracle σ) ≤ xH ↔
            ∀ b, q.xHi = some b →
              if b.strict then (σ p).x < (σ b.idx).x else (σ p).x ≤ (σ b.idx).x := by
          cases hopt : q.xHi with
          | none => simp [xH, upperSlotM, hopt, hx_le2]
          | some b =>
            obtain ⟨hk, hkeq⟩ := lowerBoundLt_eq_coord .x σ xArr b.idx hxStrict
              (hxCoord q hq_mem b (Or.inr hopt))
            have hord := hx_ord _ hk
            simp only [ColoredPoint.coord_x] at hkeq hord
            simp only [xH, upperSlotM, hopt, FreeM.eval_bind, FreeM.eval_pure, Option.some.injEq,
              forall_eq']
            cases b.strict with
            | true =>
              simp only [↓reduceIte, ← hkeq]
              rw [hord.2.2.1]
              omega
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, ← hkeq]
              exact hord.2.2.2.symm
        have h3 : yL ≤ (slotAxisM .y yArr p).eval (compOracle σ) ↔
            ∀ b, q.yLo = some b →
              if b.strict then (σ b.idx).y < (σ p).y else (σ b.idx).y ≤ (σ p).y := by
          cases hopt : q.yLo with
          | none => simp [yL, lowerSlotM, hopt]
          | some b =>
            obtain ⟨hk, hkeq⟩ := lowerBoundLt_eq_coord .y σ yArr b.idx hyStrict
              (hyCoord q hq_mem b (Or.inl hopt))
            have hord := hy_ord _ hk
            simp only [ColoredPoint.coord_y] at hkeq hord
            simp only [yL, lowerSlotM, hopt, FreeM.eval_bind, FreeM.eval_pure, Option.some.injEq,
              forall_eq']
            cases b.strict with
            | true =>
              simp only [↓reduceIte, ← hkeq]
              rw [hord.1]
              omega
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, ← hkeq]
              exact hord.2.1.symm
        have h4 : (slotAxisM .y yArr p).eval (compOracle σ) ≤ yH ↔
            ∀ b, q.yHi = some b →
              if b.strict then (σ p).y < (σ b.idx).y else (σ p).y ≤ (σ b.idx).y := by
          cases hopt : q.yHi with
          | none => simp [yH, upperSlotM, hopt, hy_le2]
          | some b =>
            obtain ⟨hk, hkeq⟩ := lowerBoundLt_eq_coord .y σ yArr b.idx hyStrict
              (hyCoord q hq_mem b (Or.inr hopt))
            have hord := hy_ord _ hk
            simp only [ColoredPoint.coord_y] at hkeq hord
            simp only [yH, upperSlotM, hopt, FreeM.eval_bind, FreeM.eval_pure, Option.some.injEq,
              forall_eq']
            cases b.strict with
            | true =>
              simp only [↓reduceIte, ← hkeq]
              rw [hord.2.2.1]
              omega
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, ← hkeq]
              exact hord.2.2.2.symm
        exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨h1.mp a, h2.mp b, h3.mp c, h4.mp d⟩,
          fun ⟨a, b, c, d⟩ ↦ ⟨h1.mpr a, h2.mpr b, h3.mpr c, h4.mpr d⟩⟩
      cases hc : q.color with
      | some c =>
        simp only [scanGrid, decide_eq_true_eq, Finset.mem_Icc]
        constructor
        · rintro ⟨x, ⟨hxL, hxH⟩, y, ⟨hyL, hyH⟩, hmem⟩
          obtain ⟨p, hpQ, hpeq⟩ := (insertPointsGridM_spec σ xArr yArr Q _).mp hmem
          simp only [Prod.mk.injEq] at hpeq
          rcases hpeq with ⟨hcol, rfl, rfl⟩
          have hbox := (hpoint_iff p).mp ⟨hxL, hxH, hyL, hyH⟩
          refine ⟨p, hpQ, ?_, hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2⟩
          intro c' hc'; rw [hc] at hc'; cases hc'; exact hcol.symm
        · rintro ⟨p, hpQ, hcol, hxLo, hxHi, hyLo, hyHi⟩
          have hslots := (hpoint_iff p).mpr ⟨hxLo, hxHi, hyLo, hyHi⟩
          refine ⟨(slotAxisM .x xArr p).eval (compOracle σ), ⟨hslots.1, hslots.2.1⟩,
            (slotAxisM .y yArr p).eval (compOracle σ), ⟨hslots.2.2.1, hslots.2.2.2⟩, ?_⟩
          rw [insertPointsGridM_spec]
          exact ⟨p, hpQ, by rw [hcol c hc]⟩
      | none =>
        simp only [scanGrid, decide_eq_true_eq, Finset.mem_Icc]
        constructor
        · rintro ⟨x, ⟨hxL, hxH⟩, y, ⟨hyL, hyH⟩, hmem | hmem⟩
          · obtain ⟨p, hpQ, hpeq⟩ := (insertPointsGridM_spec σ xArr yArr Q _).mp hmem
            simp only [Prod.mk.injEq] at hpeq
            rcases hpeq with ⟨_, rfl, rfl⟩
            have hbox := (hpoint_iff p).mp ⟨hxL, hxH, hyL, hyH⟩
            exact ⟨p, hpQ, ⟨(fun _ h ↦ by rw [hc] at h; cases h),
              hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2⟩⟩
          · obtain ⟨p, hpQ, hpeq⟩ := (insertPointsGridM_spec σ xArr yArr Q _).mp hmem
            simp only [Prod.mk.injEq] at hpeq
            rcases hpeq with ⟨_, rfl, rfl⟩
            have hbox := (hpoint_iff p).mp ⟨hxL, hxH, hyL, hyH⟩
            exact ⟨p, hpQ, ⟨(fun _ h ↦ by rw [hc] at h; cases h),
              hbox.1, hbox.2.1, hbox.2.2.1, hbox.2.2.2⟩⟩
        · rintro ⟨p, hpQ, _, hxLo, hxHi, hyLo, hyHi⟩
          have hslots := (hpoint_iff p).mpr ⟨hxLo, hxHi, hyLo, hyHi⟩
          refine ⟨(slotAxisM .x xArr p).eval (compOracle σ), ⟨hslots.1, hslots.2.1⟩,
            (slotAxisM .y yArr p).eval (compOracle σ), ⟨hslots.2.2.1, hslots.2.2.2⟩, ?_⟩
          cases hcol : (σ p).color
          · left; rw [insertPointsGridM_spec]; exact ⟨p, hpQ, by rw [hcol]⟩
          · right; rw [insertPointsGridM_spec]; exact ⟨p, hpQ, by rw [hcol]⟩
    | succ j =>
      simp only [answerQueriesGridM, FreeM.eval_bind, FreeM.eval_pure, List.getElem_cons_succ]
      exact ih (fun q' hq' ↦ hqs q' (List.mem_cons_of_mem q hq')) j (Nat.succ_lt_succ_iff.mp hj)

private theorem lowerSlotM_countQueries_le {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint)
    (arr : Array (Fin n)) (b : Option (CompBound n)) :
    (lowerSlotM ax arr b).countQueries (compOracle σ) ≤ Nat.log 2 arr.size + 1 := by
  cases b with
  | none => simp [lowerSlotM]
  | some b =>
    simp only [lowerSlotM, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
    exact lowerBoundLtAxisM_countQueries_le ax σ arr b.idx

private theorem upperSlotM_countQueries_le {n : ℕ} (ax : Axis) (σ : Fin n → ColoredPoint)
    (arr : Array (Fin n)) (b : Option (CompBound n)) :
    (upperSlotM ax arr b).countQueries (compOracle σ) ≤ Nat.log 2 arr.size + 1 := by
  cases b with
  | none => simp [upperSlotM]
  | some b =>
    simp only [upperSlotM, FreeM.countQueries_bind, FreeM.countQueries_pure, add_zero]
    exact lowerBoundLtAxisM_countQueries_le ax σ arr b.idx

private theorem answerQueriesGridM_countQueries_le {n : ℕ} (σ : Fin n → ColoredPoint)
    (xArr yArr : Array (Fin n)) (grid : Finset (Color × ℕ × ℕ)) (qs : List (CompBoxQuery n)) :
    (answerQueriesGridM xArr yArr grid qs).countQueries (compOracle σ) ≤
      qs.length * (2 * (Nat.log 2 xArr.size + 1) + 2 * (Nat.log 2 yArr.size + 1) +
        (2 * xArr.size + 1) * (2 * yArr.size + 1)) := by
  induction qs with
  | nil => simp [answerQueriesGridM]
  | cons q qs ih =>
    simp only [answerQueriesGridM, FreeM.countQueries_bind, countQueries_tickN,
      FreeM.countQueries_pure, add_zero, List.length_cons]
    have h1 := lowerSlotM_countQueries_le .x σ xArr q.xLo
    have h2 := upperSlotM_countQueries_le .x σ xArr q.xHi
    have h3 := lowerSlotM_countQueries_le .y σ yArr q.yLo
    have h4 := upperSlotM_countQueries_le .y σ yArr q.yHi
    have hmul : (qs.length + 1) * (2 * (Nat.log 2 xArr.size + 1) +
        2 * (Nat.log 2 yArr.size + 1) + (2 * xArr.size + 1) * (2 * yArr.size + 1)) =
        qs.length * (2 * (Nat.log 2 xArr.size + 1) + 2 * (Nat.log 2 yArr.size + 1) +
          (2 * xArr.size + 1) * (2 * yArr.size + 1)) +
        (2 * (Nat.log 2 xArr.size + 1) + 2 * (Nat.log 2 yArr.size + 1) +
          (2 * xArr.size + 1) * (2 * yArr.size + 1)) := by
      ring
    omega

/-- Query and RAM-step complexity of Chan's batch orthogonal range-emptiness:
at most `10 * m * (log₂(r + 2) + 1) + 50 * (r + 1)^3`. -/
theorem batchRangeEmptinessM_countQueries_le {n : ℕ} (colors : Fin n → Color)
    (σ : Fin n → ColoredPoint) (Q : List (Fin n)) (queries : List (CompBoxQuery n)) :
    (batchRangeEmptinessM colors Q queries).countQueries (compOracle σ) ≤
      10 * Q.length * (Nat.log 2 (queries.length + 2) + 1) + 50 * (queries.length + 1) ^ 3 := by
  simp only [batchRangeEmptinessM, FreeM.countQueries_bind]
  set r := queries.length
  set xCol := collectAxisBounds .x queries
  set yCol := collectAxisBounds .y queries
  have hxCol : xCol.length ≤ 2 * r := collectAxisBounds_length_le .x queries
  have hyCol : yCol.length ≤ 2 * r := collectAxisBounds_length_le .y queries
  set xSorted := (sortAxisM .x xCol).eval (compOracle σ)
  set ySorted := (sortAxisM .y yCol).eval (compOracle σ)
  have hxS_len : xSorted.length = xCol.length := sortAxisM_length .x σ xCol
  have hyS_len : ySorted.length = yCol.length := sortAxisM_length .y σ yCol
  set xArr := ((dedupSortedAxisM .x xSorted).eval (compOracle σ)).toArray
  set yArr := ((dedupSortedAxisM .y ySorted).eval (compOracle σ)).toArray
  have hxA_le : xArr.size ≤ 2 * r := by
    have := dedupSortedAxisM_length_le .x σ xSorted
    simp only [xArr, List.size_toArray]
    omega
  have hyA_le : yArr.size ≤ 2 * r := by
    have := dedupSortedAxisM_length_le .y σ ySorted
    simp only [yArr, List.size_toArray]
    omega
  have hlog2r : Nat.log 2 (2 * r) ≤ Nat.log 2 (r + 2) + 1 := by
    rcases Nat.eq_zero_or_pos r with hr | hr
    · simp [hr]
    · have h1 : 2 * r ≤ 2 * (r + 2) := by omega
      calc Nat.log 2 (2 * r) ≤ Nat.log 2 (2 * (r + 2)) := Nat.log_mono_right h1
        _ = Nat.log 2 (r + 2) + 1 := by
            rw [Nat.mul_comm 2, Nat.log_mul_base (by decide) (by omega)]
  have hlog_xA : Nat.log 2 xArr.size ≤ Nat.log 2 (r + 2) + 1 :=
    le_trans (Nat.log_mono_right hxA_le) hlog2r
  have hlog_yA : Nat.log 2 yArr.size ≤ Nat.log 2 (r + 2) + 1 :=
    le_trans (Nat.log_mono_right hyA_le) hlog2r
  have hclog_le : Nat.clog 2 (2 * r) ≤ 2 * r + 1 := by
    have hpow : 2 * r ≤ 2 ^ (2 * r) := Nat.le_of_lt Nat.lt_two_pow_self
    have := Nat.clog_le_of_le_pow hpow
    omega
  have hsortX : (sortAxisM .x xCol).countQueries (compOracle σ) ≤ 2 * r * (2 * r + 1) := by
    calc (sortAxisM .x xCol).countQueries (compOracle σ)
        ≤ xCol.length * Nat.clog 2 xCol.length := sortAxisM_countQueries_le .x σ xCol
      _ ≤ (2 * r) * Nat.clog 2 (2 * r) := Nat.mul_le_mul hxCol (Nat.clog_mono_right 2 hxCol)
      _ ≤ (2 * r) * (2 * r + 1) := Nat.mul_le_mul_left _ hclog_le
  have hsortY : (sortAxisM .y yCol).countQueries (compOracle σ) ≤ 2 * r * (2 * r + 1) := by
    calc (sortAxisM .y yCol).countQueries (compOracle σ)
        ≤ yCol.length * Nat.clog 2 yCol.length := sortAxisM_countQueries_le .y σ yCol
      _ ≤ (2 * r) * Nat.clog 2 (2 * r) := Nat.mul_le_mul hyCol (Nat.clog_mono_right 2 hyCol)
      _ ≤ (2 * r) * (2 * r + 1) := Nat.mul_le_mul_left _ hclog_le
  have hdedX : (dedupSortedAxisM .x xSorted).countQueries (compOracle σ) ≤ 2 * r := by
    have := dedupSortedAxisM_countQueries_le .x σ xSorted; omega
  have hdedY : (dedupSortedAxisM .y ySorted).countQueries (compOracle σ) ≤ 2 * r := by
    have := dedupSortedAxisM_countQueries_le .y σ ySorted; omega
  have hins : (insertPointsGridM colors xArr yArr Q).countQueries (compOracle σ) ≤
      10 * Q.length * (Nat.log 2 (r + 2) + 1) := by
    have h0 := insertPointsGridM_countQueries_le colors σ xArr yArr Q
    have hcoeff : 2 * (Nat.log 2 xArr.size + 1) + 2 * (Nat.log 2 yArr.size + 1) + 1 ≤
        10 * (Nat.log 2 (r + 2) + 1) := by omega
    calc (insertPointsGridM colors xArr yArr Q).countQueries (compOracle σ)
        ≤ Q.length * (2 * (Nat.log 2 xArr.size + 1) + 2 * (Nat.log 2 yArr.size + 1) + 1) := h0
      _ ≤ Q.length * (10 * (Nat.log 2 (r + 2) + 1)) := Nat.mul_le_mul_left _ hcoeff
      _ = 10 * Q.length * (Nat.log 2 (r + 2) + 1) := by ring
  have hans : (answerQueriesGridM xArr yArr
      ((insertPointsGridM colors xArr yArr Q).eval (compOracle σ)) queries).countQueries
        (compOracle σ) ≤
      r * (4 * (r + 3) + (4 * r + 1) * (4 * r + 1)) := by
    have h0 := answerQueriesGridM_countQueries_le σ xArr yArr
      ((insertPointsGridM colors xArr yArr Q).eval (compOracle σ)) queries
    have hgrid : (2 * xArr.size + 1) * (2 * yArr.size + 1) ≤ (4 * r + 1) * (4 * r + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hstep : 2 * (Nat.log 2 xArr.size + 1) + 2 * (Nat.log 2 yArr.size + 1) +
        (2 * xArr.size + 1) * (2 * yArr.size + 1) ≤
        4 * (r + 3) + (4 * r + 1) * (4 * r + 1) := by
      have : Nat.log 2 xArr.size + 1 ≤ r + 3 := by
        have := Nat.log_lt_self 2 (x := r + 2) (by omega)
        omega
      have : Nat.log 2 yArr.size + 1 ≤ r + 3 := by
        have := Nat.log_lt_self 2 (x := r + 2) (by omega)
        omega
      omega
    exact le_trans h0 (Nat.mul_le_mul_left r hstep)
  have hpoly : 2 * r * (2 * r + 1) + 2 * r + (2 * r * (2 * r + 1) + 2 * r) +
      r * (4 * (r + 3) + (4 * r + 1) * (4 * r + 1)) ≤ 50 * (r + 1) ^ 3 := by
    nlinarith
  omega

theorem CompBoxQuery.contains_iff {n : ℕ} (σ : Fin n → ColoredPoint)
    (q : CompBoxQuery n) (i : Fin n) :
    q.contains σ i ↔
      (∀ c, q.color = some c → (σ i).color = c) ∧
      (∀ b, q.xLo = some b →
        if b.strict then (σ b.idx).x < (σ i).x else (σ b.idx).x ≤ (σ i).x) ∧
      (∀ b, q.xHi = some b →
        if b.strict then (σ i).x < (σ b.idx).x else (σ i).x ≤ (σ b.idx).x) ∧
      (∀ b, q.yLo = some b →
        if b.strict then (σ b.idx).y < (σ i).y else (σ b.idx).y ≤ (σ i).y) ∧
      (∀ b, q.yHi = some b →
        if b.strict then (σ i).y < (σ b.idx).y else (σ i).y ≤ (σ b.idx).y) := Iff.rfl

end Papers.arxiv_2106_05638
