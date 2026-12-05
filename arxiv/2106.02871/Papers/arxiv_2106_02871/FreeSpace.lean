module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeniy Vodolazskiy, "Discrete Frechet
   distance for closed curves", arXiv:2106.02871, https://arxiv.org/abs/2106.02871. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_02871.Defs

import Mathlib.Data.List.Range

/-!
# Free-Space Diagram, Moves, and Equivalence with Closed Discrete Fréchet Distance

This module formalizes the free-space diagram construction in Section 3 of Evgeniy Vodolazskiy,
*Discrete Frechet distance for closed curves* (`arXiv:2106.02871`), covering:

* The doubled free-space diagram `D = {0, ..., 2m - 1} × {0, ..., n - 1}` and grid distance
  `gridDist` (`main.tex:236-246`).
* Directional moves `upMove`, `rightMove`, `uprightMove` (`main.tex:247-273`) and their exact
  inverses `downMove`, `leftMove`, `downleftMove` (`main.tex:405-408`).
* Monotone closed paths `MonotoneClosedPath` on `D` from `(i*, 0)` (`i* < m`) to `(i* + m, n)`
  (`main.tex:326-338`).
* The bridge equivalence proving that `closedDiscreteFrechetDist U V` equals the minimum
  path cost over all monotone closed paths on `D` (`main.tex:332-338`).

## Main definitions

* `GridPt`, `gridDist`: points of the doubled free space `D` and their curve distances.
* `upMove`, `rightMove`, `uprightMove`, `downMove`, `leftMove`, `downleftMove`: diagram moves.
* `GridStep`, `UnrolledStep`: directed steps on `D` and on the unrolled lattice `ℕ × ℕ`.
* `MonotoneClosedPath`: a monotone path on `D` from `(i*, 0)` (`i* < m`) to `(i* + m, n)`.

## Main results

* `upMove_eq_some_iff`, `rightMove_eq_some_iff`, `uprightMove_eq_some_iff`: exact inverse
  correspondence between forward and backward diagram moves.
* `closedDiscreteFrechetDist_le_iff_exists_path`: `δ_{dcF}(U, V) ≤ r` iff there exists a
  monotone closed path of cost at most `r`.
* `isLeast_closedDiscreteFrechetDist_pathCost`: `δ_{dcF}(U, V)` is the minimum path cost.
-/

public section

namespace Papers.arxiv_2106_02871

/-! ### Free-Space Diagram and Grid Moves -/

/-- A point `(i, j)` in the doubled free-space diagram
`D = {0, ..., 2m - 1} × {0, ..., n - 1}` (`main.tex:236-238`). -/
abbrev GridPt (m n : ℕ) := Fin (2 * m) × Fin n

/-- Distance `d(i, j)` between the curve points indexed by `(i, j) ∈ D` (`main.tex:239-246`). -/
noncomputable def gridDist {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (U : Fin m → M) (V : Fin n → M) (p : GridPt m n) : ℝ :=
  if h : p.1.val < m then dist (U ⟨p.1.val, h⟩) (V p.2)
  else dist (U ⟨p.1.val - m, by omega⟩) (V p.2)

/-- `gridDist U V (i, j)` equals `dist (U (i mod m)) (V j)`. -/
theorem gridDist_eq_mod {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (U : Fin m → M) (V : Fin n → M) (p : GridPt m n) :
    gridDist U V p =
      dist (U ⟨p.1.val % m, Nat.mod_lt _ (by have := p.1.isLt; omega)⟩) (V p.2) := by
  unfold gridDist
  split_ifs with h
  · congr 2
    exact Fin.ext (Nat.mod_eq_of_lt h).symm
  · congr 2
    apply Fin.ext
    dsimp only
    have hlt : p.1.val - m < m := by have := p.1.isLt; omega
    have hge : m ≤ p.1.val := by omega
    rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt]

/-- Upward move `up(i, j)` on `D` (`main.tex:249-253`). -/
@[expose] def upMove (m n : ℕ) (p : GridPt m n) : Option (GridPt m n) :=
  if h : p.2.val + 1 < n then
    some (p.1, ⟨p.2.val + 1, h⟩)
  else if hm : m ≤ p.1.val then
    some (⟨p.1.val - m, by have := p.1.isLt; omega⟩, ⟨0, Nat.zero_lt_of_lt p.2.isLt⟩)
  else
    none

/-- Rightward move `right(i, j)` on `D` (`main.tex:256-258`). -/
@[expose] def rightMove (m n : ℕ) (p : GridPt m n) : Option (GridPt m n) :=
  if h : p.1.val + 1 < 2 * m then
    some (⟨p.1.val + 1, h⟩, p.2)
  else
    none

/-- Diagonal move `upright(i, j)` on `D` (`main.tex:260-264` with the `main.tex:270-273`
wrap-around domain `m + 1 ≤ i + 1 ≤ 2m`, i.e. `m ≤ i + 1 < 2m` in 0-based indexing). -/
@[expose] def uprightMove (m n : ℕ) (p : GridPt m n) : Option (GridPt m n) :=
  if h : p.1.val + 1 < 2 * m ∧ p.2.val + 1 < n then
    some (⟨p.1.val + 1, h.1⟩, ⟨p.2.val + 1, h.2⟩)
  else if h2 : p.2.val + 1 = n ∧ m ≤ p.1.val + 1 ∧ p.1.val + 1 < 2 * m then
    some (⟨p.1.val + 1 - m, by omega⟩, ⟨0, Nat.zero_lt_of_lt p.2.isLt⟩)
  else
    none

/-- Leftward inverse move `left(i, j) = right⁻¹(i, j)` (`main.tex:406`). -/
@[expose] def leftMove (m n : ℕ) (p : GridPt m n) : Option (GridPt m n) :=
  if h : 0 < p.1.val then
    some (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, p.2)
  else
    none

/-- Downward inverse move `down(i, j) = up⁻¹(i, j)` (`main.tex:406`). -/
@[expose] def downMove (m n : ℕ) (p : GridPt m n) : Option (GridPt m n) :=
  if h : 0 < p.2.val then
    some (p.1, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩)
  else if hm : p.1.val < m then
    some (⟨p.1.val + m, by omega⟩,
      ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt p.2.isLt) Nat.one_pos⟩)
  else
    none

/-- Down-left inverse move `downleft(i, j) = upright⁻¹(i, j)` (`main.tex:406`). -/
@[expose] def downleftMove (m n : ℕ) (p : GridPt m n) : Option (GridPt m n) :=
  if h : 0 < p.1.val ∧ 0 < p.2.val then
    some (⟨p.1.val - 1, by have := p.1.isLt; omega⟩,
      ⟨p.2.val - 1, by have := p.2.isLt; omega⟩)
  else if h2 : p.2.val = 0 ∧ p.1.val < m then
    some (⟨p.1.val + m - 1, by omega⟩,
      ⟨n - 1, Nat.sub_lt (Nat.zero_lt_of_lt p.2.isLt) Nat.one_pos⟩)
  else
    none

/-- `downMove` is the exact partial inverse of `upMove`. -/
theorem upMove_eq_some_iff {m n : ℕ} (p q : GridPt m n) :
    upMove m n p = some q ↔ downMove m n q = some p := by
  have hp1 := p.1.isLt
  have hp2 := p.2.isLt
  have hq1 := q.1.isLt
  have hq2 := q.2.isLt
  unfold upMove downMove
  constructor
  · intro h
    split_ifs at h with h1 h2
    · injection h with hq
      subst hq
      rw [dite_eq_left (Nat.succ_pos _)]
      congr 1
    · injection h with hq
      subst hq
      rw [dite_eq_right (Nat.lt_irrefl 0), dite_eq_left (by omega : p.1.val - m < m)]
      congr 1
      exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
  · intro h
    split_ifs at h with h1 h2
    · injection h with hp
      subst hp
      rw [dite_eq_left (by omega : q.2.val - 1 + 1 < n)]
      congr 1
      exact Prod.ext rfl (Fin.ext (by dsimp only; omega))
    · injection h with hp
      subst hp
      rw [dite_eq_right (by omega : ¬ (n - 1 + 1 < n)), dite_eq_left (by omega : m ≤ q.1.val + m)]
      congr 1
      exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))

/-- `leftMove` is the exact partial inverse of `rightMove`. -/
theorem rightMove_eq_some_iff {m n : ℕ} (p q : GridPt m n) :
    rightMove m n p = some q ↔ leftMove m n q = some p := by
  have hp1 := p.1.isLt
  have hq1 := q.1.isLt
  unfold rightMove leftMove
  constructor
  · intro h
    split_ifs at h with h1
    injection h with hq
    subst hq
    rw [dite_eq_left (Nat.succ_pos _)]
    congr 1
  · intro h
    split_ifs at h with h1
    injection h with hp
    subst hp
    rw [dite_eq_left (by omega : q.1.val - 1 + 1 < 2 * m)]
    congr 1
    exact Prod.ext (Fin.ext (by dsimp only; omega)) rfl

/-- `downleftMove` is the exact partial inverse of `uprightMove`. -/
theorem uprightMove_eq_some_iff {m n : ℕ} (p q : GridPt m n) :
    uprightMove m n p = some q ↔ downleftMove m n q = some p := by
  have hp1 := p.1.isLt
  have hp2 := p.2.isLt
  have hq1 := q.1.isLt
  have hq2 := q.2.isLt
  unfold uprightMove downleftMove
  constructor
  · intro h
    split_ifs at h with h1 h2
    · injection h with hq
      subst hq
      rw [dite_eq_left ⟨Nat.succ_pos _, Nat.succ_pos _⟩]
      congr 1
    · injection h with hq
      subst hq
      rw [dite_eq_right (by omega : ¬ (0 < p.1.val + 1 - m ∧ 0 < 0)),
        dite_eq_left (⟨rfl, by omega⟩ : 0 = 0 ∧ p.1.val + 1 - m < m)]
      congr 1
      exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
  · intro h
    split_ifs at h with h1 h2
    · injection h with hp
      subst hp
      rw [dite_eq_left (by omega : q.1.val - 1 + 1 < 2 * m ∧ q.2.val - 1 + 1 < n)]
      congr 1
      exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
    · injection h with hp
      subst hp
      have hnlt : ¬ (q.1.val + m - 1 + 1 < 2 * m ∧ n - 1 + 1 < n) := by omega
      have hcond : n - 1 + 1 = n ∧ m ≤ q.1.val + m - 1 + 1 ∧ q.1.val + m - 1 + 1 < 2 * m := by
        omega
      rw [dite_eq_right hnlt, dite_eq_left hcond]
      congr 1
      exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))

/-- A single directed edge `p → q` on the free-space diagram `D`. -/
def GridStep (m n : ℕ) (p q : GridPt m n) : Prop :=
  upMove m n p = some q ∨ rightMove m n p = some q ∨ uprightMove m n p = some q

/-- Characterization of `GridStep`. -/
theorem gridStep_iff {m n : ℕ} (p q : GridPt m n) :
    GridStep m n p q ↔
      upMove m n p = some q ∨ rightMove m n p = some q ∨ uprightMove m n p = some q := by
  rfl

/-- Predecessor characterization of `GridStep` via `leftMove`, `downMove`, and `downleftMove`. -/
theorem gridStep_iff_pred {m n : ℕ} (p q : GridPt m n) :
    GridStep m n p q ↔
      downMove m n q = some p ∨ leftMove m n q = some p ∨ downleftMove m n q = some p := by
  rw [gridStep_iff, upMove_eq_some_iff, rightMove_eq_some_iff, uprightMove_eq_some_iff]

/-! ### Unrolled Monotone Paths and Equivalence with Closed Discrete Fréchet Distance -/

/-- A single non-wrapping monotone step `(1, 0)`, `(0, 1)`, or `(1, 1)` on `ℕ × ℕ`. -/
def UnrolledStep (p q : ℕ × ℕ) : Prop :=
  (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨
  (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨
  (q.1 = p.1 + 1 ∧ q.2 = p.2 + 1)

/-- Characterization of `UnrolledStep`. -/
theorem unrolledStep_iff (p q : ℕ × ℕ) :
    UnrolledStep p q ↔
      (q.1 = p.1 ∧ q.2 = p.2 + 1) ∨
      (q.1 = p.1 + 1 ∧ q.2 = p.2) ∨
      (q.1 = p.1 + 1 ∧ q.2 = p.2 + 1) := by
  rfl

/-- An unrolled step strictly increases `p.1 + p.2`. -/
theorem UnrolledStep.sum_lt {p q : ℕ × ℕ} (h : UnrolledStep p q) :
    p.1 + p.2 < q.1 + q.2 := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

/-- An unrolled step between two points of `D` is a `GridStep`. -/
theorem gridStep_of_unrolledStep {m n : ℕ} {p q : GridPt m n}
    (h : UnrolledStep (p.1.val, p.2.val) (q.1.val, q.2.val)) :
    GridStep m n p q := by
  have hq1 := q.1.isLt
  have hq2 := q.2.isLt
  rw [gridStep_iff]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    unfold upMove
    have hlt : p.2.val + 1 < n := by omega
    rw [dite_eq_left hlt]
    congr 1
    exact Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)
  · right; left
    unfold rightMove
    have hlt : p.1.val + 1 < 2 * m := by omega
    rw [dite_eq_left hlt]
    congr 1
    exact Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)
  · right; right
    unfold uprightMove
    have hlt : p.1.val + 1 < 2 * m ∧ p.2.val + 1 < n := by omega
    rw [dite_eq_left hlt]
    congr 1
    exact Prod.ext (Fin.ext h1.symm) (Fin.ext h2.symm)

/-- A wrap-around unrolled step from `p ∈ D` to `(c + m, n)` (`c < m`) is a `GridStep`
to `(c, 0)`. -/
theorem gridStep_wrap_of_unrolledStep {m n : ℕ} {p : GridPt m n} {c : Fin m} {hn : 0 < n}
    (h : UnrolledStep (p.1.val, p.2.val) (c.val + m, n)) :
    GridStep m n p (⟨c.val, by have := c.isLt; omega⟩, ⟨0, hn⟩) := by
  have hp1 := p.1.isLt
  have hp2 := p.2.isLt
  have hc := c.isLt
  rw [gridStep_iff]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    unfold upMove
    have hnlt : ¬ (p.2.val + 1 < n) := by omega
    have hge : m ≤ p.1.val := by omega
    rw [dite_eq_right hnlt, dite_eq_left hge]
    congr 1
    exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext rfl)
  · omega
  · right; right
    unfold uprightMove
    have hnlt : ¬ (p.1.val + 1 < 2 * m ∧ p.2.val + 1 < n) := by omega
    have hcond : p.2.val + 1 = n ∧ m ≤ p.1.val + 1 ∧ p.1.val + 1 < 2 * m := by omega
    rw [dite_eq_right hnlt, dite_eq_left hcond]
    congr 1
    exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext rfl)

/-- Every `GridStep m n p q` is either a non-wrapping `UnrolledStep` from `p` to `q`, or a
top-row wrap-around step to `(endCol, 0)` (`endCol < m`) corresponding to an `UnrolledStep`
from `p` to `(endCol + m, n)`. -/
theorem gridStep_unrolled_or_wrap {m n : ℕ} {p q : GridPt m n} (h : GridStep m n p q) :
    UnrolledStep (p.1.val, p.2.val) (q.1.val, q.2.val) ∨
    ∃ (endCol : Fin m) (hn : 0 < n),
      q = (⟨endCol.val, by have := endCol.isLt; omega⟩, ⟨0, hn⟩) ∧
      UnrolledStep (p.1.val, p.2.val) (endCol.val + m, n) := by
  have hp1 := p.1.isLt
  have hp2 := p.2.isLt
  have hn : 0 < n := Nat.zero_lt_of_lt hp2
  rw [gridStep_iff] at h
  unfold upMove rightMove uprightMove at h
  rcases h with hup | hright | hupright
  · split_ifs at hup with h1 h2
    · injection hup with hq; subst hq
      exact Or.inl (Or.inl ⟨rfl, rfl⟩)
    · injection hup with hq; subst hq
      refine Or.inr ⟨⟨p.1.val - m, by omega⟩, hn, rfl, ?_⟩
      exact Or.inl ⟨by dsimp only; omega, by omega⟩
  · split_ifs at hright with h1
    injection hright with hq; subst hq
    exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · split_ifs at hupright with h1 h2
    · injection hupright with hq; subst hq
      exact Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · injection hupright with hq; subst hq
      refine Or.inr ⟨⟨p.1.val + 1 - m, by omega⟩, hn, rfl, ?_⟩
      exact Or.inr (Or.inr ⟨by dsimp only; omega, by omega⟩)

/-- A monotone path on `D` from a bottom point `(i*, 0)` (`i* < m`) to `(i* + m, n)`
(`main.tex:326-338`, `main.tex:445-446`). -/
@[ext]
structure MonotoneClosedPath (m n : ℕ) where
  /-- Sequence of grid points in `D` visited by the path before the final wrap-around step. -/
  pts : List (GridPt m n)
  /-- The path visits at least one grid point. -/
  nonempty : pts ≠ []
  /-- The starting column `i*` satisfies `i* < m` (`1 ≤ i* ≤ m` in 1-based indexing). -/
  head_fst_lt : (pts.head nonempty).1.val < m
  /-- The starting row is `0` (`j = 1` in 1-based indexing). -/
  head_snd_eq : (pts.head nonempty).2.val = 0
  /-- Consecutive points advance monotonically on the grid without wrapping. -/
  isChain : pts.IsChain (fun p q ↦ UnrolledStep (p.1.val, p.2.val) (q.1.val, q.2.val))
  /-- The final step wraps from `pts.getLast` to `(i* + m, n) ≡ (i*, 0)`. -/
  wrapStep : UnrolledStep
    ((pts.getLast nonempty).1.val, (pts.getLast nonempty).2.val)
    ((pts.head nonempty).1.val + m, n)

/-- Maximum grid distance `max_{(i, j) ∈ P} d(i, j)` along a monotone closed path `P`. -/
noncomputable def MonotoneClosedPath.cost {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (U : Fin m → M) (V : Fin n → M) (P : MonotoneClosedPath m n) : ℝ :=
  listMax (P.pts.map (gridDist U V)) (by simp [P.nonempty])

/-- Every grid point on `P` has distance at most `P.cost U V`. -/
theorem MonotoneClosedPath.gridDist_le_cost {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (U : Fin m → M) (V : Fin n → M) (P : MonotoneClosedPath m n) {p : GridPt m n}
    (hp : p ∈ P.pts) : gridDist U V p ≤ P.cost U V :=
  le_listMax _ _ _ (List.mem_map_of_mem hp)

/-- `P.cost U V` is achieved at some grid point on `P`. -/
theorem MonotoneClosedPath.exists_mem_cost_eq {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (U : Fin m → M) (V : Fin n → M) (P : MonotoneClosedPath m n) :
    ∃ p ∈ P.pts, gridDist U V p = P.cost U V :=
  List.mem_map.mp (listMax_mem (P.pts.map (gridDist U V)) (by simp [P.nonempty]))

/-- `P.cost U V ≤ r` iff every point on `P` has `gridDist U V p ≤ r`. -/
theorem MonotoneClosedPath.cost_le_iff {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (U : Fin m → M) (V : Fin n → M) (P : MonotoneClosedPath m n) (r : ℝ) :
    P.cost U V ≤ r ↔ ∀ p ∈ P.pts, gridDist U V p ≤ r := by
  unfold MonotoneClosedPath.cost
  rw [listMax_le_iff]
  constructor
  · intro h p hp
    exact h _ (List.mem_map_of_mem hp)
  · intro h x hx
    rcases List.mem_map.mp hx with ⟨p, hp, rfl⟩
    exact h p hp

/-- Every vertex on a `MonotoneClosedPath` has a `GridStep` successor that also lies on the path. -/
theorem MonotoneClosedPath.has_next_step {m n : ℕ} (P : MonotoneClosedPath m n)
    {p : GridPt m n} (hp : p ∈ P.pts) :
    ∃ q ∈ P.pts, GridStep m n p q := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
  by_cases hnext : k + 1 < P.pts.length
  · refine ⟨P.pts[k + 1], List.getElem_mem hnext, gridStep_of_unrolledStep ?_⟩
    exact List.isChain_iff_getElem.mp P.isChain k hnext
  · have hlast : P.pts[k] = P.pts.getLast P.nonempty := by
      rw [List.getLast_eq_getElem]
      congr 1
      omega
    have hhead : P.pts.head P.nonempty =
        (⟨(P.pts.head P.nonempty).1.val, by have := P.head_fst_lt; omega⟩,
         ⟨0, Nat.zero_lt_of_lt (P.pts.head P.nonempty).2.isLt⟩) :=
      Prod.ext (Fin.ext rfl) (Fin.ext P.head_snd_eq)
    refine ⟨P.pts.head P.nonempty, List.head_mem P.nonempty, ?_⟩
    rw [hlast, hhead]
    exact gridStep_wrap_of_unrolledStep (c := ⟨(P.pts.head P.nonempty).1.val, P.head_fst_lt⟩)
      (hn := Nat.zero_lt_of_lt (P.pts.head P.nonempty).2.isLt) P.wrapStep

private lemma unrolledStep_mono {seq : ℕ → ℕ × ℕ} (hstep : ∀ t, UnrolledStep (seq t) (seq (t + 1)))
    {a b : ℕ} (hab : a ≤ b) : (seq a).1 ≤ (seq b).1 ∧ (seq a).2 ≤ (seq b).2 := by
  induction hab with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | @step k _ ih =>
    have hs := hstep k
    rw [Nat.succ_eq_add_one]
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega

private lemma unrolledStep_from_coupling {m n : ℕ} (L : Coupling m n) (sU : Fin m) (sV : Fin n) :
    let l := L.pairs.length
    let seq : ℕ → ℕ × ℕ := fun t ↦
      let p := L.pairs[t % l]'(Nat.mod_lt _ (List.length_pos_iff.mpr L.nonempty))
      ((t / l) * m + p.1.val + sU.val, (t / l) * n + p.2.val + sV.val)
    ∀ t, UnrolledStep (seq t) (seq (t + 1)) := by
  intro l seq t
  have hl : 0 < l := List.length_pos_iff.mpr L.nonempty
  by_cases hlt : t % l + 1 < l
  · have hdiv : (t + 1) / l = t / l := by
      have h1 : t = l * (t / l) + t % l := (Nat.div_add_mod t l).symm
      have h2 : t + 1 = l * (t / l) + (t % l + 1) := by omega
      rw [h2, Nat.mul_add_div hl, Nat.div_eq_of_lt hlt, Nat.add_zero]
    have hmod : (t + 1) % l = t % l + 1 := by
      have h1 : t = l * (t / l) + t % l := (Nat.div_add_mod t l).symm
      have h2 : t + 1 = l * (t / l) + (t % l + 1) := by omega
      rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hstep := (couplingStep_iff _ _).mp
      (List.isChain_iff_getElem.mp L.isChain (t % l) hlt)
    have hseq1 : seq (t + 1) =
        ((t / l) * m + (L.pairs[t % l + 1]'hlt).1.val + sU.val,
         (t / l) * n + (L.pairs[t % l + 1]'hlt).2.val + sV.val) := by
      simp only [seq, hdiv, hmod]
    rw [hseq1]
    rcases hstep with ⟨h1, h2, hne⟩
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exfalso
      exact hne (Prod.ext (Fin.ext h1) (Fin.ext h2))
    · left; exact ⟨by dsimp only [seq]; omega, by dsimp only [seq]; omega⟩
    · right; left; exact ⟨by dsimp only [seq]; omega, by dsimp only [seq]; omega⟩
    · right; right; exact ⟨by dsimp only [seq]; omega, by dsimp only [seq]; omega⟩
  · have hmod_eq : t % l = l - 1 := by
      have := Nat.mod_lt t hl
      omega
    have hdiv : (t + 1) / l = t / l + 1 := by
      have h1 : t = l * (t / l) + t % l := (Nat.div_add_mod t l).symm
      have h2 : t + 1 = l * (t / l + 1) + 0 := by rw [Nat.mul_succ]; omega
      rw [h2, Nat.mul_add_div hl, Nat.zero_div, Nat.add_zero]
    have hmod : (t + 1) % l = 0 := by
      have h1 : t = l * (t / l) + t % l := (Nat.div_add_mod t l).symm
      have h2 : t + 1 = l * (t / l + 1) := by rw [Nat.mul_succ]; omega
      rw [h2, Nat.mul_mod_right]
    have hlast : L.pairs[t % l]'(Nat.mod_lt _ hl) = L.pairs.getLast L.nonempty := by
      rw [List.getLast_eq_getElem]
      congr 1
    have hhead : L.pairs[0]'hl = L.pairs.head L.nonempty := (List.head_eq_getElem_zero _).symm
    have hlf := L.last_fst
    have hls := L.last_snd
    have hhf := L.head_fst
    have hhs := L.head_snd
    have hseq0 : seq t =
        ((t / l) * m + (L.pairs.getLast L.nonempty).1.val + sU.val,
         (t / l) * n + (L.pairs.getLast L.nonempty).2.val + sV.val) := by
      simp only [seq, hlast]
    have hseq1 : seq (t + 1) =
        ((t / l + 1) * m + (L.pairs.head L.nonempty).1.val + sU.val,
         (t / l + 1) * n + (L.pairs.head L.nonempty).2.val + sV.val) := by
      simp only [seq, hdiv, hmod, hhead]
    rw [hseq0, hseq1]
    right; right
    constructor <;> (dsimp only; rw [Nat.succ_mul]; omega)

private lemma exists_path_of_coupling {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (U : Fin m → M) (V : Fin n → M) (r : ℝ)
    (sU : Fin m) (sV : Fin n) (L : Coupling m n)
    (hL : couplingCost (cyclicShift U sU.val) (cyclicShift V sV.val) L ≤ r) :
    ∃ P : MonotoneClosedPath m n, P.cost U V ≤ r := by
  classical
  let l := L.pairs.length
  have hl : 0 < l := List.length_pos_iff.mpr L.nonempty
  let seq : ℕ → ℕ × ℕ := fun t ↦
    let p := L.pairs[t % l]'(Nat.mod_lt _ hl)
    ((t / l) * m + p.1.val + sU.val, (t / l) * n + p.2.val + sV.val)
  have hstep : ∀ t, UnrolledStep (seq t) (seq (t + 1)) :=
    unrolledStep_from_coupling L sU sV
  have hper : ∀ t, seq (t + l) = ((seq t).1 + m, (seq t).2 + n) := by
    intro t
    have hdiv : (t + l) / l = t / l + 1 := Nat.add_div_right t hl
    have hmod : (t + l) % l = t % l := Nat.add_mod_right t l
    simp only [seq, hdiv, hmod, Nat.succ_mul]
    exact Prod.ext (by omega) (by omega)
  have h0y : (seq 0).2 < n := by
    have hhead : L.pairs[0]'hl = L.pairs.head L.nonempty := (List.head_eq_getElem_zero _).symm
    have hhs := L.head_snd
    have hsV := sV.isLt
    simp only [seq, Nat.zero_div, Nat.zero_mod, hhead, hhs, Nat.zero_mul, Nat.zero_add]
    exact hsV
  have hly : n ≤ (seq l).2 := by
    have h1 : (seq l).2 = (seq 0).2 + n := by simpa using congrArg Prod.snd (hper 0)
    omega
  let t₀ := Nat.find (⟨l, hly⟩ : ∃ t, n ≤ (seq t).2)
  have ht₀_ge : n ≤ (seq t₀).2 := Nat.find_spec (⟨l, hly⟩ : ∃ t, n ≤ (seq t).2)
  have ht₀_pos : 0 < t₀ := by
    by_contra h0
    have heq : t₀ = 0 := by omega
    rw [heq] at ht₀_ge
    omega
  have ht₀_prev : (seq (t₀ - 1)).2 < n :=
    Nat.lt_of_not_ge (Nat.find_min (⟨l, hly⟩ : ∃ t, n ≤ (seq t).2) (by omega : t₀ - 1 < t₀))
  have ht₀_eq : (seq t₀).2 = n := by
    have hs := hstep (t₀ - 1)
    rw [show t₀ - 1 + 1 = t₀ by omega] at hs
    rcases hs with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  have ht₀_end_prev : (seq (t₀ + l - 1)).2 < 2 * n := by
    have hp := hper (t₀ - 1)
    rw [show t₀ - 1 + l = t₀ + l - 1 by omega] at hp
    have h2 : (seq (t₀ + l - 1)).2 = (seq (t₀ - 1)).2 + n := congrArg Prod.snd hp
    omega
  let xBase := (seq t₀).1 - (seq t₀).1 % m
  have hxBase_le : xBase ≤ (seq t₀).1 := Nat.sub_le _ _
  have hx_lt : ∀ k < l, (seq (t₀ + k)).1 - xBase < 2 * m := by
    intro k hk
    have hle := (unrolledStep_mono hstep (by omega : t₀ + k ≤ t₀ + l)).1
    have hp := congrArg Prod.fst (hper t₀)
    have hmod := Nat.mod_lt (seq t₀).1 hm
    dsimp only [xBase] at *
    omega
  have hy_lt : ∀ k < l, (seq (t₀ + k)).2 - n < n := by
    intro k hk
    have hle := (unrolledStep_mono hstep (by omega : t₀ + k ≤ t₀ + l - 1)).2
    omega
  let pts : List (GridPt m n) :=
    (List.finRange l).map fun k ↦
      (⟨(seq (t₀ + k.val)).1 - xBase, hx_lt k.val k.isLt⟩,
       ⟨(seq (t₀ + k.val)).2 - n, hy_lt k.val k.isLt⟩)
  have hpts_ne : pts ≠ [] := by simp [pts, List.finRange_eq_nil_iff, hl.ne']
  have hpts_head : pts.head hpts_ne =
      (⟨(seq t₀).1 - xBase, hx_lt 0 hl⟩, ⟨(seq t₀).2 - n, hy_lt 0 hl⟩) := by
    rw [List.head_eq_getElem_zero]
    simp [pts]
  have hpts_last : pts.getLast hpts_ne =
      (⟨(seq (t₀ + (l - 1))).1 - xBase, hx_lt (l - 1) (by omega)⟩,
       ⟨(seq (t₀ + (l - 1))).2 - n, hy_lt (l - 1) (by omega)⟩) := by
    rw [List.getLast_eq_getElem]
    simp only [pts, List.length_map, List.length_finRange, List.getElem_map,
      List.getElem_finRange, Fin.val_cast]
  let P : MonotoneClosedPath m n :=
    { pts := pts
      nonempty := hpts_ne
      head_fst_lt := by
        rw [hpts_head]
        dsimp only [xBase]
        have := Nat.mod_lt (seq t₀).1 hm
        have := Nat.mod_le (seq t₀).1 m
        omega
      head_snd_eq := by
        rw [hpts_head]
        dsimp only
        omega
      isChain := by
        rw [List.isChain_iff_getElem]
        intro k hk
        simp only [pts, List.length_map, List.length_finRange] at hk
        simp only [pts, List.getElem_map, List.getElem_finRange, Fin.val_cast]
        have hs := hstep (t₀ + k)
        have hmo := unrolledStep_mono hstep (by omega : t₀ ≤ t₀ + k)
        have hx1 : xBase ≤ (seq (t₀ + k)).1 := hxBase_le.trans hmo.1
        have hy1 : n ≤ (seq (t₀ + k)).2 := ht₀_ge.trans hmo.2
        rw [show t₀ + k + 1 = t₀ + (k + 1) by omega] at hs
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨by dsimp only; omega, by dsimp only; omega⟩
        · right; left; exact ⟨by dsimp only; omega, by dsimp only; omega⟩
        · right; right; exact ⟨by dsimp only; omega, by dsimp only; omega⟩
      wrapStep := by
        rw [hpts_last, hpts_head]
        have hs := hstep (t₀ + (l - 1))
        rw [show t₀ + (l - 1) + 1 = t₀ + l by omega, hper t₀] at hs
        have hmo := unrolledStep_mono hstep (by omega : t₀ ≤ t₀ + (l - 1))
        have hx1 : xBase ≤ (seq (t₀ + (l - 1))).1 := hxBase_le.trans hmo.1
        have hy1 : n ≤ (seq (t₀ + (l - 1))).2 := ht₀_ge.trans hmo.2
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; exact ⟨by dsimp only; omega, by dsimp only; omega⟩
        · right; left; exact ⟨by dsimp only; omega, by dsimp only; omega⟩
        · right; right; exact ⟨by dsimp only; omega, by dsimp only; omega⟩ }
  refine ⟨P, (P.cost_le_iff U V r).mpr fun p hp ↦ ?_⟩
  simp only [P, pts, List.mem_map] at hp
  rcases hp with ⟨k, _, rfl⟩
  rw [gridDist_eq_mod]
  dsimp only
  have hmo := unrolledStep_mono hstep (by omega : t₀ ≤ t₀ + k.val)
  have hx1 : xBase ≤ (seq (t₀ + k.val)).1 := hxBase_le.trans hmo.1
  have hy1 : n ≤ (seq (t₀ + k.val)).2 := ht₀_ge.trans hmo.2
  let idx := (t₀ + k.val) % l
  have hidx : idx < l := Nat.mod_lt _ hl
  have hp_mem : L.pairs[idx]'hidx ∈ L.pairs := List.getElem_mem hidx
  have hdist := (couplingCost_le_iff _ _ L r).mp hL _ hp_mem
  rw [cyclicShift_apply, cyclicShift_apply] at hdist
  have hxmod : ((seq (t₀ + k.val)).1 - xBase) % m = ((L.pairs[idx]'hidx).1.val + sU.val) % m := by
    have hdiv := Nat.div_add_mod (seq t₀).1 m
    have hx : xBase = m * ((seq t₀).1 / m) := by dsimp only [xBase]; omega
    have hseqx : (seq (t₀ + k.val)).1 =
        m * ((t₀ + k.val) / l) + (L.pairs[idx]'hidx).1.val + sU.val := by
      dsimp only [seq, idx]; rw [Nat.mul_comm]
    have heq : ((seq (t₀ + k.val)).1 - xBase) + m * ((seq t₀).1 / m) =
        ((L.pairs[idx]'hidx).1.val + sU.val) + m * ((t₀ + k.val) / l) := by
      omega
    have h1 := congrArg (· % m) heq
    simpa [Nat.add_mul_mod_self_left] using h1
  have hymod : ((seq (t₀ + k.val)).2 - n) = ((L.pairs[idx]'hidx).2.val + sV.val) % n := by
    have hlt := hy_lt k.val k.isLt
    have hseqy : (seq (t₀ + k.val)).2 =
        n * ((t₀ + k.val) / l) + (L.pairs[idx]'hidx).2.val + sV.val := by
      dsimp only [seq, idx]; rw [Nat.mul_comm]
    have heq : ((seq (t₀ + k.val)).2 - n) + n * 1 =
        ((L.pairs[idx]'hidx).2.val + sV.val) + n * ((t₀ + k.val) / l) := by
      omega
    have h1 := congrArg (· % n) heq
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt] at h1
    exact h1
  have hUeq : (⟨((seq (t₀ + k.val)).1 - xBase) % m,
      Nat.mod_lt _ hm⟩ : Fin m) =
      ⟨((L.pairs[idx]'hidx).1.val + sU.val) % m, Nat.mod_lt _ hm⟩ := Fin.ext hxmod
  have hVeq : (⟨(seq (t₀ + k.val)).2 - n, hy_lt k.val k.isLt⟩ : Fin n) =
      ⟨((L.pairs[idx]'hidx).2.val + sV.val) % n, Nat.mod_lt _ hn⟩ := Fin.ext hymod
  rw [hUeq, hVeq]
  exact hdist

private lemma unrolledStep_from_path {m n : ℕ} (P : MonotoneClosedPath m n) :
    let l := P.pts.length
    let seq : ℕ → ℕ × ℕ := fun t ↦
      let p := P.pts[t % l]'(Nat.mod_lt _ (List.length_pos_iff.mpr P.nonempty))
      ((t / l) * m + p.1.val, (t / l) * n + p.2.val)
    ∀ t, UnrolledStep (seq t) (seq (t + 1)) := by
  intro l seq t
  have hl : 0 < l := List.length_pos_iff.mpr P.nonempty
  by_cases hlt : t % l + 1 < l
  · have hdiv : (t + 1) / l = t / l := by
      have h1 : t = l * (t / l) + t % l := (Nat.div_add_mod t l).symm
      have h2 : t + 1 = l * (t / l) + (t % l + 1) := by omega
      rw [h2, Nat.mul_add_div hl, Nat.div_eq_of_lt hlt, Nat.add_zero]
    have hmod : (t + 1) % l = t % l + 1 := by
      have h1 : t = l * (t / l) + t % l := (Nat.div_add_mod t l).symm
      have h2 : t + 1 = l * (t / l) + (t % l + 1) := by omega
      rw [h2, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hs := List.isChain_iff_getElem.mp P.isChain (t % l) hlt
    have hseq1 : seq (t + 1) =
        ((t / l) * m + (P.pts[t % l + 1]'hlt).1.val,
         (t / l) * n + (P.pts[t % l + 1]'hlt).2.val) := by
      simp only [seq, hdiv, hmod]
    rw [hseq1]
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; exact ⟨by dsimp only [seq]; omega, by dsimp only [seq]; omega⟩
    · right; left; exact ⟨by dsimp only [seq]; omega, by dsimp only [seq]; omega⟩
    · right; right; exact ⟨by dsimp only [seq]; omega, by dsimp only [seq]; omega⟩
  · have hmod_eq : t % l = l - 1 := by have := Nat.mod_lt t hl; omega
    have hdiv : (t + 1) / l = t / l + 1 := by
      have h1 : t = l * (t / l) + t % l := (Nat.div_add_mod t l).symm
      have h2 : t + 1 = l * (t / l + 1) + 0 := by rw [Nat.mul_succ]; omega
      rw [h2, Nat.mul_add_div hl, Nat.zero_div, Nat.add_zero]
    have hmod : (t + 1) % l = 0 := by
      have h1 : t = l * (t / l) + t % l := (Nat.div_add_mod t l).symm
      have h2 : t + 1 = l * (t / l + 1) := by rw [Nat.mul_succ]; omega
      rw [h2, Nat.mul_mod_right]
    have hlast : P.pts[t % l]'(Nat.mod_lt _ hl) = P.pts.getLast P.nonempty := by
      rw [List.getLast_eq_getElem]; congr 1
    have hhead : P.pts[0]'hl = P.pts.head P.nonempty := (List.head_eq_getElem_zero _).symm
    have hseq0 : seq t =
        ((t / l) * m + (P.pts.getLast P.nonempty).1.val,
         (t / l) * n + (P.pts.getLast P.nonempty).2.val) := by
      simp only [seq, hlast]
    have hseq1 : seq (t + 1) =
        ((t / l + 1) * m + (P.pts.head P.nonempty).1.val,
         (t / l + 1) * n + (P.pts.head P.nonempty).2.val) := by
      simp only [seq, hdiv, hmod, hhead]
    rw [hseq0, hseq1]
    have hhs := P.head_snd_eq
    rcases P.wrapStep with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left; constructor <;> (dsimp only; rw [Nat.succ_mul]; omega)
    · right; left; constructor <;> (dsimp only; rw [Nat.succ_mul]; omega)
    · right; right; constructor <;> (dsimp only; rw [Nat.succ_mul]; omega)

private lemma exists_coupling_of_path {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (U : Fin m → M) (V : Fin n → M) (r : ℝ)
    (P : MonotoneClosedPath m n) (hP : P.cost U V ≤ r) :
    ∃ (sU : Fin m) (sV : Fin n) (L : Coupling m n),
      couplingCost (cyclicShift U sU.val) (cyclicShift V sV.val) L ≤ r := by
  classical
  let l := P.pts.length
  have hl : 0 < l := List.length_pos_iff.mpr P.nonempty
  let seq : ℕ → ℕ × ℕ := fun t ↦
    let p := P.pts[t % l]'(Nat.mod_lt _ hl)
    ((t / l) * m + p.1.val, (t / l) * n + p.2.val)
  have hstep : ∀ t, UnrolledStep (seq t) (seq (t + 1)) := unrolledStep_from_path P
  have hper : ∀ t, seq (t + l) = ((seq t).1 + m, (seq t).2 + n) := by
    intro t
    have hdiv : (t + l) / l = t / l + 1 := Nat.add_div_right t hl
    have hmod : (t + l) % l = t % l := Nat.add_mod_right t l
    simp only [seq, hdiv, hmod, Nat.succ_mul]
    exact Prod.ext (by omega) (by omega)
  have hex_span : ∃ (r₀ len : ℕ), 0 < len ∧
      (seq (r₀ + (len - 1))).1 = (seq r₀).1 + m - 1 ∧
      (seq (r₀ + (len - 1))).2 = (seq r₀).2 + n - 1 := by
    by_cases hdiag : ∃ t, (seq (t + 1)).1 = (seq t).1 + 1 ∧ (seq (t + 1)).2 = (seq t).2 + 1
    · rcases hdiag with ⟨t, hx, hy⟩
      refine ⟨t + 1, l, hl, ?_, ?_⟩
      · have h1 : t + 1 + (l - 1) = t + l := by omega
        rw [h1, hper t]; dsimp only; omega
      · have h1 : t + 1 + (l - 1) = t + l := by omega
        rw [h1, hper t]; dsimp only; omega
    · have hax : ∀ t, ((seq (t + 1)).1 = (seq t).1 ∧ (seq (t + 1)).2 = (seq t).2 + 1) ∨
          ((seq (t + 1)).1 = (seq t).1 + 1 ∧ (seq (t + 1)).2 = (seq t).2) := by
        intro t
        rcases hstep t with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact absurd ⟨t, h⟩ hdiag
      have hsum_step : ∀ k, (seq k).1 + (seq k).2 = (seq 0).1 + (seq 0).2 + k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rcases hax k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      have hl_ge : 2 ≤ l := by
        have h1 := hsum_step l
        have h2 : (seq l).1 = (seq 0).1 + m := by simpa using congrArg Prod.fst (hper 0)
        have h3 : (seq l).2 = (seq 0).2 + n := by simpa using congrArg Prod.snd (hper 0)
        omega
      have hex_right : ∃ t, (seq (t + 1)).1 = (seq t).1 + 1 := by
        by_contra hnone
        have hall : ∀ k, (seq k).1 = (seq 0).1 := by
          intro k
          induction k with
          | zero => rfl
          | succ k ih =>
            rcases hax k with ⟨h1, _⟩ | ⟨h1, _⟩
            · omega
            · exact absurd ⟨k, h1⟩ hnone
        have h2 : (seq l).1 = (seq 0).1 + m := by simpa using congrArg Prod.fst (hper 0)
        have := hall l
        omega
      rcases hex_right with ⟨t₁, ht₁⟩
      have hex_up_after : ∃ d, (seq (t₁ + d + 1)).2 = (seq (t₁ + d)).2 + 1 := by
        by_contra hnone
        have hall : ∀ d, (seq (t₁ + d)).2 = (seq t₁).2 := by
          intro d
          induction d with
          | zero => simp
          | succ d ih =>
            rcases hax (t₁ + d) with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact absurd ⟨d, h2⟩ hnone
            · rw [show t₁ + (d + 1) = t₁ + d + 1 by omega]; omega
        have hp : (seq (t₁ + l)).2 = (seq t₁).2 + n := congrArg Prod.snd (hper t₁)
        have := hall l
        omega
      let d₀ := Nat.find hex_up_after
      have hd₀_up : (seq (t₁ + d₀ + 1)).2 = (seq (t₁ + d₀)).2 + 1 := Nat.find_spec hex_up_after
      have hd₀_pos : 0 < d₀ := by
        by_contra h0
        have heq : d₀ = 0 := by omega
        have h0' : (seq (t₁ + 1)).2 = (seq t₁).2 + 1 := by
          simpa [heq] using hd₀_up
        rcases hax t₁ with ⟨h1, _⟩ | ⟨_, h2⟩ <;> omega
      have hd₀_prev_not_up : ¬ ((seq (t₁ + (d₀ - 1) + 1)).2 = (seq (t₁ + (d₀ - 1))).2 + 1) :=
        Nat.find_min hex_up_after (by omega : d₀ - 1 < d₀)
      let t := t₁ + (d₀ - 1)
      have ht_right : (seq (t + 1)).1 = (seq t).1 + 1 ∧ (seq (t + 1)).2 = (seq t).2 := by
        rcases hax t with ⟨_, h2⟩ | h
        · exact absurd h2 hd₀_prev_not_up
        · exact h
      have ht_up : (seq (t + 2)).1 = (seq (t + 1)).1 ∧ (seq (t + 2)).2 = (seq (t + 1)).2 + 1 := by
        have h1 : t + 1 = t₁ + d₀ := by omega
        rw [show t + 2 = t₁ + d₀ + 1 by omega, h1]
        rcases hax (t₁ + d₀) with h | ⟨_, h2⟩
        · exact h
        · omega
      refine ⟨t + 2, l - 1, by omega, ?_, ?_⟩
      · have h1 : t + 2 + (l - 1 - 1) = t + l := by omega
        rw [h1, hper t]; dsimp only; omega
      · have h1 : t + 2 + (l - 1 - 1) = t + l := by omega
        rw [h1, hper t]; dsimp only; omega
  rcases hex_span with ⟨r₀, len, hlen, hx_end, hy_end⟩
  have hx_lt : ∀ k < len, (seq (r₀ + k)).1 - (seq r₀).1 < m := by
    intro k hk
    have := (unrolledStep_mono hstep (by omega : r₀ + k ≤ r₀ + (len - 1))).1
    omega
  have hy_lt : ∀ k < len, (seq (r₀ + k)).2 - (seq r₀).2 < n := by
    intro k hk
    have := (unrolledStep_mono hstep (by omega : r₀ + k ≤ r₀ + (len - 1))).2
    omega
  let sU : Fin m := ⟨(seq r₀).1 % m, Nat.mod_lt _ hm⟩
  let sV : Fin n := ⟨(seq r₀).2 % n, Nat.mod_lt _ hn⟩
  let pairs : List (Fin m × Fin n) :=
    (List.finRange len).map fun k ↦
      (⟨(seq (r₀ + k.val)).1 - (seq r₀).1, hx_lt k.val k.isLt⟩,
       ⟨(seq (r₀ + k.val)).2 - (seq r₀).2, hy_lt k.val k.isLt⟩)
  have hpairs_ne : pairs ≠ [] := by simp [pairs, List.finRange_eq_nil_iff, hlen.ne']
  let L : Coupling m n :=
    { pairs := pairs
      nonempty := hpairs_ne
      head_fst := by
        rw [List.head_eq_getElem_zero]
        simp [pairs]
      head_snd := by
        rw [List.head_eq_getElem_zero]
        simp [pairs]
      last_fst := by
        rw [List.getLast_eq_getElem]
        simp only [pairs, List.length_map, List.length_finRange, List.getElem_map,
          List.getElem_finRange, Fin.val_cast]
        omega
      last_snd := by
        rw [List.getLast_eq_getElem]
        simp only [pairs, List.length_map, List.length_finRange, List.getElem_map,
          List.getElem_finRange, Fin.val_cast]
        omega
      isChain := by
        rw [List.isChain_iff_getElem]
        intro k hk
        simp only [pairs, List.length_map, List.length_finRange] at hk
        simp only [pairs, List.getElem_map, List.getElem_finRange, Fin.val_cast]
        rw [couplingStep_iff]
        have hs := hstep (r₀ + k)
        have hmo := unrolledStep_mono hstep (by omega : r₀ ≤ r₀ + k)
        have hx1 := hmo.1
        have hy1 := hmo.2
        rw [show r₀ + k + 1 = r₀ + (k + 1) by omega] at hs
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨Or.inl (by dsimp only; omega), Or.inr (by dsimp only; omega), ?_⟩
          intro heq
          have h2' := congrArg (fun q : Fin m × Fin n ↦ q.2.val) heq
          dsimp only at h2'
          omega
        · refine ⟨Or.inr (by dsimp only; omega), Or.inl (by dsimp only; omega), ?_⟩
          intro heq
          have h1' := congrArg (fun q : Fin m × Fin n ↦ q.1.val) heq
          dsimp only at h1'
          omega
        · refine ⟨Or.inr (by dsimp only; omega), Or.inr (by dsimp only; omega), ?_⟩
          intro heq
          have h1' := congrArg (fun q : Fin m × Fin n ↦ q.1.val) heq
          dsimp only at h1'
          omega }
  refine ⟨sU, sV, L, (couplingCost_le_iff _ _ L r).mpr fun p hp ↦ ?_⟩
  simp only [L, pairs, List.mem_map] at hp
  rcases hp with ⟨k, _, rfl⟩
  let idx := (r₀ + k.val) % l
  have hidx : idx < l := Nat.mod_lt _ hl
  have hpmem : P.pts[idx]'hidx ∈ P.pts := List.getElem_mem hidx
  have hdist := (P.cost_le_iff U V r).mp hP _ hpmem
  rw [gridDist_eq_mod] at hdist
  have hmo := unrolledStep_mono hstep (by omega : r₀ ≤ r₀ + k.val)
  have hx1 := hmo.1
  have hy1 := hmo.2
  have hxmod : ((seq (r₀ + k.val)).1 - (seq r₀).1 + sU.val) % m = (P.pts[idx]'hidx).1.val % m := by
    have hdiv := Nat.div_add_mod (seq r₀).1 m
    have hseqx : (seq (r₀ + k.val)).1 = m * ((r₀ + k.val) / l) + (P.pts[idx]'hidx).1.val := by
      dsimp only [seq, idx]; rw [Nat.mul_comm]
    have heq : ((seq (r₀ + k.val)).1 - (seq r₀).1 + (seq r₀).1 % m) + m * ((seq r₀).1 / m) =
        (P.pts[idx]'hidx).1.val + m * ((r₀ + k.val) / l) := by
      omega
    have h1 := congrArg (· % m) heq
    simpa [sU, Nat.add_mul_mod_self_left] using h1
  have hymod : ((seq (r₀ + k.val)).2 - (seq r₀).2 + sV.val) % n = (P.pts[idx]'hidx).2.val := by
    have hdiv := Nat.div_add_mod (seq r₀).2 n
    have hseqy : (seq (r₀ + k.val)).2 = n * ((r₀ + k.val) / l) + (P.pts[idx]'hidx).2.val := by
      dsimp only [seq, idx]; rw [Nat.mul_comm]
    have heq : ((seq (r₀ + k.val)).2 - (seq r₀).2 + (seq r₀).2 % n) + n * ((seq r₀).2 / n) =
        (P.pts[idx]'hidx).2.val + n * ((r₀ + k.val) / l) := by
      omega
    have h1 := congrArg (· % n) heq
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (P.pts[idx]'hidx).2.isLt] at h1
    exact h1
  rw [cyclicShift_apply, cyclicShift_apply]
  have hUeq : (⟨((seq (r₀ + k.val)).1 - (seq r₀).1 + sU.val) % m, Nat.mod_lt _ hm⟩ : Fin m) =
      ⟨(P.pts[idx]'hidx).1.val % m, Nat.mod_lt _ hm⟩ := Fin.ext hxmod
  have hVeq : (⟨((seq (r₀ + k.val)).2 - (seq r₀).2 + sV.val) % n, Nat.mod_lt _ hn⟩ : Fin n) =
      (P.pts[idx]'hidx).2 := Fin.ext hymod
  rw [hUeq, hVeq]
  exact hdist

/-- **Bridge Theorem** (`main.tex:332-338`): `δ_{dcF}(U, V) ≤ r` iff there exists a monotone closed
path on the free-space diagram `D` of cost at most `r`. -/
theorem closedDiscreteFrechetDist_le_iff_exists_path {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (U : Fin m → M) (V : Fin n → M) (r : ℝ) :
    closedDiscreteFrechetDist U V ≤ r ↔
      ∃ P : MonotoneClosedPath m n, P.cost U V ≤ r := by
  rw [closedDiscreteFrechetDist_le_iff hm hn U V r]
  constructor
  · rintro ⟨sU, sV, L, hL⟩
    exact exists_path_of_coupling hm hn U V r sU sV L hL
  · rintro ⟨P, hP⟩
    exact exists_coupling_of_path hm hn U V r P hP

/-- `closedDiscreteFrechetDist U V` is the minimum cost over all monotone closed paths on `D`. -/
theorem isLeast_closedDiscreteFrechetDist_pathCost {M : Type*} [PseudoMetricSpace M] {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (U : Fin m → M) (V : Fin n → M) :
    IsLeast { r : ℝ | ∃ P : MonotoneClosedPath m n, P.cost U V = r }
      (closedDiscreteFrechetDist U V) := by
  constructor
  · obtain ⟨P, hP⟩ := (closedDiscreteFrechetDist_le_iff_exists_path hm hn U V
      (closedDiscreteFrechetDist U V)).mp le_rfl
    have hge : closedDiscreteFrechetDist U V ≤ P.cost U V :=
      (closedDiscreteFrechetDist_le_iff_exists_path hm hn U V (P.cost U V)).mpr ⟨P, le_rfl⟩
    exact ⟨P, le_antisymm hP hge⟩
  · rintro r ⟨P, rfl⟩
    exact (closedDiscreteFrechetDist_le_iff_exists_path hm hn U V (P.cost U V)).mpr ⟨P, le_rfl⟩

end Papers.arxiv_2106_02871
