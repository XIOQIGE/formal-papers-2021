module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. V. Yashina, A. G. Tatashev, M. J. Fomina, "Discrete two-countour system with one-directional
motion", arXiv:2104.09464, https://arxiv.org/abs/2104.09464. Original paper copyright (c) 2021
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Dynamics.PeriodicPts.PreperiodicSet
public import Mathlib.Data.Rat.Init
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs

import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Discrete Two-Contour System: Canonical State Space, Transition Rule, and Limit Cycles

This module formalizes the discrete two-contour one-directional cellular automaton system of
Sections 2 and 3 of M. V. Yashina, A. G. Tatashev, and M. J. Fomina, *Discrete two-countour system
with one-directional motion* (`arXiv:2104.09464`).

Each contour $i \in \{1, 2\}$ consists of $n$ cells modeled canonically by `ZMod n` and carries a
contiguous cluster of $l_i < n$ particles indexed by its front particle
$\alpha_i \in \mathrm{ZMod}\,n$. Node $1$ lies between cells $0, 1$ on contour $1$ and cells
$d, d+1$ on contour $2$; node $2$ lies between cells $d, d+1$ on contour $1$ and cells $0, 1$ on
contour $2$.

## Main declarations

- `Papers.arxiv_2104_09464.clusterCells`, `Papers.arxiv_2104_09464.occupiesNode`: cells
  occupied by a cluster and node-occupancy predicates.
- `Papers.arxiv_2104_09464.IsAcceptable`, `Papers.arxiv_2104_09464.Delay1`,
  `Papers.arxiv_2104_09464.Delay2`, `Papers.arxiv_2104_09464.step`: acceptable state
  invariant, delay rules (including competition resolution), deterministic step map, and
  acceptability preservation (`isAcceptable_step`).
- `Papers.arxiv_2104_09464.moveCount1`, `Papers.arxiv_2104_09464.moveCount2`,
  `Papers.arxiv_2104_09464.totalMove1`, `Papers.arxiv_2104_09464.totalMove2`,
  `Papers.arxiv_2104_09464.IsFreeMotion`, `Papers.arxiv_2104_09464.EntersFreeMotion`,
  `Papers.arxiv_2104_09464.IsCollapse`, `Papers.arxiv_2104_09464.EntersCollapse`: movement
  counts, free motion, and collapse.
- `Papers.arxiv_2104_09464.limitTime`, `Papers.arxiv_2104_09464.limitPoint`,
  `Papers.arxiv_2104_09464.limitPeriod`, `Papers.arxiv_2104_09464.avgSpeed1`,
  `Papers.arxiv_2104_09464.avgSpeed2`: canonical limit-cycle representatives, period, and
  average cluster velocities $v_i = A_i / T$, together with periodic-orbit invariance and
  segment-stepping lemmas.

## Source correspondence

- Section 2 (System description, lines 70–85 of `archiv-OM-27_11_20.tex`): `clusterCells`,
  `occupiesNode`, `IsAcceptable`, `Delay1`, `Delay2`, `step`, `isAcceptable_step`.
- Section 3 (Limit cycles, average cluster speed, free motion, and collapse, lines 86–98):
  `moveCount1`, `moveCount2`, `totalMove1`, `totalMove2`, `IsFreeMotion`, `EntersFreeMotion`,
  `IsCollapse`, `EntersCollapse`, `limitTime`, `limitPoint`, `limitPeriod`, `avgSpeed1`,
  `avgSpeed2`.

## Formalization Notes

None for Sections 2–3 definitions (the typo `d \le \frac{1}{2}` in line 82 stands for `d \le n/2`
as given in line 72).
-/

public section

namespace Papers.arxiv_2104_09464

open Function

section Geometry

/-- The set of cells on `ZMod n` occupied by a contiguous cluster of length `l` whose front
particle is at cell `α`. -/
@[expose] def clusterCells (n : ℕ) (α : ZMod n) (l : ℕ) : Set (ZMod n) :=
  {c : ZMod n | ∃ k : ℕ, k < l ∧ c = α - (k : ZMod n)}

/-- Definitional unfolding of `clusterCells`. -/
lemma clusterCells_def (n : ℕ) (α : ZMod n) (l : ℕ) :
    clusterCells n α l = {c : ZMod n | ∃ k : ℕ, k < l ∧ c = α - (k : ZMod n)} :=
  rfl

/-- Membership characterization for `clusterCells`. -/
@[simp, grind =]
lemma mem_clusterCells_iff (n : ℕ) (α : ZMod n) (l : ℕ) (c : ZMod n) :
    c ∈ clusterCells n α l ↔ ∃ k : ℕ, k < l ∧ c = α - (k : ZMod n) :=
  Iff.rfl

/-- Decidability of cluster cell membership `c ∈ clusterCells n α l`. -/
instance decidableMemClusterCells (n : ℕ) (α : ZMod n) (l : ℕ) (c : ZMod n) :
    Decidable (c ∈ clusterCells n α l) :=
  decidable_of_iff (∃ k : Fin l, c = α - (k.1 : ZMod n))
    ⟨fun ⟨k, hk⟩ ↦ ⟨k.1, k.2, hk⟩, fun ⟨k, hk, h⟩ ↦ ⟨⟨k, hk⟩, h⟩⟩

/-- When `l ≤ n` and `[NeZero n]`, `c ∈ clusterCells n α l` holds if and only if
`(α - c).val < l`. -/
lemma mem_clusterCells_iff_val_sub_lt {n : ℕ} [NeZero n] {α c : ZMod n} {l : ℕ} (hl : l ≤ n) :
    c ∈ clusterCells n α l ↔ (α - c).val < l := by
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [sub_sub_cancel, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hk hl)]
    exact hk
  · intro hlt
    refine ⟨(α - c).val, hlt, ?_⟩
    rw [ZMod.natCast_zmod_val, sub_sub_self]

/-- A cluster of length `l` with front particle at `α` occupies the node situated between cells `b`
and `b + 1` on its contour if it has particles in both cells `b` and `b + 1`. -/
@[expose] def occupiesNode (n : ℕ) (α : ZMod n) (l : ℕ) (b : ZMod n) : Prop :=
  b ∈ clusterCells n α l ∧ b + 1 ∈ clusterCells n α l

/-- Definitional unfolding of `occupiesNode`. -/
lemma occupiesNode_def (n : ℕ) (α : ZMod n) (l : ℕ) (b : ZMod n) :
    occupiesNode n α l b = (b ∈ clusterCells n α l ∧ b + 1 ∈ clusterCells n α l) :=
  rfl

/-- Characterization of `occupiesNode`. -/
@[simp, grind =]
lemma occupiesNode_iff (n : ℕ) (α : ZMod n) (l : ℕ) (b : ZMod n) :
    occupiesNode n α l b ↔ b ∈ clusterCells n α l ∧ b + 1 ∈ clusterCells n α l :=
  Iff.rfl

/-- Decidability of the node occupancy predicate `occupiesNode n α l b`. -/
instance decidableOccupiesNode (n : ℕ) (α : ZMod n) (l : ℕ) (b : ZMod n) :
    Decidable (occupiesNode n α l b) :=
  inferInstanceAs (Decidable (b ∈ clusterCells n α l ∧ b + 1 ∈ clusterCells n α l))

/-- For `l < n` and `[NeZero n]`, a cluster with front particle `α` occupies node `(b, b + 1)` if
and only if `1 ≤ (α - b).val` and `(α - b).val < l`. -/
lemma occupiesNode_iff_val_sub {n : ℕ} [NeZero n] {α b : ZMod n} {l : ℕ} (hl : l < n) :
    occupiesNode n α l b ↔ 1 ≤ (α - b).val ∧ (α - b).val < l := by
  rw [occupiesNode_iff, mem_clusterCells_iff_val_sub_lt hl.le,
    mem_clusterCells_iff_val_sub_lt hl.le]
  have h1 : (α - (b + 1)).val = if α - b = 0 then n - 1 else (α - b).val - 1 := by
    have hsub : α - (b + 1) = (α - b) - 1 := by ring
    rw [hsub]
    split_ifs with h0
    · rw [h0, zero_sub]
      have hn : 0 < n := NeZero.pos n
      have hcast : (-1 : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
        rw [Nat.cast_sub hn, ZMod.natCast_self, zero_sub, Nat.cast_one]
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    · have hvpos : 1 ≤ (α - b).val := by
        by_contra hlt
        have hz : (α - b).val = 0 := by omega
        exact h0 (by rw [← ZMod.natCast_zmod_val (α - b), hz, Nat.cast_zero])
      have hvlt : (α - b).val < n := ZMod.val_lt _
      have hcast : (α - b) - 1 = (((α - b).val - 1 : ℕ) : ZMod n) := by
        rw [Nat.cast_sub hvpos, ZMod.natCast_zmod_val, Nat.cast_one]
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  rw [h1]
  split_ifs with h0
  · have hv : (α - b).val = 0 := by rw [h0, ZMod.val_zero]
    rw [hv]
    omega
  · have hvpos : 1 ≤ (α - b).val := by
      by_contra hlt
      have hz : (α - b).val = 0 := by omega
      exact h0 (by rw [← ZMod.natCast_zmod_val (α - b), hz, Nat.cast_zero])
    omega

/-- A cluster of length at most `1` never occupies any node when `l < n`. -/
lemma not_occupiesNode_of_le_one {n : ℕ} [NeZero n] {α b : ZMod n} {l : ℕ}
    (hl1 : l ≤ 1) (hl : l < n) : ¬occupiesNode n α l b := by
  rw [occupiesNode_iff_val_sub hl]
  omega

/-- Auxiliary `ZMod` residue formula when `b ≤ a` and `a - b < n`. -/
lemma val_sub_natCast_of_le {n : ℕ} {a b : ℕ} (hba : b ≤ a) (hlt : a - b < n) :
    ((a : ZMod n) - (b : ZMod n)).val = a - b := by
  have : NeZero n := ⟨by omega⟩
  have hcast : ((a : ZMod n) - (b : ZMod n)) = ((a - b : ℕ) : ZMod n) := by
    rw [Nat.cast_sub hba]
  rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- Auxiliary `ZMod` residue formula when `a < b` and `b - a ≤ n`. -/
lemma val_sub_natCast_of_lt {n : ℕ} {a b : ℕ} (hab : a < b) (hle : b - a ≤ n) :
    ((a : ZMod n) - (b : ZMod n)).val = n + a - b := by
  have : NeZero n := ⟨by omega⟩
  have hcast : ((a : ZMod n) - (b : ZMod n)) = ((n + a - b : ℕ) : ZMod n) := by
    have hle' : b ≤ n + a := by omega
    rw [Nat.cast_sub hle', Nat.cast_add, ZMod.natCast_self, zero_add]
  have hlt : n + a - b < n := by omega
  rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- Auxiliary `ZMod` equality test for natural residues in `[0, n)`. -/
lemma natCast_eq_natCast_iff_of_lt {n a b : ℕ} (ha : a < n) (hb : b < n) :
    (a : ZMod n) = (b : ZMod n) ↔ a = b := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · intro h
    have hv := congrArg ZMod.val h
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hv
  · rintro rfl; rfl

private lemma natCast_ne_zero_of_pos_lt {n d : ℕ} (hd0 : 0 < d) (hd : d < n) :
    (d : ZMod n) ≠ 0 := by
  have : NeZero n := ⟨by omega⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hd, ZMod.val_zero] at hv
  omega

end Geometry

section Dynamics

/-- A state `(α₁, α₂)` is acceptable if clusters `1` and `2` do not simultaneously occupy the same
node (node `1` is at `0` on contour `1` and `d` on contour `2`; node `2` is at `d` on contour `1`
and `0` on contour `2`). -/
@[expose] def IsAcceptable (n d l₁ l₂ : ℕ) (s : ZMod n × ZMod n) : Prop :=
  ¬(occupiesNode n s.1 l₁ 0 ∧ occupiesNode n s.2 l₂ (d : ZMod n)) ∧
    ¬(occupiesNode n s.1 l₁ (d : ZMod n) ∧ occupiesNode n s.2 l₂ 0)

/-- Definitional unfolding of `IsAcceptable`. -/
lemma isAcceptable_def (n d l₁ l₂ : ℕ) (s : ZMod n × ZMod n) :
    IsAcceptable n d l₁ l₂ s =
      (¬(occupiesNode n s.1 l₁ 0 ∧ occupiesNode n s.2 l₂ (d : ZMod n)) ∧
        ¬(occupiesNode n s.1 l₁ (d : ZMod n) ∧ occupiesNode n s.2 l₂ 0)) :=
  rfl

/-- Simp characterization of `IsAcceptable`. -/
@[simp, grind =]
lemma isAcceptable_iff (n d l₁ l₂ : ℕ) (s : ZMod n × ZMod n) :
    IsAcceptable n d l₁ l₂ s ↔
      ¬(occupiesNode n s.1 l₁ 0 ∧ occupiesNode n s.2 l₂ (d : ZMod n)) ∧
        ¬(occupiesNode n s.1 l₁ (d : ZMod n) ∧ occupiesNode n s.2 l₂ 0) :=
  Iff.rfl

/-- Decidability of the state acceptability predicate `IsAcceptable n d l₁ l₂ s`. -/
instance decidableIsAcceptable (n d l₁ l₂ : ℕ) (s : ZMod n × ZMod n) :
    Decidable (IsAcceptable n d l₁ l₂ s) :=
  inferInstanceAs (Decidable (¬(occupiesNode n s.1 l₁ 0 ∧ occupiesNode n s.2 l₂ (d : ZMod n)) ∧
    ¬(occupiesNode n s.1 l₁ (d : ZMod n) ∧ occupiesNode n s.2 l₂ 0)))

/-- Cluster `1` is delayed at state `s` if either it is at node `1` (`s.1 = 0`) while cluster `2`
occupies or competes at node `1` (`occupiesNode ... d ∨ s.2 = d`), or it is at node `2`
(`s.1 = d`) while cluster `2` occupies node `2`. -/
@[expose] def Delay1 (n d l₂ : ℕ) (s : ZMod n × ZMod n) : Prop :=
  (s.1 = 0 ∧ (occupiesNode n s.2 l₂ (d : ZMod n) ∨ s.2 = (d : ZMod n))) ∨
    (s.1 = (d : ZMod n) ∧ occupiesNode n s.2 l₂ 0)

/-- Definitional unfolding of `Delay1`. -/
lemma delay1_def (n d l₂ : ℕ) (s : ZMod n × ZMod n) :
    Delay1 n d l₂ s =
      ((s.1 = 0 ∧ (occupiesNode n s.2 l₂ (d : ZMod n) ∨ s.2 = (d : ZMod n))) ∨
        (s.1 = (d : ZMod n) ∧ occupiesNode n s.2 l₂ 0)) :=
  rfl

/-- Simp characterization of `Delay1`. -/
@[simp, grind =]
lemma delay1_iff (n d l₂ : ℕ) (s : ZMod n × ZMod n) :
    Delay1 n d l₂ s ↔
      (s.1 = 0 ∧ (occupiesNode n s.2 l₂ (d : ZMod n) ∨ s.2 = (d : ZMod n))) ∨
        (s.1 = (d : ZMod n) ∧ occupiesNode n s.2 l₂ 0) :=
  Iff.rfl

/-- Decidability of cluster `1`'s delay predicate `Delay1 n d l₂ s`. -/
instance decidableDelay1 (n d l₂ : ℕ) (s : ZMod n × ZMod n) :
    Decidable (Delay1 n d l₂ s) :=
  inferInstanceAs (Decidable ((s.1 = 0 ∧ (occupiesNode n s.2 l₂ (d : ZMod n) ∨ s.2 = (d : ZMod n)))
    ∨ (s.1 = (d : ZMod n) ∧ occupiesNode n s.2 l₂ 0)))

/-- Cluster `2` is delayed at state `s` if either it is at node `1` (`s.2 = d`) while cluster `1`
occupies node `1`, or it is at node `2` (`s.2 = 0`) while cluster `1` occupies or competes at
node `2` (`occupiesNode ... d ∨ s.1 = d`). -/
@[expose] def Delay2 (n d l₁ : ℕ) (s : ZMod n × ZMod n) : Prop :=
  (s.2 = (d : ZMod n) ∧ occupiesNode n s.1 l₁ 0) ∨
    (s.2 = 0 ∧ (occupiesNode n s.1 l₁ (d : ZMod n) ∨ s.1 = (d : ZMod n)))

/-- Definitional unfolding of `Delay2`. -/
lemma delay2_def (n d l₁ : ℕ) (s : ZMod n × ZMod n) :
    Delay2 n d l₁ s =
      ((s.2 = (d : ZMod n) ∧ occupiesNode n s.1 l₁ 0) ∨
        (s.2 = 0 ∧ (occupiesNode n s.1 l₁ (d : ZMod n) ∨ s.1 = (d : ZMod n)))) :=
  rfl

/-- Simp characterization of `Delay2`. -/
@[simp, grind =]
lemma delay2_iff (n d l₁ : ℕ) (s : ZMod n × ZMod n) :
    Delay2 n d l₁ s ↔
      (s.2 = (d : ZMod n) ∧ occupiesNode n s.1 l₁ 0) ∨
        (s.2 = 0 ∧ (occupiesNode n s.1 l₁ (d : ZMod n) ∨ s.1 = (d : ZMod n))) :=
  Iff.rfl

/-- Decidability of cluster `2`'s delay predicate `Delay2 n d l₁ s`. -/
instance decidableDelay2 (n d l₁ : ℕ) (s : ZMod n × ZMod n) :
    Decidable (Delay2 n d l₁ s) :=
  inferInstanceAs (Decidable ((s.2 = (d : ZMod n) ∧ occupiesNode n s.1 l₁ 0) ∨
    (s.2 = 0 ∧ (occupiesNode n s.1 l₁ (d : ZMod n) ∨ s.1 = (d : ZMod n)))))

lemma not_delay1_of_ne {n d l₂ : ℕ} {s : ZMod n × ZMod n} (h0 : s.1 ≠ 0)
    (hd : s.1 ≠ (d : ZMod n)) : ¬Delay1 n d l₂ s := by
  rintro (⟨h, _⟩ | ⟨h, _⟩)
  · exact h0 h
  · exact hd h

lemma not_delay2_of_ne {n d l₁ : ℕ} {s : ZMod n × ZMod n} (h0 : s.2 ≠ 0)
    (hd : s.2 ≠ (d : ZMod n)) : ¬Delay2 n d l₁ s := by
  rintro (⟨h, _⟩ | ⟨h, _⟩)
  · exact hd h
  · exact h0 h

lemma delay1_zero_iff {n d l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₂0 : 0 < l₂)
    (hl₂ : l₂ < n) (y : ZMod n) :
    Delay1 n d l₂ (0, y) ↔ (y - (d : ZMod n)).val < l₂ := by
  have hd0' : (d : ZMod n) ≠ 0 := natCast_ne_zero_of_pos_lt hd0 (by omega)
  rw [delay1_iff]
  simp only [true_and, hd0'.symm, false_and, or_false, occupiesNode_iff_val_sub hl₂]
  constructor
  · rintro (⟨_, hlt⟩ | rfl)
    · exact hlt
    · rw [sub_self, ZMod.val_zero]; exact hl₂0
  · intro hlt
    by_cases hy : y = (d : ZMod n)
    · exact Or.inr hy
    · have hvpos : 1 ≤ (y - (d : ZMod n)).val := by
        by_contra h0
        have hz : (y - (d : ZMod n)).val = 0 := by omega
        exact hy (sub_eq_zero.mp
          (by rw [← ZMod.natCast_zmod_val (y - (d : ZMod n)), hz, Nat.cast_zero]))
      exact Or.inl ⟨hvpos, hlt⟩

lemma delay1_d_iff {n d l₂ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₂ : l₂ < n)
    (y : ZMod n) :
    Delay1 n d l₂ ((d : ZMod n), y) ↔ 1 ≤ y.val ∧ y.val < l₂ := by
  have hd0' : (d : ZMod n) ≠ 0 := natCast_ne_zero_of_pos_lt hd0 (by omega)
  rw [delay1_iff]
  simp only [hd0', false_and, true_and, false_or, occupiesNode_iff_val_sub hl₂, sub_zero]

lemma delay2_d_iff {n d l₁ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁ : l₁ < n)
    (x : ZMod n) :
    Delay2 n d l₁ (x, (d : ZMod n)) ↔ 1 ≤ x.val ∧ x.val < l₁ := by
  have hd0' : (d : ZMod n) ≠ 0 := natCast_ne_zero_of_pos_lt hd0 (by omega)
  rw [delay2_iff]
  simp only [true_and, hd0', false_and, or_false, occupiesNode_iff_val_sub hl₁, sub_zero]

lemma delay2_zero_iff {n d l₁ : ℕ} [NeZero n] (hd0 : 0 < d) (hd : 2 * d ≤ n) (hl₁0 : 0 < l₁)
    (hl₁ : l₁ < n) (x : ZMod n) :
    Delay2 n d l₁ (x, 0) ↔ (x - (d : ZMod n)).val < l₁ := by
  have hd0' : (d : ZMod n) ≠ 0 := natCast_ne_zero_of_pos_lt hd0 (by omega)
  rw [delay2_iff]
  simp only [hd0'.symm, false_and, true_and, false_or, occupiesNode_iff_val_sub hl₁]
  constructor
  · rintro (⟨_, hlt⟩ | rfl)
    · exact hlt
    · rw [sub_self, ZMod.val_zero]; exact hl₁0
  · intro hlt
    by_cases hx : x = (d : ZMod n)
    · exact Or.inr hx
    · have hvpos : 1 ≤ (x - (d : ZMod n)).val := by
        by_contra h0
        have hz : (x - (d : ZMod n)).val = 0 := by omega
        exact hx (sub_eq_zero.mp
          (by rw [← ZMod.natCast_zmod_val (x - (d : ZMod n)), hz, Nat.cast_zero]))
      exact Or.inl ⟨hvpos, hlt⟩

/-- Single discrete time-step transition of the two-contour system. -/
@[expose] def step (n d l₁ l₂ : ℕ) (s : ZMod n × ZMod n) : ZMod n × ZMod n :=
  (if Delay1 n d l₂ s then s.1 else s.1 + 1, if Delay2 n d l₁ s then s.2 else s.2 + 1)

/-- Definitional unfolding of `step`. -/
lemma step_def (n d l₁ l₂ : ℕ) (s : ZMod n × ZMod n) :
    step n d l₁ l₂ s =
      (if Delay1 n d l₂ s then s.1 else s.1 + 1, if Delay2 n d l₁ s then s.2 else s.2 + 1) :=
  rfl

/-- First coordinate of `step`. -/
@[simp, grind =]
lemma step_fst (n d l₁ l₂ : ℕ) (s : ZMod n × ZMod n) :
    (step n d l₁ l₂ s).1 = if Delay1 n d l₂ s then s.1 else s.1 + 1 :=
  rfl

/-- Second coordinate of `step`. -/
@[simp, grind =]
lemma step_snd (n d l₁ l₂ : ℕ) (s : ZMod n × ZMod n) :
    (step n d l₁ l₂ s).2 = if Delay2 n d l₁ s then s.2 else s.2 + 1 :=
  rfl

private lemma occupiesNode_succ_of_not_eq {n : ℕ} [NeZero n] {α b : ZMod n} {l : ℕ}
    (hl : l < n) (hocc : occupiesNode n (α + 1) l b) (hne : α ≠ b) :
    occupiesNode n α l b := by
  rw [occupiesNode_iff_val_sub hl] at hocc ⊢
  have hneq0 : (α - b) ≠ 0 := sub_ne_zero.mpr hne
  have hvpos : 1 ≤ (α - b).val := by
    by_contra hlt
    have hz : (α - b).val = 0 := by omega
    exact hneq0 (by rw [← ZMod.natCast_zmod_val (α - b), hz, Nat.cast_zero])
  have hv_lt : (α - b).val < n := ZMod.val_lt _
  have hsucc : ((α + 1) - b).val = if (α - b).val + 1 = n then 0 else (α - b).val + 1 := by
    have heq : (α + 1) - b = (((α - b).val + 1 : ℕ) : ZMod n) := by
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    rw [heq, ZMod.val_natCast]
    split_ifs with hfull
    · rw [hfull, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [hsucc] at hocc
  split_ifs at hocc with hfull <;> omega

private lemma step_fst_of_delay {n d l₁ l₂ : ℕ} {s : ZMod n × ZMod n} (h : Delay1 n d l₂ s) :
    (step n d l₁ l₂ s).1 = s.1 := by
  rw [step_fst]; split_ifs; rfl

private lemma step_fst_of_not_delay {n d l₁ l₂ : ℕ} {s : ZMod n × ZMod n} (h : ¬Delay1 n d l₂ s) :
    (step n d l₁ l₂ s).1 = s.1 + 1 := by
  rw [step_fst]; split_ifs; rfl

private lemma step_snd_of_delay {n d l₁ l₂ : ℕ} {s : ZMod n × ZMod n} (h : Delay2 n d l₁ s) :
    (step n d l₁ l₂ s).2 = s.2 := by
  rw [step_snd]; split_ifs; rfl

private lemma step_snd_of_not_delay {n d l₁ l₂ : ℕ} {s : ZMod n × ZMod n} (h : ¬Delay2 n d l₁ s) :
    (step n d l₁ l₂ s).2 = s.2 + 1 := by
  rw [step_snd]; split_ifs; rfl

/-- If `(α, β)` is acceptable and `l₁, l₂ < n`, then `step n d l₁ l₂ (α, β)` is also
acceptable. -/
theorem isAcceptable_step {n d l₁ l₂ : ℕ} [NeZero n] (hl₁ : l₁ < n) (hl₂ : l₂ < n)
    {s : ZMod n × ZMod n} (hs : IsAcceptable n d l₁ l₂ s) :
    IsAcceptable n d l₁ l₂ (step n d l₁ l₂ s) := by
  rcases hs with ⟨hnode1, hnode2⟩
  refine ⟨?_, ?_⟩
  · rintro ⟨ho1, ho2⟩
    by_cases hd1 : Delay1 n d l₂ s <;> by_cases hd2 : Delay2 n d l₁ s
    · rw [step_fst_of_delay hd1] at ho1; rw [step_snd_of_delay hd2] at ho2
      exact hnode1 ⟨ho1, ho2⟩
    · rw [step_fst_of_delay hd1] at ho1; rw [step_snd_of_not_delay hd2] at ho2
      by_cases heq2 : s.2 = (d : ZMod n)
      · exact hd2 (Or.inl ⟨heq2, ho1⟩)
      · exact hnode1 ⟨ho1, occupiesNode_succ_of_not_eq hl₂ ho2 heq2⟩
    · rw [step_fst_of_not_delay hd1] at ho1; rw [step_snd_of_delay hd2] at ho2
      by_cases heq1 : s.1 = 0
      · exact hd1 (Or.inl ⟨heq1, Or.inl ho2⟩)
      · exact hnode1 ⟨occupiesNode_succ_of_not_eq hl₁ ho1 heq1, ho2⟩
    · rw [step_fst_of_not_delay hd1] at ho1; rw [step_snd_of_not_delay hd2] at ho2
      by_cases heq1 : s.1 = 0 <;> by_cases heq2 : s.2 = (d : ZMod n)
      · exact hd1 (Or.inl ⟨heq1, Or.inr heq2⟩)
      · exact hd1 (Or.inl ⟨heq1, Or.inl (occupiesNode_succ_of_not_eq hl₂ ho2 heq2)⟩)
      · exact hd2 (Or.inl ⟨heq2, occupiesNode_succ_of_not_eq hl₁ ho1 heq1⟩)
      · exact hnode1 ⟨occupiesNode_succ_of_not_eq hl₁ ho1 heq1,
          occupiesNode_succ_of_not_eq hl₂ ho2 heq2⟩
  · rintro ⟨ho1, ho2⟩
    by_cases hd1 : Delay1 n d l₂ s <;> by_cases hd2 : Delay2 n d l₁ s
    · rw [step_fst_of_delay hd1] at ho1; rw [step_snd_of_delay hd2] at ho2
      exact hnode2 ⟨ho1, ho2⟩
    · rw [step_fst_of_delay hd1] at ho1; rw [step_snd_of_not_delay hd2] at ho2
      by_cases heq2 : s.2 = 0
      · exact hd2 (Or.inr ⟨heq2, Or.inl ho1⟩)
      · exact hnode2 ⟨ho1, occupiesNode_succ_of_not_eq hl₂ ho2 heq2⟩
    · rw [step_fst_of_not_delay hd1] at ho1; rw [step_snd_of_delay hd2] at ho2
      by_cases heq1 : s.1 = (d : ZMod n)
      · exact hd1 (Or.inr ⟨heq1, ho2⟩)
      · exact hnode2 ⟨occupiesNode_succ_of_not_eq hl₁ ho1 heq1, ho2⟩
    · rw [step_fst_of_not_delay hd1] at ho1; rw [step_snd_of_not_delay hd2] at ho2
      by_cases heq1 : s.1 = (d : ZMod n) <;> by_cases heq2 : s.2 = 0
      · exact hd2 (Or.inr ⟨heq2, Or.inr heq1⟩)
      · exact hd1 (Or.inr ⟨heq1, occupiesNode_succ_of_not_eq hl₂ ho2 heq2⟩)
      · exact hd2 (Or.inr ⟨heq2, Or.inl (occupiesNode_succ_of_not_eq hl₁ ho1 heq1)⟩)
      · exact hnode2 ⟨occupiesNode_succ_of_not_eq hl₁ ho1 heq1,
          occupiesNode_succ_of_not_eq hl₂ ho2 heq2⟩

/-- Acceptability is preserved along arbitrary forward iterates of `step`. -/
lemma isAcceptable_iterate_step {n d l₁ l₂ : ℕ} [NeZero n] (hl₁ : l₁ < n) (hl₂ : l₂ < n)
    {s : ZMod n × ZMod n} (hs : IsAcceptable n d l₁ l₂ s) (t : ℕ) :
    IsAcceptable n d l₁ l₂ ((step n d l₁ l₂)^[t] s) := by
  induction t with
  | zero => exact hs
  | succ t ih =>
    rw [iterate_succ_apply']
    exact isAcceptable_step hl₁ hl₂ ih

end Dynamics

section Velocities

/-- Indicator `1` if cluster `1` advances at state `s`, and `0` if delayed. -/
@[expose] def moveCount1 (n d l₂ : ℕ) (s : ZMod n × ZMod n) : ℕ :=
  if Delay1 n d l₂ s then 0 else 1

/-- Indicator `1` if cluster `2` advances at state `s`, and `0` if delayed. -/
@[expose] def moveCount2 (n d l₁ : ℕ) (s : ZMod n × ZMod n) : ℕ :=
  if Delay2 n d l₁ s then 0 else 1

/-- Definitional unfolding of `moveCount1`. -/
lemma moveCount1_def (n d l₂ : ℕ) (s : ZMod n × ZMod n) :
    moveCount1 n d l₂ s = if Delay1 n d l₂ s then 0 else 1 :=
  rfl

/-- Definitional unfolding of `moveCount2`. -/
lemma moveCount2_def (n d l₁ : ℕ) (s : ZMod n × ZMod n) :
    moveCount2 n d l₁ s = if Delay2 n d l₁ s then 0 else 1 :=
  rfl

lemma moveCount1_of_delay {n d l₂ : ℕ} {s : ZMod n × ZMod n} (h : Delay1 n d l₂ s) :
    moveCount1 n d l₂ s = 0 := by
  rw [moveCount1_def]; split_ifs; rfl

lemma moveCount1_of_not_delay {n d l₂ : ℕ} {s : ZMod n × ZMod n} (h : ¬Delay1 n d l₂ s) :
    moveCount1 n d l₂ s = 1 := by
  rw [moveCount1_def]; split_ifs; rfl

lemma moveCount2_of_delay {n d l₁ : ℕ} {s : ZMod n × ZMod n} (h : Delay2 n d l₁ s) :
    moveCount2 n d l₁ s = 0 := by
  rw [moveCount2_def]; split_ifs; rfl

lemma moveCount2_of_not_delay {n d l₁ : ℕ} {s : ZMod n × ZMod n} (h : ¬Delay2 n d l₁ s) :
    moveCount2 n d l₁ s = 1 := by
  rw [moveCount2_def]; split_ifs; rfl

/-- Total number of transitions made by cluster `1` in `T` steps starting from `s`. -/
@[expose] def totalMove1 (n d l₁ l₂ T : ℕ) (s : ZMod n × ZMod n) : ℕ :=
  ∑ t ∈ Finset.range T, moveCount1 n d l₂ ((step n d l₁ l₂)^[t] s)

/-- Total number of transitions made by cluster `2` in `T` steps starting from `s`. -/
@[expose] def totalMove2 (n d l₁ l₂ T : ℕ) (s : ZMod n × ZMod n) : ℕ :=
  ∑ t ∈ Finset.range T, moveCount2 n d l₁ ((step n d l₁ l₂)^[t] s)

/-- Definitional unfolding of `totalMove1`. -/
lemma totalMove1_def (n d l₁ l₂ T : ℕ) (s : ZMod n × ZMod n) :
    totalMove1 n d l₁ l₂ T s =
      ∑ t ∈ Finset.range T, moveCount1 n d l₂ ((step n d l₁ l₂)^[t] s) :=
  rfl

/-- Definitional unfolding of `totalMove2`. -/
lemma totalMove2_def (n d l₁ l₂ T : ℕ) (s : ZMod n × ZMod n) :
    totalMove2 n d l₁ l₂ T s =
      ∑ t ∈ Finset.range T, moveCount2 n d l₁ ((step n d l₁ l₂)^[t] s) :=
  rfl

@[simp]
lemma totalMove1_zero (n d l₁ l₂ : ℕ) (s : ZMod n × ZMod n) :
    totalMove1 n d l₁ l₂ 0 s = 0 := by
  simp [totalMove1_def]

@[simp]
lemma totalMove2_zero (n d l₁ l₂ : ℕ) (s : ZMod n × ZMod n) :
    totalMove2 n d l₁ l₂ 0 s = 0 := by
  simp [totalMove2_def]

@[simp]
lemma totalMove1_one (n d l₁ l₂ : ℕ) (s : ZMod n × ZMod n) :
    totalMove1 n d l₁ l₂ 1 s = moveCount1 n d l₂ s := by
  rw [totalMove1_def, Finset.sum_range_one, iterate_zero_apply]

@[simp]
lemma totalMove2_one (n d l₁ l₂ : ℕ) (s : ZMod n × ZMod n) :
    totalMove2 n d l₁ l₂ 1 s = moveCount2 n d l₁ s := by
  rw [totalMove2_def, Finset.sum_range_one, iterate_zero_apply]

lemma totalMove1_add (n d l₁ l₂ a b : ℕ) (s : ZMod n × ZMod n) :
    totalMove1 n d l₁ l₂ (a + b) s =
      totalMove1 n d l₁ l₂ a s + totalMove1 n d l₁ l₂ b ((step n d l₁ l₂)^[a] s) := by
  simp only [totalMove1_def, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← iterate_add_apply, add_comm t a]

lemma totalMove2_add (n d l₁ l₂ a b : ℕ) (s : ZMod n × ZMod n) :
    totalMove2 n d l₁ l₂ (a + b) s =
      totalMove2 n d l₁ l₂ a s + totalMove2 n d l₁ l₂ b ((step n d l₁ l₂)^[a] s) := by
  simp only [totalMove2_def, Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← iterate_add_apply, add_comm t a]

lemma totalMove1_le (n d l₁ l₂ T : ℕ) (s : ZMod n × ZMod n) :
    totalMove1 n d l₁ l₂ T s ≤ T := by
  calc totalMove1 n d l₁ l₂ T s
      ≤ ∑ _t ∈ Finset.range T, 1 := Finset.sum_le_sum fun _ _ ↦ by
        rw [moveCount1_def]; split_ifs <;> omega
    _ = T := by simp

lemma totalMove2_le (n d l₁ l₂ T : ℕ) (s : ZMod n × ZMod n) :
    totalMove2 n d l₁ l₂ T s ≤ T := by
  calc totalMove2 n d l₁ l₂ T s
      ≤ ∑ _t ∈ Finset.range T, 1 := Finset.sum_le_sum fun _ _ ↦ by
        rw [moveCount2_def]; split_ifs <;> omega
    _ = T := by simp

/-- After `t` steps, the first coordinate equals `s.1 + totalMove1 n d l₁ l₂ t s` in `ZMod n`. -/
lemma iterate_step_fst_eq (n d l₁ l₂ t : ℕ) (s : ZMod n × ZMod n) :
    ((step n d l₁ l₂)^[t] s).1 = s.1 + (totalMove1 n d l₁ l₂ t s : ZMod n) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [iterate_succ_apply', step_fst, ih, totalMove1_add, Nat.cast_add, add_assoc]
    rw [totalMove1_one, moveCount1_def]
    split_ifs <;> simp

/-- After `t` steps, the second coordinate equals `s.2 + totalMove2 n d l₁ l₂ t s` in `ZMod n`. -/
lemma iterate_step_snd_eq (n d l₁ l₂ t : ℕ) (s : ZMod n × ZMod n) :
    ((step n d l₁ l₂)^[t] s).2 = s.2 + (totalMove2 n d l₁ l₂ t s : ZMod n) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [iterate_succ_apply', step_snd, ih, totalMove2_add, Nat.cast_add, add_assoc]
    rw [totalMove2_one, moveCount2_def]
    split_ifs <;> simp

/-- Over any periodic orbit `(step^[T] p = p)`, `n` divides `totalMove1 n d l₁ l₂ T p`. -/
lemma dvd_totalMove1_of_isPeriodicPt {n d l₁ l₂ T : ℕ} {p : ZMod n × ZMod n}
    (hp : IsPeriodicPt (step n d l₁ l₂) T p) :
    n ∣ totalMove1 n d l₁ l₂ T p := by
  have hfst : p.1 + (totalMove1 n d l₁ l₂ T p : ZMod n) = p.1 := by
    rw [← iterate_step_fst_eq, hp.eq]
  have hz : ((totalMove1 n d l₁ l₂ T p : ℕ) : ZMod n) = 0 := add_eq_left.mp hfst
  exact (ZMod.natCast_eq_zero_iff (totalMove1 n d l₁ l₂ T p) n).mp hz

/-- Over any periodic orbit `(step^[T] p = p)`, `n` divides `totalMove2 n d l₁ l₂ T p`. -/
lemma dvd_totalMove2_of_isPeriodicPt {n d l₁ l₂ T : ℕ} {p : ZMod n × ZMod n}
    (hp : IsPeriodicPt (step n d l₁ l₂) T p) :
    n ∣ totalMove2 n d l₁ l₂ T p := by
  have hsnd : p.2 + (totalMove2 n d l₁ l₂ T p : ZMod n) = p.2 := by
    rw [← iterate_step_snd_eq, hp.eq]
  have hz : ((totalMove2 n d l₁ l₂ T p : ℕ) : ZMod n) = 0 := add_eq_left.mp hsnd
  exact (ZMod.natCast_eq_zero_iff (totalMove2 n d l₁ l₂ T p) n).mp hz

/-- A state `s` is in a state of free motion if neither cluster is ever delayed from `s` onward. -/
def IsFreeMotion (n d l₁ l₂ : ℕ) (s : ZMod n × ZMod n) : Prop :=
  ∀ t : ℕ, ¬Delay1 n d l₂ ((step n d l₁ l₂)^[t] s) ∧ ¬Delay2 n d l₁ ((step n d l₁ l₂)^[t] s)

/-- Definitional unfolding of `IsFreeMotion`. -/
lemma isFreeMotion_def (n d l₁ l₂ : ℕ) (s : ZMod n × ZMod n) :
    IsFreeMotion n d l₁ l₂ s =
      ∀ t : ℕ, ¬Delay1 n d l₂ ((step n d l₁ l₂)^[t] s) ∧
        ¬Delay2 n d l₁ ((step n d l₁ l₂)^[t] s) := by
  rfl

/-- A state `s` enters a state of free motion if some forward iterate of `s` is in free motion. -/
def EntersFreeMotion (n d l₁ l₂ : ℕ) (s : ZMod n × ZMod n) : Prop :=
  ∃ t₀ : ℕ, IsFreeMotion n d l₁ l₂ ((step n d l₁ l₂)^[t₀] s)

/-- Definitional unfolding of `EntersFreeMotion`. -/
lemma entersFreeMotion_def (n d l₁ l₂ : ℕ) (s : ZMod n × ZMod n) :
    EntersFreeMotion n d l₁ l₂ s =
      ∃ t₀ : ℕ, IsFreeMotion n d l₁ l₂ ((step n d l₁ l₂)^[t₀] s) := by
  rfl

/-- A state `s` is in a state of collapse if neither cluster ever moves from `s` onward. -/
def IsCollapse (n d l₁ l₂ : ℕ) (s : ZMod n × ZMod n) : Prop :=
  ∀ t : ℕ, Delay1 n d l₂ ((step n d l₁ l₂)^[t] s) ∧ Delay2 n d l₁ ((step n d l₁ l₂)^[t] s)

/-- Definitional unfolding of `IsCollapse`. -/
lemma isCollapse_def (n d l₁ l₂ : ℕ) (s : ZMod n × ZMod n) :
    IsCollapse n d l₁ l₂ s =
      ∀ t : ℕ, Delay1 n d l₂ ((step n d l₁ l₂)^[t] s) ∧
        Delay2 n d l₁ ((step n d l₁ l₂)^[t] s) := by
  rfl

/-- A state `s` enters collapse if some forward iterate of `s` is in a state of collapse. -/
def EntersCollapse (n d l₁ l₂ : ℕ) (s : ZMod n × ZMod n) : Prop :=
  ∃ t₀ : ℕ, IsCollapse n d l₁ l₂ ((step n d l₁ l₂)^[t₀] s)

/-- Definitional unfolding of `EntersCollapse`. -/
lemma entersCollapse_def (n d l₁ l₂ : ℕ) (s : ZMod n × ZMod n) :
    EntersCollapse n d l₁ l₂ s =
      ∃ t₀ : ℕ, IsCollapse n d l₁ l₂ ((step n d l₁ l₂)^[t₀] s) := by
  rfl

/-- A state `s` is a collapse state if and only if both clusters are delayed at `s`. -/
@[simp, grind =]
lemma isCollapse_iff_delay {n d l₁ l₂ : ℕ} {s : ZMod n × ZMod n} :
    IsCollapse n d l₁ l₂ s ↔ Delay1 n d l₂ s ∧ Delay2 n d l₁ s := by
  constructor
  · intro h; exact h 0
  · rintro ⟨hd1, hd2⟩ t
    have hfix : step n d l₁ l₂ s = s :=
      Prod.ext (step_fst_of_delay hd1) (step_snd_of_delay hd2)
    rw [IsFixedPt.iterate hfix t]
    exact ⟨hd1, hd2⟩

/-- When `2 ≤ n`, a state `s` is a collapse state if and only if `step` fixes `s`. -/
lemma isCollapse_iff_step_eq {n d l₁ l₂ : ℕ} (hn : 2 ≤ n) {s : ZMod n × ZMod n} :
    IsCollapse n d l₁ l₂ s ↔ step n d l₁ l₂ s = s := by
  have : NeZero n := ⟨by omega⟩
  rw [isCollapse_iff_delay]
  constructor
  · rintro ⟨hd1, hd2⟩
    exact Prod.ext (step_fst_of_delay hd1) (step_snd_of_delay hd2)
  · intro hfix
    have h10 : (1 : ZMod n) ≠ 0 := by
      intro h0
      have hv := congrArg ZMod.val h0
      have h1 : (1 : ZMod n).val = 1 := by
        rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      rw [h1, ZMod.val_zero] at hv
      omega
    have hfst := congrArg Prod.fst hfix
    have hsnd := congrArg Prod.snd hfix
    constructor <;> by_contra hn_d
    · rw [step_fst_of_not_delay hn_d] at hfst
      exact h10 (add_eq_left.mp hfst)
    · rw [step_snd_of_not_delay hn_d] at hsnd
      exact h10 (add_eq_left.mp hsnd)

/-- Any state reached from `s` that enters free motion witnesses `EntersFreeMotion s`. -/
lemma entersFreeMotion_of_reach {n d l₁ l₂ : ℕ} {s q : ZMod n × ZMod n} {k : ℕ}
    (hk : (step n d l₁ l₂)^[k] s = q) (hq : EntersFreeMotion n d l₁ l₂ q) :
    EntersFreeMotion n d l₁ l₂ s := by
  rcases hq with ⟨t₀, ht₀⟩
  refine ⟨t₀ + k, ?_⟩
  rw [iterate_add_apply, hk]
  exact ht₀

/-- Any state reached from `s` that enters collapse witnesses `EntersCollapse s`. -/
lemma entersCollapse_of_reach {n d l₁ l₂ : ℕ} {s q : ZMod n × ZMod n} {k : ℕ}
    (hk : (step n d l₁ l₂)^[k] s = q) (hq : EntersCollapse n d l₁ l₂ q) :
    EntersCollapse n d l₁ l₂ s := by
  rcases hq with ⟨t₀, ht₀⟩
  refine ⟨t₀ + k, ?_⟩
  rw [iterate_add_apply, hk]
  exact ht₀

/-- If `step^[T] p = p` for `0 < T` and both clusters move `T` times in `T` steps, then `p` is in
free motion. -/
lemma isFreeMotion_of_isPeriodicPt_of_totalMove {n d l₁ l₂ T : ℕ} {p : ZMod n × ZMod n}
    (hT : 0 < T) (hp : IsPeriodicPt (step n d l₁ l₂) T p)
    (hm1 : totalMove1 n d l₁ l₂ T p = T) (hm2 : totalMove2 n d l₁ l₂ T p = T) :
    IsFreeMotion n d l₁ l₂ p := by
  have hall₁ : ∀ t ∈ Finset.range T, ¬Delay1 n d l₂ ((step n d l₁ l₂)^[t] p) := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨t₀, ht₀_mem, ht₀_d⟩
    have hlt : totalMove1 n d l₁ l₂ T p < T := by
      have hsub : totalMove1 n d l₁ l₂ T p =
          (∑ t ∈ (Finset.range T).erase t₀, moveCount1 n d l₂ ((step n d l₁ l₂)^[t] p)) +
            moveCount1 n d l₂ ((step n d l₁ l₂)^[t₀] p) := by
        rw [totalMove1_def, ← Finset.sum_erase_add _ _ ht₀_mem]
      have h0 : moveCount1 n d l₂ ((step n d l₁ l₂)^[t₀] p) = 0 := moveCount1_of_delay ht₀_d
      have hsum_le :
          ∑ t ∈ (Finset.range T).erase t₀, moveCount1 n d l₂ ((step n d l₁ l₂)^[t] p) ≤
            ((Finset.range T).erase t₀).card := by
        calc ∑ t ∈ (Finset.range T).erase t₀, moveCount1 n d l₂ ((step n d l₁ l₂)^[t] p)
            ≤ ∑ _t ∈ (Finset.range T).erase t₀, 1 := Finset.sum_le_sum fun _ _ ↦ by
              rw [moveCount1_def]; split_ifs <;> omega
          _ = ((Finset.range T).erase t₀).card := by simp
      have hcard : ((Finset.range T).erase t₀).card = T - 1 := by
        rw [Finset.card_erase_of_mem ht₀_mem, Finset.card_range]
      omega
    omega
  have hall₂ : ∀ t ∈ Finset.range T, ¬Delay2 n d l₁ ((step n d l₁ l₂)^[t] p) := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨t₀, ht₀_mem, ht₀_d⟩
    have hlt : totalMove2 n d l₁ l₂ T p < T := by
      have hsub : totalMove2 n d l₁ l₂ T p =
          (∑ t ∈ (Finset.range T).erase t₀, moveCount2 n d l₁ ((step n d l₁ l₂)^[t] p)) +
            moveCount2 n d l₁ ((step n d l₁ l₂)^[t₀] p) := by
        rw [totalMove2_def, ← Finset.sum_erase_add _ _ ht₀_mem]
      have h0 : moveCount2 n d l₁ ((step n d l₁ l₂)^[t₀] p) = 0 := moveCount2_of_delay ht₀_d
      have hsum_le :
          ∑ t ∈ (Finset.range T).erase t₀, moveCount2 n d l₁ ((step n d l₁ l₂)^[t] p) ≤
            ((Finset.range T).erase t₀).card := by
        calc ∑ t ∈ (Finset.range T).erase t₀, moveCount2 n d l₁ ((step n d l₁ l₂)^[t] p)
            ≤ ∑ _t ∈ (Finset.range T).erase t₀, 1 := Finset.sum_le_sum fun _ _ ↦ by
              rw [moveCount2_def]; split_ifs <;> omega
          _ = ((Finset.range T).erase t₀).card := by simp
      have hcard : ((Finset.range T).erase t₀).card = T - 1 := by
        rw [Finset.card_erase_of_mem ht₀_mem, Finset.card_range]
      omega
    omega
  intro t
  have hmod : (step n d l₁ l₂)^[t] p = (step n d l₁ l₂)^[t % T] p :=
    (hp.iterate_mod_apply t).symm
  rw [hmod]
  exact ⟨hall₁ _ (Finset.mem_range.mpr (Nat.mod_lt t hT)),
    hall₂ _ (Finset.mem_range.mpr (Nat.mod_lt t hT))⟩

/-- If `s` is in free motion, then `s` returns to itself after `n` steps. -/
lemma isFreeMotion_periodic {n d l₁ l₂ : ℕ} {s : ZMod n × ZMod n}
    (hs : IsFreeMotion n d l₁ l₂ s) :
    (step n d l₁ l₂)^[n] s = s ∧ totalMove1 n d l₁ l₂ n s = n ∧ totalMove2 n d l₁ l₂ n s = n := by
  have hm1 : ∀ k : ℕ, totalMove1 n d l₁ l₂ k s = k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [totalMove1_add, ih, totalMove1_one, moveCount1_of_not_delay (hs k).1]
  have hm2 : ∀ k : ℕ, totalMove2 n d l₁ l₂ k s = k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [totalMove2_add, ih, totalMove2_one, moveCount2_of_not_delay (hs k).2]
  refine ⟨Prod.ext ?_ ?_, hm1 n, hm2 n⟩
  · rw [iterate_step_fst_eq, hm1 n, ZMod.natCast_self, add_zero]
  · rw [iterate_step_snd_eq, hm2 n, ZMod.natCast_self, add_zero]

/-- On a finite state space (`[NeZero n]`), every initial state `s` eventually enters a periodic
point under `step n d l₁ l₂`. -/
theorem exists_iterate_mem_periodicPts (n d l₁ l₂ : ℕ) [NeZero n] (s : ZMod n × ZMod n) :
    ∃ t₀ : ℕ, (step n d l₁ l₂)^[t₀] s ∈ periodicPts (step n d l₁ l₂) := by
  rw [← Dynamics.mem_singlePreperiodicSet_iff_exists_iterate_mem_periodicPts,
    Dynamics.singlePreperiodicSet_eq_univ_of_finite]
  trivial

/-- First time `t₀` at which the forward orbit from `s` enters `periodicPts (step n d l₁ l₂)`. -/
noncomputable def limitTime (n d l₁ l₂ : ℕ) [NeZero n] (s : ZMod n × ZMod n) : ℕ := by
  classical
  exact Nat.find (exists_iterate_mem_periodicPts n d l₁ l₂ s)

/-- Canonical entry point into the limit cycle reached from initial state `s`. -/
noncomputable def limitPoint (n d l₁ l₂ : ℕ) [NeZero n] (s : ZMod n × ZMod n) :
    ZMod n × ZMod n :=
  (step n d l₁ l₂)^[limitTime n d l₁ l₂ s] s

/-- Definitional unfolding of `limitPoint`. -/
lemma limitPoint_def (n d l₁ l₂ : ℕ) [NeZero n] (s : ZMod n × ZMod n) :
    limitPoint n d l₁ l₂ s = (step n d l₁ l₂)^[limitTime n d l₁ l₂ s] s := by
  rfl

lemma limitTime_min {n d l₁ l₂ : ℕ} [NeZero n] {s : ZMod n × ZMod n} {t₀ : ℕ}
    (ht₀ : (step n d l₁ l₂)^[t₀] s ∈ periodicPts (step n d l₁ l₂)) :
    limitTime n d l₁ l₂ s ≤ t₀ := by
  classical
  exact Nat.find_min' (exists_iterate_mem_periodicPts n d l₁ l₂ s) ht₀

lemma limitPoint_mem_periodicPts (n d l₁ l₂ : ℕ) [NeZero n] (s : ZMod n × ZMod n) :
    limitPoint n d l₁ l₂ s ∈ periodicPts (step n d l₁ l₂) := by
  classical
  exact Nat.find_spec (exists_iterate_mem_periodicPts n d l₁ l₂ s)

lemma isAcceptable_limitPoint {n d l₁ l₂ : ℕ} [NeZero n] (hl₁ : l₁ < n) (hl₂ : l₂ < n)
    {s : ZMod n × ZMod n} (hs : IsAcceptable n d l₁ l₂ s) :
    IsAcceptable n d l₁ l₂ (limitPoint n d l₁ l₂ s) :=
  isAcceptable_iterate_step hl₁ hl₂ hs _

/-- Minimal period `T` of the limit cycle reached from `s`. -/
noncomputable def limitPeriod (n d l₁ l₂ : ℕ) [NeZero n] (s : ZMod n × ZMod n) : ℕ :=
  minimalPeriod (step n d l₁ l₂) (limitPoint n d l₁ l₂ s)

/-- Definitional unfolding of `limitPeriod`. -/
lemma limitPeriod_def (n d l₁ l₂ : ℕ) [NeZero n] (s : ZMod n × ZMod n) :
    limitPeriod n d l₁ l₂ s = minimalPeriod (step n d l₁ l₂) (limitPoint n d l₁ l₂ s) := by
  rfl

lemma limitPeriod_pos (n d l₁ l₂ : ℕ) [NeZero n] (s : ZMod n × ZMod n) :
    0 < limitPeriod n d l₁ l₂ s :=
  minimalPeriod_pos_of_mem_periodicPts (limitPoint_mem_periodicPts n d l₁ l₂ s)

/-- Average speed `v₁ = A₁ / T` of cluster `1` on the limit cycle reached from `s`. -/
noncomputable def avgSpeed1 (n d l₁ l₂ : ℕ) [NeZero n] (s : ZMod n × ZMod n) : ℚ :=
  (totalMove1 n d l₁ l₂ (limitPeriod n d l₁ l₂ s) (limitPoint n d l₁ l₂ s) : ℚ) /
    limitPeriod n d l₁ l₂ s

/-- Average speed `v₂ = A₂ / T` of cluster `2` on the limit cycle reached from `s`. -/
noncomputable def avgSpeed2 (n d l₁ l₂ : ℕ) [NeZero n] (s : ZMod n × ZMod n) : ℚ :=
  (totalMove2 n d l₁ l₂ (limitPeriod n d l₁ l₂ s) (limitPoint n d l₁ l₂ s) : ℚ) /
    limitPeriod n d l₁ l₂ s

/-- Definitional unfolding of `avgSpeed1`. -/
lemma avgSpeed1_def (n d l₁ l₂ : ℕ) [NeZero n] (s : ZMod n × ZMod n) :
    avgSpeed1 n d l₁ l₂ s =
      (totalMove1 n d l₁ l₂ (limitPeriod n d l₁ l₂ s) (limitPoint n d l₁ l₂ s) : ℚ) /
        limitPeriod n d l₁ l₂ s := by
  rfl

/-- Definitional unfolding of `avgSpeed2`. -/
lemma avgSpeed2_def (n d l₁ l₂ : ℕ) [NeZero n] (s : ZMod n × ZMod n) :
    avgSpeed2 n d l₁ l₂ s =
      (totalMove2 n d l₁ l₂ (limitPeriod n d l₁ l₂ s) (limitPoint n d l₁ l₂ s) : ℚ) /
        limitPeriod n d l₁ l₂ s := by
  rfl

private lemma totalMove1_shift_eq {n d l₁ l₂ T : ℕ} {p : ZMod n × ZMod n}
    (hp : IsPeriodicPt (step n d l₁ l₂) T p) (k : ℕ) :
    totalMove1 n d l₁ l₂ T ((step n d l₁ l₂)^[k] p) = totalMove1 n d l₁ l₂ T p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih, iterate_succ_apply']
    have hsplit : totalMove1 n d l₁ l₂ (T + 1) ((step n d l₁ l₂)^[k] p) =
        totalMove1 n d l₁ l₂ T ((step n d l₁ l₂)^[k] p) +
          moveCount1 n d l₂ ((step n d l₁ l₂)^[T + k] p) := by
      rw [totalMove1_add, totalMove1_one, ← iterate_add_apply, add_comm T k]
    have hsplit2 : totalMove1 n d l₁ l₂ (1 + T) ((step n d l₁ l₂)^[k] p) =
        moveCount1 n d l₂ ((step n d l₁ l₂)^[k] p) +
          totalMove1 n d l₁ l₂ T (step n d l₁ l₂ ((step n d l₁ l₂)^[k] p)) := by
      rw [totalMove1_add, totalMove1_one, iterate_one]
    rw [add_comm T 1] at hsplit
    have hstep_eq : moveCount1 n d l₂ ((step n d l₁ l₂)^[T + k] p) =
        moveCount1 n d l₂ ((step n d l₁ l₂)^[k] p) := by
      have hk : (step n d l₁ l₂)^[T + k] p = (step n d l₁ l₂)^[k] p := by
        rw [add_comm T k, iterate_add_apply, hp.eq]
      rw [hk]
    rw [hsplit2, hstep_eq] at hsplit
    omega

private lemma totalMove2_shift_eq {n d l₁ l₂ T : ℕ} {p : ZMod n × ZMod n}
    (hp : IsPeriodicPt (step n d l₁ l₂) T p) (k : ℕ) :
    totalMove2 n d l₁ l₂ T ((step n d l₁ l₂)^[k] p) = totalMove2 n d l₁ l₂ T p := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih, iterate_succ_apply']
    have hsplit : totalMove2 n d l₁ l₂ (T + 1) ((step n d l₁ l₂)^[k] p) =
        totalMove2 n d l₁ l₂ T ((step n d l₁ l₂)^[k] p) +
          moveCount2 n d l₁ ((step n d l₁ l₂)^[T + k] p) := by
      rw [totalMove2_add, totalMove2_one, ← iterate_add_apply, add_comm T k]
    have hsplit2 : totalMove2 n d l₁ l₂ (1 + T) ((step n d l₁ l₂)^[k] p) =
        moveCount2 n d l₁ ((step n d l₁ l₂)^[k] p) +
          totalMove2 n d l₁ l₂ T (step n d l₁ l₂ ((step n d l₁ l₂)^[k] p)) := by
      rw [totalMove2_add, totalMove2_one, iterate_one]
    rw [add_comm T 1] at hsplit
    have hstep_eq : moveCount2 n d l₁ ((step n d l₁ l₂)^[T + k] p) =
        moveCount2 n d l₁ ((step n d l₁ l₂)^[k] p) := by
      have hk : (step n d l₁ l₂)^[T + k] p = (step n d l₁ l₂)^[k] p := by
        rw [add_comm T k, iterate_add_apply, hp.eq]
      rw [hk]
    rw [hsplit2, hstep_eq] at hsplit
    omega

private lemma totalMove1_mul_of_isPeriodicPt {n d l₁ l₂ T : ℕ} {p : ZMod n × ZMod n}
    (hp : IsPeriodicPt (step n d l₁ l₂) T p) (k : ℕ) :
    totalMove1 n d l₁ l₂ (k * T) p = k * totalMove1 n d l₁ l₂ T p := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkp : (step n d l₁ l₂)^[k * T] p = p := (hp.const_mul k).eq
    rw [Nat.add_one_mul, totalMove1_add, ih, hkp]
    ring

private lemma totalMove2_mul_of_isPeriodicPt {n d l₁ l₂ T : ℕ} {p : ZMod n × ZMod n}
    (hp : IsPeriodicPt (step n d l₁ l₂) T p) (k : ℕ) :
    totalMove2 n d l₁ l₂ (k * T) p = k * totalMove2 n d l₁ l₂ T p := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hkp : (step n d l₁ l₂)^[k * T] p = p := (hp.const_mul k).eq
    rw [Nat.add_one_mul, totalMove2_add, ih, hkp]
    ring

/-- Any periodic point `p` reached from `s` in `t₀` steps lies on the forward orbit of
`limitPoint s`, shares the same minimal period `limitPeriod s`, and has the same cycle moves. -/
lemma limitPoint_orbit_of_reach {n d l₁ l₂ : ℕ} [NeZero n] {s p : ZMod n × ZMod n} {t₀ : ℕ}
    (hreach : (step n d l₁ l₂)^[t₀] s = p) (hp : p ∈ periodicPts (step n d l₁ l₂)) :
    (∃ k : ℕ, (step n d l₁ l₂)^[k] p = limitPoint n d l₁ l₂ s) ∧
      minimalPeriod (step n d l₁ l₂) p = limitPeriod n d l₁ l₂ s ∧
      totalMove1 n d l₁ l₂ (limitPeriod n d l₁ l₂ s) p =
        totalMove1 n d l₁ l₂ (limitPeriod n d l₁ l₂ s) (limitPoint n d l₁ l₂ s) ∧
      totalMove2 n d l₁ l₂ (limitPeriod n d l₁ l₂ s) p =
        totalMove2 n d l₁ l₂ (limitPeriod n d l₁ l₂ s) (limitPoint n d l₁ l₂ s) := by
  set m := limitTime n d l₁ l₂ s
  have hle : m ≤ t₀ := limitTime_min (hreach ▸ hp)
  have hlp : limitPoint n d l₁ l₂ s ∈ periodicPts (step n d l₁ l₂) :=
    limitPoint_mem_periodicPts n d l₁ l₂ s
  have hstep : (step n d l₁ l₂)^[t₀ - m] (limitPoint n d l₁ l₂ s) = p := by
    rw [limitPoint_def, ← iterate_add_apply, Nat.sub_add_cancel hle, hreach]
  have hmin : minimalPeriod (step n d l₁ l₂) p = limitPeriod n d l₁ l₂ s := by
    rw [← hstep, minimalPeriod_apply_iterate hlp, limitPeriod_def]
  have hper_lp : IsPeriodicPt (step n d l₁ l₂) (limitPeriod n d l₁ l₂ s) (limitPoint n d l₁ l₂ s) :=
    isPeriodicPt_minimalPeriod _ _
  have hm1 : totalMove1 n d l₁ l₂ (limitPeriod n d l₁ l₂ s) p =
      totalMove1 n d l₁ l₂ (limitPeriod n d l₁ l₂ s) (limitPoint n d l₁ l₂ s) := by
    rw [← hstep]
    exact totalMove1_shift_eq hper_lp (t₀ - m)
  have hm2 : totalMove2 n d l₁ l₂ (limitPeriod n d l₁ l₂ s) p =
      totalMove2 n d l₁ l₂ (limitPeriod n d l₁ l₂ s) (limitPoint n d l₁ l₂ s) := by
    rw [← hstep]
    exact totalMove2_shift_eq hper_lp (t₀ - m)
  have hback : ∃ k : ℕ, (step n d l₁ l₂)^[k] p = limitPoint n d l₁ l₂ s := by
    have hTpos : 0 < limitPeriod n d l₁ l₂ s := limitPeriod_pos n d l₁ l₂ s
    let q := (t₀ - m) / limitPeriod n d l₁ l₂ s + 1
    refine ⟨q * limitPeriod n d l₁ l₂ s - (t₀ - m), ?_⟩
    rw [← hstep, ← iterate_add_apply]
    have hle_mul : t₀ - m ≤ q * limitPeriod n d l₁ l₂ s := by
      have hlt := Nat.lt_div_mul_add hTpos (a := t₀ - m)
      have hmul : q * limitPeriod n d l₁ l₂ s =
          (t₀ - m) / limitPeriod n d l₁ l₂ s * limitPeriod n d l₁ l₂ s +
            limitPeriod n d l₁ l₂ s := by
        dsimp [q]; ring
      omega
    rw [Nat.sub_add_cancel hle_mul]
    exact (hper_lp.const_mul q).eq
  exact ⟨hback, hmin, hm1, hm2⟩

/-- If `s` reaches a periodic state `p` of period `M > 0`, then `avgSpeed1 s` and `avgSpeed2 s`
equal the `M`-step cycle averages at `p`. -/
lemma avgSpeed_eq_of_reach_isPeriodicPt {n d l₁ l₂ M t₀ : ℕ} [NeZero n]
    {s p : ZMod n × ZMod n} (hM : 0 < M) (hreach : (step n d l₁ l₂)^[t₀] s = p)
    (hp : IsPeriodicPt (step n d l₁ l₂) M p) :
    avgSpeed1 n d l₁ l₂ s = (totalMove1 n d l₁ l₂ M p : ℚ) / M ∧
      avgSpeed2 n d l₁ l₂ s = (totalMove2 n d l₁ l₂ M p : ℚ) / M := by
  have hmem : p ∈ periodicPts (step n d l₁ l₂) := mk_mem_periodicPts hM hp
  obtain ⟨_, hmin, hm1, hm2⟩ := limitPoint_orbit_of_reach hreach hmem
  have hdvd : limitPeriod n d l₁ l₂ s ∣ M := by
    rw [← hmin]
    exact hp.minimalPeriod_dvd
  rcases hdvd with ⟨k, hk⟩
  have hTpos : 0 < limitPeriod n d l₁ l₂ s := limitPeriod_pos n d l₁ l₂ s
  have hkpos : 0 < k := by
    by_contra hk0
    have : k = 0 := by omega
    rw [this, mul_zero] at hk
    omega
  have hper_p : IsPeriodicPt (step n d l₁ l₂) (limitPeriod n d l₁ l₂ s) p := by
    rw [← hmin]
    exact isPeriodicPt_minimalPeriod _ _
  have hmul1 : totalMove1 n d l₁ l₂ M p = k * totalMove1 n d l₁ l₂ (limitPeriod n d l₁ l₂ s) p := by
    rw [hk, mul_comm]
    exact totalMove1_mul_of_isPeriodicPt hper_p k
  have hmul2 : totalMove2 n d l₁ l₂ M p = k * totalMove2 n d l₁ l₂ (limitPeriod n d l₁ l₂ s) p := by
    rw [hk, mul_comm]
    exact totalMove2_mul_of_isPeriodicPt hper_p k
  rw [avgSpeed1_def, avgSpeed2_def, ← hm1, ← hm2, hmul1, hmul2, hk]
  have hTq : (limitPeriod n d l₁ l₂ s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hTpos.ne'
  have hkq : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
  push_cast
  constructor <;> field_simp

/-- If `s` enters free motion, then `avgSpeed1 s = 1` and `avgSpeed2 s = 1`. -/
theorem avgSpeed_eq_one_of_entersFreeMotion {n d l₁ l₂ : ℕ} [NeZero n] {s : ZMod n × ZMod n}
    (hs : EntersFreeMotion n d l₁ l₂ s) :
    avgSpeed1 n d l₁ l₂ s = 1 ∧ avgSpeed2 n d l₁ l₂ s = 1 := by
  rcases hs with ⟨t₀, ht₀⟩
  obtain ⟨hper, hm1, hm2⟩ := isFreeMotion_periodic ht₀
  have havg := avgSpeed_eq_of_reach_isPeriodicPt (NeZero.pos n) rfl hper
  rw [hm1, hm2] at havg
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simpa [div_self hnq] using havg

/-- If `s` enters collapse, then `avgSpeed1 s = 0` and `avgSpeed2 s = 0`. -/
theorem avgSpeed_eq_zero_of_entersCollapse {n d l₁ l₂ : ℕ} [NeZero n] {s : ZMod n × ZMod n}
    (hs : EntersCollapse n d l₁ l₂ s) :
    avgSpeed1 n d l₁ l₂ s = 0 ∧ avgSpeed2 n d l₁ l₂ s = 0 := by
  rcases hs with ⟨t₀, ht₀⟩
  have hfix : IsPeriodicPt (step n d l₁ l₂) 1 ((step n d l₁ l₂)^[t₀] s) := by
    rw [IsPeriodicPt, IsFixedPt, iterate_one]
    exact Prod.ext (step_fst_of_delay (ht₀ 0).1) (step_snd_of_delay (ht₀ 0).2)
  have havg := avgSpeed_eq_of_reach_isPeriodicPt Nat.zero_lt_one rfl hfix
  have hm1 : totalMove1 n d l₁ l₂ 1 ((step n d l₁ l₂)^[t₀] s) = 0 := by
    rw [totalMove1_one]
    exact moveCount1_of_delay (ht₀ 0).1
  have hm2 : totalMove2 n d l₁ l₂ 1 ((step n d l₁ l₂)^[t₀] s) = 0 := by
    rw [totalMove2_one]
    exact moveCount2_of_delay (ht₀ 0).2
  rw [hm1, hm2] at havg
  simpa using havg

/-- Uniqueness of the limit cycle: if `q` is a periodic state and every acceptable periodic point
reaches `q`, then every acceptable periodic point lies on the forward orbit of `q` (and shares the
same minimal period). -/
lemma single_limitCycle_of_sink {n d l₁ l₂ : ℕ} (q : ZMod n × ZMod n)
    (hsink : ∀ p : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ p →
      p ∈ periodicPts (step n d l₁ l₂) → ∃ t : ℕ, (step n d l₁ l₂)^[t] p = q) :
    ∀ p : ZMod n × ZMod n, IsAcceptable n d l₁ l₂ p → p ∈ periodicPts (step n d l₁ l₂) →
      (∃ k : ℕ, (step n d l₁ l₂)^[k] q = p) ∧
        minimalPeriod (step n d l₁ l₂) p = minimalPeriod (step n d l₁ l₂) q := by
  intro p hp_acc hp_per
  obtain ⟨t, ht⟩ := hsink p hp_acc hp_per
  have hT_pos : 0 < minimalPeriod (step n d l₁ l₂) p := minimalPeriod_pos_of_mem_periodicPts hp_per
  let r := t / minimalPeriod (step n d l₁ l₂) p + 1
  have hle : t ≤ r * minimalPeriod (step n d l₁ l₂) p := by
    have hlt := Nat.lt_div_mul_add hT_pos (a := t)
    have hmul : r * minimalPeriod (step n d l₁ l₂) p =
        t / minimalPeriod (step n d l₁ l₂) p * minimalPeriod (step n d l₁ l₂) p +
          minimalPeriod (step n d l₁ l₂) p := by
      dsimp [r]; ring
    omega
  refine ⟨⟨r * minimalPeriod (step n d l₁ l₂) p - t, ?_⟩, ?_⟩
  · rw [← ht, ← iterate_add_apply, Nat.sub_add_cancel hle]
    exact ((isPeriodicPt_minimalPeriod (step n d l₁ l₂) p).const_mul r).eq
  · rw [← ht, minimalPeriod_apply_iterate hp_per]

end Velocities

section SegmentStepping

/-- Free-motion segment lemma: if neither cluster is delayed during `m` consecutive steps starting
from `(a₁, a₂)`, then after `m` steps the state is `(a₁ + m, a₂ + m)` and both clusters advance `m`
cells. -/
lemma iterate_step_free {n d l₁ l₂ : ℕ} (a₁ a₂ : ZMod n) (m : ℕ)
    (hfree : ∀ j : ℕ, j < m →
      ¬Delay1 n d l₂ (a₁ + (j : ZMod n), a₂ + (j : ZMod n)) ∧
      ¬Delay2 n d l₁ (a₁ + (j : ZMod n), a₂ + (j : ZMod n))) :
    (step n d l₁ l₂)^[m] (a₁, a₂) = (a₁ + (m : ZMod n), a₂ + (m : ZMod n)) ∧
      totalMove1 n d l₁ l₂ m (a₁, a₂) = m ∧ totalMove2 n d l₁ l₂ m (a₁, a₂) = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm := ih (fun j hj ↦ hfree j (Nat.lt_succ_of_lt hj))
    rcases hm with ⟨hpos, hm1, hm2⟩
    have hd := hfree m (Nat.lt_succ_self m)
    have hstep1 : (step n d l₁ l₂)^[m + 1] (a₁, a₂) =
        (a₁ + ((m + 1 : ℕ) : ZMod n), a₂ + ((m + 1 : ℕ) : ZMod n)) := by
      rw [iterate_succ_apply', hpos]
      refine Prod.ext ?_ ?_
      · rw [step_fst_of_not_delay hd.1]; push_cast; rw [add_assoc]
      · rw [step_snd_of_not_delay hd.2]; push_cast; rw [add_assoc]
    refine ⟨hstep1, ?_, ?_⟩
    · rw [totalMove1_add, hm1, hpos, totalMove1_one, moveCount1_of_not_delay hd.1]
    · rw [totalMove2_add, hm2, hpos, totalMove2_one, moveCount2_of_not_delay hd.2]

/-- Open-interval free-segment variant: checks delays explicitly at `j = 0` and assumes neither
cluster hits `0` or `d` for `0 < j < m`. -/
lemma iterate_step_free_open {n d l₁ l₂ : ℕ} (a₁ a₂ : ZMod n) (m : ℕ)
    (h0 : 0 < m → ¬Delay1 n d l₂ (a₁, a₂) ∧ ¬Delay2 n d l₁ (a₁, a₂))
    (hopen : ∀ j : ℕ, 0 < j → j < m →
      a₁ + (j : ZMod n) ≠ 0 ∧ a₁ + (j : ZMod n) ≠ (d : ZMod n) ∧
      a₂ + (j : ZMod n) ≠ 0 ∧ a₂ + (j : ZMod n) ≠ (d : ZMod n)) :
    (step n d l₁ l₂)^[m] (a₁, a₂) = (a₁ + (m : ZMod n), a₂ + (m : ZMod n)) ∧
      totalMove1 n d l₁ l₂ m (a₁, a₂) = m ∧ totalMove2 n d l₁ l₂ m (a₁, a₂) = m := by
  refine iterate_step_free a₁ a₂ m fun j hj ↦ ?_
  rcases Nat.eq_zero_or_pos j with rfl | hjpos
  · simpa using h0 hj
  · have hne := hopen j hjpos hj
    exact ⟨not_delay1_of_ne hne.1 hne.2.1, not_delay2_of_ne hne.2.2.1 hne.2.2.2⟩

/-- Wait-segment lemma for cluster `1`: if cluster `1` is delayed while cluster `2` is not delayed
for `m` consecutive steps starting from `(a₁, a₂)`, then after `m` steps the state is
`(a₁, a₂ + m)` with `totalMove1 = 0` and `totalMove2 = m`. -/
lemma iterate_step_wait1 {n d l₁ l₂ : ℕ} (a₁ a₂ : ZMod n) (m : ℕ)
    (hwait : ∀ j : ℕ, j < m →
      Delay1 n d l₂ (a₁, a₂ + (j : ZMod n)) ∧
      ¬Delay2 n d l₁ (a₁, a₂ + (j : ZMod n))) :
    (step n d l₁ l₂)^[m] (a₁, a₂) = (a₁, a₂ + (m : ZMod n)) ∧
      totalMove1 n d l₁ l₂ m (a₁, a₂) = 0 ∧ totalMove2 n d l₁ l₂ m (a₁, a₂) = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm := ih (fun j hj ↦ hwait j (Nat.lt_succ_of_lt hj))
    rcases hm with ⟨hpos, hm1, hm2⟩
    have hd := hwait m (Nat.lt_succ_self m)
    have hstep1 : (step n d l₁ l₂)^[m + 1] (a₁, a₂) = (a₁, a₂ + ((m + 1 : ℕ) : ZMod n)) := by
      rw [iterate_succ_apply', hpos]
      refine Prod.ext (step_fst_of_delay hd.1) ?_
      rw [step_snd_of_not_delay hd.2]; push_cast; rw [add_assoc]
    refine ⟨hstep1, ?_, ?_⟩
    · rw [totalMove1_add, hm1, hpos, totalMove1_one, moveCount1_of_delay hd.1]
    · rw [totalMove2_add, hm2, hpos, totalMove2_one, moveCount2_of_not_delay hd.2]

/-- Wait-segment lemma for cluster `2`: if cluster `2` is delayed while cluster `1` is not delayed
for `m` consecutive steps starting from `(a₁, a₂)`, then after `m` steps the state is
`(a₁ + m, a₂)` with `totalMove1 = m` and `totalMove2 = 0`. -/
lemma iterate_step_wait2 {n d l₁ l₂ : ℕ} (a₁ a₂ : ZMod n) (m : ℕ)
    (hwait : ∀ j : ℕ, j < m →
      ¬Delay1 n d l₂ (a₁ + (j : ZMod n), a₂) ∧
      Delay2 n d l₁ (a₁ + (j : ZMod n), a₂)) :
    (step n d l₁ l₂)^[m] (a₁, a₂) = (a₁ + (m : ZMod n), a₂) ∧
      totalMove1 n d l₁ l₂ m (a₁, a₂) = m ∧ totalMove2 n d l₁ l₂ m (a₁, a₂) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm := ih (fun j hj ↦ hwait j (Nat.lt_succ_of_lt hj))
    rcases hm with ⟨hpos, hm1, hm2⟩
    have hd := hwait m (Nat.lt_succ_self m)
    have hstep1 : (step n d l₁ l₂)^[m + 1] (a₁, a₂) = (a₁ + ((m + 1 : ℕ) : ZMod n), a₂) := by
      rw [iterate_succ_apply', hpos]
      refine Prod.ext ?_ (step_snd_of_delay hd.2)
      rw [step_fst_of_not_delay hd.1]; push_cast; rw [add_assoc]
    refine ⟨hstep1, ?_, ?_⟩
    · rw [totalMove1_add, hm1, hpos, totalMove1_one, moveCount1_of_not_delay hd.1]
    · rw [totalMove2_add, hm2, hpos, totalMove2_one, moveCount2_of_delay hd.2]

end SegmentStepping

end Papers.arxiv_2104_09464
