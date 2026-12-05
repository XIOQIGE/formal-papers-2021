module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Daniel W. Cranston, Jiaxi Nie, Jacques Verstraëte, and Alexandra Wesolek, "On Asymptotic Packing
of Geometric Graphs", arXiv:2111.03933, https://arxiv.org/abs/2111.03933. Original paper copyright
(c) 2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Sym.Sym2

/-!
# Convex Geometric Graphs: Cyclic Distance, Arcs, Crossings, and Convex Isomorphism

This module formalizes the combinatorial model of convex geometric graphs (CGGs) on
`SimpleGraph (Fin n)` whose vertices `0, 1, ..., n - 1` appear in clockwise cyclic order on the
boundary of their convex hull, from Section 1.2 (*Convex Geometric Graphs (CGG)*) of Cranston,
Nie, Verstraëte, and Wesolek (*On Asymptotic Packing of Geometric Graphs*, `arXiv:2111.03933`):

- **Clockwise distance and cyclic edge length**: `cwDist`, `cyclicLen`, `edgeCyclicLen`,
  `IsExtremalPair`, and dihedral symmetries `finShift`, `finReflect`.
- **Clockwise arcs, crossings, and plane CGGs**: `InOpenCwArc`, `InClosedCwArc`, `CyclicCrosses`,
  and `IsPlaneCGG`.
- **Convex isomorphism and copies in `K_n`**: `ConvexIso`, `AreConvexIso`, `cggEdgeCount`,
  `IsCyclicCw`, `IsCyclicMono`, and `CGGCopy`.

## Main declarations

- `Papers.arxiv_2111_03933.cwDist`, `Papers.arxiv_2111_03933.cyclicLen`,
  `Papers.arxiv_2111_03933.edgeCyclicLen`, `Papers.arxiv_2111_03933.finShift`,
  `Papers.arxiv_2111_03933.finReflect`, `Papers.arxiv_2111_03933.IsExtremalPair`.
- `Papers.arxiv_2111_03933.InOpenCwArc`, `Papers.arxiv_2111_03933.InClosedCwArc`,
  `Papers.arxiv_2111_03933.CyclicCrosses`, `Papers.arxiv_2111_03933.IsPlaneCGG`.
- `Papers.arxiv_2111_03933.ConvexIso`, `Papers.arxiv_2111_03933.AreConvexIso`,
  `Papers.arxiv_2111_03933.cggEdgeCount`, `Papers.arxiv_2111_03933.IsCyclicCw`,
  `Papers.arxiv_2111_03933.IsCyclicMono`, `Papers.arxiv_2111_03933.CGGCopy`.

## Source correspondence

- Section 1.2 (*Convex Geometric Graphs (CGG)*) of
  `On_Asymptotic_Packing_of_Geometric_Graphs.tex`
  (`arXiv:2111.03933`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2111_03933

/-! ### Clockwise distance, cyclic length, and dihedral symmetries -/

/-- Clockwise distance from `u` to `v` around `Fin n` in clockwise cyclic order. -/
def cwDist {n : ℕ} (u v : Fin n) : ℕ :=
  (v.val + n - u.val) % n

theorem cwDist_def {n : ℕ} (u v : Fin n) :
    cwDist u v = (v.val + n - u.val) % n :=
  rfl

/-- Cyclic length of the pair `{u, v}` in `Fin n`, i.e. the shorter arc length between `u` and
`v`. -/
def cyclicLen {n : ℕ} (u v : Fin n) : ℕ :=
  min (cwDist u v) (cwDist v u)

theorem cyclicLen_def {n : ℕ} (u v : Fin n) :
    cyclicLen u v = min (cwDist u v) (cwDist v u) :=
  rfl

/-- Symmetry of `cyclicLen`. -/
theorem cyclicLen_comm {n : ℕ} (u v : Fin n) : cyclicLen u v = cyclicLen v u :=
  min_comm _ _

/-- Cyclic length of an unordered pair (edge) in `Sym2 (Fin n)`. -/
def edgeCyclicLen {n : ℕ} (e : Sym2 (Fin n)) : ℕ :=
  Sym2.lift ⟨cyclicLen, cyclicLen_comm⟩ e

/-- Clockwise rotation of `Fin n` by `s` steps. -/
def finShift {n : ℕ} (s : ℕ) (i : Fin n) : Fin n :=
  ⟨(i.val + s) % n, Nat.mod_lt _ (Fin.pos i)⟩

theorem finShift_def {n : ℕ} (s : ℕ) (i : Fin n) :
    finShift s i = ⟨(i.val + s) % n, Nat.mod_lt _ (Fin.pos i)⟩ :=
  rfl

theorem finShift_val {n : ℕ} (s : ℕ) (i : Fin n) :
    (finShift s i).val = (i.val + s) % n :=
  rfl

/-- Reflection of `Fin n` fixing `0` and reversing clockwise cyclic order. -/
def finReflect {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(n - i.val) % n, Nat.mod_lt _ (Fin.pos i)⟩

theorem finReflect_def {n : ℕ} (i : Fin n) :
    finReflect i = ⟨(n - i.val) % n, Nat.mod_lt _ (Fin.pos i)⟩ :=
  rfl

theorem finReflect_val {n : ℕ} (i : Fin n) :
    (finReflect i).val = (n - i.val) % n :=
  rfl

/-- Two vertices of a CGG form an extremal pair if their cyclic length is `1`. -/
def IsExtremalPair {n : ℕ} (u v : Fin n) : Prop :=
  cyclicLen u v = 1

theorem IsExtremalPair_def {n : ℕ} (u v : Fin n) :
    IsExtremalPair u v ↔ cyclicLen u v = 1 :=
  Iff.rfl

@[simp]
theorem edgeCyclicLen_mk {n : ℕ} (u v : Fin n) :
    edgeCyclicLen s(u, v) = cyclicLen u v :=
  rfl

theorem isExtremalPair_iff {n : ℕ} (u v : Fin n) :
    IsExtremalPair u v ↔ cyclicLen u v = 1 :=
  Iff.rfl

theorem isExtremalPair_comm {n : ℕ} (u v : Fin n) :
    IsExtremalPair u v ↔ IsExtremalPair v u := by
  simp only [IsExtremalPair, cyclicLen_comm]

theorem cwDist_lt {n : ℕ} (u v : Fin n) : cwDist u v < n :=
  Nat.mod_lt _ (Fin.pos u)

@[simp]
theorem cwDist_self {n : ℕ} (u : Fin n) : cwDist u u = 0 := by
  have h : u.val + n - u.val = n := by omega
  simp [cwDist, h]

theorem cwDist_of_le {n : ℕ} {u v : Fin n} (h : u.val ≤ v.val) :
    cwDist u v = v.val - u.val := by
  unfold cwDist
  have h1 : v.val + n - u.val = (v.val - u.val) + n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem cwDist_of_gt {n : ℕ} {u v : Fin n} (h : v.val < u.val) :
    cwDist u v = v.val + n - u.val := by
  unfold cwDist
  exact Nat.mod_eq_of_lt (by omega)

@[simp]
theorem cwDist_eq_zero_iff {n : ℕ} {u v : Fin n} : cwDist u v = 0 ↔ u = v := by
  constructor
  · intro h
    by_cases huv : u.val ≤ v.val
    · rw [cwDist_of_le huv] at h
      exact Fin.ext (by omega)
    · rw [cwDist_of_gt (by omega)] at h
      omega
  · rintro rfl
    exact cwDist_self u

theorem cwDist_pos_iff {n : ℕ} {u v : Fin n} : 0 < cwDist u v ↔ u ≠ v := by
  rw [Nat.pos_iff_ne_zero, ne_eq, cwDist_eq_zero_iff]

/-- For distinct vertices `u ≠ v` in `Fin n`, the two clockwise arc lengths sum to `n`. -/
theorem cwDist_add_cwDist_eq {n : ℕ} {u v : Fin n} (huv : u ≠ v) :
    cwDist u v + cwDist v u = n := by
  have hne : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h | h
  · rw [cwDist_of_le (le_of_lt h), cwDist_of_gt h]; omega
  · rw [cwDist_of_gt h, cwDist_of_le (le_of_lt h)]; omega

theorem cwDist_add_cwDist_of_le {n : ℕ} {u v x : Fin n}
    (h : cwDist u x ≤ cwDist u v) : cwDist u x + cwDist x v = cwDist u v := by
  have hu := u.isLt
  have hv := v.isLt
  have hx := x.isLt
  by_cases hux : u.val ≤ x.val <;> by_cases huv : u.val ≤ v.val <;> by_cases hxv : x.val ≤ v.val
  · rw [cwDist_of_le hux, cwDist_of_le huv] at h
    rw [cwDist_of_le hux, cwDist_of_le huv, cwDist_of_le hxv]; omega
  · rw [cwDist_of_le hux, cwDist_of_le huv] at h; omega
  · rw [cwDist_of_le hux, cwDist_of_gt (u := u) (v := v) (by omega)] at h
    rw [cwDist_of_le hux, cwDist_of_gt (u := u) (v := v) (by omega), cwDist_of_le hxv]; omega
  · rw [cwDist_of_le hux, cwDist_of_gt (u := u) (v := v) (by omega)] at h
    rw [cwDist_of_le hux, cwDist_of_gt (u := u) (v := v) (by omega),
      cwDist_of_gt (u := x) (v := v) (by omega)]; omega
  · rw [cwDist_of_gt (u := u) (v := x) (by omega), cwDist_of_le huv] at h; omega
  · rw [cwDist_of_gt (u := u) (v := x) (by omega), cwDist_of_le huv] at h; omega
  · rw [cwDist_of_gt (u := u) (v := x) (by omega), cwDist_of_gt (u := u) (v := v) (by omega)] at h
    rw [cwDist_of_gt (u := u) (v := x) (by omega), cwDist_of_gt (u := u) (v := v) (by omega),
      cwDist_of_le hxv]; omega
  · rw [cwDist_of_gt (u := u) (v := x) (by omega), cwDist_of_gt (u := u) (v := v) (by omega)] at h
    omega

theorem cwDist_eq_cwDist_iff {n : ℕ} {u x y : Fin n} :
    cwDist u x = cwDist u y ↔ x = y := by
  constructor
  · intro h
    have h1 := cwDist_add_cwDist_of_le (le_of_eq h)
    have h2 : cwDist x y = 0 := by omega
    exact cwDist_eq_zero_iff.mp h2
  · rintro rfl; rfl

@[simp]
theorem cyclicLen_self {n : ℕ} (u : Fin n) : cyclicLen u u = 0 := by
  simp [cyclicLen]

@[simp]
theorem cyclicLen_eq_zero_iff {n : ℕ} {u v : Fin n} : cyclicLen u v = 0 ↔ u = v := by
  unfold cyclicLen
  constructor
  · intro h
    rcases min_eq_iff.mp h with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact cwDist_eq_zero_iff.mp h1
    · exact (cwDist_eq_zero_iff.mp h2).symm
  · rintro rfl
    simp

theorem cyclicLen_pos_iff {n : ℕ} {u v : Fin n} : 0 < cyclicLen u v ↔ u ≠ v := by
  rw [Nat.pos_iff_ne_zero, ne_eq, cyclicLen_eq_zero_iff]

theorem cyclicLen_le_cwDist {n : ℕ} (u v : Fin n) : cyclicLen u v ≤ cwDist u v :=
  min_le_left _ _

theorem cyclicLen_le_cwDist_swap {n : ℕ} (u v : Fin n) : cyclicLen u v ≤ cwDist v u :=
  min_le_right _ _

/-- Every pair of vertices in `Fin n` has cyclic length at most `n / 2`. -/
theorem cyclicLen_le_half {n : ℕ} (u v : Fin n) : cyclicLen u v ≤ n / 2 := by
  by_cases huv : u = v
  · subst huv; simp
  · have hsum := cwDist_add_cwDist_eq huv
    unfold cyclicLen
    omega

theorem edgeCyclicLen_le_half {n : ℕ} (e : Sym2 (Fin n)) : edgeCyclicLen e ≤ n / 2 := by
  induction e using Sym2.ind with
  | _ u v => exact cyclicLen_le_half u v

theorem edgeCyclicLen_pos_iff {n : ℕ} (e : Sym2 (Fin n)) :
    0 < edgeCyclicLen e ↔ ¬ e.IsDiag := by
  induction e using Sym2.ind with
  | _ u v => simp [cyclicLen_pos_iff]

theorem isExtremalPair_ne {n : ℕ} {u v : Fin n} (h : IsExtremalPair u v) : u ≠ v :=
  cyclicLen_pos_iff.mp (by rw [h]; exact Nat.one_pos)

@[simp]
theorem finShift_zero {n : ℕ} (i : Fin n) : finShift 0 i = i := by
  ext
  simp [finShift, Nat.mod_eq_of_lt i.isLt]

theorem finShift_add {n : ℕ} (s t : ℕ) (i : Fin n) :
    finShift s (finShift t i) = finShift (t + s) i := by
  ext
  simp [finShift, Nat.add_assoc]

theorem finShift_self {n : ℕ} (i : Fin n) : finShift n i = i := by
  ext
  simp [finShift, Nat.mod_eq_of_lt i.isLt]

theorem finShift_cwDist {n : ℕ} (u v : Fin n) : finShift (cwDist u v) u = v := by
  ext
  by_cases h : u.val ≤ v.val
  · simp [finShift, cwDist_of_le h, Nat.add_sub_cancel' h, Nat.mod_eq_of_lt v.isLt]
  · have hlt : v.val < u.val := by omega
    have heq : u.val + (v.val + n - u.val) = v.val + n := by omega
    simp [finShift, cwDist_of_gt hlt, heq, Nat.mod_eq_of_lt v.isLt]

theorem cwDist_finShift_right {n : ℕ} (u : Fin n) (s : ℕ) :
    cwDist u (finShift s u) = s % n := by
  have hn : 0 < n := Fin.pos u
  unfold cwDist finShift
  dsimp only
  have h1 : (u.val + s) % n < n := Nat.mod_lt _ hn
  by_cases hge : u.val ≤ (u.val + s) % n
  · have h2 : (u.val + s) % n + n - u.val = ((u.val + s) % n - u.val) + n := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h3 : u.val + ((u.val + s) % n - u.val) = (u.val + s) % n := by omega
    have h4 : (u.val + ((u.val + s) % n - u.val)) % n = (u.val + s) % n := by
      rw [h3, Nat.mod_eq_of_lt h1]
    have h5 : ((u.val + s) % n - u.val) % n = s % n :=
      Nat.ModEq.add_left_cancel' u.val h4
    rwa [Nat.mod_eq_of_lt (by omega)] at h5
  · have hlt : (u.val + s) % n < u.val := by omega
    have h2 : (u.val + s) % n + n - u.val < n := by omega
    rw [Nat.mod_eq_of_lt h2]
    have h3 : u.val + ((u.val + s) % n + n - u.val) = (u.val + s) % n + n := by omega
    have h4 : (u.val + ((u.val + s) % n + n - u.val)) % n = (u.val + s) % n := by
      rw [h3, Nat.add_mod_right, Nat.mod_eq_of_lt h1]
    have h5 : ((u.val + s) % n + n - u.val) % n = s % n :=
      Nat.ModEq.add_left_cancel' u.val h4
    rwa [Nat.mod_eq_of_lt h2] at h5

/-- Clockwise rotation preserves clockwise distance. -/
theorem cwDist_finShift {n : ℕ} (s : ℕ) (u v : Fin n) :
    cwDist (finShift s u) (finShift s v) = cwDist u v := by
  have hv : finShift s v = finShift (cwDist u v) (finShift s u) := by
    conv_lhs => rw [← finShift_cwDist u v]
    rw [finShift_add, finShift_add, Nat.add_comm]
  rw [hv, cwDist_finShift_right, Nat.mod_eq_of_lt (cwDist_lt u v)]

/-- Clockwise rotation preserves cyclic length. -/
theorem cyclicLen_finShift {n : ℕ} (s : ℕ) (u v : Fin n) :
    cyclicLen (finShift s u) (finShift s v) = cyclicLen u v := by
  simp only [cyclicLen, cwDist_finShift]

theorem edgeCyclicLen_map_finShift {n : ℕ} (s : ℕ) (e : Sym2 (Fin n)) :
    edgeCyclicLen (Sym2.map (finShift s) e) = edgeCyclicLen e := by
  induction e using Sym2.ind with
  | _ u v => simp [cyclicLen_finShift]

theorem finShift_injective {n : ℕ} (s : ℕ) : Function.Injective (finShift (n := n) s) := by
  intro u v h
  have hd : cwDist (finShift s u) (finShift s v) = 0 := by rw [h, cwDist_self]
  rw [cwDist_finShift, cwDist_eq_zero_iff] at hd
  exact hd

/-- Clockwise rotation by `s` steps as an equivalence `Fin n ≃ Fin n`. -/
def finShiftEquiv (n s : ℕ) : Fin n ≃ Fin n where
  toFun := finShift s
  invFun := finShift (n - s % n)
  left_inv i := by
    rw [finShift_add]
    ext
    have hn : 0 < n := Fin.pos i
    have hlt : s % n < n := Nat.mod_lt s hn
    have hm : (s + (n - s % n)) % n = 0 := by
      rw [← Nat.mod_add_mod, Nat.add_sub_cancel' (le_of_lt hlt), Nat.mod_self]
    rw [finShift]
    dsimp only
    rw [Nat.add_mod, hm, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    rw [finShift_add]
    ext
    have hn : 0 < n := Fin.pos i
    have hlt : s % n < n := Nat.mod_lt s hn
    have hm : ((n - s % n) + s) % n = 0 := by
      rw [← Nat.add_mod_mod, Nat.sub_add_cancel (le_of_lt hlt), Nat.mod_self]
    rw [finShift]
    dsimp only
    rw [Nat.add_mod, hm, add_zero, Nat.mod_mod, Nat.mod_eq_of_lt i.isLt]

@[simp]
theorem finShiftEquiv_apply (n s : ℕ) (i : Fin n) : finShiftEquiv n s i = finShift s i :=
  rfl

@[simp]
theorem finReflect_finReflect {n : ℕ} (i : Fin n) : finReflect (finReflect i) = i := by
  ext
  unfold finReflect
  dsimp only
  by_cases hi : i.val = 0
  · simp [hi]
  · have h1 : n - i.val < n := by omega
    rw [Nat.mod_eq_of_lt h1]
    have h2 : n - (n - i.val) = i.val := by omega
    rw [h2, Nat.mod_eq_of_lt i.isLt]

theorem finReflect_injective {n : ℕ} : Function.Injective (finReflect (n := n)) :=
  Function.LeftInverse.injective finReflect_finReflect

/-- Reflection of `Fin n` fixing `0` as an involutive equivalence `Fin n ≃ Fin n`. -/
def finReflectEquiv (n : ℕ) : Fin n ≃ Fin n where
  toFun := finReflect
  invFun := finReflect
  left_inv := finReflect_finReflect
  right_inv := finReflect_finReflect

@[simp]
theorem finReflectEquiv_apply (n : ℕ) (i : Fin n) : finReflectEquiv n i = finReflect i :=
  rfl

@[simp]
theorem finReflectEquiv_symm (n : ℕ) : (finReflectEquiv n).symm = finReflectEquiv n :=
  rfl

/-- Reflection reverses clockwise distance. -/
theorem cwDist_finReflect {n : ℕ} (u v : Fin n) :
    cwDist (finReflect u) (finReflect v) = cwDist v u := by
  unfold cwDist finReflect
  dsimp only
  by_cases hu : u.val = 0 <;> by_cases hv : v.val = 0
  · simp [hu, hv]
  · have h1 : n - v.val < n := by omega
    rw [hu, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt h1]
    simp [Nat.mod_eq_of_lt h1]
  · have h1 : n - u.val < n := by omega
    rw [hv, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt h1]
    have h2 : 0 + n - (n - u.val) = u.val := by omega
    have h3 : u.val + n - 0 = u.val + n := by omega
    rw [h2, h3, Nat.add_mod_right, Nat.mod_eq_of_lt u.isLt]
  · have hu1 : n - u.val < n := by omega
    have hv1 : n - v.val < n := by omega
    rw [Nat.mod_eq_of_lt hu1, Nat.mod_eq_of_lt hv1]
    have h2 : n - v.val + n - (n - u.val) = u.val + n - v.val := by omega
    rw [h2]

/-- Reflection preserves cyclic length. -/
theorem cyclicLen_finReflect {n : ℕ} (u v : Fin n) :
    cyclicLen (finReflect u) (finReflect v) = cyclicLen u v := by
  simp only [cyclicLen, cwDist_finReflect, min_comm]

theorem edgeCyclicLen_map_finReflect {n : ℕ} (e : Sym2 (Fin n)) :
    edgeCyclicLen (Sym2.map finReflect e) = edgeCyclicLen e := by
  induction e using Sym2.ind with
  | _ u v => simp [cyclicLen_finReflect]

/-! ### Clockwise arcs, crossings, and plane CGGs -/

/-- `x` lies strictly inside the clockwise arc from `u` to `v`. -/
def InOpenCwArc {n : ℕ} (u v x : Fin n) : Prop :=
  0 < cwDist u x ∧ cwDist u x < cwDist u v

theorem InOpenCwArc_def {n : ℕ} (u v x : Fin n) :
    InOpenCwArc u v x ↔ 0 < cwDist u x ∧ cwDist u x < cwDist u v :=
  Iff.rfl

/-- `x` lies in the closed clockwise arc from `u` to `v` (including `u` and `v`). -/
def InClosedCwArc {n : ℕ} (u v x : Fin n) : Prop :=
  cwDist u x ≤ cwDist u v

theorem InClosedCwArc_def {n : ℕ} (u v x : Fin n) :
    InClosedCwArc u v x ↔ cwDist u x ≤ cwDist u v :=
  Iff.rfl

theorem inClosedCwArc_left {n : ℕ} (u v : Fin n) : InClosedCwArc u v u := by
  simp [InClosedCwArc]

theorem inClosedCwArc_right {n : ℕ} (u v : Fin n) : InClosedCwArc u v v :=
  le_rfl

/-- Pairs `{u, v}` and `{x, y}` cross in clockwise cyclic order on `Fin n`. -/
def CyclicCrosses {n : ℕ} (u v x y : Fin n) : Prop :=
  (InOpenCwArc u v x ∧ InOpenCwArc v u y) ∨ (InOpenCwArc u v y ∧ InOpenCwArc v u x)

theorem CyclicCrosses_def {n : ℕ} (u v x y : Fin n) :
    CyclicCrosses u v x y ↔
      (InOpenCwArc u v x ∧ InOpenCwArc v u y) ∨ (InOpenCwArc u v y ∧ InOpenCwArc v u x) :=
  Iff.rfl

/-- A CGG is plane if no two of its edges cross in cyclic order. -/
def IsPlaneCGG {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ ⦃u v x y : Fin n⦄, G.Adj u v → G.Adj x y → ¬ CyclicCrosses u v x y

theorem inOpenCwArc_ne_left {n : ℕ} {u v x : Fin n} (h : InOpenCwArc u v x) : x ≠ u :=
  (cwDist_pos_iff.mp h.1).symm

theorem inOpenCwArc_ne_right {n : ℕ} {u v x : Fin n} (h : InOpenCwArc u v x) : x ≠ v := by
  rintro rfl
  exact lt_irrefl _ h.2

theorem inOpenCwArc_ne_endpoints {n : ℕ} {u v x : Fin n} (h : InOpenCwArc u v x) : u ≠ v :=
  cwDist_pos_iff.mp (lt_trans h.1 h.2)

theorem inOpenCwArc_of_inOpenCwArc_iff_not_inClosedCwArc {n : ℕ} {u v x : Fin n} (huv : u ≠ v) :
    InOpenCwArc u v x ↔ ¬ InClosedCwArc v u x := by
  unfold InOpenCwArc InClosedCwArc
  have hsum := cwDist_add_cwDist_eq huv
  by_cases hxu : x = u
  · subst hxu; simp
  by_cases hxv : x = v
  · subst hxv; simp
  have hux : 0 < cwDist u x := cwDist_pos_iff.mpr (Ne.symm hxu)
  have hxv_pos : 0 < cwDist x v := cwDist_pos_iff.mpr hxv
  have hsum_xv := cwDist_add_cwDist_eq hxv
  constructor
  · rintro ⟨_, hlt⟩ hle
    have hadd := cwDist_add_cwDist_of_le (le_of_lt hlt)
    omega
  · intro hnot
    refine ⟨hux, ?_⟩
    by_contra hge
    push Not at hge
    have hadd := cwDist_add_cwDist_of_le hge
    have hlt_n := cwDist_lt u x
    omega

theorem inClosedCwArc_iff_not_inOpenCwArc {n : ℕ} {u v x : Fin n} (huv : u ≠ v) :
    InClosedCwArc u v x ↔ ¬ InOpenCwArc v u x := by
  rw [inOpenCwArc_of_inOpenCwArc_iff_not_inClosedCwArc (Ne.symm huv), not_not]

theorem inClosedCwArc_iff_eq_or_inOpenCwArc {n : ℕ} {u v x : Fin n} :
    InClosedCwArc u v x ↔ x = u ∨ x = v ∨ InOpenCwArc u v x := by
  unfold InClosedCwArc InOpenCwArc
  constructor
  · intro h
    rcases Nat.eq_zero_or_pos (cwDist u x) with h0 | hpos
    · left; exact (cwDist_eq_zero_iff.mp h0).symm
    · rcases lt_or_eq_of_le h with hlt | heq
      · right; right; exact ⟨hpos, hlt⟩
      · right; left; exact cwDist_eq_cwDist_iff.mp heq
  · rintro (rfl | rfl | ⟨_, hlt⟩)
    · simp
    · exact le_rfl
    · exact le_of_lt hlt

@[simp]
theorem inOpenCwArc_finShift {n : ℕ} (s : ℕ) (u v x : Fin n) :
    InOpenCwArc (finShift s u) (finShift s v) (finShift s x) ↔ InOpenCwArc u v x := by
  simp only [InOpenCwArc, cwDist_finShift]

@[simp]
theorem inClosedCwArc_finShift {n : ℕ} (s : ℕ) (u v x : Fin n) :
    InClosedCwArc (finShift s u) (finShift s v) (finShift s x) ↔ InClosedCwArc u v x := by
  simp only [InClosedCwArc, cwDist_finShift]

theorem inOpenCwArc_finReflect {n : ℕ} (u v x : Fin n) :
    InOpenCwArc (finReflect u) (finReflect v) (finReflect x) ↔ InOpenCwArc v u x := by
  by_cases huv : u = v
  · subst huv; simp [InOpenCwArc]
  have hr : finReflect u ≠ finReflect v := fun h ↦ huv (finReflect_injective h)
  constructor
  · intro h
    have h1 : cwDist x u < cwDist v u := by
      simpa [InOpenCwArc, cwDist_finReflect] using h.2
    have h2 : 0 < cwDist x u := by
      simpa [InOpenCwArc, cwDist_finReflect] using h.1
    have hxu : x ≠ u := cwDist_pos_iff.mp h2
    have hxv : x ≠ v := by
      rintro rfl; exact lt_irrefl _ h1
    have hsum1 := cwDist_add_cwDist_eq hxu
    have hsum2 := cwDist_add_cwDist_eq (Ne.symm huv)
    have hsum3 := cwDist_add_cwDist_eq hxv
    by_contra hnot
    rw [inOpenCwArc_of_inOpenCwArc_iff_not_inClosedCwArc (Ne.symm huv), not_not] at hnot
    have hadd := cwDist_add_cwDist_of_le hnot
    omega
  · intro h
    have hxv : x ≠ v := inOpenCwArc_ne_left h
    have hxu : x ≠ u := inOpenCwArc_ne_right h
    have hvx : 0 < cwDist v x := h.1
    have hlt_vu : cwDist v x < cwDist v u := h.2
    have hadd := cwDist_add_cwDist_of_le (le_of_lt hlt_vu)
    have hxu_pos : 0 < cwDist x u := cwDist_pos_iff.mpr hxu
    unfold InOpenCwArc
    rw [cwDist_finReflect, cwDist_finReflect]
    exact ⟨hxu_pos, by omega⟩

theorem inClosedCwArc_finReflect {n : ℕ} (u v x : Fin n) :
    InClosedCwArc (finReflect u) (finReflect v) (finReflect x) ↔ InClosedCwArc v u x := by
  by_cases huv : u = v
  · subst huv
    simp only [InClosedCwArc, cwDist_self, Nat.le_zero, cwDist_eq_zero_iff]
    exact ⟨fun h ↦ finReflect_injective h, fun h ↦ congrArg finReflect h⟩
  have hr : finReflect u ≠ finReflect v := fun h ↦ huv (finReflect_injective h)
  rw [inClosedCwArc_iff_not_inOpenCwArc hr, inOpenCwArc_finReflect,
    ← inClosedCwArc_iff_not_inOpenCwArc (Ne.symm huv)]

/-- Characterization of `InOpenCwArc` by linear order `<` on `Fin n`. -/
theorem inOpenCwArc_iff_lt {n : ℕ} (u v x : Fin n) :
    InOpenCwArc u v x ↔ (u < x ∧ x < v) ∨ (x < v ∧ v < u) ∨ (v < u ∧ u < x) := by
  unfold InOpenCwArc
  by_cases hux : u.val ≤ x.val <;> by_cases huv : u.val ≤ v.val
  · rw [cwDist_of_le hux, cwDist_of_le huv]
    simp only [Fin.lt_def]; omega
  · rw [cwDist_of_le hux, cwDist_of_gt (by omega)]
    simp only [Fin.lt_def]; omega
  · rw [cwDist_of_gt (by omega), cwDist_of_le huv]
    simp only [Fin.lt_def]; omega
  · rw [cwDist_of_gt (by omega), cwDist_of_gt (by omega)]
    simp only [Fin.lt_def]; omega

theorem cyclicCrosses_swap_left {n : ℕ} (u v x y : Fin n) :
    CyclicCrosses u v x y ↔ CyclicCrosses v u x y := by
  unfold CyclicCrosses
  tauto

theorem cyclicCrosses_swap_right {n : ℕ} (u v x y : Fin n) :
    CyclicCrosses u v x y ↔ CyclicCrosses u v y x := by
  unfold CyclicCrosses
  tauto

private theorem cyclicCrosses_imp_symm {n : ℕ} {u v x y : Fin n}
    (h : CyclicCrosses u v x y) : CyclicCrosses x y u v := by
  have helper : ∀ a b c d : Fin n,
      InOpenCwArc a b c → InOpenCwArc b a d → InOpenCwArc c d b ∧ InOpenCwArc d c a := by
    intro a b c d h1 h2
    have hab : a ≠ b := inOpenCwArc_ne_endpoints h1
    have hda : d ≠ a := inOpenCwArc_ne_right h2
    have hac_pos : 0 < cwDist a c := h1.1
    have hac_lt : cwDist a c < cwDist a b := h1.2
    have hnot : ¬ InClosedCwArc a b d :=
      (inClosedCwArc_iff_not_inOpenCwArc hab).not.mpr (not_not.mpr h2)
    have hlt_bd : cwDist a b < cwDist a d := Nat.lt_of_not_le hnot
    have hlt_cd : cwDist a c < cwDist a d := lt_trans hac_lt hlt_bd
    have hadd_cb := cwDist_add_cwDist_of_le (le_of_lt hac_lt)
    have hadd_cd := cwDist_add_cwDist_of_le (le_of_lt hlt_cd)
    have hcb_pos : 0 < cwDist c b := by omega
    have hsum_da := cwDist_add_cwDist_eq (Ne.symm hda)
    have hcd_ne : c ≠ d := by
      intro heq; subst heq; exact lt_irrefl _ hlt_cd
    have hsum_dc := cwDist_add_cwDist_eq hcd_ne
    have hlt_ad : cwDist a d < n := cwDist_lt a d
    have hda_pos : 0 < cwDist d a := cwDist_pos_iff.mpr hda
    refine ⟨⟨hcb_pos, by omega⟩, ⟨hda_pos, ?_⟩⟩
    omega
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr (helper u v x y h1 h2)
  · exact Or.inl (helper u v y x h1 h2).symm

/-- Crossing is symmetric between the two vertex pairs. -/
theorem cyclicCrosses_symm {n : ℕ} (u v x y : Fin n) :
    CyclicCrosses u v x y ↔ CyclicCrosses x y u v :=
  ⟨cyclicCrosses_imp_symm, cyclicCrosses_imp_symm⟩

theorem cyclicCrosses_ne_left {n : ℕ} {u v x y : Fin n} (h : CyclicCrosses u v x y) : u ≠ v := by
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact inOpenCwArc_ne_endpoints h1

theorem cyclicCrosses_ne_right {n : ℕ} {u v x y : Fin n} (h : CyclicCrosses u v x y) : x ≠ y :=
  cyclicCrosses_ne_left ((cyclicCrosses_symm u v x y).mp h)

theorem cyclicCrosses_ne_fst_fst {n : ℕ} {u v x y : Fin n} (h : CyclicCrosses u v x y) : u ≠ x := by
  rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
  · exact (inOpenCwArc_ne_left h1).symm
  · exact (inOpenCwArc_ne_right h2).symm

theorem cyclicCrosses_ne_fst_snd {n : ℕ} {u v x y : Fin n} (h : CyclicCrosses u v x y) : u ≠ y :=
  cyclicCrosses_ne_fst_fst ((cyclicCrosses_swap_right u v x y).mp h)

theorem cyclicCrosses_ne_snd_fst {n : ℕ} {u v x y : Fin n} (h : CyclicCrosses u v x y) : v ≠ x :=
  cyclicCrosses_ne_fst_fst ((cyclicCrosses_swap_left u v x y).mp h)

theorem cyclicCrosses_ne_snd_snd {n : ℕ} {u v x y : Fin n} (h : CyclicCrosses u v x y) : v ≠ y :=
  cyclicCrosses_ne_fst_snd ((cyclicCrosses_swap_left u v x y).mp h)

/-- An extremal pair cannot cross any other pair of vertices. -/
theorem not_cyclicCrosses_of_isExtremalPair {n : ℕ} {u v : Fin n}
    (h : IsExtremalPair u v) (x y : Fin n) : ¬ CyclicCrosses u v x y := by
  unfold IsExtremalPair cyclicLen at h
  intro hc
  rcases min_cases (cwDist u v) (cwDist v u) with ⟨heq, _⟩ | ⟨heq, _⟩
  · rw [heq] at h
    rcases hc with ⟨⟨h1, h2⟩, _⟩ | ⟨⟨h1, h2⟩, _⟩ <;> omega
  · rw [heq] at h
    rcases hc with ⟨_, ⟨h1, h2⟩⟩ | ⟨_, ⟨h1, h2⟩⟩ <;> omega

/-- For ordered pairs `a < b` and `c < d`, cyclic crossing is equivalent to strict interleaving. -/
theorem cyclicCrosses_iff_lt {n : ℕ} {a b c d : Fin n} (hab : a < b) (hcd : c < d) :
    CyclicCrosses a b c d ↔ (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b) := by
  unfold CyclicCrosses
  rw [inOpenCwArc_iff_lt, inOpenCwArc_iff_lt, inOpenCwArc_iff_lt, inOpenCwArc_iff_lt]
  simp only [Fin.lt_def] at hab hcd ⊢
  omega

@[simp]
theorem cyclicCrosses_finShift {n : ℕ} (s : ℕ) (u v x y : Fin n) :
    CyclicCrosses (finShift s u) (finShift s v) (finShift s x) (finShift s y) ↔
      CyclicCrosses u v x y := by
  simp only [CyclicCrosses, inOpenCwArc_finShift]

@[simp]
theorem cyclicCrosses_finReflect {n : ℕ} (u v x y : Fin n) :
    CyclicCrosses (finReflect u) (finReflect v) (finReflect x) (finReflect y) ↔
      CyclicCrosses u v x y := by
  simp only [CyclicCrosses, inOpenCwArc_finReflect]
  tauto

/-! ### Convex isomorphism -/

/-- A convex isomorphism between CGGs `G₁` and `G₂` is a graph isomorphism that preserves cyclic
edge lengths between all pairs of vertices. -/
structure ConvexIso {m n : ℕ} (G₁ : SimpleGraph (Fin m)) (G₂ : SimpleGraph (Fin n)) where
  /-- The underlying bijection between vertex sets. -/
  toEquiv : Fin m ≃ Fin n
  /-- Preservation of cyclic lengths for all vertex pairs. -/
  map_cyclicLen : ∀ x y, cyclicLen (toEquiv x) (toEquiv y) = cyclicLen x y
  /-- Preservation and reflection of adjacency. -/
  map_adj_iff' : ∀ {x y}, G₂.Adj (toEquiv x) (toEquiv y) ↔ G₁.Adj x y

/-- Two CGGs are convex-isomorphic if there exists a `ConvexIso` between them. -/
def AreConvexIso {m n : ℕ} (G₁ : SimpleGraph (Fin m)) (G₂ : SimpleGraph (Fin n)) : Prop :=
  Nonempty (ConvexIso G₁ G₂)

/-- The number of edges of a CGG on `Fin m`. -/
noncomputable def cggEdgeCount {m : ℕ} (G : SimpleGraph (Fin m)) : ℕ := by
  classical exact G.edgeFinset.card

theorem cggEdgeCount_def {m : ℕ} (G : SimpleGraph (Fin m)) :
    cggEdgeCount G = by classical exact G.edgeFinset.card :=
  rfl

theorem cggEdgeCount_eq_card_edgeFinset {m : ℕ} (G : SimpleGraph (Fin m))
    [Fintype G.edgeSet] : cggEdgeCount G = G.edgeFinset.card := by
  unfold cggEdgeCount
  congr 1
  ext e
  simp only [SimpleGraph.mem_edgeFinset]

/-- The identity convex isomorphism on `G`. -/
def ConvexIso.refl {m : ℕ} (G : SimpleGraph (Fin m)) : ConvexIso G G where
  toEquiv := Equiv.refl _
  map_cyclicLen _ _ := rfl
  map_adj_iff' := Iff.rfl

/-- Inverse of a convex isomorphism. -/
def ConvexIso.symm {m n : ℕ} {G₁ : SimpleGraph (Fin m)} {G₂ : SimpleGraph (Fin n)}
    (e : ConvexIso G₁ G₂) : ConvexIso G₂ G₁ where
  toEquiv := e.toEquiv.symm
  map_cyclicLen x y := by
    have h := e.map_cyclicLen (e.toEquiv.symm x) (e.toEquiv.symm y)
    simpa using h.symm
  map_adj_iff' {x y} := by
    have h := e.map_adj_iff' (x := e.toEquiv.symm x) (y := e.toEquiv.symm y)
    simpa using h.symm

/-- Composition of convex isomorphisms. -/
def ConvexIso.trans {k m n : ℕ} {G₁ : SimpleGraph (Fin k)} {G₂ : SimpleGraph (Fin m)}
    {G₃ : SimpleGraph (Fin n)} (e₁ : ConvexIso G₁ G₂) (e₂ : ConvexIso G₂ G₃) :
    ConvexIso G₁ G₃ where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_cyclicLen x y := by
    simp only [Equiv.trans_apply, e₂.map_cyclicLen, e₁.map_cyclicLen]
  map_adj_iff' :=
    (e₂.map_adj_iff').trans (e₁.map_adj_iff')

/-- The underlying abstract graph isomorphism of a convex isomorphism. -/
def ConvexIso.toGraphIso {m n : ℕ} {G₁ : SimpleGraph (Fin m)} {G₂ : SimpleGraph (Fin n)}
    (e : ConvexIso G₁ G₂) : G₁ ≃g G₂ where
  toEquiv := e.toEquiv
  map_rel_iff' := e.map_adj_iff'

/-- Convex-isomorphic CGGs have the same number of vertices. -/
theorem ConvexIso.card_eq {m n : ℕ} {G₁ : SimpleGraph (Fin m)} {G₂ : SimpleGraph (Fin n)}
    (e : ConvexIso G₁ G₂) : m = n := by
  have h := Fintype.card_congr e.toEquiv
  simpa using h

/-- Convex-isomorphic CGGs have the same number of edges. -/
theorem ConvexIso.cggEdgeCount_eq {m n : ℕ} {G₁ : SimpleGraph (Fin m)}
    {G₂ : SimpleGraph (Fin n)} (e : ConvexIso G₁ G₂) :
    cggEdgeCount G₁ = cggEdgeCount G₂ := by
  classical
  unfold cggEdgeCount
  refine Finset.card_bij (fun a _ ↦ Sym2.map e.toEquiv a) ?_ ?_ ?_
  · intro a ha
    rw [SimpleGraph.mem_edgeFinset] at ha ⊢
    induction a using Sym2.ind with
    | _ u v => exact e.map_adj_iff'.mpr ha
  · intro a₁ _ a₂ _ h
    exact Sym2.map.injective e.toEquiv.injective h
  · intro b hb
    refine ⟨Sym2.map e.toEquiv.symm b, ?_, ?_⟩
    · rw [SimpleGraph.mem_edgeFinset] at hb ⊢
      induction b using Sym2.ind with
      | _ u v => exact e.symm.map_adj_iff'.mpr hb
    · induction b using Sym2.ind with
      | _ u v => simp

theorem AreConvexIso.refl {m : ℕ} (G : SimpleGraph (Fin m)) : AreConvexIso G G :=
  ⟨ConvexIso.refl G⟩

theorem AreConvexIso.symm {m n : ℕ} {G₁ : SimpleGraph (Fin m)} {G₂ : SimpleGraph (Fin n)}
    (h : AreConvexIso G₁ G₂) : AreConvexIso G₂ G₁ :=
  h.map ConvexIso.symm

theorem AreConvexIso.trans {k m n : ℕ} {G₁ : SimpleGraph (Fin k)}
    {G₂ : SimpleGraph (Fin m)} {G₃ : SimpleGraph (Fin n)}
    (h₁ : AreConvexIso G₁ G₂) (h₂ : AreConvexIso G₂ G₃) : AreConvexIso G₁ G₃ :=
  ⟨h₁.some.trans h₂.some⟩

theorem AreConvexIso.card_eq {m n : ℕ} {G₁ : SimpleGraph (Fin m)} {G₂ : SimpleGraph (Fin n)}
    (h : AreConvexIso G₁ G₂) : m = n :=
  h.some.card_eq

theorem AreConvexIso.cggEdgeCount_eq {m n : ℕ} {G₁ : SimpleGraph (Fin m)}
    {G₂ : SimpleGraph (Fin n)} (h : AreConvexIso G₁ G₂) :
    cggEdgeCount G₁ = cggEdgeCount G₂ :=
  h.some.cggEdgeCount_eq

/-! ### CGG copies in `K_n` -/

/-- A map `φ : Fin m → Fin n` preserves clockwise cyclic order. -/
def IsCyclicCw {m n : ℕ} (φ : Fin m → Fin n) : Prop :=
  Function.Injective φ ∧ ∀ i j k : Fin m, InOpenCwArc i k j → InOpenCwArc (φ i) (φ k) (φ j)

/-- A map `φ : Fin m → Fin n` preserves cyclic order up to reflection. -/
def IsCyclicMono {m n : ℕ} (φ : Fin m → Fin n) : Prop :=
  IsCyclicCw φ ∨ IsCyclicCw (φ ∘ finReflect)

theorem isCyclicCw_comp_finReflect_iff {m n : ℕ} (φ : Fin m → Fin n) :
    IsCyclicCw (φ ∘ finReflect) ↔
      Function.Injective φ ∧
        ∀ i j k : Fin m, InOpenCwArc i k j → InOpenCwArc (φ k) (φ i) (φ j) := by
  unfold IsCyclicCw
  constructor
  · rintro ⟨hinj, hord⟩
    refine ⟨fun x y h ↦ finReflect_injective (hinj (by simpa using h)), ?_⟩
    intro i j k hijk
    have hr : InOpenCwArc (finReflect k) (finReflect i) (finReflect j) :=
      (inOpenCwArc_finReflect k i j).mpr hijk
    have hres := hord (finReflect k) (finReflect j) (finReflect i) hr
    simpa [Function.comp] using hres
  · rintro ⟨hinj, hord⟩
    refine ⟨hinj.comp finReflect_injective, ?_⟩
    intro i j k hijk
    have hr : InOpenCwArc (finReflect k) (finReflect i) (finReflect j) :=
      (inOpenCwArc_finReflect k i j).mpr hijk
    exact hord (finReflect k) (finReflect j) (finReflect i) hr

theorem isCyclicCw_finReflect_comp_iff {m n : ℕ} (φ : Fin m → Fin n) :
    IsCyclicCw (finReflect ∘ φ) ↔ IsCyclicCw (φ ∘ finReflect) := by
  rw [isCyclicCw_comp_finReflect_iff]
  unfold IsCyclicCw
  constructor
  · rintro ⟨hinj, hord⟩
    refine ⟨fun x y h ↦ hinj (congrArg finReflect h), ?_⟩
    intro i j k hijk
    exact (inOpenCwArc_finReflect (φ i) (φ k) (φ j)).mp (hord i j k hijk)
  · rintro ⟨hinj, hord⟩
    refine ⟨finReflect_injective.comp hinj, ?_⟩
    intro i j k hijk
    exact (inOpenCwArc_finReflect (φ i) (φ k) (φ j)).mpr (hord i j k hijk)

/-- Any strictly increasing map `Fin m → Fin n` preserves clockwise cyclic order. -/
theorem StrictMono.isCyclicCw {m n : ℕ} {φ : Fin m → Fin n} (hφ : StrictMono φ) :
    IsCyclicCw φ := by
  refine ⟨hφ.injective, ?_⟩
  intro i j k hijk
  rw [inOpenCwArc_iff_lt] at hijk ⊢
  rcases hijk with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hφ h1, hφ h2⟩
  · exact Or.inr (Or.inl ⟨hφ h1, hφ h2⟩)
  · exact Or.inr (Or.inr ⟨hφ h1, hφ h2⟩)

theorem IsCyclicCw.inClosedCwArc {m n : ℕ} {φ : Fin m → Fin n} (hφ : IsCyclicCw φ)
    {u v x : Fin m} (h : InClosedCwArc u v x) : InClosedCwArc (φ u) (φ v) (φ x) := by
  rw [inClosedCwArc_iff_eq_or_inOpenCwArc] at h ⊢
  rcases h with rfl | rfl | hopen
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (hφ.2 u x v hopen))

theorem IsCyclicCw.comp {k m n : ℕ} {φ : Fin m → Fin n} {ψ : Fin k → Fin m}
    (hφ : IsCyclicCw φ) (hψ : IsCyclicCw ψ) : IsCyclicCw (φ ∘ ψ) :=
  ⟨hφ.1.comp hψ.1, fun i j l h ↦ hφ.2 _ _ _ (hψ.2 i j l h)⟩

theorem IsCyclicCw.finShift_comp {m n : ℕ} {φ : Fin m → Fin n}
    (hφ : IsCyclicCw φ) (s : ℕ) : IsCyclicCw (finShift s ∘ φ) :=
  ⟨(finShift_injective s).comp hφ.1,
    fun i j k h ↦ (inOpenCwArc_finShift s _ _ _).mpr (hφ.2 i j k h)⟩

theorem IsCyclicMono.injective {m n : ℕ} {φ : Fin m → Fin n} (hφ : IsCyclicMono φ) :
    Function.Injective φ := by
  rcases hφ with h | h
  · exact h.1
  · exact ((isCyclicCw_comp_finReflect_iff φ).mp h).1

theorem IsCyclicMono.finShift_comp {m n : ℕ} {φ : Fin m → Fin n}
    (hφ : IsCyclicMono φ) (s : ℕ) : IsCyclicMono (finShift s ∘ φ) := by
  rcases hφ with h | h
  · exact Or.inl (h.finShift_comp s)
  · exact Or.inr (h.finShift_comp s)

theorem IsCyclicMono.finReflect_comp {m n : ℕ} {φ : Fin m → Fin n}
    (hφ : IsCyclicMono φ) : IsCyclicMono (finReflect ∘ φ) := by
  rcases hφ with h | h
  · right
    rw [isCyclicCw_comp_finReflect_iff]
    exact ⟨finReflect_injective.comp h.1, fun i j k hijk ↦
      (inOpenCwArc_finReflect _ _ _).mpr (h.2 i j k hijk)⟩
  · left
    exact (isCyclicCw_finReflect_comp_iff φ).mpr h

/-- Composition of two cyclic-order-preserving (up to reflection) maps is again cyclic-monotone. -/
theorem IsCyclicMono.comp {k m n : ℕ} {φ : Fin m → Fin n} {ψ : Fin k → Fin m}
    (hφ : IsCyclicMono φ) (hψ : IsCyclicMono ψ) : IsCyclicMono (φ ∘ ψ) := by
  rcases hφ with hφ | hφ <;> rcases hψ with hψ | hψ
  · exact Or.inl (hφ.comp hψ)
  · right
    rw [isCyclicCw_comp_finReflect_iff] at hψ ⊢
    exact ⟨hφ.1.comp hψ.1, fun i j l h ↦ hφ.2 _ _ _ (hψ.2 i j l h)⟩
  · right
    rw [isCyclicCw_comp_finReflect_iff] at hφ ⊢
    exact ⟨hφ.1.comp hψ.1, fun i j l h ↦ hφ.2 _ _ _ (hψ.2 i j l h)⟩
  · left
    rw [isCyclicCw_comp_finReflect_iff] at hφ hψ
    exact ⟨hφ.1.comp hψ.1, fun i j l h ↦ hφ.2 _ _ _ (hψ.2 i j l h)⟩

private theorem dihedral_of_preserve_cyclicLen {n : ℕ} (f : Fin n ≃ Fin n)
    (hf : ∀ x y, cyclicLen (f x) (f y) = cyclicLen x y) :
    (∃ s : ℕ, ∀ x, f x = finShift s x) ∨
    (∃ s : ℕ, ∀ x, f x = finShift s (finReflect x)) := by
  by_cases hn0 : n = 0
  · subst hn0; left; exact ⟨0, fun x ↦ Fin.elim0 x⟩
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  by_cases hn1 : n = 1
  · subst hn1; left; refine ⟨0, fun x ↦ ?_⟩; ext; omega
  by_cases hn2 : n = 2
  · subst hn2
    left
    refine ⟨(f ⟨0, by omega⟩).val, fun x ↦ ?_⟩
    have h0 : (f ⟨0, by omega⟩).val < 2 := (f ⟨0, by omega⟩).isLt
    have h1 : (f ⟨1, by omega⟩).val < 2 := (f ⟨1, by omega⟩).isLt
    have hne : f ⟨0, by omega⟩ ≠ f ⟨1, by omega⟩ :=
      fun h ↦ by have := f.injective h; simp at this
    have hval : (f ⟨0, by omega⟩).val ≠ (f ⟨1, by omega⟩).val :=
      fun h ↦ hne (Fin.ext h)
    ext
    simp only [finShift]
    rcases x with ⟨_ | _ | k, hk⟩
    · dsimp only
      simp only [Nat.zero_add]
      exact (Nat.mod_eq_of_lt (f 0).isLt).symm
    · dsimp only
      set a := (f ⟨0, by omega⟩).val
      set b := (f ⟨1, by omega⟩).val
      have ha : a < 2 := (f ⟨0, by omega⟩).isLt
      have hb : b < 2 := (f ⟨1, by omega⟩).isLt
      have hab : a ≠ b := hval
      have ha01 : a = 0 ∨ a = 1 := by omega
      have hb01 : b = 0 ∨ b = 1 := by omega
      rcases ha01 with ha0 | ha1 <;> rcases hb01 with hb0 | hb1 <;> simp_all
    · omega
  have hn3 : 3 ≤ n := by omega
  let s : ℕ := (f ⟨0, hn⟩).val
  let g : Fin n ≃ Fin n := f.trans (finShiftEquiv n s).symm
  have hg_len : ∀ x y, cyclicLen (g x) (g y) = cyclicLen x y := by
    intro x y
    change cyclicLen (finShift (n - s % n) (f x)) (finShift (n - s % n) (f y)) = cyclicLen x y
    rw [cyclicLen_finShift, hf]
  have hg0 : g ⟨0, hn⟩ = ⟨0, hn⟩ := by
    apply (finShiftEquiv n s).injective
    simp only [g, Equiv.trans_apply, Equiv.apply_symm_apply]
    ext
    simp [finShift, s, Nat.mod_eq_of_lt (f ⟨0, hn⟩).isLt]
  have hlen01 : cyclicLen (⟨0, hn⟩ : Fin n) ⟨1, by omega⟩ = 1 := by
    unfold cyclicLen
    rw [cwDist_of_le (by dsimp only; omega), cwDist_of_gt (by dsimp only; omega)]
    dsimp only; omega
  have hg1_len : cyclicLen (⟨0, hn⟩ : Fin n) (g ⟨1, by omega⟩) = 1 := by
    rw [← hg0, hg_len, hlen01]
  have hg1_cases : (g ⟨1, by omega⟩).val = 1 ∨ (g ⟨1, by omega⟩).val = n - 1 := by
    have hval := hg1_len
    unfold cyclicLen at hval
    have hne : (⟨0, hn⟩ : Fin n) ≠ g ⟨1, by omega⟩ :=
      (cyclicLen_pos_iff.mp (by rw [hg1_len]; exact Nat.one_pos))
    have hpos : 0 < (g ⟨1, by omega⟩).val :=
      Nat.pos_of_ne_zero (fun h ↦ hne (Fin.ext h.symm))
    have hlt := (g ⟨1, by omega⟩).isLt
    rw [cwDist_of_le (by dsimp only; omega), cwDist_of_gt (by dsimp only; omega)] at hval
    dsimp only at hval
    omega
  have id_of_fix01 : ∀ h : Fin n ≃ Fin n,
      (∀ x y, cyclicLen (h x) (h y) = cyclicLen x y) →
      h ⟨0, hn⟩ = ⟨0, hn⟩ → (h ⟨1, by omega⟩).val = 1 → ∀ x, h x = x := by
    intro h hh_len hh0 hh1
    suffices hall : ∀ k (hk : k < n), (h ⟨k, hk⟩).val = k by
      intro x; exact Fin.ext (hall x.val x.isLt)
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      by_cases hk0 : k = 0
      · subst hk0; exact congrArg Fin.val hh0
      by_cases hk1 : k = 1
      · subst hk1; exact hh1
      have hk2 : 2 ≤ k := by omega
      have hprev : (h ⟨k - 1, by omega⟩).val = k - 1 := ih (k - 1) (by omega) (by omega)
      have hprev2 : (h ⟨k - 2, by omega⟩).val = k - 2 := ih (k - 2) (by omega) (by omega)
      have hlen : cyclicLen (h ⟨k - 1, by omega⟩) (h ⟨k, hk⟩) = 1 := by
        rw [hh_len]
        unfold cyclicLen
        rw [cwDist_of_le (by dsimp only; omega), cwDist_of_gt (by dsimp only; omega)]
        dsimp only; omega
      have hne_prev : h ⟨k - 1, by omega⟩ ≠ h ⟨k, hk⟩ :=
        cyclicLen_pos_iff.mp (by rw [hlen]; exact Nat.one_pos)
      have hne_prev2 : h ⟨k - 2, by omega⟩ ≠ h ⟨k, hk⟩ := by
        intro heq
        have := h.injective heq
        have hv := congrArg Fin.val this
        dsimp only at hv; omega
      have hv_lt := (h ⟨k, hk⟩).isLt
      have hne1 : (h ⟨k, hk⟩).val ≠ k - 1 := fun hv ↦ hne_prev (Fin.ext (by omega))
      have hne2 : (h ⟨k, hk⟩).val ≠ k - 2 := fun hv ↦ hne_prev2 (Fin.ext (by omega))
      unfold cyclicLen at hlen
      rcases lt_or_gt_of_ne hne1 with hlt | hgt
      · rw [cwDist_of_gt (by omega), cwDist_of_le (by omega)] at hlen
        omega
      · rw [cwDist_of_le (by omega), cwDist_of_gt (by omega)] at hlen
        omega
  rcases hg1_cases with hg1 | hg1
  · left
    refine ⟨s, fun x ↦ ?_⟩
    have hgx := id_of_fix01 g hg_len hg0 hg1 x
    have hfx := congrArg (finShiftEquiv n s) hgx
    simpa [g] using hfx
  · right
    let h : Fin n ≃ Fin n := g.trans (finReflectEquiv n)
    have hh_len : ∀ x y, cyclicLen (h x) (h y) = cyclicLen x y := by
      intro x y
      change cyclicLen (finReflect (g x)) (finReflect (g y)) = cyclicLen x y
      rw [cyclicLen_finReflect, hg_len]
    have hh0 : h ⟨0, hn⟩ = ⟨0, hn⟩ := by
      change finReflect (g ⟨0, hn⟩) = ⟨0, hn⟩
      rw [hg0]; ext; simp [finReflect]
    have hh1 : (h ⟨1, by omega⟩).val = 1 := by
      change (finReflect (g ⟨1, by omega⟩)).val = 1
      simp only [finReflect, hg1]
      have hsub : n - (n - 1) = 1 := by omega
      rw [hsub, Nat.mod_eq_of_lt (by omega)]
    refine ⟨s, fun x ↦ ?_⟩
    have hhx := id_of_fix01 h hh_len hh0 hh1 x
    have hgx : g x = finReflect x := by
      have := congrArg finReflect hhx
      simpa [h] using this
    have hfx := congrArg (finShiftEquiv n s) hgx
    simpa [g] using hfx

/-- Every convex isomorphism preserves cyclic order up to reflection. -/
theorem ConvexIso.isCyclicMono {m n : ℕ} {G₁ : SimpleGraph (Fin m)}
    {G₂ : SimpleGraph (Fin n)} (e : ConvexIso G₁ G₂) : IsCyclicMono e.toEquiv := by
  have hmn : m = n := e.card_eq
  subst hmn
  rcases dihedral_of_preserve_cyclicLen e.toEquiv e.map_cyclicLen with ⟨s, hs⟩ | ⟨s, hs⟩
  · left
    have heq : (e.toEquiv : Fin m → Fin m) = finShift s ∘ id := by
      funext x; exact hs x
    rw [heq]
    exact (StrictMono.isCyclicCw strictMono_id).finShift_comp s
  · right
    have heq : (e.toEquiv : Fin m → Fin m) ∘ finReflect = finShift s ∘ id := by
      funext x; simp [Function.comp, hs]
    rw [heq]
    exact (StrictMono.isCyclicCw strictMono_id).finShift_comp s

/-- Pre-composing a cyclic-monotone map with a convex isomorphism preserves `IsCyclicMono`. -/
theorem IsCyclicMono.comp_convexIso {k m n : ℕ} {G₁ : SimpleGraph (Fin k)}
    {G₂ : SimpleGraph (Fin m)} {φ : Fin m → Fin n} (hφ : IsCyclicMono φ)
    (e : ConvexIso G₁ G₂) : IsCyclicMono (φ ∘ e.toEquiv) :=
  hφ.comp e.isCyclicMono

/-- A convex-isomorphic copy of a CGG `G` on `Fin m` inside the complete CGG `K_n`. -/
structure CGGCopy {m : ℕ} (G : SimpleGraph (Fin m)) (n : ℕ) where
  /-- The vertex embedding into `Fin n`. -/
  emb : Fin m ↪ Fin n
  /-- The embedding preserves cyclic order up to reflection. -/
  cyclicMono : IsCyclicMono emb

/-- The set of edges of `K_n` covered by a copy `c` of `G`. -/
noncomputable def CGGCopy.edgeFinset {m n : ℕ} {G : SimpleGraph (Fin m)}
    (c : CGGCopy G n) : Finset (Sym2 (Fin n)) := by
  classical exact G.edgeFinset.image (Sym2.map c.emb)

theorem CGGCopy.edgeFinset_def {m n : ℕ} {G : SimpleGraph (Fin m)}
    (c : CGGCopy G n) :
    c.edgeFinset = by classical exact G.edgeFinset.image (Sym2.map c.emb) :=
  rfl

/-- The set of cyclic edge lengths occurring in a copy `c` of `G` in `K_n`. -/
noncomputable def CGGCopy.lengthSet {m n : ℕ} {G : SimpleGraph (Fin m)}
    (c : CGGCopy G n) : Finset ℕ :=
  c.edgeFinset.image edgeCyclicLen

theorem CGGCopy.lengthSet_def {m n : ℕ} {G : SimpleGraph (Fin m)}
    (c : CGGCopy G n) : c.lengthSet = c.edgeFinset.image edgeCyclicLen :=
  rfl

theorem CGGCopy.mem_lengthSet {m n : ℕ} {G : SimpleGraph (Fin m)}
    (c : CGGCopy G n) (l : ℕ) :
    l ∈ c.lengthSet ↔ ∃ e ∈ c.edgeFinset, edgeCyclicLen e = l :=
  Finset.mem_image

theorem CGGCopy.mem_edgeFinset {m n : ℕ} {G : SimpleGraph (Fin m)}
    (c : CGGCopy G n) (e : Sym2 (Fin n)) :
    e ∈ c.edgeFinset ↔ ∃ u v : Fin m, G.Adj u v ∧ e = s(c.emb u, c.emb v) := by
  classical
  unfold CGGCopy.edgeFinset
  rw [Finset.mem_image]
  constructor
  · rintro ⟨e', he', rfl⟩
    rw [SimpleGraph.mem_edgeFinset] at he'
    induction e' using Sym2.ind with
    | _ u v => exact ⟨u, v, he', rfl⟩
  · rintro ⟨u, v, hadj, rfl⟩
    exact ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj, rfl⟩

theorem CGGCopy.edgeFinset_eq {m n : ℕ} {G : SimpleGraph (Fin m)} [Fintype G.edgeSet]
    (c : CGGCopy G n) : c.edgeFinset = G.edgeFinset.image (Sym2.map c.emb) := by
  ext e
  rw [CGGCopy.mem_edgeFinset, Finset.mem_image]
  constructor
  · rintro ⟨u, v, hadj, rfl⟩
    exact ⟨s(u, v), SimpleGraph.mem_edgeFinset.mpr hadj, rfl⟩
  · rintro ⟨e', he', rfl⟩
    rw [SimpleGraph.mem_edgeFinset] at he'
    induction e' using Sym2.ind with
    | _ u v => exact ⟨u, v, he', rfl⟩

theorem CGGCopy.card_edgeFinset {m n : ℕ} {G : SimpleGraph (Fin m)}
    (c : CGGCopy G n) : c.edgeFinset.card = cggEdgeCount G := by
  classical
  unfold CGGCopy.edgeFinset cggEdgeCount
  exact Finset.card_image_of_injective _ (Sym2.map.injective c.emb.injective)

theorem CGGCopy.not_isDiag_of_mem_edgeFinset {m n : ℕ} {G : SimpleGraph (Fin m)}
    (c : CGGCopy G n) {e : Sym2 (Fin n)} (he : e ∈ c.edgeFinset) : ¬ e.IsDiag := by
  rcases (c.mem_edgeFinset e).mp he with ⟨u, v, hadj, rfl⟩
  simp [c.emb.injective.eq_iff, hadj.ne]

theorem CGGCopy.lengthSet_subset_Icc {m n : ℕ} {G : SimpleGraph (Fin m)}
    (c : CGGCopy G n) : c.lengthSet ⊆ Finset.Icc 1 (n / 2) := by
  intro l hl
  unfold CGGCopy.lengthSet at hl
  rcases Finset.mem_image.mp hl with ⟨e, he, rfl⟩
  rw [Finset.mem_Icc]
  exact ⟨(edgeCyclicLen_pos_iff e).mpr (c.not_isDiag_of_mem_edgeFinset he),
    edgeCyclicLen_le_half e⟩

/-- Rotate a copy `c` of `G` in `K_n` clockwise by `s` steps. -/
def CGGCopy.shift {m n : ℕ} {G : SimpleGraph (Fin m)} (c : CGGCopy G n) (s : ℕ) :
    CGGCopy G n where
  emb := c.emb.trans (finShiftEquiv n s).toEmbedding
  cyclicMono := c.cyclicMono.finShift_comp s

/-- Reflect a copy `c` of `G` in `K_n`. -/
def CGGCopy.reflect {m n : ℕ} {G : SimpleGraph (Fin m)} (c : CGGCopy G n) :
    CGGCopy G n where
  emb := c.emb.trans (finReflectEquiv n).toEmbedding
  cyclicMono := c.cyclicMono.finReflect_comp

/-- Construct a `CGGCopy` from a strictly increasing map `Fin m → Fin n`. -/
def CGGCopy.ofStrictMono {m n : ℕ} (G : SimpleGraph (Fin m)) (f : Fin m → Fin n)
    (hf : StrictMono f) : CGGCopy G n where
  emb := ⟨f, hf.injective⟩
  cyclicMono := Or.inl (StrictMono.isCyclicCw hf)

/-- Transport a copy of `G₂` in `K_n` along a convex isomorphism `G₁ ≃ G₂`. -/
def CGGCopy.ofConvexIso {m₁ m₂ n : ℕ} {G₁ : SimpleGraph (Fin m₁)}
    {G₂ : SimpleGraph (Fin m₂)} (e : ConvexIso G₁ G₂) (c : CGGCopy G₂ n) :
    CGGCopy G₁ n where
  emb := e.toEquiv.toEmbedding.trans c.emb
  cyclicMono := c.cyclicMono.comp_convexIso e

theorem CGGCopy.edgeFinset_shift {m n : ℕ} {G : SimpleGraph (Fin m)}
    (c : CGGCopy G n) (s : ℕ) :
    (c.shift s).edgeFinset = c.edgeFinset.image (Sym2.map (finShift s)) := by
  ext e
  rw [CGGCopy.mem_edgeFinset, Finset.mem_image]
  constructor
  · rintro ⟨u, v, hadj, rfl⟩
    exact ⟨s(c.emb u, c.emb v), (c.mem_edgeFinset _).mpr ⟨u, v, hadj, rfl⟩, rfl⟩
  · rintro ⟨e', he', rfl⟩
    rcases (c.mem_edgeFinset e').mp he' with ⟨u, v, hadj, rfl⟩
    exact ⟨u, v, hadj, rfl⟩

@[simp]
theorem CGGCopy.lengthSet_shift {m n : ℕ} {G : SimpleGraph (Fin m)}
    (c : CGGCopy G n) (s : ℕ) : (c.shift s).lengthSet = c.lengthSet := by
  unfold CGGCopy.lengthSet
  rw [CGGCopy.edgeFinset_shift, Finset.image_image]
  congr 1
  funext e
  exact edgeCyclicLen_map_finShift s e

@[simp]
theorem CGGCopy.lengthSet_reflect {m n : ℕ} {G : SimpleGraph (Fin m)}
    (c : CGGCopy G n) : c.reflect.lengthSet = c.lengthSet := by
  ext l
  simp only [CGGCopy.lengthSet, Finset.mem_image, CGGCopy.mem_edgeFinset]
  constructor
  · rintro ⟨e, ⟨u, v, hadj, rfl⟩, rfl⟩
    refine ⟨s(c.emb u, c.emb v), ⟨u, v, hadj, rfl⟩, ?_⟩
    exact (cyclicLen_finReflect (c.emb u) (c.emb v)).symm
  · rintro ⟨e, ⟨u, v, hadj, rfl⟩, rfl⟩
    refine ⟨s(finReflect (c.emb u), finReflect (c.emb v)), ⟨u, v, hadj, rfl⟩, ?_⟩
    exact cyclicLen_finReflect (c.emb u) (c.emb v)

@[simp]
theorem CGGCopy.edgeFinset_ofConvexIso {m₁ m₂ n : ℕ} {G₁ : SimpleGraph (Fin m₁)}
    {G₂ : SimpleGraph (Fin m₂)} (e : ConvexIso G₁ G₂) (c : CGGCopy G₂ n) :
    (c.ofConvexIso e).edgeFinset = c.edgeFinset := by
  ext a
  rw [CGGCopy.mem_edgeFinset, CGGCopy.mem_edgeFinset]
  constructor
  · rintro ⟨u, v, hadj, rfl⟩
    exact ⟨e.toEquiv u, e.toEquiv v, e.map_adj_iff'.mpr hadj, rfl⟩
  · rintro ⟨u, v, hadj, rfl⟩
    refine ⟨e.toEquiv.symm u, e.toEquiv.symm v, ?_, ?_⟩
    · exact e.map_adj_iff'.mp (by simpa using hadj)
    · simp [CGGCopy.ofConvexIso]

@[simp]
theorem CGGCopy.lengthSet_ofConvexIso {m₁ m₂ n : ℕ} {G₁ : SimpleGraph (Fin m₁)}
    {G₂ : SimpleGraph (Fin m₂)} (e : ConvexIso G₁ G₂) (c : CGGCopy G₂ n) :
    (c.ofConvexIso e).lengthSet = c.lengthSet := by
  simp only [CGGCopy.lengthSet, CGGCopy.edgeFinset_ofConvexIso]

end Papers.arxiv_2111_03933
