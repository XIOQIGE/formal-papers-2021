module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thong Le, Dan Gusfield, "Matrix Chain
   Multiplication and Polygon Triangulation Revisited and Generalized", arXiv:2104.01777,
   https://arxiv.org/abs/2104.01777. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Sym.Sym2

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Convex Polygon Triangulations and Monotonic Triangle Weights

Core definitions for the formalization of Thong Le and Dan Gusfield, *Matrix Chain Multiplication
and Polygon Triangulation Revisited and Generalized* (`arXiv:2104.01777`, Section 1 and
Section 1.1).

## Main definitions

- `cwDist`, `cwNext`, `cwPrev`, `cwShift`, `polyReflect`, `InStrictArc`, `strictArc`, `cwArc`:
  clockwise cyclic geometry on the vertices `Fin n` of a convex `n`-gon `P(n)`.
- `IsBoundaryAdj`, `IsBoundaryEdge`, `IsInternalEdge`, `Crosses`: polygon sides, internal
  diagonals, and interior chord crossings.
- `Triangulation n`: maximal sets of pairwise non-crossing internal diagonals of `P(n)`,
  together with `isEdge`, `triangles`, `IsExternal`, `internalDegree`, `degree`, `triangleCount`,
  `fan`, `rotate`, and `reflect`.
- `TriangleWeightFn`, `TriangleWeightFn.IsMonotonicOn`, `multiplicativeWeight`,
  `additiveWeight`, `triangulationWeight`, `optWeight`, `IsOptimal`: triangle-weight functions
  and optimal polygon triangulations.
- `rankVert`: ordering vertices of `P(n, w)` in increasing order of weight.
-/

public section

namespace Papers.arxiv_2104_01777

/-! ### Section 1: Cyclic Geometry on `Fin n` -/

/-- Clockwise cyclic distance from vertex `u` to vertex `v` around an `n`-gon. -/
@[expose] def cwDist {n : ℕ} (u v : Fin n) : ℕ :=
  (v.val + n - u.val) % n

/-- The immediate clockwise neighbor of vertex `u` on an `n`-gon. -/
@[expose] def cwNext {n : ℕ} (u : Fin n) : Fin n :=
  ⟨(u.val + 1) % n, Nat.mod_lt _ (Fin.pos u)⟩

/-- The immediate counterclockwise neighbor of vertex `u` on an `n`-gon. -/
@[expose] def cwPrev {n : ℕ} (u : Fin n) : Fin n :=
  ⟨(u.val + n - 1) % n, Nat.mod_lt _ (Fin.pos u)⟩

/-- Cyclic clockwise shift of vertex `u` by `k` steps around an `n`-gon. -/
@[expose] def cwShift {n : ℕ} (k : ℕ) (u : Fin n) : Fin n :=
  ⟨(u.val + k) % n, Nat.mod_lt _ (Fin.pos u)⟩

/-- Order-reversing reflection `i ↦ n - 1 - i` on `Fin n`. -/
@[expose] def polyReflect {n : ℕ} (u : Fin n) : Fin n :=
  ⟨n - 1 - u.val, by omega⟩

theorem cwNext_val {n : ℕ} (u : Fin n) : (cwNext u).val = (u.val + 1) % n := rfl

theorem cwPrev_val {n : ℕ} (u : Fin n) : (cwPrev u).val = (u.val + n - 1) % n := rfl

theorem cwShift_val {n : ℕ} (k : ℕ) (u : Fin n) : (cwShift k u).val = (u.val + k) % n := rfl

theorem cwDist_lt {n : ℕ} (u v : Fin n) : cwDist u v < n :=
  Nat.mod_lt _ (Fin.pos u)

@[simp]
theorem cwDist_self {n : ℕ} (u : Fin n) : cwDist u u = 0 := by
  unfold cwDist
  have hu : u.val < n := u.isLt
  have h1 : u.val + n - u.val = n := by omega
  rw [h1, Nat.mod_self]

theorem cwDist_of_le {n : ℕ} {u v : Fin n} (h : u ≤ v) : cwDist u v = v.val - u.val := by
  unfold cwDist
  have hu : u.val < n := u.isLt
  have hv : v.val < n := v.isLt
  have huv : u.val ≤ v.val := h
  have h1 : v.val + n - u.val = (v.val - u.val) + n := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem cwDist_of_lt_symm {n : ℕ} {u v : Fin n} (h : v < u) : cwDist u v = n + v.val - u.val := by
  unfold cwDist
  have hu : u.val < n := u.isLt
  have hv : v.val < n := v.isLt
  have hvu : v.val < u.val := h
  have h1 : v.val + n - u.val = n + v.val - u.val := by omega
  rw [h1, Nat.mod_eq_of_lt (by omega)]

@[simp]
theorem cwDist_eq_zero_iff {n : ℕ} {u v : Fin n} : cwDist u v = 0 ↔ u = v := by
  constructor
  · intro h
    by_cases hle : u ≤ v
    · rw [cwDist_of_le hle] at h
      ext; have : u.val ≤ v.val := hle; omega
    · have hlt : v < u := lt_of_not_ge hle
      rw [cwDist_of_lt_symm hlt] at h
      have := u.isLt; omega
  · rintro rfl; exact cwDist_self u

theorem cwDist_pos_iff {n : ℕ} {u v : Fin n} : 0 < cwDist u v ↔ u ≠ v := by
  rw [Nat.pos_iff_ne_zero, ne_eq, cwDist_eq_zero_iff]

theorem cwDist_add_symm {n : ℕ} {u v : Fin n} (h : u ≠ v) : cwDist u v + cwDist v u = n := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [cwDist_of_le hlt.le, cwDist_of_lt_symm hlt]
    have := u.isLt; have := v.isLt; have : u.val < v.val := hlt; omega
  · rw [cwDist_of_lt_symm hgt, cwDist_of_le hgt.le]
    have := u.isLt; have := v.isLt; have : v.val < u.val := hgt; omega

theorem cwDist_cwShift {n : ℕ} (k : ℕ) (u v : Fin n) :
    cwDist (cwShift k u) (cwShift k v) = cwDist u v := by
  unfold cwDist cwShift
  have hn : 0 < n := Fin.pos u
  have hu : u.val < n := u.isLt
  have hv : v.val < n := v.isLt
  have hcancel : ∀ x y z : ℕ, (x + z) % n = (y + z) % n → x % n = y % n := by
    intro x y z hxyz
    have hz : z % n < n := Nat.mod_lt z hn
    by_cases hz0 : z % n = 0
    · have h1 : (x + z) % n = x % n := by
        rw [Nat.add_mod, hz0, Nat.add_zero, Nat.mod_mod]
      have h2 : (y + z) % n = y % n := by
        rw [Nat.add_mod, hz0, Nat.add_zero, Nat.mod_mod]
      rw [← h1, ← h2, hxyz]
    · have hstep' : ∀ t : ℕ, ((t + z) + (n - z % n)) % n = t % n := by
        intro t
        have hlt : n - z % n < n := by omega
        calc ((t + z) + (n - z % n)) % n
            = (t + (z + (n - z % n))) % n := by rw [Nat.add_assoc]
          _ = (t % n + (z + (n - z % n)) % n) % n := Nat.add_mod _ _ _
          _ = (t % n + (z % n + (n - z % n) % n) % n) % n := by rw [Nat.add_mod z]
          _ = (t % n + (z % n + (n - z % n)) % n) % n := by rw [Nat.mod_eq_of_lt hlt]
          _ = t % n := by
                have : z % n + (n - z % n) = n := by omega
                rw [this, Nat.mod_self, Nat.add_zero, Nat.mod_mod]
      rw [← hstep' x, ← hstep' y]
      calc ((x + z) + (n - z % n)) % n
          = ((x + z) % n + (n - z % n) % n) % n := Nat.add_mod _ _ _
        _ = ((y + z) % n + (n - z % n) % n) % n := by rw [hxyz]
        _ = ((y + z) + (n - z % n)) % n := (Nat.add_mod _ _ _).symm
  apply hcancel _ _ (u.val + k)
  have ha : (u.val + k) % n < n := Nat.mod_lt _ hn
  have h1 : (((v.val + k) % n + n - (u.val + k) % n) + (u.val + k)) % n = (v.val + k) % n := by
    calc (((v.val + k) % n + n - (u.val + k) % n) + (u.val + k)) % n
        = (((v.val + k) % n + n - (u.val + k) % n) % n + (u.val + k) % n) % n :=
            Nat.add_mod _ _ _
      _ = (((v.val + k) % n + n - (u.val + k) % n) + (u.val + k) % n) % n :=
            Nat.mod_add_mod _ _ _
      _ = ((v.val + k) % n + n) % n := by
            have : (v.val + k) % n + n - (u.val + k) % n + (u.val + k) % n =
                (v.val + k) % n + n := by omega
            rw [this]
      _ = (v.val + k) % n := by rw [Nat.add_mod_right, Nat.mod_mod]
  have h2 : ((v.val + n - u.val) + (u.val + k)) % n = (v.val + k) % n := by
    have : (v.val + n - u.val) + (u.val + k) = (v.val + k) + n := by omega
    rw [this, Nat.add_mod_right]
  exact h1.trans h2.symm

theorem cwShift_cwDist {n : ℕ} (u v : Fin n) : cwShift (cwDist u v) u = v := by
  ext
  simp only [cwShift, cwDist]
  have hu : u.val < n := u.isLt
  have hv : v.val < n := v.isLt
  by_cases hle : u.val ≤ v.val
  · have h1 : v.val + n - u.val = (v.val - u.val) + n := by omega
    have hlt : v.val - u.val < n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    have h2 : u.val + (v.val - u.val) = v.val := by omega
    rw [h2, Nat.mod_eq_of_lt hv]
  · have h1 : v.val + n - u.val < n := by omega
    rw [Nat.mod_eq_of_lt h1]
    have h2 : u.val + (v.val + n - u.val) = v.val + n := by omega
    rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt hv]

theorem cwDist_cwShift_self {n : ℕ} (u : Fin n) {k : ℕ} (hk : k < n) :
    cwDist u (cwShift k u) = k := by
  have hu : u.val < n := u.isLt
  have h1 := cwDist_cwShift u.val (⟨0, Fin.pos u⟩ : Fin n) ⟨k, hk⟩
  have h2 : cwShift u.val (⟨0, Fin.pos u⟩ : Fin n) = u := by
    ext; simp [cwShift, Nat.mod_eq_of_lt hu]
  have h3 : cwShift u.val (⟨k, hk⟩ : Fin n) = cwShift k u := by
    ext; simp [cwShift, Nat.add_comm]
  rw [h2, h3] at h1
  rw [h1, cwDist_of_le (show (⟨0, Fin.pos u⟩ : Fin n) ≤ ⟨k, hk⟩ from Nat.zero_le k)]
  simp

theorem cwShift_add {n : ℕ} (j k : ℕ) (u : Fin n) :
    cwShift j (cwShift k u) = cwShift (k + j) u := by
  ext
  simp [cwShift, Nat.mod_add_mod, Nat.add_assoc]

@[simp]
theorem cwShift_zero {n : ℕ} (u : Fin n) : cwShift 0 u = u := by
  ext; simp [cwShift, Nat.mod_eq_of_lt u.isLt]

@[simp]
theorem cwShift_n {n : ℕ} (u : Fin n) : cwShift n u = u := by
  ext; simp [cwShift, Nat.mod_eq_of_lt u.isLt]

theorem cwShift_injective {n : ℕ} (k : ℕ) : Function.Injective (cwShift (n := n) k) := by
  intro x y hxy
  have h := cwDist_cwShift k x y
  rw [hxy, cwDist_self] at h
  exact cwDist_eq_zero_iff.mp h.symm

theorem cwNext_eq_cwShift {n : ℕ} (u : Fin n) : cwNext u = cwShift 1 u := rfl

theorem cwPrev_eq_cwShift {n : ℕ} (u : Fin n) : cwPrev u = cwShift (n - 1) u := by
  ext
  simp only [cwPrev, cwShift]
  have := Fin.pos u
  have : u.val + n - 1 = u.val + (n - 1) := by omega
  rw [this]

@[simp]
theorem cwPrev_cwNext {n : ℕ} (u : Fin n) : cwPrev (cwNext u) = u := by
  rw [cwPrev_eq_cwShift, cwNext_eq_cwShift, cwShift_add]
  have hn : 1 + (n - 1) = n := by have := Fin.pos u; omega
  rw [hn, cwShift_n]

@[simp]
theorem cwNext_cwPrev {n : ℕ} (u : Fin n) : cwNext (cwPrev u) = u := by
  rw [cwPrev_eq_cwShift, cwNext_eq_cwShift, cwShift_add]
  have hn : n - 1 + 1 = n := by have := Fin.pos u; omega
  rw [hn, cwShift_n]

theorem cwDist_cwNext {n : ℕ} (hn : 2 ≤ n) (u : Fin n) : cwDist u (cwNext u) = 1 := by
  rw [cwNext_eq_cwShift]
  exact cwDist_cwShift_self u (by omega)

theorem cwDist_cwPrev_self {n : ℕ} (hn : 2 ≤ n) (u : Fin n) : cwDist (cwPrev u) u = 1 := by
  have h := cwDist_cwNext hn (cwPrev u)
  rwa [cwNext_cwPrev] at h

theorem cwDist_eq_one_iff {n : ℕ} (hn : 2 ≤ n) {u v : Fin n} :
    cwDist u v = 1 ↔ v = cwNext u := by
  constructor
  · intro h
    rw [← cwShift_cwDist u v, h, cwNext_eq_cwShift]
  · rintro rfl; exact cwDist_cwNext hn u

theorem cwDist_symm_eq_one_iff {n : ℕ} (hn : 2 ≤ n) {u v : Fin n} :
    cwDist v u = 1 ↔ v = cwPrev u := by
  rw [cwDist_eq_one_iff hn]
  constructor
  · intro h; rw [h, cwPrev_cwNext]
  · rintro rfl; rw [cwNext_cwPrev]

theorem polyReflect_val {n : ℕ} (u : Fin n) : (polyReflect u).val = n - 1 - u.val := rfl

@[simp]
theorem polyReflect_polyReflect {n : ℕ} (u : Fin n) : polyReflect (polyReflect u) = u := by
  ext; simp only [polyReflect]; have := u.isLt; omega

theorem polyReflect_injective {n : ℕ} : Function.Injective (polyReflect (n := n)) :=
  Function.LeftInverse.injective polyReflect_polyReflect

theorem polyReflect_lt_iff {n : ℕ} {u v : Fin n} :
    polyReflect u < polyReflect v ↔ v < u := by
  simp only [Fin.lt_def, polyReflect]
  have := u.isLt; have := v.isLt; omega

theorem cwDist_polyReflect {n : ℕ} (u v : Fin n) :
    cwDist (polyReflect v) (polyReflect u) = cwDist u v := by
  rcases lt_trichotomy u v with hlt | rfl | hgt
  · have hlt' : polyReflect v < polyReflect u := polyReflect_lt_iff.mpr hlt
    rw [cwDist_of_le hlt.le, cwDist_of_le hlt'.le]
    simp only [polyReflect]; have := u.isLt; have := v.isLt; have : u.val < v.val := hlt; omega
  · simp
  · have hgt' : polyReflect u < polyReflect v := polyReflect_lt_iff.mpr hgt
    rw [cwDist_of_lt_symm hgt, cwDist_of_lt_symm hgt']
    simp only [polyReflect]; have := u.isLt; have := v.isLt; have : v.val < u.val := hgt; omega

/-- `x` lies strictly between `u` and `v` walking clockwise around the `n`-gon. -/
def InStrictArc {n : ℕ} (u v x : Fin n) : Prop :=
  0 < cwDist u x ∧ cwDist u x < cwDist u v

instance {n : ℕ} (u v x : Fin n) : Decidable (InStrictArc u v x) :=
  inferInstanceAs (Decidable (0 < cwDist u x ∧ cwDist u x < cwDist u v))

theorem inStrictArc_iff {n : ℕ} {u v x : Fin n} :
    InStrictArc u v x ↔ 0 < cwDist u x ∧ cwDist u x < cwDist u v := Iff.rfl

/-- The finite set of vertices strictly between `u` and `v` walking clockwise. -/
def strictArc {n : ℕ} (u v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (InStrictArc u v)

/-- The closed clockwise arc of vertices from `u` to `v` (inclusive). -/
def cwArc {n : ℕ} (u v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun x ↦ cwDist u x ≤ cwDist u v)

@[simp]
theorem mem_strictArc {n : ℕ} {u v x : Fin n} : x ∈ strictArc u v ↔ InStrictArc u v x := by
  simp [strictArc]

@[simp]
theorem mem_cwArc {n : ℕ} {u v x : Fin n} : x ∈ cwArc u v ↔ cwDist u x ≤ cwDist u v := by
  simp [cwArc]

theorem cwDist_add_of_inStrictArc {n : ℕ} {u v x : Fin n} (hx : InStrictArc u v x) :
    cwDist u x + cwDist x v = cwDist u v := by
  have hux : cwDist u x < n := cwDist_lt u x
  have huv : cwDist u v < n := cwDist_lt u v
  have h1 : cwShift (cwDist u x) u = x := cwShift_cwDist u x
  have h2 : cwShift (cwDist u v) u = v := cwShift_cwDist u v
  have h3 : cwDist x v = cwDist (⟨cwDist u x, hux⟩ : Fin n) ⟨cwDist u v, huv⟩ := by
    have hsh := cwDist_cwShift u.val (⟨cwDist u x, hux⟩ : Fin n) ⟨cwDist u v, huv⟩
    have hx' : cwShift u.val (⟨cwDist u x, hux⟩ : Fin n) = x := by
      have : cwShift u.val (⟨cwDist u x, hux⟩ : Fin n) = cwShift (cwDist u x) u := by
        ext; simp [cwShift, Nat.add_comm]
      exact this.trans h1
    have hv' : cwShift u.val (⟨cwDist u v, huv⟩ : Fin n) = v := by
      have : cwShift u.val (⟨cwDist u v, huv⟩ : Fin n) = cwShift (cwDist u v) u := by
        ext; simp [cwShift, Nat.add_comm]
      exact this.trans h2
    rw [hx', hv'] at hsh
    exact hsh
  rw [h3, cwDist_of_le (show (⟨cwDist u x, hux⟩ : Fin n) ≤ ⟨cwDist u v, huv⟩ from hx.2.le)]
  dsimp only
  have := hx.2
  omega

theorem inStrictArc_cwShift {n : ℕ} (k : ℕ) {u v x : Fin n} :
    InStrictArc (cwShift k u) (cwShift k v) (cwShift k x) ↔ InStrictArc u v x := by
  simp [InStrictArc, cwDist_cwShift]

theorem inStrictArc_of_lt {n : ℕ} {u v x : Fin n} (huv : u < v) :
    InStrictArc u v x ↔ u < x ∧ x < v := by
  rw [inStrictArc_iff, cwDist_of_le huv.le]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hle : u ≤ x
    · rw [cwDist_of_le hle] at h1 h2
      exact ⟨by change u.val < x.val; omega, by change x.val < v.val; omega⟩
    · have hlt : x < u := lt_of_not_ge hle
      rw [cwDist_of_lt_symm hlt] at h2
      have := u.isLt; have := v.isLt; have := x.isLt
      have : x.val < u.val := hlt; have : u.val < v.val := huv
      omega
  · rintro ⟨h1, h2⟩
    rw [cwDist_of_le h1.le]
    have : u.val < x.val := h1; have : x.val < v.val := h2
    omega

theorem inStrictArc_of_gt {n : ℕ} {u v x : Fin n} (hvu : v < u) :
    InStrictArc u v x ↔ u < x ∨ x < v := by
  rw [inStrictArc_iff, cwDist_of_lt_symm hvu]
  have hu : u.val < n := u.isLt
  have hv : v.val < n := v.isLt
  have hx : x.val < n := x.isLt
  have hlt : v.val < u.val := hvu
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hle : u ≤ x
    · rw [cwDist_of_le hle] at h1
      left; change u.val < x.val; omega
    · have hxu : x < u := lt_of_not_ge hle
      rw [cwDist_of_lt_symm hxu] at h2
      right; change x.val < v.val; omega
  · rintro (hux | hxv)
    · rw [cwDist_of_le hux.le]
      have : u.val < x.val := hux; omega
    · have hxu : x < u := lt_trans hxv hvu
      rw [cwDist_of_lt_symm hxu]
      have : x.val < v.val := hxv; omega

theorem inStrictArc_ne_left {n : ℕ} {u v x : Fin n} (hx : InStrictArc u v x) : x ≠ u := by
  intro h; subst h; simp [InStrictArc] at hx

theorem inStrictArc_ne_right {n : ℕ} {u v x : Fin n} (hx : InStrictArc u v x) : x ≠ v := by
  intro h; subst h; exact lt_irrefl _ hx.2

theorem not_inStrictArc_of_mem_cwArc {n : ℕ} {u v x : Fin n} (huv : u ≠ v)
    (hx : x ∈ cwArc u v) : ¬ InStrictArc v u x := by
  intro hrev
  rcases eq_or_ne x u with rfl | hxu
  · exact inStrictArc_ne_right hrev rfl
  · rcases eq_or_ne x v with rfl | hxv
    · exact inStrictArc_ne_left hrev rfl
    · rw [mem_cwArc] at hx
      have hx' : InStrictArc u v x := ⟨cwDist_pos_iff.mpr hxu.symm, lt_of_le_of_ne hx (by
        intro heq; apply hxv
        have hsh := cwShift_cwDist u x; rw [heq, cwShift_cwDist] at hsh; exact hsh.symm)⟩
      have h1 := cwDist_add_of_inStrictArc hx'
      have h2 := cwDist_add_of_inStrictArc hrev
      have h3 := cwDist_add_symm huv
      have h4 := cwDist_add_symm hxu
      have h5 := cwDist_add_symm hxv
      omega

theorem mem_cwArc_or_inStrictArc {n : ℕ} {u v : Fin n} (huv : u ≠ v) (x : Fin n) :
    x ∈ cwArc u v ∨ InStrictArc v u x := by
  by_cases hx : cwDist u x ≤ cwDist u v
  · exact Or.inl (mem_cwArc.mpr hx)
  · right
    have hlt : cwDist u v < cwDist u x := Nat.lt_of_not_le hx
    have hxu : x ≠ u := by rintro rfl; simp at hlt
    have hxv : x ≠ v := by rintro rfl; exact lt_irrefl _ hlt
    have h1 : cwDist v x = cwDist u x - cwDist u v := by
      have hvx : cwDist u v + cwDist v x = cwDist u x :=
        cwDist_add_of_inStrictArc ⟨cwDist_pos_iff.mpr huv, hlt⟩
      omega
    have h2 : cwDist v u = n - cwDist u v := by
      have := cwDist_add_symm huv; omega
    have h3 : cwDist u x < n := cwDist_lt u x
    exact ⟨by omega, by omega⟩

theorem card_cwArc {n : ℕ} (u v : Fin n) : (cwArc u v).card = cwDist u v + 1 := by
  have hbi : cwArc u v = Finset.image (fun k : Fin (cwDist u v + 1) ↦ cwShift k.val u)
      Finset.univ := by
    ext x
    simp only [mem_cwArc, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hx
      exact ⟨⟨cwDist u x, Nat.lt_succ_of_le hx⟩, cwShift_cwDist u x⟩
    · rintro ⟨k, rfl⟩
      have hk : k.val < n := lt_of_lt_of_le k.isLt (cwDist_lt u v)
      rw [cwDist_cwShift_self u hk]
      exact Nat.le_of_lt_succ k.isLt
  rw [hbi, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    dsimp only at hab
    have ha : a.val < n := lt_of_lt_of_le a.isLt (cwDist_lt u v)
    have hb : b.val < n := lt_of_lt_of_le b.isLt (cwDist_lt u v)
    have h1 := cwDist_cwShift_self u ha
    have h2 := cwDist_cwShift_self u hb
    rw [hab] at h1
    ext; omega

theorem card_strictArc {n : ℕ} {u v : Fin n} (h : u ≠ v) :
    (strictArc u v).card = cwDist u v - 1 := by
  have hpos : 0 < cwDist u v := cwDist_pos_iff.mpr h
  have hsub : cwArc u v = insert u (insert v (strictArc u v)) := by
    ext x
    simp only [mem_cwArc, Finset.mem_insert, mem_strictArc, inStrictArc_iff]
    constructor
    · intro hx
      by_cases hxu : x = u
      · exact Or.inl hxu
      · by_cases hxv : x = v
        · exact Or.inr (Or.inl hxv)
        · right; right
          refine ⟨cwDist_pos_iff.mpr (Ne.symm hxu), lt_of_le_of_ne hx ?_⟩
          intro heq; apply hxv
          have hsh := cwShift_cwDist u x; rw [heq, cwShift_cwDist] at hsh; exact hsh.symm
    · rintro (rfl | rfl | ⟨_, hlt⟩)
      · simp
      · exact le_rfl
      · exact hlt.le
  have h1 : u ∉ insert v (strictArc u v) := by
    simp only [Finset.mem_insert, mem_strictArc, not_or]
    exact ⟨h, fun hx ↦ inStrictArc_ne_left hx rfl⟩
  have h2 : v ∉ strictArc u v := fun hx ↦ inStrictArc_ne_right (mem_strictArc.mp hx) rfl
  have hc := card_cwArc u v
  rw [hsub, Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2] at hc
  omega

/-! ### Section 2: Boundary Edges, Internal Diagonals, and Chord Crossing -/

/-- Two vertices `u, v` are adjacent along the boundary of the `n`-gon. -/
def IsBoundaryAdj {n : ℕ} (u v : Fin n) : Prop :=
  cwDist u v = 1 ∨ cwDist v u = 1

instance {n : ℕ} (u v : Fin n) : Decidable (IsBoundaryAdj u v) :=
  inferInstanceAs (Decidable (cwDist u v = 1 ∨ cwDist v u = 1))

theorem isBoundaryAdj_iff {n : ℕ} {u v : Fin n} :
    IsBoundaryAdj u v ↔ cwDist u v = 1 ∨ cwDist v u = 1 := Iff.rfl

theorem isBoundaryAdj_symm {n : ℕ} {u v : Fin n} (h : IsBoundaryAdj u v) :
    IsBoundaryAdj v u := h.symm

theorem isBoundaryAdj_ne {n : ℕ} {u v : Fin n} (h : IsBoundaryAdj u v) : u ≠ v := by
  rintro rfl; simp [IsBoundaryAdj] at h

theorem isBoundaryAdj_cwShift {n : ℕ} (k : ℕ) {u v : Fin n} :
    IsBoundaryAdj (cwShift k u) (cwShift k v) ↔ IsBoundaryAdj u v := by
  simp [IsBoundaryAdj, cwDist_cwShift]

theorem isBoundaryAdj_polyReflect {n : ℕ} {u v : Fin n} :
    IsBoundaryAdj (polyReflect u) (polyReflect v) ↔ IsBoundaryAdj u v := by
  simp [IsBoundaryAdj, cwDist_polyReflect, or_comm]

theorem isBoundaryAdj_iff_next_or_prev {n : ℕ} (hn : 2 ≤ n) {u v : Fin n} :
    IsBoundaryAdj u v ↔ v = cwNext u ∨ v = cwPrev u := by
  rw [IsBoundaryAdj, cwDist_eq_one_iff hn, cwDist_symm_eq_one_iff hn]

/-- Boolean decision procedure for `IsBoundaryEdge`. -/
@[expose] def isBoundaryEdgeBool {n : ℕ} : Sym2 (Fin n) → Bool :=
  Sym2.lift ⟨fun u v ↦ decide (IsBoundaryAdj u v), fun _ _ ↦
    decide_eq_decide.mpr ⟨isBoundaryAdj_symm, isBoundaryAdj_symm⟩⟩

/-- An unordered pair of vertices forming a boundary side of the `n`-gon. -/
@[expose] def IsBoundaryEdge {n : ℕ} (e : Sym2 (Fin n)) : Prop :=
  isBoundaryEdgeBool e = true

instance {n : ℕ} (e : Sym2 (Fin n)) : Decidable (IsBoundaryEdge e) :=
  inferInstanceAs (Decidable (isBoundaryEdgeBool e = true))

@[simp]
theorem isBoundaryEdge_mk {n : ℕ} (u v : Fin n) :
    IsBoundaryEdge s(u, v) ↔ IsBoundaryAdj u v := by
  simp [IsBoundaryEdge, isBoundaryEdgeBool]

/-- An unordered pair of distinct non-adjacent vertices (an internal diagonal of `P(n)`). -/
@[expose] def IsInternalEdge {n : ℕ} (e : Sym2 (Fin n)) : Prop :=
  ¬ e.IsDiag ∧ ¬ IsBoundaryEdge e

instance {n : ℕ} (e : Sym2 (Fin n)) : Decidable (IsInternalEdge e) :=
  inferInstanceAs (Decidable (¬ e.IsDiag ∧ ¬ IsBoundaryEdge e))

theorem isInternalEdge_ne {n : ℕ} {u v : Fin n} (h : IsInternalEdge s(u, v)) : u ≠ v :=
  mt Sym2.mk_isDiag_iff.mpr h.1

theorem isInternalEdge_mk_iff {n : ℕ} {u v : Fin n} :
    IsInternalEdge s(u, v) ↔ u ≠ v ∧ 2 ≤ cwDist u v ∧ 2 ≤ cwDist v u := by
  simp only [IsInternalEdge, Sym2.mk_isDiag_iff, isBoundaryEdge_mk, IsBoundaryAdj, not_or]
  constructor
  · rintro ⟨hne, h1, h2⟩
    have hp1 : 0 < cwDist u v := cwDist_pos_iff.mpr hne
    have hp2 : 0 < cwDist v u := cwDist_pos_iff.mpr (Ne.symm hne)
    exact ⟨hne, by omega, by omega⟩
  · rintro ⟨hne, h1, h2⟩
    exact ⟨hne, by omega, by omega⟩

theorem not_isInternalEdge_three (e : Sym2 (Fin 3)) : ¬ IsInternalEdge e := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [isInternalEdge_mk_iff]
    rintro ⟨hne, h1, h2⟩
    have := cwDist_add_symm hne
    omega

/-- Ordered crossing predicate for sorted endpoints `a < b` and `c < d`. -/
def CrossesOrdered {n : ℕ} (a b c d : Fin n) : Prop :=
  (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b)

/-- Crossing predicate for pairs `(a, b)` and `(c, d)` of vertices in `Fin n`. -/
def CrossesPair {n : ℕ} (a b c d : Fin n) : Prop :=
  CrossesOrdered (min a b) (max a b) (min c d) (max c d)

instance {n : ℕ} (a b c d : Fin n) : Decidable (CrossesPair a b c d) :=
  inferInstanceAs (Decidable ((min a b < min c d ∧ min c d < max a b ∧ max a b < max c d) ∨
    (min c d < min a b ∧ min a b < max c d ∧ max c d < max a b)))

theorem crossesPair_comm_left {n : ℕ} (a b c d : Fin n) :
    CrossesPair a b c d ↔ CrossesPair b a c d := by
  simp [CrossesPair, min_comm, max_comm]

theorem crossesPair_comm_right {n : ℕ} (a b c d : Fin n) :
    CrossesPair a b c d ↔ CrossesPair a b d c := by
  simp [CrossesPair, min_comm, max_comm]

theorem crossesPair_symm {n : ℕ} (a b c d : Fin n) :
    CrossesPair a b c d ↔ CrossesPair c d a b := by
  simp [CrossesPair, CrossesOrdered, or_comm]

/-- Boolean decision procedure for `Crosses`. -/
@[expose] def crossesBool {n : ℕ} : Sym2 (Fin n) → Sym2 (Fin n) → Bool :=
  Sym2.lift₂ ⟨fun a b c d ↦ decide (CrossesPair a b c d), fun a b c d ↦
    ⟨by simp [crossesPair_comm_left a b c d], by simp [crossesPair_comm_right a b c d]⟩⟩

/-- Two chords of `P(n)` cross strictly in the interior of `P(n)`. -/
@[expose] def Crosses {n : ℕ} (e₁ e₂ : Sym2 (Fin n)) : Prop :=
  crossesBool e₁ e₂ = true

instance {n : ℕ} (e₁ e₂ : Sym2 (Fin n)) : Decidable (Crosses e₁ e₂) :=
  inferInstanceAs (Decidable (crossesBool e₁ e₂ = true))

@[simp]
theorem crosses_mk {n : ℕ} (a b c d : Fin n) :
    Crosses s(a, b) s(c, d) ↔ CrossesPair a b c d := by
  simp [Crosses, crossesBool]

theorem crossesOrdered_iff {n : ℕ} {a b c d : Fin n} :
    CrossesOrdered a b c d ↔ (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b) := Iff.rfl

theorem crossesPair_iff {n : ℕ} {a b c d : Fin n} :
    CrossesPair a b c d ↔ CrossesOrdered (min a b) (max a b) (min c d) (max c d) := Iff.rfl

theorem crosses_mk_of_le {n : ℕ} {a b c d : Fin n} (hab : a ≤ b) (hcd : c ≤ d) :
    Crosses s(a, b) s(c, d) ↔ (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b) := by
  rw [crosses_mk, crossesPair_iff, crossesOrdered_iff,
    min_eq_left hab, max_eq_right hab, min_eq_left hcd, max_eq_right hcd]

theorem crosses_symm {n : ℕ} {e₁ e₂ : Sym2 (Fin n)} : Crosses e₁ e₂ ↔ Crosses e₂ e₁ := by
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d => simpa only [crosses_mk] using crossesPair_symm a b c d

theorem crosses_irrefl {n : ℕ} (e : Sym2 (Fin n)) : ¬ Crosses e e := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [crosses_mk, CrossesPair, CrossesOrdered, not_or]
    exact ⟨fun h ↦ lt_irrefl _ h.1, fun h ↦ lt_irrefl _ h.1⟩

/-- Crossing in terms of clockwise strict arcs (manifestly cyclically invariant). -/
theorem crossesPair_iff_strictArc {n : ℕ} {a b c d : Fin n} (hab : a ≠ b) :
    CrossesPair a b c d ↔
      (InStrictArc a b c ∧ InStrictArc b a d) ∨ (InStrictArc a b d ∧ InStrictArc b a c) := by
  have hmain : ∀ {x y u v : Fin n}, x < y → u ≤ v →
      (CrossesPair x y u v ↔
        (InStrictArc x y u ∧ InStrictArc y x v) ∨ (InStrictArc x y v ∧ InStrictArc y x u)) := by
    intro x y u v hxy huv
    rw [CrossesPair, CrossesOrdered, min_eq_left hxy.le, max_eq_right hxy.le,
      min_eq_left huv, max_eq_right huv,
      inStrictArc_of_lt hxy, inStrictArc_of_lt hxy,
      inStrictArc_of_gt hxy, inStrictArc_of_gt hxy]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact Or.inl ⟨⟨h1, h2⟩, Or.inl h3⟩
      · exact Or.inr ⟨⟨h2, h3⟩, Or.inr h1⟩
    · rintro (⟨⟨h1, h2⟩, h3 | h3⟩ | ⟨⟨h1, h2⟩, h3 | h3⟩)
      · exact Or.inl ⟨h1, h2, h3⟩
      · exact absurd (lt_trans h3 h1) (not_lt_of_ge huv)
      · exact absurd (lt_trans h2 h3) (not_lt_of_ge huv)
      · exact Or.inr ⟨h3, h1, h2⟩
  rcases lt_or_gt_of_ne hab with hlt | hgt <;> rcases le_total c d with hcd | hdc
  · exact hmain hlt hcd
  · rw [crossesPair_comm_right, hmain hlt hdc]; tauto
  · rw [crossesPair_comm_left, hmain hgt hcd]; tauto
  · rw [crossesPair_comm_left, crossesPair_comm_right, hmain hgt hdc]; tauto

theorem not_crossesPair_self_left {n : ℕ} (a c d : Fin n) : ¬ CrossesPair a a c d := by
  simp only [CrossesPair, CrossesOrdered, min_self, max_self, not_or]
  exact ⟨fun h ↦ lt_asymm h.1 h.2.1, fun h ↦ lt_asymm h.2.1 h.2.2⟩

theorem crosses_cwShift {n : ℕ} (k : ℕ) {e₁ e₂ : Sym2 (Fin n)} :
    Crosses (Sym2.map (cwShift k) e₁) (Sym2.map (cwShift k) e₂) ↔ Crosses e₁ e₂ := by
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      simp only [Sym2.map_mk, crosses_mk]
      by_cases hab : a = b
      · subst hab
        exact iff_of_false (not_crossesPair_self_left _ _ _) (not_crossesPair_self_left _ _ _)
      · have hab' : cwShift k a ≠ cwShift k b := (cwShift_injective k).ne hab
        rw [crossesPair_iff_strictArc hab', crossesPair_iff_strictArc hab]
        simp [inStrictArc_cwShift]

theorem crosses_polyReflect {n : ℕ} {e₁ e₂ : Sym2 (Fin n)} :
    Crosses (Sym2.map polyReflect e₁) (Sym2.map polyReflect e₂) ↔ Crosses e₁ e₂ := by
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      simp only [Sym2.map_mk, crosses_mk, CrossesPair, CrossesOrdered]
      have hmin : ∀ x y : Fin n, min (polyReflect x) (polyReflect y) = polyReflect (max x y) := by
        intro x y
        rcases le_total x y with h | h
        · rw [max_eq_right h, min_eq_right]
          exact le_of_not_gt (fun h' ↦ not_lt_of_ge h (polyReflect_lt_iff.mp h'))
        · rw [max_eq_left h, min_eq_left]
          exact le_of_not_gt (fun h' ↦ not_lt_of_ge h (polyReflect_lt_iff.mp h'))
      have hmax : ∀ x y : Fin n, max (polyReflect x) (polyReflect y) = polyReflect (min x y) := by
        intro x y
        rcases le_total x y with h | h
        · rw [min_eq_left h, max_eq_left]
          exact le_of_not_gt (fun h' ↦ not_lt_of_ge h (polyReflect_lt_iff.mp h'))
        · rw [min_eq_right h, max_eq_right]
          exact le_of_not_gt (fun h' ↦ not_lt_of_ge h (polyReflect_lt_iff.mp h'))
      rw [hmin, hmax, hmin, hmax]
      simp only [polyReflect_lt_iff]
      tauto

theorem crosses_orderEmb {m n : ℕ} (f : Fin m ↪o Fin n) {a b c d : Fin m} :
    CrossesPair (f a) (f b) (f c) (f d) ↔ CrossesPair a b c d := by
  simp only [CrossesPair, CrossesOrdered, ← f.monotone.map_min, ← f.monotone.map_max,
    f.lt_iff_lt]

theorem not_crosses_of_share_endpoint {n : ℕ} (a b c : Fin n) :
    ¬ Crosses s(a, b) s(a, c) := by
  simp only [crosses_mk, CrossesPair, CrossesOrdered, not_or]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rcases le_total a b with hab | hba <;> rcases le_total a c with hac | hca
    · rw [min_eq_left hab, min_eq_left hac] at h1; exact lt_irrefl _ h1
    · rw [min_eq_left hab, min_eq_right hca] at h1; exact not_lt_of_ge hca h1
    · rw [max_eq_left hba, min_eq_left hac] at h2; exact lt_irrefl _ h2
    · rw [max_eq_left hba, max_eq_left hca] at h3; exact lt_irrefl _ h3
  · rintro ⟨h1, h2, h3⟩
    rcases le_total a b with hab | hba <;> rcases le_total a c with hac | hca
    · rw [min_eq_left hab, min_eq_left hac] at h1; exact lt_irrefl _ h1
    · rw [min_eq_left hab, max_eq_left hca] at h2; exact lt_irrefl _ h2
    · rw [min_eq_right hba, min_eq_left hac] at h1; exact not_lt_of_ge hba h1
    · rw [max_eq_left hba, max_eq_left hca] at h3; exact lt_irrefl _ h3

theorem not_crosses_boundaryEdge {n : ℕ} {e d : Sym2 (Fin n)} (he : IsBoundaryEdge e) :
    ¬ Crosses e d := by
  induction e using Sym2.ind with
  | _ a b =>
    induction d using Sym2.ind with
    | _ c d =>
      rw [isBoundaryEdge_mk] at he
      have hab : a ≠ b := isBoundaryAdj_ne he
      rw [crosses_mk, crossesPair_iff_strictArc hab]
      rcases he with h1 | h1
      · rintro (⟨hc, _⟩ | ⟨hd, _⟩)
        · exact absurd hc.2 (by rw [h1]; exact not_lt_of_ge hc.1)
        · exact absurd hd.2 (by rw [h1]; exact not_lt_of_ge hd.1)
      · rintro (⟨_, hd⟩ | ⟨_, hc⟩)
        · exact absurd hd.2 (by rw [h1]; exact not_lt_of_ge hd.1)
        · exact absurd hc.2 (by rw [h1]; exact not_lt_of_ge hc.1)

/-! ### Section 3: Triangulations of Convex Polygons -/

/-- A triangulation of the convex `n`-gon `P(n)`: a maximal set of pairwise non-crossing
internal diagonals (`main.tex:200-204`). -/
@[ext]
structure Triangulation (n : ℕ) where
  /-- The set of added internal diagonals. -/
  diags : Finset (Sym2 (Fin n))
  /-- Every diagonal in `diags` is an internal edge of `P(n)`. -/
  isInternal : ∀ e ∈ diags, IsInternalEdge e
  /-- No two internal diagonals cross in the interior of `P(n)`. -/
  nonCrossing : ∀ e₁ ∈ diags, ∀ e₂ ∈ diags, ¬ Crosses e₁ e₂
  /-- No additional internal diagonal can be added without crossing an existing diagonal. -/
  maximal : ∀ e, IsInternalEdge e → (∀ d ∈ diags, ¬ Crosses e d) → e ∈ diags

namespace Triangulation

instance (n : ℕ) : DecidableEq (Triangulation n) := fun T₁ T₂ ↦
  decidable_of_iff (T₁.diags = T₂.diags) ⟨Triangulation.ext, congrArg diags⟩

noncomputable instance (n : ℕ) : Fintype (Triangulation n) :=
  Fintype.ofInjective (fun T : Triangulation n ↦ T.diags) (fun _ _ h ↦ Triangulation.ext h)

/-- Two vertices are connected in `T` (by either a boundary side of `P(n)` or an internal
diagonal of `T`). -/
def isEdge {n : ℕ} (T : Triangulation n) (u v : Fin n) : Prop :=
  IsBoundaryAdj u v ∨ s(u, v) ∈ T.diags

instance {n : ℕ} (T : Triangulation n) (u v : Fin n) : Decidable (T.isEdge u v) :=
  inferInstanceAs (Decidable (IsBoundaryAdj u v ∨ s(u, v) ∈ T.diags))

theorem isEdge_iff {n : ℕ} {T : Triangulation n} {u v : Fin n} :
    T.isEdge u v ↔ IsBoundaryAdj u v ∨ s(u, v) ∈ T.diags := Iff.rfl

theorem isEdge_symm {n : ℕ} {T : Triangulation n} {u v : Fin n} (h : T.isEdge u v) :
    T.isEdge v u := by
  rcases h with hb | hd
  · exact Or.inl (isBoundaryAdj_symm hb)
  · exact Or.inr (by rwa [Sym2.eq_swap])

theorem isEdge_ne {n : ℕ} {T : Triangulation n} {u v : Fin n} (h : T.isEdge u v) : u ≠ v := by
  rcases h with hb | hd
  · exact isBoundaryAdj_ne hb
  · exact isInternalEdge_ne (T.isInternal _ hd)

/-- An ordered triple `(a, b, c)` with `a < b < c` forms a face triangle in `T`. -/
def isTriangle {n : ℕ} (T : Triangulation n) (a b c : Fin n) : Prop :=
  a < b ∧ b < c ∧ T.isEdge a b ∧ T.isEdge b c ∧ T.isEdge a c

instance {n : ℕ} (T : Triangulation n) (a b c : Fin n) : Decidable (T.isTriangle a b c) :=
  inferInstanceAs (Decidable (a < b ∧ b < c ∧ T.isEdge a b ∧ T.isEdge b c ∧ T.isEdge a c))

theorem isTriangle_iff {n : ℕ} {T : Triangulation n} {a b c : Fin n} :
    T.isTriangle a b c ↔ a < b ∧ b < c ∧ T.isEdge a b ∧ T.isEdge b c ∧ T.isEdge a c := Iff.rfl

/-- The finite set of triangles of `T`, each canonically represented as `(a, b, c)` with
`a < b < c`. -/
def triangles {n : ℕ} (T : Triangulation n) : Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter (fun t ↦ T.isTriangle t.1 t.2.1 t.2.2)

@[simp]
theorem mem_triangles {n : ℕ} {T : Triangulation n} {t : Fin n × Fin n × Fin n} :
    t ∈ T.triangles ↔ T.isTriangle t.1 t.2.1 t.2.2 := by
  simp [triangles]

theorem mem_triangles_iff {n : ℕ} {T : Triangulation n} {a b c : Fin n} :
    (a, b, c) ∈ T.triangles ↔ a < b ∧ b < c ∧ T.isEdge a b ∧ T.isEdge b c ∧ T.isEdge a c := by
  rw [mem_triangles, isTriangle_iff]

/-- A vertex `u` is external (an ear) in `T` if it is incident to no internal diagonals
(`main.tex:253-254`). -/
def IsExternal {n : ℕ} (T : Triangulation n) (u : Fin n) : Prop :=
  ∀ v : Fin n, s(u, v) ∉ T.diags

instance {n : ℕ} (T : Triangulation n) (u : Fin n) : Decidable (T.IsExternal u) :=
  inferInstanceAs (Decidable (∀ v : Fin n, s(u, v) ∉ T.diags))

theorem isExternal_iff {n : ℕ} {T : Triangulation n} {u : Fin n} :
    T.IsExternal u ↔ ∀ v : Fin n, s(u, v) ∉ T.diags := Iff.rfl

theorem isExternal_iff_edge_imp_boundary {n : ℕ} {T : Triangulation n} {u : Fin n} :
    T.IsExternal u ↔ ∀ v, T.isEdge u v → IsBoundaryAdj u v := by
  constructor
  · intro hu v hv
    rcases hv with hb | hd
    · exact hb
    · exact absurd hd (hu v)
  · intro h v hd
    exact (T.isInternal _ hd).2 ((isBoundaryEdge_mk u v).mpr (h v (Or.inr hd)))

/-- Number of internal diagonals incident to vertex `u` in `T`. -/
def internalDegree {n : ℕ} (T : Triangulation n) (u : Fin n) : ℕ :=
  (Finset.univ.filter (fun v : Fin n ↦ s(u, v) ∈ T.diags)).card

/-- Total degree of vertex `u` in `T` (boundary sides plus internal diagonals). -/
def degree {n : ℕ} (T : Triangulation n) (u : Fin n) : ℕ :=
  (Finset.univ.filter (fun v : Fin n ↦ T.isEdge u v)).card

/-- Number of triangles of `T` containing vertex `u`. -/
def triangleCount {n : ℕ} (T : Triangulation n) (u : Fin n) : ℕ :=
  (T.triangles.filter (fun t ↦ u = t.1 ∨ u = t.2.1 ∨ u = t.2.2)).card

theorem internalDegree_eq_card {n : ℕ} (T : Triangulation n) (u : Fin n) :
    T.internalDegree u = (Finset.univ.filter (fun v : Fin n ↦ s(u, v) ∈ T.diags)).card := by
  unfold internalDegree; rfl

theorem triangleCount_eq_card {n : ℕ} (T : Triangulation n) (u : Fin n) :
    T.triangleCount u = (T.triangles.filter (fun t ↦ u = t.1 ∨ u = t.2.1 ∨ u = t.2.2)).card := by
  unfold triangleCount; rfl

theorem degree_eq_internalDegree_add_two {n : ℕ} (hn : 3 ≤ n) (T : Triangulation n) (u : Fin n) :
    T.degree u = T.internalDegree u + 2 := by
  unfold degree internalDegree
  have hdisj : Disjoint (Finset.univ.filter (fun v : Fin n ↦ IsBoundaryAdj u v))
      (Finset.univ.filter (fun v : Fin n ↦ s(u, v) ∈ T.diags)) := by
    rw [Finset.disjoint_filter]
    intro v _ hb hd
    exact (T.isInternal _ hd).2 ((isBoundaryEdge_mk u v).mpr hb)
  have hunion : Finset.univ.filter (fun v : Fin n ↦ T.isEdge u v) =
      Finset.univ.filter (fun v : Fin n ↦ IsBoundaryAdj u v) ∪
      Finset.univ.filter (fun v : Fin n ↦ s(u, v) ∈ T.diags) := by
    ext v
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    simp [isEdge]
  have hbd : Finset.univ.filter (fun v : Fin n ↦ IsBoundaryAdj u v) = {cwNext u, cwPrev u} := by
    ext v; simp [isBoundaryAdj_iff_next_or_prev (by omega : 2 ≤ n)]
  have hne : cwNext u ≠ cwPrev u := by
    intro h
    have h1 := cwDist_cwNext (by omega) u
    have h2 := cwDist_cwPrev_self (by omega) u
    rw [← h] at h2
    have hne' : u ≠ cwNext u := by
      intro h'; rw [← h', cwDist_self] at h1; omega
    have hsum := cwDist_add_symm hne'
    omega
  rw [hunion, Finset.card_union_of_disjoint hdisj, hbd, Finset.card_pair hne, Nat.add_comm]

/-- The fan triangulation from vertex `0` of `P(n)` (`n ≥ 3`). -/
def fan (n : ℕ) (hn : 3 ≤ n) : Triangulation n where
  diags := (Finset.univ.filter (fun k : Fin n ↦ 2 ≤ k.val ∧ k.val + 2 ≤ n)).image
    (fun k ↦ s(⟨0, by omega⟩, k))
  isInternal := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨k, hk, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rw [isInternalEdge_mk_iff]
    refine ⟨by intro h; have := congrArg Fin.val h; dsimp at this; omega, ?_, ?_⟩
    · rw [cwDist_of_le (show (⟨0, by omega⟩ : Fin n) ≤ k from Nat.zero_le k.val)]; simp; omega
    · rw [cwDist_of_lt_symm (show (⟨0, by omega⟩ : Fin n) < k by
        change 0 < k.val; omega)]
      simp; omega
  nonCrossing := by
    intro e₁ he₁ e₂ he₂
    rcases Finset.mem_image.mp he₁ with ⟨k₁, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨k₂, _, rfl⟩
    exact not_crosses_of_share_endpoint _ _ _
  maximal := by
    intro e hint hnc
    induction e using Sym2.ind with
    | _ a b =>
      wlog hlt : a < b generalizing a b
      · have hne : a ≠ b := isInternalEdge_ne hint
        have hba : b < a := lt_of_le_of_ne (le_of_not_gt hlt) hne.symm
        rw [Sym2.eq_swap]
        exact this b a (by rwa [Sym2.eq_swap])
          (fun d hd ↦ by rw [Sym2.eq_swap]; exact hnc d hd) hba
      · rw [isInternalEdge_mk_iff] at hint
        rcases hint with ⟨hne, h1, h2⟩
        rw [cwDist_of_le hlt.le] at h1
        rw [cwDist_of_lt_symm hlt] at h2
        by_cases ha0 : a.val = 0
        · refine Finset.mem_image.mpr ⟨b, by simp; omega, ?_⟩
          have : a = ⟨0, by omega⟩ := Fin.ext ha0
          rw [this]
        · exfalso
          have ha_pos : 0 < a.val := Nat.pos_of_ne_zero ha0
          let k : Fin n := ⟨a.val + 1, by have := b.isLt; omega⟩
          have hk_mem : s(⟨0, by omega⟩, k) ∈
              (Finset.univ.filter (fun k : Fin n ↦ 2 ≤ k.val ∧ k.val + 2 ≤ n)).image
                (fun k ↦ s(⟨0, by omega⟩, k)) := by
            refine Finset.mem_image.mpr ⟨k, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, k]
            have := b.isLt; omega
          apply hnc _ hk_mem
          rw [crosses_mk, CrossesPair, CrossesOrdered,
            min_eq_left hlt.le, max_eq_right hlt.le,
            min_eq_left (show (⟨0, by omega⟩ : Fin n) ≤ k from Nat.zero_le k.val),
            max_eq_right (show (⟨0, by omega⟩ : Fin n) ≤ k from Nat.zero_le k.val)]
          right
          refine ⟨by change 0 < a.val; omega,
            by change a.val < a.val + 1; omega,
            by change a.val + 1 < b.val; omega⟩

theorem diags_fan (n : ℕ) (hn : 3 ≤ n) :
    (fan n hn).diags = (Finset.univ.filter (fun k : Fin n ↦ 2 ≤ k.val ∧ k.val + 2 ≤ n)).image
      (fun k ↦ s(⟨0, by omega⟩, k)) := by rfl

theorem nonempty_of_three_le {n : ℕ} (hn : 3 ≤ n) : Nonempty (Triangulation n) :=
  ⟨fan n hn⟩

/-- Unique triangulation of a triangle (`n = 3`). -/
theorem diags_eq_empty_three (T : Triangulation 3) : T.diags = ∅ := by
  ext e
  simp only [Finset.notMem_empty, iff_false]
  intro h
  exact not_isInternalEdge_three e (T.isInternal e h)

/-- Rotating a triangulation clockwise by `k` vertices. -/
def rotate {n : ℕ} (k : ℕ) (T : Triangulation n) : Triangulation n where
  diags := T.diags.image (Sym2.map (cwShift k))
  isInternal := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨d, hd, rfl⟩
    induction d using Sym2.ind with
    | _ u v =>
      have hi := T.isInternal _ hd
      rw [isInternalEdge_mk_iff] at hi
      rw [Sym2.map_mk, isInternalEdge_mk_iff, cwDist_cwShift, cwDist_cwShift]
      exact ⟨(cwShift_injective k).ne hi.1, hi.2.1, hi.2.2⟩
  nonCrossing := by
    intro e₁ he₁ e₂ he₂
    rcases Finset.mem_image.mp he₁ with ⟨d₁, hd₁, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨d₂, hd₂, rfl⟩
    rw [crosses_cwShift]
    exact T.nonCrossing d₁ hd₁ d₂ hd₂
  maximal := by
    intro e he hnc
    by_cases hn0 : n = 0
    · subst hn0
      induction e using Sym2.ind with
      | _ u _ => exact Fin.elim0 u
    · have hk_inv : ∀ x : Fin n, cwShift k (cwShift (n - k % n) x) = x := by
        intro x
        rw [cwShift_add]
        have hklt : k % n < n := Nat.mod_lt k (Nat.pos_of_ne_zero hn0)
        have h1 : n - k % n + k = (k / n + 1) * n := by
          have hdm := Nat.div_add_mod k n
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (k / n) n]
          omega
        ext; simp [cwShift, h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt x.isLt]
      let e' := Sym2.map (cwShift (n - k % n)) e
      have he_eq : Sym2.map (cwShift k) e' = e := by
        dsimp [e']; rw [Sym2.map_map]
        have hcomp : cwShift k ∘ cwShift (n - k % n) = id := funext hk_inv
        rw [hcomp, Sym2.map_id, id_eq]
      have he' : IsInternalEdge e' := by
        induction e using Sym2.ind with
        | _ u v =>
          rw [isInternalEdge_mk_iff] at he
          simp only [e', Sym2.map_mk, isInternalEdge_mk_iff, cwDist_cwShift]
          exact ⟨(cwShift_injective _).ne he.1, he.2.1, he.2.2⟩
      have hmem : e' ∈ T.diags := T.maximal e' he' fun d hd ↦ by
        intro hc
        apply hnc (Sym2.map (cwShift k) d) (Finset.mem_image_of_mem _ hd)
        rw [← he_eq, crosses_cwShift]
        exact hc
      rw [← he_eq]
      exact Finset.mem_image_of_mem _ hmem

theorem diags_rotate {n : ℕ} (k : ℕ) (T : Triangulation n) :
    (T.rotate k).diags = T.diags.image (Sym2.map (cwShift k)) := by rfl

theorem mem_diags_rotate {n : ℕ} (k : ℕ) (T : Triangulation n) (u v : Fin n) :
    s(cwShift k u, cwShift k v) ∈ (T.rotate k).diags ↔ s(u, v) ∈ T.diags := by
  simp only [rotate, Finset.mem_image]
  constructor
  · rintro ⟨d, hd, heq⟩
    induction d using Sym2.ind with
    | _ a b =>
      rw [Sym2.map_mk, Sym2.eq_iff] at heq
      have hinj := cwShift_injective (n := n) k
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← hinj h1, ← hinj h2]; exact hd
      · rw [← hinj h1, ← hinj h2, Sym2.eq_swap]; exact hd
  · intro h
    exact ⟨s(u, v), h, Sym2.map_mk _ _ _⟩

theorem isEdge_rotate {n : ℕ} (k : ℕ) (T : Triangulation n) (u v : Fin n) :
    (T.rotate k).isEdge (cwShift k u) (cwShift k v) ↔ T.isEdge u v := by
  simp only [isEdge, isBoundaryAdj_cwShift, mem_diags_rotate]

/-- Reflecting a triangulation via `polyReflect`. -/
def reflect {n : ℕ} (T : Triangulation n) : Triangulation n where
  diags := T.diags.image (Sym2.map polyReflect)
  isInternal := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨d, hd, rfl⟩
    induction d using Sym2.ind with
    | _ u v =>
      have hi := T.isInternal _ hd
      rw [isInternalEdge_mk_iff] at hi
      rw [Sym2.map_mk, isInternalEdge_mk_iff, cwDist_polyReflect, cwDist_polyReflect]
      exact ⟨polyReflect_injective.ne hi.1, hi.2.2, hi.2.1⟩
  nonCrossing := by
    intro e₁ he₁ e₂ he₂
    rcases Finset.mem_image.mp he₁ with ⟨d₁, hd₁, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨d₂, hd₂, rfl⟩
    rw [crosses_polyReflect]
    exact T.nonCrossing d₁ hd₁ d₂ hd₂
  maximal := by
    intro e he hnc
    let e' := Sym2.map polyReflect e
    have he_eq : Sym2.map polyReflect e' = e := by
      dsimp [e']; rw [Sym2.map_map]
      have hcomp : polyReflect (n := n) ∘ polyReflect = id := funext polyReflect_polyReflect
      rw [hcomp, Sym2.map_id, id_eq]
    have he' : IsInternalEdge e' := by
      induction e using Sym2.ind with
      | _ u v =>
        rw [isInternalEdge_mk_iff] at he
        simp only [e', Sym2.map_mk, isInternalEdge_mk_iff, cwDist_polyReflect]
        exact ⟨polyReflect_injective.ne he.1, he.2.2, he.2.1⟩
    have hmem : e' ∈ T.diags := T.maximal e' he' fun d hd ↦ by
      intro hc
      apply hnc (Sym2.map polyReflect d) (Finset.mem_image_of_mem _ hd)
      rw [← he_eq, crosses_polyReflect]
      exact hc
    rw [← he_eq]
    exact Finset.mem_image_of_mem _ hmem

theorem diags_reflect {n : ℕ} (T : Triangulation n) :
    T.reflect.diags = T.diags.image (Sym2.map polyReflect) := by rfl

theorem mem_diags_reflect {n : ℕ} (T : Triangulation n) (u v : Fin n) :
    s(polyReflect u, polyReflect v) ∈ T.reflect.diags ↔ s(u, v) ∈ T.diags := by
  simp only [reflect, Finset.mem_image]
  constructor
  · rintro ⟨d, hd, heq⟩
    induction d using Sym2.ind with
    | _ a b =>
      rw [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [← polyReflect_injective h1, ← polyReflect_injective h2]; exact hd
      · rw [← polyReflect_injective h1, ← polyReflect_injective h2, Sym2.eq_swap]; exact hd
  · intro h
    exact ⟨s(u, v), h, Sym2.map_mk _ _ _⟩

theorem isEdge_reflect {n : ℕ} (T : Triangulation n) (u v : Fin n) :
    T.reflect.isEdge (polyReflect u) (polyReflect v) ↔ T.isEdge u v := by
  simp only [isEdge, isBoundaryAdj_polyReflect, mem_diags_reflect]

end Triangulation

/-! ### Section 4: Triangle-Weight Functions and Optimality -/

/-- A symmetric triangle-weight function assigning a real weight `val a b c` to a triangle
whose three vertices have weights `a, b, c` (`main.tex:207-216`). -/
structure TriangleWeightFn where
  /-- Weight assigned to a triangle with vertex weights `(a, b, c)`. -/
  val : ℝ → ℝ → ℝ → ℝ
  /-- Symmetry in the first two arguments. -/
  symm₁₂ : ∀ a b c, val a b c = val b a c
  /-- Symmetry in the last two arguments. -/
  symm₂₃ : ∀ a b c, val a b c = val a c b

namespace TriangleWeightFn

theorem symm₁₃ (f : TriangleWeightFn) (a b c : ℝ) : f.val a b c = f.val c b a := by
  rw [f.symm₁₂, f.symm₂₃, f.symm₁₂]

theorem symm_cyc (f : TriangleWeightFn) (a b c : ℝ) : f.val a b c = f.val b c a := by
  rw [f.symm₁₂, f.symm₂₃]

/-- Strict monotonicity of `f` on a set `S ⊆ ℝ` of admissible vertex weights (`main.tex:213-215`):
`f(x, y, z) < f(a, b, c)` whenever `x ≤ a`, `y ≤ b`, `z ≤ c` in `S` with at least one strict. -/
def IsMonotonicOn (f : TriangleWeightFn) (S : Set ℝ) : Prop :=
  ∀ a₁ a₂ a₃ b₁ b₂ b₃,
    a₁ ∈ S → a₂ ∈ S → a₃ ∈ S → b₁ ∈ S → b₂ ∈ S → b₃ ∈ S →
    a₁ ≤ b₁ → a₂ ≤ b₂ → a₃ ≤ b₃ → (a₁ < b₁ ∨ a₂ < b₂ ∨ a₃ < b₃) →
    f.val a₁ a₂ a₃ < f.val b₁ b₂ b₃

/-- Global strict monotonicity of `f` on all of `ℝ`. -/
def IsMonotonic (f : TriangleWeightFn) : Prop :=
  f.IsMonotonicOn Set.univ

theorem IsMonotonicOn.mono {f : TriangleWeightFn} {S T : Set ℝ}
    (hf : f.IsMonotonicOn T) (hST : S ⊆ T) : f.IsMonotonicOn S :=
  fun _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 ↦
    hf _ _ _ _ _ _ (hST h1) (hST h2) (hST h3) (hST h4) (hST h5) (hST h6)

theorem IsMonotonic.isMonotonicOn {f : TriangleWeightFn} (hf : f.IsMonotonic) (S : Set ℝ) :
    f.IsMonotonicOn S :=
  IsMonotonicOn.mono hf (Set.subset_univ S)

theorem IsMonotonicOn.lt_of_lt_fst {f : TriangleWeightFn} {S : Set ℝ}
    (hf : f.IsMonotonicOn S) {a b x y : ℝ} (ha : a ∈ S) (hb : b ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    (hab : a < b) : f.val a x y < f.val b x y :=
  hf a x y b x y ha hx hy hb hx hy hab.le le_rfl le_rfl (Or.inl hab)

theorem IsMonotonicOn.le_of_le {f : TriangleWeightFn} {S : Set ℝ}
    (hf : f.IsMonotonicOn S) {a₁ a₂ a₃ b₁ b₂ b₃ : ℝ}
    (h1 : a₁ ∈ S) (h2 : a₂ ∈ S) (h3 : a₃ ∈ S) (h4 : b₁ ∈ S) (h5 : b₂ ∈ S) (h6 : b₃ ∈ S)
    (hle1 : a₁ ≤ b₁) (hle2 : a₂ ≤ b₂) (hle3 : a₃ ≤ b₃) :
    f.val a₁ a₂ a₃ ≤ f.val b₁ b₂ b₃ := by
  by_cases hlt : a₁ < b₁ ∨ a₂ < b₂ ∨ a₃ < b₃
  · exact (hf _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 hle1 hle2 hle3 hlt).le
  · push Not at hlt
    have e1 : a₁ = b₁ := le_antisymm hle1 hlt.1
    have e2 : a₂ = b₂ := le_antisymm hle2 hlt.2.1
    have e3 : a₃ = b₃ := le_antisymm hle3 hlt.2.2
    rw [e1, e2, e3]

end TriangleWeightFn

/-- The multiplicative triangle-weight function `f(x, y, z) = x * y * z` (`main.tex:210-211`). -/
@[expose] def multiplicativeWeight : TriangleWeightFn where
  val a b c := a * b * c
  symm₁₂ _ _ _ := by ring
  symm₂₃ _ _ _ := by ring

/-- The additive triangle-weight function `f(x, y, z) = x + y + z` (`main.tex:211-212`). -/
@[expose] def additiveWeight : TriangleWeightFn where
  val a b c := a + b + c
  symm₁₂ _ _ _ := by ring
  symm₂₃ _ _ _ := by ring

@[simp]
theorem multiplicativeWeight_val (a b c : ℝ) : multiplicativeWeight.val a b c = a * b * c := rfl

@[simp]
theorem additiveWeight_val (a b c : ℝ) : additiveWeight.val a b c = a + b + c := rfl

theorem multiplicativeWeight_isMonotonicOn_pos :
    multiplicativeWeight.IsMonotonicOn (Set.Ioi (0 : ℝ)) := by
  intro a₁ a₂ a₃ b₁ b₂ b₃ ha₁ ha₂ ha₃ hb₁ hb₂ hb₃ h1 h2 h3 hlt
  simp only [Set.mem_Ioi] at ha₁ ha₂ ha₃ hb₁ hb₂ hb₃
  simp only [multiplicativeWeight_val]
  have h12_pos : 0 < a₁ * a₂ := mul_pos ha₁ ha₂
  rcases hlt with hlt1 | hlt2 | hlt3
  · have h12 : a₁ * a₂ < b₁ * b₂ := by nlinarith
    have h12b : 0 < b₁ * b₂ := mul_pos hb₁ hb₂
    nlinarith
  · have h12 : a₁ * a₂ < b₁ * b₂ := by nlinarith
    have h12b : 0 < b₁ * b₂ := mul_pos hb₁ hb₂
    nlinarith
  · have h12 : a₁ * a₂ ≤ b₁ * b₂ := by nlinarith
    nlinarith

theorem additiveWeight_isMonotonic : additiveWeight.IsMonotonic := by
  intro a₁ a₂ a₃ b₁ b₂ b₃ _ _ _ _ _ _ h1 h2 h3 hlt
  simp only [additiveWeight_val]
  rcases hlt with h | h | h <;> linarith

/-- Total weight of a polygon triangulation `T` under triangle-weight function `f` and
vertex weight assignment `w` (`main.tex:215-216`). -/
def triangulationWeight {n : ℕ} (f : TriangleWeightFn) (w : Fin n → ℝ)
    (T : Triangulation n) : ℝ :=
  ∑ t ∈ T.triangles, f.val (w t.1) (w t.2.1) (w t.2.2)

theorem triangulationWeight_eq_sum {n : ℕ} (f : TriangleWeightFn) (w : Fin n → ℝ)
    (T : Triangulation n) :
    triangulationWeight f w T = ∑ t ∈ T.triangles, f.val (w t.1) (w t.2.1) (w t.2.2) := by
  unfold triangulationWeight; rfl

/-- `T` is an optimal (minimum-weight) triangulation of `P(n, w)` under `f`. -/
def IsOptimal {n : ℕ} (f : TriangleWeightFn) (w : Fin n → ℝ) (T : Triangulation n) : Prop :=
  ∀ T' : Triangulation n, triangulationWeight f w T ≤ triangulationWeight f w T'

theorem isOptimal_iff {n : ℕ} {f : TriangleWeightFn} {w : Fin n → ℝ} {T : Triangulation n} :
    IsOptimal f w T ↔
      ∀ T' : Triangulation n, triangulationWeight f w T ≤ triangulationWeight f w T' :=
  Iff.rfl

/-- The minimum triangulation weight of `P(n, w)` (`n ≥ 3`). -/
noncomputable def optWeight {n : ℕ} (f : TriangleWeightFn) (w : Fin n → ℝ) (hn : 3 ≤ n) : ℝ :=
  (Finset.univ : Finset (Triangulation n)).inf'
    ⟨Triangulation.fan n hn, Finset.mem_univ _⟩ (triangulationWeight f w)

theorem optWeight_le {n : ℕ} (f : TriangleWeightFn) (w : Fin n → ℝ) (hn : 3 ≤ n)
    (T : Triangulation n) : optWeight f w hn ≤ triangulationWeight f w T :=
  Finset.inf'_le _ (Finset.mem_univ T)

theorem exists_isOptimal {n : ℕ} (f : TriangleWeightFn) (w : Fin n → ℝ) (hn : 3 ≤ n) :
    ∃ T : Triangulation n, IsOptimal f w T := by
  obtain ⟨T, _, hT⟩ := Finset.exists_mem_eq_inf'
    (s := (Finset.univ : Finset (Triangulation n)))
    ⟨Triangulation.fan n hn, Finset.mem_univ _⟩ (triangulationWeight f w)
  exact ⟨T, fun T' ↦ hT.symm ▸ Finset.inf'_le _ (Finset.mem_univ T')⟩

theorem isOptimal_iff_weight_eq {n : ℕ} (f : TriangleWeightFn) (w : Fin n → ℝ) (hn : 3 ≤ n)
    (T : Triangulation n) : IsOptimal f w T ↔ triangulationWeight f w T = optWeight f w hn := by
  constructor
  · intro h
    apply le_antisymm
    · exact Finset.le_inf' _ _ (fun T' _ ↦ h T')
    · exact optWeight_le f w hn T
  · intro h T'
    rw [h]; exact optWeight_le f w hn T'

/-! ### Section 5: Order Statistics of Vertex Weights -/

/-- The permutation ordering vertices of `P(n, w)` in increasing order of weight:
`rankVert w 0` is `v₁` (minimum weight), `rankVert w 1` is `v₂`, etc. -/
noncomputable def rankVert {n : ℕ} (w : Fin n → ℝ) : Equiv.Perm (Fin n) :=
  Tuple.sort w

theorem rankVert_mono {n : ℕ} (w : Fin n → ℝ) : Monotone (w ∘ rankVert w) :=
  Tuple.monotone_sort w

theorem rankVert_strictMono {n : ℕ} {w : Fin n → ℝ} (hinj : Function.Injective w) :
    StrictMono (w ∘ rankVert w) :=
  (rankVert_mono w).strictMono_of_injective (hinj.comp (rankVert w).injective)

theorem rankVert_lt_of_ne_lt {n : ℕ} {w : Fin n → ℝ} (hinj : Function.Injective w)
    {k : Fin n} {x : Fin n} (hx : ∀ j : Fin n, j ≤ k → x ≠ rankVert w j) :
    w (rankVert w k) < w x := by
  obtain ⟨m, rfl⟩ := (rankVert w).surjective x
  have hkm : k < m := by
    by_contra hle
    exact hx m (le_of_not_gt hle) rfl
  exact rankVert_strictMono hinj hkm

end Papers.arxiv_2104_01777
