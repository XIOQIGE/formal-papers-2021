module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar Aceval Garcia,
   "On the Number of Maximum Inner Distance Latin Squares", arXiv:2112.13912 (v1),
   https://arxiv.org/abs/2112.13912. Original paper copyright (c) 2021 Omar Aceval Garcia,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Combinatorics.LatinSquare.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Core Definitions for Maximum Inner Distance Latin Squares

Core objects, arithmetic operations, graph carriers, difference rows, difference matrices, and
extended difference rows for the study of inner distance in Latin rectangles and Latin squares
from Omar Aceval Garcia, *On the Number of Maximum Inner Distance Latin Squares*
(`arXiv:2112.13912v1`).

## Main declarations (`namespace Papers.arxiv_2112_13912`)

- **Modular arithmetic and cyclic distance**:
  `finAddMod`, `finSubMod`, `finNegMod`, `cyclicDist`, `cyclicDist_comm`, `cyclicDist_self`,
  `cyclicDist_eq_zero_iff`, `cyclicDist_le_half`, `cyclicDist_finAddMod_right`,
  `cyclicDist_finNegMod`, `cyclicDist_eq_zmod`, `le_cyclicDist_iff`,
  `le_cyclicDist_even_mid_iff`, `le_cyclicDist_odd_mid_iff`.
- **Grid adjacency and inner distance**:
  `rectAdj`, `rectAdjPairs`, `rectInnerDist`, `innerDist`, `rowInnerDist`, `LS`, `MiD`,
  `le_rectInnerDist_iff`, `le_innerDist_iff`, `le_rowInnerDist_iff`, `le_rectInnerDist_two_iff`,
  `innerDist_eq_iff`, `rowInnerDist_eq_iff`, `innerDist_pos`, `instDecidableEqLatinSquare`,
  `instFiniteLatinSquare`.
- **Symbol permutations, additions, and distance conjugation**:
  `symbolPerm`, `addPerm`, `addShift`, `rowAddShift`, `distConjPerm`, `distConjugate`,
  `innerDist_addShift`, `rowInnerDist_rowAddShift`, `innerDist_distConjugate`.
- **Distance-`k` graphs, Latin rows, circulants, and difference matrices**:
  `distGraph`, `maxDistGraph`, `IsLatinRow`, `IsNormalRow`, `IsCyclicRow`,
  `IsCirculant`, `IsBackCirculant`, `circulantOfRow`, `backCirculantOfRow`,
  `diffRow`, `horizDiff`, `vertDiff`, `IsValidDiffRow`, `IsCompatibleDiffMatrices`,
  `fromDiffRow`, `fromDiffMatrices`, `IsRowProduct`, `rowProductTable`.
- **Extended difference rows and neighbor structure**:
  `extDiffRow`, `extDiffTail`, `extDiffRotate`, `extDiffNeg`, `rowA`, `rowC`,
  `IsNormalMiDRow`, `IsExtDiffRowMiD`, `AreNeighbors`, `IsDetermined`.

## Source correspondence

- Section 1 (`main.tex`, lines 61–122):
  `cyclicDist`, `rectAdj`, `rectInnerDist`, `innerDist`, `rowInnerDist`.
- Section 2.1 (lines 138–151, 453–456):
  `LS`, `symbolPerm`, `addShift`, `distConjugate`.
- Section 2.2 (lines 293–309):
  `distGraph`, `maxDistGraph`, `IsLatinRow`, `IsNormalRow`, `IsCyclicRow`,
  `diffRow`, `IsCirculant`, `IsBackCirculant`, `circulantOfRow`, `backCirculantOfRow`.
- Section 2.3 (lines 355–462):
  `horizDiff`, `vertDiff`, `IsValidDiffRow`, `IsCompatibleDiffMatrices`,
  `fromDiffRow`, `fromDiffMatrices`, `IsRowProduct`, `rowProductTable`.
- Section 3.1–3.3 (lines 490–592, 795–851):
  `MiD`, `extDiffRow`, `extDiffTail`, `extDiffRotate`, `extDiffNeg`,
  `rowA`, `rowC`, `IsNormalMiDRow`, `IsExtDiffRowMiD`, `AreNeighbors`, `IsDetermined`.

## Formalization Notes

None in this definitions module.
-/

@[expose] public section

namespace Papers.arxiv_2112_13912

open LatinSquare

/-! ### Modular Arithmetic on `Fin n` and Cyclic Distance -/

section ModularFin

/-- Addition modulo `n` on `Fin n`, returning `(a + b) mod n`. -/
def finAddMod (n : ℕ) (a b : Fin n) : Fin n :=
  ⟨(a.val + b.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩

/-- Definitional unfolding of `finAddMod`. -/
lemma finAddMod_def (n : ℕ) (a b : Fin n) :
    finAddMod n a b = ⟨(a.val + b.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ := rfl

/-- Value of `finAddMod n a b`. -/
@[simp, grind =] lemma finAddMod_val (n : ℕ) (a b : Fin n) :
    (finAddMod n a b).val = (a.val + b.val) % n := rfl

/-- Subtraction modulo `n` on `Fin n`, returning `(a + n - b) mod n`. -/
def finSubMod (n : ℕ) (a b : Fin n) : Fin n :=
  ⟨(a.val + n - b.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩

/-- Definitional unfolding of `finSubMod`. -/
lemma finSubMod_def (n : ℕ) (a b : Fin n) :
    finSubMod n a b = ⟨(a.val + n - b.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ := rfl

/-- Value of `finSubMod n a b`. -/
@[simp, grind =] lemma finSubMod_val (n : ℕ) (a b : Fin n) :
    (finSubMod n a b).val = (a.val + n - b.val) % n := rfl

/-- Negation modulo `n` on `Fin n`, returning `(n - a) mod n`. -/
def finNegMod (n : ℕ) (a : Fin n) : Fin n :=
  ⟨(n - a.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩

/-- Definitional unfolding of `finNegMod`. -/
lemma finNegMod_def (n : ℕ) (a : Fin n) :
    finNegMod n a = ⟨(n - a.val) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt a.isLt)⟩ := rfl

/-- Value of `finNegMod n a`. -/
@[simp, grind =] lemma finNegMod_val (n : ℕ) (a : Fin n) :
    (finNegMod n a).val = (n - a.val) % n := rfl

/-- Modular addition on `Fin n` is commutative. -/
theorem finAddMod_comm (n : ℕ) (a b : Fin n) : finAddMod n a b = finAddMod n b a := by
  ext; simp [Nat.add_comm]

/-- Modular addition on `Fin n` is associative. -/
theorem finAddMod_assoc (n : ℕ) (a b c : Fin n) :
    finAddMod n (finAddMod n a b) c = finAddMod n a (finAddMod n b c) := by
  ext
  simp only [finAddMod_val]
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

/-- Adding `0` on the right fixes `a : Fin n`. -/
@[simp] lemma finAddMod_zero {n : ℕ} (hn : 0 < n) (a : Fin n) :
    finAddMod n a ⟨0, hn⟩ = a := by
  ext; simp [Nat.mod_eq_of_lt a.isLt]

/-- Adding `0` on the left fixes `a : Fin n`. -/
@[simp] lemma zero_finAddMod {n : ℕ} (hn : 0 < n) (a : Fin n) :
    finAddMod n ⟨0, hn⟩ a = a := by
  rw [finAddMod_comm, finAddMod_zero]

/-- Subtracting an element from itself yields `0`. -/
lemma finSubMod_self {n : ℕ} (a : Fin n) :
    (finSubMod n a a).val = 0 := by
  simp only [finSubMod_val]
  have h : a.val + n - a.val = n := by omega
  rw [h, Nat.mod_self]

/-- Subtracting `0` fixes `a : Fin n`. -/
@[simp] lemma finSubMod_zero {n : ℕ} (hn : 0 < n) (a : Fin n) :
    finSubMod n a ⟨0, hn⟩ = a := by
  ext; simp [Nat.mod_eq_of_lt a.isLt]

/-- Adding `b` and then subtracting `b` modulo `n` recovers `a`. -/
@[simp] lemma finSubMod_finAddMod_cancel (n : ℕ) (a b : Fin n) :
    finSubMod n (finAddMod n a b) b = a := by
  ext
  simp only [finSubMod_val, finAddMod_val]
  have ha := a.isLt; have hb := b.isLt
  have h1 : (a.val + b.val) % n + n - b.val =
      ((a.val + b.val) % n + (n - b.val)) := by omega
  rw [h1, Nat.mod_add_mod]
  have h2 : a.val + b.val + (n - b.val) = a.val + n := by omega
  rw [h2, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

/-- Subtracting `b` and then adding `b` modulo `n` recovers `a`. -/
@[simp] lemma finAddMod_finSubMod_cancel (n : ℕ) (a b : Fin n) :
    finAddMod n (finSubMod n a b) b = a := by
  ext
  simp only [finAddMod_val, finSubMod_val]
  have ha := a.isLt; have hb := b.isLt
  rw [Nat.mod_add_mod]
  have h : a.val + n - b.val + b.val = a.val + n := by omega
  rw [h, Nat.add_mod_right, Nat.mod_eq_of_lt ha]

/-- `finSubMod n a b` vanishes if and only if `a = b`. -/
lemma finSubMod_val_eq_zero_iff (n : ℕ) (a b : Fin n) :
    (finSubMod n a b).val = 0 ↔ a = b := by
  constructor
  · intro h
    have ha := a.isLt; have hb := b.isLt
    have hdvd : n ∣ (a.val + n - b.val) := Nat.dvd_of_mod_eq_zero h
    rcases hdvd with ⟨k, hk⟩
    have hk_pos : 0 < k := by
      rcases k with _ | k
      · simp at hk; omega
      · exact Nat.succ_pos k
    have hk_lt : k < 2 := by
      by_contra hge
      push Not at hge
      have h2n : 2 * n ≤ n * k := by
        calc 2 * n = n * 2 := Nat.mul_comm 2 n
          _ ≤ n * k := Nat.mul_le_mul_left n hge
      omega
    have hk1 : k = 1 := by omega
    subst hk1
    ext; omega
  · rintro rfl; exact finSubMod_self a

/-- Right cancellation for modular addition on `Fin n`. -/
theorem finAddMod_right_cancel {n : ℕ} {a b c : Fin n}
    (h : finAddMod n a c = finAddMod n b c) : a = b := by
  have := congrArg (fun x ↦ finSubMod n x c) h
  simpa using this

/-- Left cancellation for modular addition on `Fin n`. -/
theorem finAddMod_left_cancel {n : ℕ} {a b c : Fin n}
    (h : finAddMod n c a = finAddMod n c b) : a = b := by
  rw [finAddMod_comm n c a, finAddMod_comm n c b] at h
  exact finAddMod_right_cancel h

/-- Modular negation on `Fin n` is an involution. -/
@[simp] lemma finNegMod_finNegMod (n : ℕ) (a : Fin n) :
    finNegMod n (finNegMod n a) = a := by
  ext
  simp only [finNegMod_val]
  have ha := a.isLt
  by_cases h0 : a.val = 0
  · simp [h0]
  · have h1 : (n - a.val) % n = n - a.val := Nat.mod_eq_of_lt (by omega)
    rw [h1]
    have h2 : n - (n - a.val) = a.val := by omega
    rw [h2, Nat.mod_eq_of_lt ha]

/-- Modular subtraction equals addition with the modular negation. -/
theorem finSubMod_eq_finAddMod_finNegMod (n : ℕ) (a b : Fin n) :
    finSubMod n a b = finAddMod n a (finNegMod n b) := by
  ext
  simp only [finSubMod_val, finAddMod_val, finNegMod_val]
  have hb := b.isLt
  rw [Nat.add_mod_mod]
  have h : a.val + n - b.val = a.val + (n - b.val) := by omega
  rw [h]

/-- Negating a modular difference swaps the two operands. -/
@[simp] lemma finNegMod_finSubMod (n : ℕ) (a b : Fin n) :
    finNegMod n (finSubMod n a b) = finSubMod n b a := by
  ext
  simp only [finNegMod_val, finSubMod_val]
  have ha := a.isLt; have hb := b.isLt
  by_cases h : a.val = b.val
  · have h1 : a.val + n - b.val = n := by omega
    have h2 : b.val + n - a.val = n := by omega
    rw [h1, h2, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
  · by_cases hlt : b.val < a.val
    · have h1 : (a.val + n - b.val) % n = a.val - b.val := by
        have : a.val + n - b.val = (a.val - b.val) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (b.val + n - a.val) % n = n - (a.val - b.val) := by
        have : b.val + n - a.val = n - (a.val - b.val) := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2, Nat.mod_eq_of_lt (by omega)]
    · have hgt : a.val < b.val := by omega
      have h1 : (a.val + n - b.val) % n = a.val + n - b.val := Nat.mod_eq_of_lt (by omega)
      have h2 : (b.val + n - a.val) % n = b.val - a.val := by
        have : b.val + n - a.val = (b.val - a.val) + n := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [h1, h2]
      have h3 : n - (a.val + n - b.val) = b.val - a.val := by omega
      rw [h3, Nat.mod_eq_of_lt (by omega)]

/-- Adding the same shift to both arguments leaves `finSubMod` unchanged. -/
@[simp] lemma finSubMod_finAddMod_right (n : ℕ) (a b c : Fin n) :
    finSubMod n (finAddMod n a c) (finAddMod n b c) = finSubMod n a b := by
  apply finAddMod_right_cancel (c := finAddMod n b c)
  rw [finAddMod_finSubMod_cancel, ← finAddMod_assoc, finAddMod_finSubMod_cancel]

/-- Relation between `finSubMod` and subtraction in `ZMod n`. -/
theorem finSubMod_val_eq_zmod (n : ℕ) (a b : Fin n) :
    (finSubMod n a b).val = ZMod.val ((a.val : ZMod n) - (b.val : ZMod n)) := by
  have ha := a.isLt; have hb := b.isLt
  have hsub : ((a.val : ZMod n) - (b.val : ZMod n)) = ((a.val + n - b.val : ℕ) : ZMod n) := by
    have h1 : (a.val + n - b.val : ℕ) + b.val = a.val + n := by omega
    have h2 : (((a.val + n - b.val : ℕ) + b.val : ℕ) : ZMod n) = ((a.val + n : ℕ) : ZMod n) := by
      rw [h1]
    push_cast at h2
    rw [ZMod.natCast_self, add_zero] at h2
    exact eq_sub_of_add_eq h2 |>.symm
  rw [hsub, ZMod.val_natCast, finSubMod_val]

/-- Relation between `finAddMod` and addition in `ZMod n`. -/
theorem finAddMod_val_eq_zmod (n : ℕ) (a b : Fin n) :
    (finAddMod n a b).val = ZMod.val ((a.val : ZMod n) + (b.val : ZMod n)) := by
  rw [← Nat.cast_add, ZMod.val_natCast, finAddMod_val]

/-- Cyclic distance modulo `n` between two symbols `a, b : Fin n`, defined as
`min ((a - b) mod n) ((b - a) mod n)`. -/
def cyclicDist (n : ℕ) (a b : Fin n) : ℕ :=
  min (finSubMod n a b).val (finSubMod n b a).val

/-- Definitional unfolding of `cyclicDist`. -/
lemma cyclicDist_def (n : ℕ) (a b : Fin n) :
    cyclicDist n a b = min (finSubMod n a b).val (finSubMod n b a).val := rfl

/-- Cyclic distance is symmetric. -/
theorem cyclicDist_comm (n : ℕ) (a b : Fin n) : cyclicDist n a b = cyclicDist n b a :=
  min_comm _ _

/-- Cyclic distance from a symbol to itself is zero. -/
@[simp, grind =] lemma cyclicDist_self (n : ℕ) (a : Fin n) : cyclicDist n a a = 0 := by
  simp [cyclicDist_def]

/-- Cyclic distance equals zero if and only if the two symbols are equal. -/
@[simp, grind =] lemma cyclicDist_eq_zero_iff (n : ℕ) (a b : Fin n) :
    cyclicDist n a b = 0 ↔ a = b := by
  simp only [cyclicDist_def, Nat.min_eq_zero_iff, finSubMod_val_eq_zero_iff]
  exact ⟨fun h ↦ h.elim id Eq.symm, fun h ↦ Or.inl h⟩

/-- Distinct symbols have positive cyclic distance. -/
theorem cyclicDist_pos_of_ne {n : ℕ} {a b : Fin n} (h : a ≠ b) : 0 < cyclicDist n a b :=
  Nat.pos_of_ne_zero (mt (cyclicDist_eq_zero_iff n a b).mp h)

/-- Sum of complementary modular differences for distinct symbols equals `n`. -/
theorem finSubMod_add_swap_eq {n : ℕ} {a b : Fin n} (h : a ≠ b) :
    (finSubMod n a b).val + (finSubMod n b a).val = n := by
  have ha := a.isLt; have hb := b.isLt
  have hne : a.val ≠ b.val := fun hv ↦ h (Fin.ext hv)
  simp only [finSubMod_val]
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : (a.val + n - b.val) % n = a.val + n - b.val := Nat.mod_eq_of_lt (by omega)
    have h2 : (b.val + n - a.val) % n = b.val - a.val := by
      have : b.val + n - a.val = (b.val - a.val) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · have h1 : (a.val + n - b.val) % n = a.val - b.val := by
      have : a.val + n - b.val = (a.val - b.val) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have h2 : (b.val + n - a.val) % n = b.val + n - a.val := Nat.mod_eq_of_lt (by omega)
    omega

/-- Every cyclic distance modulo `n` is at most `n / 2`. -/
theorem cyclicDist_le_half (n : ℕ) (a b : Fin n) : cyclicDist n a b ≤ n / 2 := by
  by_cases h : a = b
  · subst h; simp
  · have hsum := finSubMod_add_swap_eq h
    rw [cyclicDist_def]
    omega

/-- Cyclic distance is invariant under adding a constant shift on the right. -/
@[simp, grind =] lemma cyclicDist_finAddMod_right (n : ℕ) (a b c : Fin n) :
    cyclicDist n (finAddMod n a c) (finAddMod n b c) = cyclicDist n a b := by
  simp [cyclicDist_def]

/-- Cyclic distance is invariant under adding a constant shift on the left. -/
@[simp, grind =] lemma cyclicDist_finAddMod_left (n : ℕ) (c a b : Fin n) :
    cyclicDist n (finAddMod n c a) (finAddMod n c b) = cyclicDist n a b := by
  rw [finAddMod_comm n c a, finAddMod_comm n c b, cyclicDist_finAddMod_right]

/-- Cyclic distance is invariant under negation modulo `n`. -/
@[simp, grind =] lemma cyclicDist_finNegMod (n : ℕ) (a b : Fin n) :
    cyclicDist n (finNegMod n a) (finNegMod n b) = cyclicDist n a b := by
  have h1 : finSubMod n (finNegMod n a) (finNegMod n b) = finSubMod n b a := by
    rw [finSubMod_eq_finAddMod_finNegMod, finNegMod_finNegMod, finAddMod_comm,
      ← finSubMod_eq_finAddMod_finNegMod]
  have h2 : finSubMod n (finNegMod n b) (finNegMod n a) = finSubMod n a b := by
    rw [finSubMod_eq_finAddMod_finNegMod, finNegMod_finNegMod, finAddMod_comm,
      ← finSubMod_eq_finAddMod_finNegMod]
  rw [cyclicDist_def, h1, h2, min_comm, ← cyclicDist_def]

/-- Cyclic distance agrees with `min (ZMod.val (a - b)) (ZMod.val (b - a))`. -/
theorem cyclicDist_eq_zmod (n : ℕ) (a b : Fin n) :
    cyclicDist n a b =
      min (ZMod.val ((a.val : ZMod n) - (b.val : ZMod n)))
        (ZMod.val ((b.val : ZMod n) - (a.val : ZMod n))) := by
  rw [cyclicDist_def, finSubMod_val_eq_zmod, finSubMod_val_eq_zmod]

/-- For `1 ≤ k`, `k ≤ cyclicDist n a b` holds iff the modular difference lies in `[k, n - k]`. -/
theorem le_cyclicDist_iff {n k : ℕ} (hk : 1 ≤ k) (a b : Fin n) :
    k ≤ cyclicDist n a b ↔ k ≤ (finSubMod n a b).val ∧ (finSubMod n a b).val ≤ n - k := by
  by_cases hab : a = b
  · subst hab
    simp only [cyclicDist_self, finSubMod_self]
    omega
  · have hsum := finSubMod_add_swap_eq hab
    rw [cyclicDist_def, le_min_iff]
    omega

/-- For even order `2 * m` (`m ≥ 2`), cyclic distance `≥ m - 1` holds iff the modular difference
belongs to `{m - 1, m, m + 1}`. -/
theorem le_cyclicDist_even_mid_iff {m : ℕ} (hm : 2 ≤ m) (a b : Fin (2 * m)) :
    m - 1 ≤ cyclicDist (2 * m) a b ↔
      (finSubMod (2 * m) a b).val = m - 1 ∨
        (finSubMod (2 * m) a b).val = m ∨
        (finSubMod (2 * m) a b).val = m + 1 := by
  rw [le_cyclicDist_iff (by omega)]
  omega

/-- For odd order `2 * m + 1` (`m ≥ 1`), cyclic distance `≥ m` holds iff the modular difference
is `m` or `m + 1`. -/
theorem le_cyclicDist_odd_mid_iff {m : ℕ} (hm : 1 ≤ m) (a b : Fin (2 * m + 1)) :
    m ≤ cyclicDist (2 * m + 1) a b ↔
      (finSubMod (2 * m + 1) a b).val = m ∨ (finSubMod (2 * m + 1) a b).val = m + 1 := by
  rw [le_cyclicDist_iff (by omega)]
  omega

end ModularFin

/-! ### Grid Adjacency and Inner Distance -/

section InnerDistance

/-- Two cells in an `m × n` grid are adjacent if they share a horizontal or vertical edge. -/
def rectAdj {m n : ℕ} (p q : Fin m × Fin n) : Prop :=
  (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
    (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val))

/-- Decidability of grid adjacency. -/
instance instDecidableRectAdj {m n : ℕ} (p q : Fin m × Fin n) : Decidable (rectAdj p q) := by
  unfold rectAdj; infer_instance

/-- Characterization of `rectAdj`. -/
@[simp, grind =] lemma rectAdj_iff {m n : ℕ} (p q : Fin m × Fin n) :
    rectAdj p q ↔
      (p.1 = q.1 ∧ (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)) ∨
        (p.2 = q.2 ∧ (p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val)) := Iff.rfl

/-- Grid adjacency is symmetric. -/
theorem rectAdj_symm {m n : ℕ} {p q : Fin m × Fin n} (h : rectAdj p q) : rectAdj q p := by
  rcases h with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩
  · exact Or.inl ⟨h1.symm, Or.inr h2⟩
  · exact Or.inl ⟨h1.symm, Or.inl h2⟩
  · exact Or.inr ⟨h1.symm, Or.inr h2⟩
  · exact Or.inr ⟨h1.symm, Or.inl h2⟩

/-- Grid adjacency is irreflexive. -/
theorem rectAdj_irrefl {m n : ℕ} (p : Fin m × Fin n) : ¬ rectAdj p p := by
  rintro (⟨_, h | h⟩ | ⟨_, h | h⟩) <;> omega

/-- The finset of all ordered pairs of adjacent cells in an `m × n` grid. -/
def rectAdjPairs (m n : ℕ) : Finset ((Fin m × Fin n) × (Fin m × Fin n)) :=
  Finset.univ.filter fun pq ↦ rectAdj pq.1 pq.2

/-- Membership characterization for `rectAdjPairs`. -/
@[simp, grind =] lemma mem_rectAdjPairs {m n : ℕ} {pq : (Fin m × Fin n) × (Fin m × Fin n)} :
    pq ∈ rectAdjPairs m n ↔ rectAdj pq.1 pq.2 := by
  simp [rectAdjPairs]

/-- `rectAdjPairs m n` is nonempty iff the grid has at least two cells in some row or column. -/
theorem rectAdjPairs_nonempty_iff (m n : ℕ) :
    (rectAdjPairs m n).Nonempty ↔ (0 < m ∧ 1 < n) ∨ (1 < m ∧ 0 < n) := by
  constructor
  · rintro ⟨⟨p, q⟩, hpq⟩
    rw [mem_rectAdjPairs, rectAdj_iff] at hpq
    rcases hpq with ⟨_, h | h⟩ | ⟨_, h | h⟩
    · exact Or.inl ⟨Nat.zero_lt_of_lt p.1.isLt, by omega⟩
    · exact Or.inl ⟨Nat.zero_lt_of_lt p.1.isLt, by omega⟩
    · exact Or.inr ⟨by omega, Nat.zero_lt_of_lt p.2.isLt⟩
    · exact Or.inr ⟨by omega, Nat.zero_lt_of_lt p.2.isLt⟩
  · rintro (⟨hm, hn⟩ | ⟨hm, hn⟩)
    · refine ⟨((⟨0, hm⟩, ⟨0, by omega⟩), (⟨0, hm⟩, ⟨1, hn⟩)), ?_⟩
      simp [rectAdj_iff]
    · refine ⟨((⟨0, by omega⟩, ⟨0, hn⟩), (⟨1, hm⟩, ⟨0, hn⟩)), ?_⟩
      simp [rectAdj_iff]

/-- The inner distance of an `m × n` matrix `R` with entries in `Fin n` is the minimum cyclic
distance between all pairs of horizontally or vertically adjacent cells (or `0` if there are no
adjacent pairs). -/
def rectInnerDist {m n : ℕ} (R : Fin m → Fin n → Fin n) : ℕ :=
  if h : (rectAdjPairs m n).Nonempty then
    (rectAdjPairs m n).inf' h fun pq ↦ cyclicDist n (R pq.1.1 pq.1.2) (R pq.2.1 pq.2.2)
  else 0

/-- Definitional unfolding of `rectInnerDist`. -/
lemma rectInnerDist_def {m n : ℕ} (R : Fin m → Fin n → Fin n) :
    rectInnerDist R =
      if h : (rectAdjPairs m n).Nonempty then
        (rectAdjPairs m n).inf' h fun pq ↦ cyclicDist n (R pq.1.1 pq.1.2) (R pq.2.1 pq.2.2)
      else 0 := rfl

/-- The inner distance of a Latin square `L` of order `n`. -/
def innerDist {n : ℕ} (L : LatinSquare (Fin n)) : ℕ :=
  rectInnerDist L.toFun

/-- Definitional unfolding of `innerDist`. -/
lemma innerDist_def {n : ℕ} (L : LatinSquare (Fin n)) :
    innerDist L = rectInnerDist L.toFun := rfl

/-- The inner distance of a length-`n` row `r : Fin n → Fin n`. -/
def rowInnerDist {n : ℕ} (r : Fin n → Fin n) : ℕ :=
  rectInnerDist (fun (_ : Fin 1) j ↦ r j)

/-- Definitional unfolding of `rowInnerDist`. -/
lemma rowInnerDist_def {n : ℕ} (r : Fin n → Fin n) :
    rowInnerDist r = rectInnerDist (fun (_ : Fin 1) j ↦ r j) := rfl

/-- When adjacent pairs exist, `k ≤ rectInnerDist R` iff every adjacent pair has cyclic distance
at least `k`. -/
theorem le_rectInnerDist_iff {m n k : ℕ} (h : (rectAdjPairs m n).Nonempty)
    (R : Fin m → Fin n → Fin n) :
    k ≤ rectInnerDist R ↔
      ∀ p q : Fin m × Fin n, rectAdj p q → k ≤ cyclicDist n (R p.1 p.2) (R q.1 q.2) := by
  rw [rectInnerDist_def, dite_eq_left h, Finset.le_inf'_iff]
  constructor
  · intro H p q hpq; exact H (p, q) (mem_rectAdjPairs.mpr hpq)
  · intro H ⟨p, q⟩ hpq; exact H p q (mem_rectAdjPairs.mp hpq)

/-- Every adjacent cell pair gives an upper bound on `rectInnerDist R`. -/
theorem rectInnerDist_le_of_adj {m n : ℕ} (R : Fin m → Fin n → Fin n)
    {p q : Fin m × Fin n} (hpq : rectAdj p q) :
    rectInnerDist R ≤ cyclicDist n (R p.1 p.2) (R q.1 q.2) :=
  (le_rectInnerDist_iff ⟨(p, q), mem_rectAdjPairs.mpr hpq⟩ R).mp le_rfl p q hpq

/-- For `n ≥ 2`, `k ≤ innerDist L` iff every horizontal and vertical step has cyclic distance at
least `k`. -/
theorem le_innerDist_iff {n k : ℕ} (hn : 2 ≤ n) (L : LatinSquare (Fin n)) :
    k ≤ innerDist L ↔
      (∀ (i : Fin n) (j : Fin (n - 1)),
        k ≤ cyclicDist n (L i ⟨j.val, by omega⟩) (L i ⟨j.val + 1, by omega⟩)) ∧
      (∀ (i : Fin (n - 1)) (j : Fin n),
        k ≤ cyclicDist n (L ⟨i.val, by omega⟩ j) (L ⟨i.val + 1, by omega⟩ j)) := by
  have hne : (rectAdjPairs n n).Nonempty :=
    (rectAdjPairs_nonempty_iff n n).mpr (Or.inl ⟨by omega, by omega⟩)
  rw [innerDist_def, le_rectInnerDist_iff hne]
  constructor
  · intro H
    refine ⟨fun i j ↦ H (i, ⟨j.val, by omega⟩) (i, ⟨j.val + 1, by omega⟩) ?_,
      fun i j ↦ H (⟨i.val, by omega⟩, j) (⟨i.val + 1, by omega⟩, j) ?_⟩
    · exact Or.inl ⟨rfl, Or.inl rfl⟩
    · exact Or.inr ⟨rfl, Or.inl rfl⟩
  · rintro ⟨Hh, Hv⟩ ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hpq
    dsimp only [rectAdj] at hpq
    have hi₁ := i₁.isLt; have hi₂ := i₂.isLt; have hj₁ := j₁.isLt; have hj₂ := j₂.isLt
    rcases hpq with ⟨hi, hj | hj⟩ | ⟨hj, hi | hi⟩
    · subst hi
      have hlt : j₁.val < n - 1 := by omega
      have h2 : j₂ = ⟨j₁.val + 1, by omega⟩ := Fin.ext hj.symm
      rw [h2]; exact Hh i₁ ⟨j₁.val, hlt⟩
    · subst hi
      have hlt : j₂.val < n - 1 := by omega
      have h1 : j₁ = ⟨j₂.val + 1, by omega⟩ := Fin.ext hj.symm
      rw [h1, cyclicDist_comm]; exact Hh i₁ ⟨j₂.val, hlt⟩
    · subst hj
      have hlt : i₁.val < n - 1 := by omega
      have h2 : i₂ = ⟨i₁.val + 1, by omega⟩ := Fin.ext hi.symm
      rw [h2]; exact Hv ⟨i₁.val, hlt⟩ j₁
    · subst hj
      have hlt : i₂.val < n - 1 := by omega
      have h1 : i₁ = ⟨i₂.val + 1, by omega⟩ := Fin.ext hi.symm
      rw [h1, cyclicDist_comm]; exact Hv ⟨i₂.val, hlt⟩ j₁

/-- For `n ≥ 2`, `k ≤ rowInnerDist r` iff every consecutive pair in `r` has cyclic distance `≥ k`.
-/
theorem le_rowInnerDist_iff {n k : ℕ} (hn : 2 ≤ n) (r : Fin n → Fin n) :
    k ≤ rowInnerDist r ↔
      ∀ j : Fin (n - 1), k ≤ cyclicDist n (r ⟨j.val, by omega⟩) (r ⟨j.val + 1, by omega⟩) := by
  have hne : (rectAdjPairs 1 n).Nonempty :=
    (rectAdjPairs_nonempty_iff 1 n).mpr (Or.inl ⟨by omega, by omega⟩)
  rw [rowInnerDist_def, le_rectInnerDist_iff hne]
  constructor
  · intro H j
    exact H (⟨0, by omega⟩, ⟨j.val, by omega⟩) (⟨0, by omega⟩, ⟨j.val + 1, by omega⟩)
      (Or.inl ⟨rfl, Or.inl rfl⟩)
  · intro H ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hpq
    dsimp only [rectAdj] at hpq
    have hi₁ := i₁.isLt; have hi₂ := i₂.isLt; have hj₁ := j₁.isLt; have hj₂ := j₂.isLt
    rcases hpq with ⟨_, hj | hj⟩ | ⟨_, hi | hi⟩
    · have hlt : j₁.val < n - 1 := by omega
      have h2 : j₂ = ⟨j₁.val + 1, by omega⟩ := Fin.ext hj.symm
      rw [h2]; exact H ⟨j₁.val, hlt⟩
    · have hlt : j₂.val < n - 1 := by omega
      have h1 : j₁ = ⟨j₂.val + 1, by omega⟩ := Fin.ext hj.symm
      rw [h1, cyclicDist_comm]; exact H ⟨j₂.val, hlt⟩
    · omega
    · omega

/-- For a `2 × n` matrix (`n ≥ 2`), `k ≤ rectInnerDist R` iff both rows have inner distance `≥ k`
and every column pair has cyclic distance `≥ k`. -/
theorem le_rectInnerDist_two_iff {n k : ℕ} (hn : 2 ≤ n) (R : Fin 2 → Fin n → Fin n) :
    k ≤ rectInnerDist R ↔
      k ≤ rowInnerDist (R 0) ∧ k ≤ rowInnerDist (R 1) ∧
        ∀ j : Fin n, k ≤ cyclicDist n (R 0 j) (R 1 j) := by
  have hne : (rectAdjPairs 2 n).Nonempty :=
    (rectAdjPairs_nonempty_iff 2 n).mpr (Or.inl ⟨by omega, by omega⟩)
  rw [le_rectInnerDist_iff hne, le_rowInnerDist_iff hn, le_rowInnerDist_iff hn]
  constructor
  · intro H
    refine ⟨fun j ↦ H (0, ⟨j.val, by omega⟩) (0, ⟨j.val + 1, by omega⟩)
        (Or.inl ⟨rfl, Or.inl rfl⟩),
      fun j ↦ H (1, ⟨j.val, by omega⟩) (1, ⟨j.val + 1, by omega⟩)
        (Or.inl ⟨rfl, Or.inl rfl⟩),
      fun j ↦ H (0, j) (1, j) (Or.inr ⟨rfl, Or.inl rfl⟩)⟩
  · rintro ⟨H0, H1, Hv⟩ ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ hpq
    dsimp only [rectAdj] at hpq
    have hi₁ := i₁.isLt; have hi₂ := i₂.isLt; have hj₁ := j₁.isLt; have hj₂ := j₂.isLt
    rcases hpq with ⟨hi, hj | hj⟩ | ⟨hj, hi | hi⟩
    · subst hi
      have hlt : j₁.val < n - 1 := by omega
      have h2 : j₂ = ⟨j₁.val + 1, by omega⟩ := Fin.ext hj.symm
      rw [h2]; fin_cases i₁
      · exact H0 ⟨j₁.val, hlt⟩
      · exact H1 ⟨j₁.val, hlt⟩
    · subst hi
      have hlt : j₂.val < n - 1 := by omega
      have h1 : j₁ = ⟨j₂.val + 1, by omega⟩ := Fin.ext hj.symm
      rw [h1, cyclicDist_comm]; fin_cases i₁
      · exact H0 ⟨j₂.val, hlt⟩
      · exact H1 ⟨j₂.val, hlt⟩
    · subst hj
      have hi1 : i₁ = 0 := Fin.ext (by omega)
      have hi2 : i₂ = 1 := Fin.ext (by omega)
      rw [hi1, hi2]; exact Hv j₁
    · subst hj
      have hi1 : i₁ = 1 := Fin.ext (by omega)
      have hi2 : i₂ = 0 := Fin.ext (by omega)
      rw [hi1, hi2, cyclicDist_comm]; exact Hv j₁

/-- Characterization of `rectInnerDist R = k` when adjacent pairs exist. -/
theorem rectInnerDist_eq_iff {m n k : ℕ} (h : (rectAdjPairs m n).Nonempty)
    (R : Fin m → Fin n → Fin n) :
    rectInnerDist R = k ↔
      k ≤ rectInnerDist R ∧
        ∃ p q : Fin m × Fin n, rectAdj p q ∧ cyclicDist n (R p.1 p.2) (R q.1 q.2) = k := by
  constructor
  · intro heq
    refine ⟨heq.ge, ?_⟩
    rw [rectInnerDist_def, dite_eq_left h] at heq
    obtain ⟨⟨p, q⟩, hpq, hval⟩ := Finset.exists_mem_eq_inf' h
      (fun pq : (Fin m × Fin n) × (Fin m × Fin n) ↦
        cyclicDist n (R pq.1.1 pq.1.2) (R pq.2.1 pq.2.2))
    exact ⟨p, q, mem_rectAdjPairs.mp hpq, hval.symm.trans heq⟩
  · rintro ⟨hle, p, q, hpq, hval⟩
    exact le_antisymm (hval ▸ rectInnerDist_le_of_adj R hpq) hle

/-- Characterization of `innerDist L = k` for `n ≥ 2`. -/
theorem innerDist_eq_iff {n k : ℕ} (hn : 2 ≤ n) (L : LatinSquare (Fin n)) :
    innerDist L = k ↔
      k ≤ innerDist L ∧
        ∃ p q : Fin n × Fin n, rectAdj p q ∧ cyclicDist n (L p.1 p.2) (L q.1 q.2) = k :=
  rectInnerDist_eq_iff ((rectAdjPairs_nonempty_iff n n).mpr (Or.inl ⟨by omega, by omega⟩)) L.toFun

/-- Characterization of `rowInnerDist r = k` for `n ≥ 2`. -/
theorem rowInnerDist_eq_iff {n k : ℕ} (hn : 2 ≤ n) (r : Fin n → Fin n) :
    rowInnerDist r = k ↔
      k ≤ rowInnerDist r ∧
        ∃ j : Fin (n - 1), cyclicDist n (r ⟨j.val, by omega⟩) (r ⟨j.val + 1, by omega⟩) = k := by
  have hne : (rectAdjPairs 1 n).Nonempty :=
    (rectAdjPairs_nonempty_iff 1 n).mpr (Or.inl ⟨by omega, by omega⟩)
  rw [rowInnerDist_def, rectInnerDist_eq_iff hne]
  constructor
  · rintro ⟨hle, ⟨i₁, j₁⟩, ⟨i₂, j₂⟩, hpq, hval⟩
    refine ⟨hle, ?_⟩
    dsimp only [rectAdj] at hpq
    have hi₁ := i₁.isLt; have hi₂ := i₂.isLt; have hj₁ := j₁.isLt; have hj₂ := j₂.isLt
    rcases hpq with ⟨_, hj | hj⟩ | ⟨_, hi | hi⟩
    · refine ⟨⟨j₁.val, by omega⟩, ?_⟩
      have h2 : j₂ = ⟨j₁.val + 1, by omega⟩ := Fin.ext hj.symm
      simpa [h2] using hval
    · refine ⟨⟨j₂.val, by omega⟩, ?_⟩
      have h1 : j₁ = ⟨j₂.val + 1, by omega⟩ := Fin.ext hj.symm
      rw [cyclicDist_comm]; simpa [h1] using hval
    · omega
    · omega
  · rintro ⟨hle, j, hj⟩
    exact ⟨hle, (⟨0, by omega⟩, ⟨j.val, by omega⟩), (⟨0, by omega⟩, ⟨j.val + 1, by omega⟩),
      Or.inl ⟨rfl, Or.inl rfl⟩, hj⟩

/-- Any Latin square of order `n ≥ 2` has positive inner distance. -/
theorem innerDist_pos {n : ℕ} (hn : 2 ≤ n) (L : LatinSquare (Fin n)) : 1 ≤ innerDist L := by
  rw [le_innerDist_iff hn]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · apply cyclicDist_pos_of_ne
    intro h
    have := (L.row_bijective i).injective h
    simp [Fin.ext_iff] at this
  · apply cyclicDist_pos_of_ne
    intro h
    have := (L.col_bijective j).injective h
    simp [Fin.ext_iff] at this

/-- Any two adjacent entries of a Latin square upper-bound its inner distance. -/
theorem innerDist_le_of_adj {n : ℕ} (L : LatinSquare (Fin n)) {p q : Fin n × Fin n}
    (hpq : rectAdj p q) : innerDist L ≤ cyclicDist n (L p.1 p.2) (L q.1 q.2) :=
  rectInnerDist_le_of_adj L.toFun hpq

/-- The set `LS(n, k)` of Latin squares of order `n` and inner distance `k`. -/
def LS (n k : ℕ) : Set (LatinSquare (Fin n)) :=
  {L | innerDist L = k}

/-- Membership in `LS n k`. -/
@[simp, grind =] lemma mem_LS_iff {n k : ℕ} {L : LatinSquare (Fin n)} :
    L ∈ LS n k ↔ innerDist L = k := Iff.rfl

/-- The set `MiD(n)` of Latin squares of order `n` and maximum inner distance `⌊(n - 1) / 2⌋`. -/
def MiD (n : ℕ) : Set (LatinSquare (Fin n)) :=
  LS n ((n - 1) / 2)

/-- Membership in `MiD n`. -/
@[simp, grind =] lemma mem_MiD_iff {n : ℕ} {L : LatinSquare (Fin n)} :
    L ∈ MiD n ↔ innerDist L = (n - 1) / 2 := Iff.rfl

/-- Decidable equality on `LatinSquare α` when `α` is finite with decidable equality. -/
scoped instance instDecidableEqLatinSquare {α : Type*} [Fintype α] [DecidableEq α] :
    DecidableEq (LatinSquare α) := fun L₁ L₂ ↦
  decidable_of_iff (L₁.toFun = L₂.toFun) ⟨fun h ↦ by cases L₁; cases L₂; congr, fun h ↦ by rw [h]⟩

/-- `LatinSquare α` is finite whenever `α` is finite. -/
scoped instance instFiniteLatinSquare {α : Type*} [Finite α] : Finite (LatinSquare α) :=
  Finite.of_injective LatinSquare.toFun fun L₁ L₂ h ↦ by cases L₁; cases L₂; congr

end InnerDistance

/-! ### Symbol Permutations, Additions, and Distance Conjugation -/

section Permutations

/-- Applying a symbol permutation `σ` to every entry of a Latin square `L`. -/
def symbolPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (L : LatinSquare (Fin n)) : LatinSquare (Fin n) :=
  L.isotopicMap (Equiv.refl _) (Equiv.refl _) σ

/-- Definitional unfolding of `symbolPerm`. -/
lemma symbolPerm_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (L : LatinSquare (Fin n)) :
    symbolPerm σ L = L.isotopicMap (Equiv.refl _) (Equiv.refl _) σ := rfl

/-- Evaluating `symbolPerm σ L` at `(i, j)`. -/
@[simp, grind =] lemma symbolPerm_apply {n : ℕ} (σ : Equiv.Perm (Fin n))
    (L : LatinSquare (Fin n)) (i j : Fin n) :
    symbolPerm σ L i j = σ (L i j) := rfl

/-- Applying the identity permutation fixes `L`. -/
@[simp] lemma symbolPerm_one {n : ℕ} (L : LatinSquare (Fin n)) :
    symbolPerm 1 L = L := by
  ext i j; rfl

/-- Composition of symbol permutations. -/
@[simp] lemma symbolPerm_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (L : LatinSquare (Fin n)) :
    symbolPerm (σ * τ) L = symbolPerm σ (symbolPerm τ L) := by
  ext i j; rfl

/-- Symbol permutation produces an isotopic Latin square. -/
theorem isotopic_symbolPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (L : LatinSquare (Fin n)) :
    L.Isotopic (symbolPerm σ L) :=
  L.isotopic_isotopicMap (Equiv.refl _) (Equiv.refl _) σ

/-- The cyclic addition permutation `x ↦ x + i (mod n)` on `Fin n`. -/
def addPerm (n : ℕ) (i : Fin n) : Equiv.Perm (Fin n) where
  toFun x := finAddMod n x i
  invFun x := finSubMod n x i
  left_inv x := finSubMod_finAddMod_cancel n x i
  right_inv x := finAddMod_finSubMod_cancel n x i

/-- Evaluating `addPerm n i` at `x`. -/
@[simp, grind =] lemma addPerm_apply (n : ℕ) (i x : Fin n) :
    addPerm n i x = finAddMod n x i := rfl

/-- Evaluating `(addPerm n i).symm` at `x`. -/
@[simp, grind =] lemma addPerm_symm_apply (n : ℕ) (i x : Fin n) :
    (addPerm n i).symm x = finSubMod n x i := rfl

/-- Addition `L + i` of a Latin square `L` by a constant `i : Fin n` modulo `n`. -/
def addShift {n : ℕ} (L : LatinSquare (Fin n)) (i : Fin n) : LatinSquare (Fin n) :=
  symbolPerm (addPerm n i) L

/-- Definitional unfolding of `addShift`. -/
lemma addShift_def {n : ℕ} (L : LatinSquare (Fin n)) (i : Fin n) :
    addShift L i = symbolPerm (addPerm n i) L := rfl

/-- Evaluating `addShift L i` at `(r, c)`. -/
@[simp, grind =] lemma addShift_apply {n : ℕ} (L : LatinSquare (Fin n)) (i r c : Fin n) :
    addShift L i r c = finAddMod n (L r c) i := rfl

/-- Shifting a Latin square by `0` leaves it unchanged. -/
@[simp] lemma addShift_zero {n : ℕ} (hn : 0 < n) (L : LatinSquare (Fin n)) :
    addShift L ⟨0, hn⟩ = L := by
  ext r c; simp

/-- Successive addition shifts compose by modular addition. -/
@[simp] lemma addShift_addShift {n : ℕ} (L : LatinSquare (Fin n)) (i j : Fin n) :
    addShift (addShift L i) j = addShift L (finAddMod n i j) := by
  ext r c; simp [finAddMod_assoc]

/-- Addition shifts are injective in the shift parameter whenever `n > 0`. -/
theorem addShift_injective {n : ℕ} (hn : 0 < n) (L : LatinSquare (Fin n)) :
    Function.Injective (addShift L) := by
  intro i j hij
  have h := congrFun (congrFun (congrArg LatinSquare.toFun hij) ⟨0, hn⟩) ⟨0, hn⟩
  exact finAddMod_left_cancel h

/-- Addition shifts preserve the inner distance of a Latin square. -/
@[simp, grind =] lemma innerDist_addShift {n : ℕ} (L : LatinSquare (Fin n)) (i : Fin n) :
    innerDist (addShift L i) = innerDist L := by
  simp only [innerDist_def, rectInnerDist_def]
  split_ifs with h
  · congr 1; ext pq; exact cyclicDist_finAddMod_right n _ _ _
  · rfl

/-- Adding a constant `i : Fin n` modulo `n` to every entry of a row `r`. -/
def rowAddShift {n : ℕ} (r : Fin n → Fin n) (i : Fin n) : Fin n → Fin n :=
  fun j ↦ finAddMod n (r j) i

/-- Evaluating `rowAddShift r i` at `j`. -/
@[simp, grind =] lemma rowAddShift_apply {n : ℕ} (r : Fin n → Fin n) (i j : Fin n) :
    rowAddShift r i j = finAddMod n (r j) i := rfl

/-- Row addition preserves `rowInnerDist`. -/
@[simp, grind =] lemma rowInnerDist_rowAddShift {n : ℕ} (r : Fin n → Fin n) (i : Fin n) :
    rowInnerDist (rowAddShift r i) = rowInnerDist r := by
  simp only [rowInnerDist_def, rectInnerDist_def]
  split_ifs with h
  · congr 1; ext pq; exact cyclicDist_finAddMod_right n _ _ _
  · rfl

/-- Subtracting from a fixed `a : Fin n` modulo `n` is an involution. -/
theorem finSubMod_involutive {n : ℕ} (a x : Fin n) :
    finSubMod n a (finSubMod n a x) = x := by
  ext
  simp only [finSubMod_val]
  have hx := x.isLt; have ha := a.isLt
  by_cases hxa : x.val ≤ a.val
  · have hm : (a.val + n - x.val) % n = a.val - x.val := by
      have : a.val + n - x.val = (a.val - x.val) + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [hm]
    have : a.val + n - (a.val - x.val) = x.val + n := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  · have hm : (a.val + n - x.val) % n = a.val + n - x.val := Nat.mod_eq_of_lt (by omega)
    rw [hm]
    have : a.val + n - (a.val + n - x.val) = x.val := by omega
    rw [this, Nat.mod_eq_of_lt hx]

/-- The involutive symbol permutation `x ↦ 2s - x (mod n)` fixing `s`, used for distance
conjugation `ℓ(s, H, V) ↦ ℓ(s, -H, -V)`. -/
def distConjPerm {n : ℕ} (s : Fin n) : Equiv.Perm (Fin n) where
  toFun x := finSubMod n (finAddMod n s s) x
  invFun x := finSubMod n (finAddMod n s s) x
  left_inv x := finSubMod_involutive (finAddMod n s s) x
  right_inv x := finSubMod_involutive (finAddMod n s s) x

/-- Evaluating `distConjPerm s` at `x`. -/
@[simp, grind =] lemma distConjPerm_apply {n : ℕ} (s x : Fin n) :
    distConjPerm s x = finSubMod n (finAddMod n s s) x := rfl

/-- `distConjPerm s` preserves cyclic distances. -/
lemma cyclicDist_distConjPerm {n : ℕ} (s a b : Fin n) :
    cyclicDist n (distConjPerm s a) (distConjPerm s b) = cyclicDist n a b := by
  simp only [distConjPerm_apply, finSubMod_eq_finAddMod_finNegMod]
  rw [cyclicDist_finAddMod_left, cyclicDist_finNegMod]

/-- The distance conjugate `ℓ(s, -H, -V)` of a Latin square `L = ℓ(s, H, V)` of order `n > 0`. -/
def distConjugate {n : ℕ} (hn : 0 < n) (L : LatinSquare (Fin n)) : LatinSquare (Fin n) :=
  symbolPerm (distConjPerm (L ⟨0, hn⟩ ⟨0, hn⟩)) L

/-- Definitional unfolding of `distConjugate`. -/
lemma distConjugate_def {n : ℕ} (hn : 0 < n) (L : LatinSquare (Fin n)) :
    distConjugate hn L = symbolPerm (distConjPerm (L ⟨0, hn⟩ ⟨0, hn⟩)) L := rfl

/-- Evaluating `distConjugate hn L` at `(i, j)`. -/
@[simp, grind =] lemma distConjugate_apply {n : ℕ} (hn : 0 < n) (L : LatinSquare (Fin n))
    (i j : Fin n) :
    distConjugate hn L i j =
      finSubMod n (finAddMod n (L ⟨0, hn⟩ ⟨0, hn⟩) (L ⟨0, hn⟩ ⟨0, hn⟩)) (L i j) := rfl

/-- Distance conjugation fixes the top-left entry. -/
lemma distConjugate_topLeft {n : ℕ} (hn : 0 < n) (L : LatinSquare (Fin n)) :
    distConjugate hn L ⟨0, hn⟩ ⟨0, hn⟩ = L ⟨0, hn⟩ ⟨0, hn⟩ := by
  simp

/-- Distance conjugation is an involution. -/
@[simp] lemma distConjugate_distConjugate {n : ℕ} (hn : 0 < n) (L : LatinSquare (Fin n)) :
    distConjugate hn (distConjugate hn L) = L := by
  apply LatinSquare.ext
  intro i j
  rw [distConjugate_apply, distConjugate_topLeft, distConjugate_apply]
  exact finSubMod_involutive _ (L i j)

/-- Distance conjugation preserves inner distance. -/
@[simp, grind =] lemma innerDist_distConjugate {n : ℕ} (hn : 0 < n) (L : LatinSquare (Fin n)) :
    innerDist (distConjugate hn L) = innerDist L := by
  simp only [innerDist_def, rectInnerDist_def]
  split_ifs with h
  · congr 1; ext pq; exact cyclicDist_distConjPerm _ _ _
  · rfl

end Permutations

/-! ### Distance-`k` Graphs, Rows, Circulants, and Difference Matrices -/

section GraphsAndDiffs

/-- The distance-`k` graph on `Fin n`: distinct symbols `x, y` are adjacent iff
`k ≤ cyclicDist n x y`. -/
def distGraph (n k : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ k ≤ cyclicDist n x y
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, cyclicDist_comm n _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `distGraph`. -/
@[simp, grind =] lemma distGraph_adj (n k : ℕ) (x y : Fin n) :
    (distGraph n k).Adj x y ↔ x ≠ y ∧ k ≤ cyclicDist n x y := Iff.rfl

/-- Decidable adjacency for `distGraph`. -/
instance instDecidableRelDistGraph (n k : ℕ) : DecidableRel (distGraph n k).Adj := fun x y ↦ by
  rw [distGraph_adj]; infer_instance

/-- The distance-`1` graph on `Fin n` is the complete graph `⊤`. -/
theorem distGraph_one_eq_top (n : ℕ) : distGraph n 1 = ⊤ := by
  ext x y
  simp only [distGraph_adj, SimpleGraph.top_adj]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, cyclicDist_pos_of_ne h⟩⟩

/-- Increasing `k` yields a subgraph of `distGraph`. -/
theorem distGraph_le_of_le {n k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : distGraph n k₂ ≤ distGraph n k₁ :=
  fun _ _ hadj ↦ ⟨hadj.1, le_trans h hadj.2⟩

/-- The maximum distance graph on `Fin n`, with threshold `⌊(n - 1) / 2⌋`. -/
def maxDistGraph (n : ℕ) : SimpleGraph (Fin n) :=
  distGraph n ((n - 1) / 2)

/-- Adjacency characterization for `maxDistGraph`. -/
@[simp, grind =] lemma maxDistGraph_adj (n : ℕ) (x y : Fin n) :
    (maxDistGraph n).Adj x y ↔ x ≠ y ∧ (n - 1) / 2 ≤ cyclicDist n x y := Iff.rfl

/-- A Latin row of order `n` is a bijection `Fin n → Fin n`. -/
def IsLatinRow {n : ℕ} (r : Fin n → Fin n) : Prop :=
  Function.Bijective r

/-- Characterization of `IsLatinRow`. -/
@[simp, grind =] lemma isLatinRow_iff {n : ℕ} {r : Fin n → Fin n} :
    IsLatinRow r ↔ Function.Bijective r := Iff.rfl

/-- A normal row of order `n > 0` is a Latin row starting at symbol `0` (representing `1` in
1-based notation). -/
def IsNormalRow {n : ℕ} (hn : 0 < n) (r : Fin n → Fin n) : Prop :=
  IsLatinRow r ∧ r ⟨0, hn⟩ = ⟨0, hn⟩

/-- Characterization of `IsNormalRow`. -/
@[simp, grind =] lemma isNormalRow_iff {n : ℕ} {hn : 0 < n} {r : Fin n → Fin n} :
    IsNormalRow hn r ↔ IsLatinRow r ∧ r ⟨0, hn⟩ = ⟨0, hn⟩ := Iff.rfl

/-- A cyclic row of distance at least `k` is a Latin row where consecutive entries and the
wrap-around pair `(r (n - 1), r 0)` all have cyclic distance at least `k`. -/
def IsCyclicRow {n : ℕ} (r : Fin n → Fin n) (k : ℕ) : Prop :=
  IsLatinRow r ∧
    (∀ j : Fin (n - 1), k ≤ cyclicDist n (r ⟨j.val, by omega⟩) (r ⟨j.val + 1, by omega⟩)) ∧
    ∀ hn : 0 < n, k ≤ cyclicDist n (r ⟨n - 1, by omega⟩) (r ⟨0, hn⟩)

/-- Characterization of `IsCyclicRow`. -/
@[simp, grind =] lemma isCyclicRow_iff {n k : ℕ} {r : Fin n → Fin n} :
    IsCyclicRow r k ↔
      IsLatinRow r ∧
        (∀ j : Fin (n - 1), k ≤ cyclicDist n (r ⟨j.val, by omega⟩) (r ⟨j.val + 1, by omega⟩)) ∧
        ∀ hn : 0 < n, k ≤ cyclicDist n (r ⟨n - 1, by omega⟩) (r ⟨0, hn⟩) := Iff.rfl

/-- A Latin square is circulant if each row is the previous row shifted right by `1`. -/
def IsCirculant {n : ℕ} (L : LatinSquare (Fin n)) : Prop :=
  ∀ (i : Fin (n - 1)) (j : Fin n),
    L ⟨i.val + 1, by omega⟩ ⟨(j.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ =
      L ⟨i.val, by omega⟩ j

/-- Characterization of `IsCirculant`. -/
@[simp, grind =] lemma isCirculant_iff {n : ℕ} {L : LatinSquare (Fin n)} :
    IsCirculant L ↔
      ∀ (i : Fin (n - 1)) (j : Fin n),
        L ⟨i.val + 1, by omega⟩ ⟨(j.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ =
          L ⟨i.val, by omega⟩ j := Iff.rfl

/-- A Latin square is back-circulant if each row is the previous row shifted left by `1`. -/
def IsBackCirculant {n : ℕ} (L : LatinSquare (Fin n)) : Prop :=
  ∀ (i : Fin (n - 1)) (j : Fin n),
    L ⟨i.val + 1, by omega⟩ j =
      L ⟨i.val, by omega⟩ ⟨(j.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

/-- Characterization of `IsBackCirculant`. -/
@[simp, grind =] lemma isBackCirculant_iff {n : ℕ} {L : LatinSquare (Fin n)} :
    IsBackCirculant L ↔
      ∀ (i : Fin (n - 1)) (j : Fin n),
        L ⟨i.val + 1, by omega⟩ j =
          L ⟨i.val, by omega⟩ ⟨(j.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ := Iff.rfl

/-- The circulant Latin square determined by its first row `r`. -/
def circulantOfRow {n : ℕ} (r : Fin n → Fin n) (hr : IsLatinRow r) : LatinSquare (Fin n) where
  toFun i j := r (finSubMod n j i)
  row_bijective i := hr.comp ⟨fun _ _ h ↦ by
    have := congrArg (fun x ↦ finAddMod n x i) h; simpa using this,
    fun y ↦ ⟨finAddMod n y i, finSubMod_finAddMod_cancel n y i⟩⟩
  col_bijective j := hr.comp ⟨fun x y h ↦ by
    have h1 := congrArg (fun z ↦ finSubMod n j z) h
    simpa [finSubMod_involutive] using h1,
    fun y ↦ ⟨finSubMod n j y, finSubMod_involutive j y⟩⟩

/-- Evaluating `circulantOfRow r hr` at `(i, j)`. -/
@[simp, grind =] lemma circulantOfRow_apply {n : ℕ} (r : Fin n → Fin n) (hr : IsLatinRow r)
    (i j : Fin n) : circulantOfRow r hr i j = r (finSubMod n j i) := rfl

/-- `circulantOfRow r hr` is circulant. -/
theorem isCirculant_circulantOfRow {n : ℕ} (r : Fin n → Fin n) (hr : IsLatinRow r) :
    IsCirculant (circulantOfRow r hr) := by
  intro i j
  simp only [circulantOfRow_apply]
  congr 1
  have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
  have h1 : (⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) =
      finAddMod n j ⟨1 % n, Nat.mod_lt _ hn⟩ := by
    ext; simp [Nat.add_mod]
  have h2 : (⟨i.val + 1, by omega⟩ : Fin n) =
      finAddMod n ⟨i.val, by omega⟩ ⟨1 % n, Nat.mod_lt _ hn⟩ := by
    ext
    simp only [finAddMod_val]
    rw [Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]
  rw [h1, h2, finSubMod_finAddMod_right]

/-- The back-circulant Latin square determined by its first row `r`. -/
def backCirculantOfRow {n : ℕ} (r : Fin n → Fin n) (hr : IsLatinRow r) : LatinSquare (Fin n) where
  toFun i j := r (finAddMod n j i)
  row_bijective i := hr.comp ⟨fun _ _ h ↦ finAddMod_right_cancel h,
    fun y ↦ ⟨finSubMod n y i, finAddMod_finSubMod_cancel n y i⟩⟩
  col_bijective j := hr.comp ⟨fun _ _ h ↦ finAddMod_left_cancel h,
    fun y ↦ ⟨finSubMod n y j, by rw [finAddMod_comm, finAddMod_finSubMod_cancel]⟩⟩

/-- Evaluating `backCirculantOfRow r hr` at `(i, j)`. -/
@[simp, grind =] lemma backCirculantOfRow_apply {n : ℕ} (r : Fin n → Fin n) (hr : IsLatinRow r)
    (i j : Fin n) : backCirculantOfRow r hr i j = r (finAddMod n j i) := rfl

/-- `backCirculantOfRow r hr` is back-circulant. -/
theorem isBackCirculant_backCirculantOfRow {n : ℕ} (r : Fin n → Fin n) (hr : IsLatinRow r) :
    IsBackCirculant (backCirculantOfRow r hr) := by
  intro i j
  simp only [backCirculantOfRow_apply]
  congr 1
  ext
  simp only [finAddMod_val]
  rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 i.val]

/-- Every circulant Latin square of order `n > 0` equals `circulantOfRow` of its first row. -/
theorem eq_circulantOfRow_of_isCirculant {n : ℕ} (hn : 0 < n) {L : LatinSquare (Fin n)}
    (hL : IsCirculant L) :
    L = circulantOfRow (L ⟨0, hn⟩) (isLatinRow_iff.mpr (L.row_bijective ⟨0, hn⟩)) := by
  apply LatinSquare.ext
  intro i j
  rw [circulantOfRow_apply]
  rcases i with ⟨iv, hiv⟩
  induction iv generalizing j with
  | zero => simp
  | succ k ih =>
    have hk : k < n - 1 := by omega
    let one : Fin n := ⟨1 % n, Nat.mod_lt _ hn⟩
    have hstep : L ⟨k + 1, hiv⟩
        ⟨((finSubMod n j one).val + 1) % n, Nat.mod_lt _ hn⟩ =
        L ⟨k, by omega⟩ (finSubMod n j one) := hL ⟨k, hk⟩ (finSubMod n j one)
    have hj1 : (⟨((finSubMod n j one).val + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) = j := by
      have h1 : (⟨((finSubMod n j one).val + 1) % n, Nat.mod_lt _ hn⟩ : Fin n) =
          finAddMod n (finSubMod n j one) one := by
        ext
        simp only [finAddMod_val, one]
        rw [Nat.add_mod_mod]
      rw [h1, finAddMod_finSubMod_cancel]
    rw [hj1] at hstep
    rw [hstep, ih (finSubMod n j one) (by omega)]
    congr 1
    ext
    simp only [finSubMod_val, one]
    have hj := j.isLt
    by_cases hn1 : n = 1
    · omega
    · have h1m : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1m]
      have hsub1 : (j.val + n - 1) % n + n - k = ((j.val + n - 1) % n + (n - k)) := by omega
      rw [hsub1, Nat.mod_add_mod]
      have hsub2 : j.val + n - 1 + (n - k) = (j.val + n - (k + 1)) + n := by omega
      rw [hsub2, Nat.add_mod_right]

/-- Every back-circulant Latin square of order `n > 0` equals `backCirculantOfRow` of its first
row. -/
theorem eq_backCirculantOfRow_of_isBackCirculant {n : ℕ} (hn : 0 < n) {L : LatinSquare (Fin n)}
    (hL : IsBackCirculant L) :
    L = backCirculantOfRow (L ⟨0, hn⟩) (isLatinRow_iff.mpr (L.row_bijective ⟨0, hn⟩)) := by
  apply LatinSquare.ext
  intro i j
  rw [backCirculantOfRow_apply]
  rcases i with ⟨iv, hiv⟩
  induction iv generalizing j with
  | zero => simp
  | succ k ih =>
    have hk : k < n - 1 := by omega
    have hstep : L ⟨k + 1, hiv⟩ j =
        L ⟨k, by omega⟩ ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩ := hL ⟨k, hk⟩ j
    rw [hstep, ih ⟨(j.val + 1) % n, Nat.mod_lt _ hn⟩ (by omega)]
    congr 1
    ext
    simp only [finAddMod_val]
    rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 k]

/-- The difference row `d_j = (r_{j+1} - r_j) mod n` of a row `r : Fin n → Fin n`. -/
def diffRow {n : ℕ} (r : Fin n → Fin n) : Fin (n - 1) → Fin n :=
  fun j ↦ finSubMod n (r ⟨j.val + 1, by omega⟩) (r ⟨j.val, by omega⟩)

/-- Evaluating `diffRow r` at `j`. -/
@[simp, grind =] lemma diffRow_apply {n : ℕ} (r : Fin n → Fin n) (j : Fin (n - 1)) :
    diffRow r j = finSubMod n (r ⟨j.val + 1, by omega⟩) (r ⟨j.val, by omega⟩) := rfl

/-- The horizontal difference matrix `H` of an `m × n` matrix `M`. -/
def horizDiff {m n : ℕ} (M : Fin m → Fin n → Fin n) : Fin m → Fin (n - 1) → Fin n :=
  fun i j ↦ finSubMod n (M i ⟨j.val + 1, by omega⟩) (M i ⟨j.val, by omega⟩)

/-- Evaluating `horizDiff M` at `(i, j)`. -/
@[simp, grind =] lemma horizDiff_apply {m n : ℕ} (M : Fin m → Fin n → Fin n)
    (i : Fin m) (j : Fin (n - 1)) :
    horizDiff M i j = finSubMod n (M i ⟨j.val + 1, by omega⟩) (M i ⟨j.val, by omega⟩) := rfl

/-- The vertical difference matrix `V` of an `m × n` matrix `M`. -/
def vertDiff {m n : ℕ} (M : Fin m → Fin n → Fin n) : Fin (m - 1) → Fin n → Fin n :=
  fun i j ↦ finSubMod n (M ⟨i.val + 1, by omega⟩ j) (M ⟨i.val, by omega⟩ j)

/-- Evaluating `vertDiff M` at `(i, j)`. -/
@[simp, grind =] lemma vertDiff_apply {m n : ℕ} (M : Fin m → Fin n → Fin n)
    (i : Fin (m - 1)) (j : Fin n) :
    vertDiff M i j = finSubMod n (M ⟨i.val + 1, by omega⟩ j) (M ⟨i.val, by omega⟩ j) := rfl

/-- A difference row `d : Fin (n - 1) → Fin n` is valid when no non-empty contiguous partial sum
`∑_{j = j₁}^{j₂} d_j` (`j₁ ≤ j₂`) is divisible by `n`. -/
def IsValidDiffRow {n : ℕ} (d : Fin (n - 1) → Fin n) : Prop :=
  ∀ j₁ j₂ : Fin (n - 1), j₁.val ≤ j₂.val →
    (∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ j₁.val ≤ j.val ∧ j.val ≤ j₂.val),
      (d j).val) % n ≠ 0

/-- Characterization of `IsValidDiffRow`. -/
@[simp, grind =] lemma isValidDiffRow_iff {n : ℕ} {d : Fin (n - 1) → Fin n} :
    IsValidDiffRow d ↔
      ∀ j₁ j₂ : Fin (n - 1), j₁.val ≤ j₂.val →
        (∑ j ∈ Finset.univ.filter (fun j : Fin (n - 1) ↦ j₁.val ≤ j.val ∧ j.val ≤ j₂.val),
          (d j).val) % n ≠ 0 :=
  Iff.rfl

/-- Compatibility condition (`h_{i,j} + v_{i,j+1} ≡ v_{i,j} + h_{i+1,j} (mod n)`) for horizontal
and vertical difference matrices `H` and `V`. -/
def IsCompatibleDiffMatrices {m n : ℕ}
    (H : Fin m → Fin (n - 1) → Fin n) (V : Fin (m - 1) → Fin n → Fin n) : Prop :=
  ∀ (i : Fin (m - 1)) (j : Fin (n - 1)),
    finAddMod n (H ⟨i.val, by omega⟩ j) (V i ⟨j.val + 1, by omega⟩) =
      finAddMod n (V i ⟨j.val, by omega⟩) (H ⟨i.val + 1, by omega⟩ j)

/-- Characterization of `IsCompatibleDiffMatrices`. -/
@[simp, grind =] lemma isCompatibleDiffMatrices_iff {m n : ℕ}
    {H : Fin m → Fin (n - 1) → Fin n} {V : Fin (m - 1) → Fin n → Fin n} :
    IsCompatibleDiffMatrices H V ↔
      ∀ (i : Fin (m - 1)) (j : Fin (n - 1)),
        finAddMod n (H ⟨i.val, by omega⟩ j) (V i ⟨j.val + 1, by omega⟩) =
          finAddMod n (V i ⟨j.val, by omega⟩) (H ⟨i.val + 1, by omega⟩ j) := Iff.rfl

/-- Reconstructs a row starting at `s` from a difference row `d`. -/
def fromDiffRow {n : ℕ} (hn : 0 < n) (s : Fin n) (d : Fin (n - 1) → Fin n) : Fin n → Fin n :=
  fun j ↦ ⟨(s.val + ∑ t ∈ Finset.univ.filter (fun t : Fin (n - 1) ↦ t.val < j.val),
    (d t).val) % n, Nat.mod_lt _ hn⟩

/-- Value of `fromDiffRow hn s d j`. -/
@[simp, grind =] lemma fromDiffRow_val {n : ℕ} (hn : 0 < n) (s : Fin n)
    (d : Fin (n - 1) → Fin n) (j : Fin n) :
    (fromDiffRow hn s d j).val =
      (s.val + ∑ t ∈ Finset.univ.filter (fun t : Fin (n - 1) ↦ t.val < j.val),
        (d t).val) % n := rfl

/-- Reconstructs an `m × n` matrix `ℓ(s, H, V)` with top-left entry `s` from difference matrices
`H` and `V`. -/
def fromDiffMatrices {m n : ℕ} (hn : 0 < n) (s : Fin n)
    (H : Fin m → Fin (n - 1) → Fin n) (V : Fin (m - 1) → Fin n → Fin n) :
    Fin m → Fin n → Fin n :=
  fun i j ↦
    ⟨(s.val +
        (∑ k ∈ Finset.univ.filter (fun k : Fin (m - 1) ↦ k.val < i.val), (V k ⟨0, hn⟩).val) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ k.val < j.val), (H i k).val)) % n,
      Nat.mod_lt _ hn⟩

/-- Value of `fromDiffMatrices hn s H V i j`. -/
@[simp, grind =] lemma fromDiffMatrices_val {m n : ℕ} (hn : 0 < n) (s : Fin n)
    (H : Fin m → Fin (n - 1) → Fin n) (V : Fin (m - 1) → Fin n → Fin n)
    (i : Fin m) (j : Fin n) :
    (fromDiffMatrices hn s H V i j).val =
      (s.val +
        (∑ k ∈ Finset.univ.filter (fun k : Fin (m - 1) ↦ k.val < i.val), (V k ⟨0, hn⟩).val) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin (n - 1) ↦ k.val < j.val), (H i k).val)) % n := rfl

/-- A Latin square `L` is a row product when all rows of its horizontal difference matrix agree
(equivalently, `L` is an addition shift of `ℓ(0, fun _ ↦ d, fun i _ ↦ d' i)`). -/
def IsRowProduct {n : ℕ} (L : LatinSquare (Fin n)) : Prop :=
  ∀ i₁ i₂ : Fin n, horizDiff L.toFun i₁ = horizDiff L.toFun i₂

/-- Characterization of `IsRowProduct`. -/
@[simp, grind =] lemma isRowProduct_iff {n : ℕ} {L : LatinSquare (Fin n)} :
    IsRowProduct L ↔ ∀ i₁ i₂ : Fin n, horizDiff L.toFun i₁ = horizDiff L.toFun i₂ := Iff.rfl

/-- Underlying table of the row product of horizontal difference row `d` and vertical difference
row `d'` with top-left entry `s`. -/
def rowProductTable {n : ℕ} (hn : 0 < n) (s : Fin n) (d d' : Fin (n - 1) → Fin n) :
    Fin n → Fin n → Fin n :=
  fromDiffMatrices hn s (fun _ ↦ d) (fun i _ ↦ d' i)

/-- Definitional unfolding of `rowProductTable`. -/
lemma rowProductTable_def {n : ℕ} (hn : 0 < n) (s : Fin n) (d d' : Fin (n - 1) → Fin n) :
    rowProductTable hn s d d' = fromDiffMatrices hn s (fun _ ↦ d) (fun i _ ↦ d' i) := rfl

end GraphsAndDiffs

/-! ### Extended Difference Rows and Neighbors (Even Order) -/

section ExtendedDiffRows

/-- The extended difference row `d_* = (ε₁, …, ε_{n-1}, h)` of a row `r : Fin n → Fin n`
(used for even `n`), where `ε_j = h_j - n / 2` for `j < n - 1` and
`h = ((r 0 - r (n - 1)) mod n) - n / 2`. -/
def extDiffRow {n : ℕ} (r : Fin n → Fin n) : Fin n → ℤ :=
  fun j ↦
    if h : j.val < n - 1 then
      ((diffRow r ⟨j.val, h⟩).val : ℤ) - (n / 2 : ℤ)
    else
      ((finSubMod n (r ⟨0, Nat.zero_lt_of_lt j.isLt⟩) (r ⟨n - 1, by omega⟩)).val : ℤ) - (n / 2 : ℤ)

/-- Evaluating `extDiffRow r` at an interior index `j < n - 1`. -/
@[simp, grind =] lemma extDiffRow_of_lt {n : ℕ} (r : Fin n → Fin n) (j : Fin n)
    (hj : j.val < n - 1) :
    extDiffRow r j = ((diffRow r ⟨j.val, hj⟩).val : ℤ) - (n / 2 : ℤ) := by
  simp [extDiffRow, hj]

/-- Evaluating `extDiffRow r` at the final index `n - 1`. -/
@[simp, grind =] lemma extDiffRow_last {n : ℕ} (hn : 0 < n) (r : Fin n → Fin n) :
    extDiffRow r ⟨n - 1, by omega⟩ =
      ((finSubMod n (r ⟨0, hn⟩) (r ⟨n - 1, by omega⟩)).val : ℤ) - (n / 2 : ℤ) := by
  simp [extDiffRow]

/-- The final entry `h` of the extended difference row of `r`. -/
def extDiffTail {n : ℕ} (hn : 0 < n) (r : Fin n → Fin n) : ℤ :=
  extDiffRow r ⟨n - 1, by omega⟩

/-- Definitional unfolding of `extDiffTail`. -/
lemma extDiffTail_def {n : ℕ} (hn : 0 < n) (r : Fin n → Fin n) :
    extDiffTail hn r = extDiffRow r ⟨n - 1, by omega⟩ := rfl

/-- Right rotation by `k` positions of an extended difference row `d : Fin n → ℤ`:
shifting `(ε₁, …, ε_n)` right by `1` yields `(ε_n, ε₁, …, ε_{n-1})`. -/
def extDiffRotate {n : ℕ} (d : Fin n → ℤ) (k : ℕ) : Fin n → ℤ :=
  fun j ↦ d ⟨(j.val + n - k % n) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩

/-- Evaluating `extDiffRotate d k` at `j`. -/
@[simp, grind =] lemma extDiffRotate_apply {n : ℕ} (d : Fin n → ℤ) (k : ℕ) (j : Fin n) :
    extDiffRotate d k j =
      d ⟨(j.val + n - k % n) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩ := rfl

/-- Rotating by `0` fixes `d`. -/
@[simp] lemma extDiffRotate_zero {n : ℕ} (d : Fin n → ℤ) : extDiffRotate d 0 = d := by
  ext j
  simp only [extDiffRotate_apply, Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right,
    Nat.mod_eq_of_lt j.isLt]

/-- Pointwise negation `-d` of an extended difference row `d : Fin n → ℤ`. -/
def extDiffNeg {n : ℕ} (d : Fin n → ℤ) : Fin n → ℤ :=
  fun j ↦ -d j

/-- Evaluating `extDiffNeg d` at `j`. -/
@[simp, grind =] lemma extDiffNeg_apply {n : ℕ} (d : Fin n → ℤ) (j : Fin n) :
    extDiffNeg d j = -d j := rfl

/-- Pointwise negation is an involution. -/
@[simp] lemma extDiffNeg_extDiffNeg {n : ℕ} (d : Fin n → ℤ) :
    extDiffNeg (extDiffNeg d) = d := by
  ext j; simp

/-- Row A: the alternating extended difference row `(0, 1, 0, …, 1, 0, 1 - n / 2)`. -/
def rowA (n : ℕ) : Fin n → ℤ :=
  fun j ↦ if j.val < n - 1 then (if j.val % 2 = 0 then 0 else 1) else 1 - (n / 2 : ℤ)

/-- Evaluating `rowA n` at `j`. -/
@[simp, grind =] lemma rowA_apply (n : ℕ) (j : Fin n) :
    rowA n j = if j.val < n - 1 then (if j.val % 2 = 0 then 0 else 1) else 1 - (n / 2 : ℤ) := rfl

/-- Row C: the cyclic extended difference row `(1, …, 1, 0, -1, …, -1, 0)` with `n / 2 - 1`
leading `1`s and `n / 2 - 1` trailing `-1`s. -/
def rowC (n : ℕ) : Fin n → ℤ :=
  fun j ↦
    if j.val < n / 2 - 1 then 1
    else if j.val = n / 2 - 1 then 0
    else if j.val < n - 1 then -1
    else 0

/-- Evaluating `rowC n` at `j`. -/
@[simp, grind =] lemma rowC_apply (n : ℕ) (j : Fin n) :
    rowC n j =
      if j.val < n / 2 - 1 then 1
      else if j.val = n / 2 - 1 then 0
      else if j.val < n - 1 then -1
      else 0 := rfl

/-- A normal row of maximum inner distance `⌊(n - 1) / 2⌋`. -/
def IsNormalMiDRow {n : ℕ} (hn : 0 < n) (r : Fin n → Fin n) : Prop :=
  IsNormalRow hn r ∧ rowInnerDist r = (n - 1) / 2

/-- Characterization of `IsNormalMiDRow`. -/
@[simp, grind =] lemma isNormalMiDRow_iff {n : ℕ} {hn : 0 < n} {r : Fin n → Fin n} :
    IsNormalMiDRow hn r ↔ IsNormalRow hn r ∧ rowInnerDist r = (n - 1) / 2 := Iff.rfl

/-- An extended difference row `d : Fin n → ℤ` arises from a normal row of maximum inner
distance. -/
def IsExtDiffRowMiD {n : ℕ} (d : Fin n → ℤ) : Prop :=
  ∃ (hn : 0 < n) (r : Fin n → Fin n), IsNormalMiDRow hn r ∧ extDiffRow r = d

/-- Characterization of `IsExtDiffRowMiD`. -/
@[simp, grind =] lemma isExtDiffRowMiD_iff {n : ℕ} {d : Fin n → ℤ} :
    IsExtDiffRowMiD d ↔
      ∃ (hn : 0 < n) (r : Fin n → Fin n), IsNormalMiDRow hn r ∧ extDiffRow r = d := Iff.rfl

/-- Two extended difference rows `d₁, d₂` are neighbors if their induced normal rows (up to an
addition shift on the second row) form a `2 × n` Latin rectangle of maximum inner distance. -/
def AreNeighbors {n : ℕ} (d₁ d₂ : Fin n → ℤ) : Prop :=
  ∃ (hn : 0 < n) (r₁ r₂ : Fin n → Fin n) (s : Fin n),
    IsNormalMiDRow hn r₁ ∧ IsNormalMiDRow hn r₂ ∧
      extDiffRow r₁ = d₁ ∧ extDiffRow r₂ = d₂ ∧
      IsLatinRectangle (fun (i : Fin 2) j ↦ if i.val = 0 then r₁ j else rowAddShift r₂ s j) ∧
      (n - 1) / 2 ≤
        rectInnerDist (fun (i : Fin 2) j ↦ if i.val = 0 then r₁ j else rowAddShift r₂ s j)

/-- Characterization of `AreNeighbors`. -/
@[simp, grind =] lemma areNeighbors_iff {n : ℕ} {d₁ d₂ : Fin n → ℤ} :
    AreNeighbors d₁ d₂ ↔
      ∃ (hn : 0 < n) (r₁ r₂ : Fin n → Fin n) (s : Fin n),
        IsNormalMiDRow hn r₁ ∧ IsNormalMiDRow hn r₂ ∧
          extDiffRow r₁ = d₁ ∧ extDiffRow r₂ = d₂ ∧
          IsLatinRectangle (fun (i : Fin 2) j ↦ if i.val = 0 then r₁ j else rowAddShift r₂ s j) ∧
          (n - 1) / 2 ≤
            rectInnerDist (fun (i : Fin 2) j ↦ if i.val = 0 then r₁ j else rowAddShift r₂ s j) :=
  Iff.rfl

/-- Two neighboring extended difference rows `d₁, d₂` are determined if there exist columns
`j₁ < j₂` in `Fin n` such that `|∑_{j = j₁}^{j₂ - 1} (d₂ j - d₁ j)| = 2`. -/
def IsDetermined {n : ℕ} (d₁ d₂ : Fin n → ℤ) : Prop :=
  AreNeighbors d₁ d₂ ∧
    ∃ j₁ j₂ : Fin n, j₁.val < j₂.val ∧
      |(∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j₁.val ≤ j.val ∧ j.val < j₂.val),
        (d₂ j - d₁ j) : ℤ)| = 2

/-- Characterization of `IsDetermined`. -/
@[simp, grind =] lemma isDetermined_iff {n : ℕ} {d₁ d₂ : Fin n → ℤ} :
    IsDetermined d₁ d₂ ↔
      AreNeighbors d₁ d₂ ∧
        ∃ j₁ j₂ : Fin n, j₁.val < j₂.val ∧
          |(∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ j₁.val ≤ j.val ∧ j.val < j₂.val),
            (d₂ j - d₁ j) : ℤ)| = 2 := Iff.rfl

end ExtendedDiffRows

end Papers.arxiv_2112_13912
