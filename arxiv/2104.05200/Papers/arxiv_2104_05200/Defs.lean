module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valeriu Motroi, Stefan Ciobaca, "A Note on
   the Performance of Algorithms for Solving Linear Diophantine Equations in the Naturals",
   arXiv:2104.05200, https://arxiv.org/abs/2104.05200. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Pi.Basic
public import Mathlib.Algebra.Group.Submonoid.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Defs.Unbundled

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Int.Cast.Basic
import Mathlib.Order.Minimal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Linear Diophantine Equations in the Naturals

This module defines the fundamental mathematical objects studied in Valeriu Motroi and Stefan
Ciobaca, *"A Note on the Performance of Algorithms for Solving Linear Diophantine Equations in
the Naturals"* (`arXiv:2104.05200`, Sections 1 and 2):

- Homogeneous linear Diophantine equations in two-sided form (`eq:lindioph`), split form, and
  signed weight form (`eq:lindioph2`, `eq:lindioph3`).
- The defect functional `defect`, the solution additive submonoid `solutionSubmonoid`, and
  minimal (nonzero) solutions `IsMinimalSolution` via Mathlib's `Minimal`.
- Maximum positive and negative weights (`maxPosWeight`, `maxNegWeight`), positive/negative
  coordinate sums (`posCoordSum`, `negCoordSum`), and Fortenbacher proposals (`IsProposal`,
  `IsIrreducibleProposal`).

## Main definitions

- `Papers.arxiv_2104_05200.defect`: signed defect `∑ i, w i * x i`.
- `Papers.arxiv_2104_05200.IsLdeSolution`: solutions of Equation (1) (`eq:lindioph`).
- `Papers.arxiv_2104_05200.IsWeightSolution`: solutions of Equation (3) (`eq:lindioph3`).
- `Papers.arxiv_2104_05200.solutionSubmonoid`: the additive submonoid of natural solutions.
- `Papers.arxiv_2104_05200.IsMinimalSolution`: minimal nonzero natural solutions.
- `Papers.arxiv_2104_05200.IsProposal`, `Papers.arxiv_2104_05200.IsIrreducibleProposal`:
  proposals and irreducible (minimal) proposals for completion procedures.

## Main results

- `Papers.arxiv_2104_05200.isLdeSolution_iff_isWeightSolution`: equivalence of Equations
  (1), (2), and (3).
- `Papers.arxiv_2104_05200.isSplitLdeSolution_iff_isWeightSolution`: equivalence of split
  equations `∑ a_i x_i = ∑ b_j y_j` with signed weight form.
- `Papers.arxiv_2104_05200.isMinimalSolution_iff_not_exists_lt`: equivalence with the paper's
  pointwise definition of minimal solutions.
-/

public section

namespace Papers.arxiv_2104_05200

section DefectAndEquations

variable {n l k : ℕ}

/-- The defect `d(x) = ∑ i, w_i x_i` of an assignment `x : Fin n → ℕ` with respect to integer
weights `w : Fin n → ℤ` (`main.tex:217-219`). -/
def defect (w : Fin n → ℤ) (x : Fin n → ℕ) : ℤ :=
  ∑ i : Fin n, w i * (x i : ℤ)

/-- Solutions of the two-sided homogeneous linear Diophantine equation (1) (`eq:lindioph`,
`main.tex:114-116`): `∑ i, a_i x_i = ∑ i, b_i x_i`. -/
def IsLdeSolution (a b x : Fin n → ℕ) : Prop :=
  ∑ i : Fin n, a i * x i = ∑ i : Fin n, b i * x i

/-- Solutions of the separated homogeneous linear Diophantine equation
`∑ i, a_i x_i = ∑ j, b_j y_j` (`main.tex:152-159`, `main.tex:477-479`). -/
def IsSplitLdeSolution (a : Fin l → ℕ) (b : Fin k → ℕ)
    (x : Fin l → ℕ) (y : Fin k → ℕ) : Prop :=
  ∑ i : Fin l, a i * x i = ∑ j : Fin k, b j * y j

/-- Solutions of the signed weight linear Diophantine equation (3) (`eq:lindioph3`,
`main.tex:175-177`): `∑ i, w_i x_i = 0`. -/
def IsWeightSolution (w : Fin n → ℤ) (x : Fin n → ℕ) : Prop :=
  defect w x = 0

/-- Decidability of `IsWeightSolution`. -/
instance instDecidableIsWeightSolution (w : Fin n → ℤ) (x : Fin n → ℕ) :
    Decidable (IsWeightSolution w x) :=
  inferInstanceAs (Decidable (defect w x = 0))

/-- Signed weight vector obtained by concatenating `+a` and `-b` (`Fin (l + k) → ℤ`). -/
def splitWeights (a : Fin l → ℕ) (b : Fin k → ℕ) : Fin (l + k) → ℤ :=
  Fin.addCases (fun i ↦ (a i : ℤ)) (fun j ↦ -(b j : ℤ))

/-- Concatenation of two natural solution vectors `x : Fin l → ℕ` and `y : Fin k → ℕ`. -/
def splitVec (x : Fin l → ℕ) (y : Fin k → ℕ) : Fin (l + k) → ℕ :=
  Fin.addCases x y

/-- Incrementing a vector `x : Fin n → ℕ` by `1` at coordinate `i`. -/
def incAt (x : Fin n → ℕ) (i : Fin n) : Fin n → ℕ :=
  x + Pi.single i 1

@[simp]
theorem defect_zero (w : Fin n → ℤ) : defect w 0 = 0 := by
  simp [defect]

theorem defect_eq_sum (w : Fin n → ℤ) (x : Fin n → ℕ) :
    defect w x = ∑ i : Fin n, w i * (x i : ℤ) := by
  rfl

theorem isWeightSolution_iff (w : Fin n → ℤ) (x : Fin n → ℕ) :
    IsWeightSolution w x ↔ defect w x = 0 := by
  rfl

@[simp]
theorem incAt_zero (i : Fin n) : incAt 0 i = Pi.single i 1 := by
  ext j
  simp [incAt]

@[simp]
theorem defect_add (w : Fin n → ℤ) (x y : Fin n → ℕ) :
    defect w (x + y) = defect w x + defect w y := by
  simp only [defect, Pi.add_apply, Nat.cast_add, mul_add, Finset.sum_add_distrib]

@[simp]
theorem defect_smul (w : Fin n → ℤ) (c : ℕ) (x : Fin n → ℕ) :
    defect w (c • x) = (c : ℤ) * defect w x := by
  simp only [defect, Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

@[simp]
theorem defect_single (w : Fin n → ℤ) (i : Fin n) (c : ℕ) :
    defect w (Pi.single i c) = w i * (c : ℤ) := by
  simp only [defect]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

@[simp]
theorem defect_incAt (w : Fin n → ℤ) (x : Fin n → ℕ) (i : Fin n) :
    defect w (incAt x i) = defect w x + w i := by
  simp [incAt]

theorem defect_sub_of_le (w : Fin n → ℤ) {x y : Fin n → ℕ} (hyx : y ≤ x) :
    defect w (x - y) = defect w x - defect w y := by
  have hadd : (x - y) + y = x := by
    ext i
    exact Nat.sub_add_cancel (hyx i)
  have h := defect_add w (x - y) y
  rw [hadd] at h
  linarith

@[simp]
theorem incAt_apply_self (x : Fin n → ℕ) (i : Fin n) : incAt x i i = x i + 1 := by
  simp [incAt]

theorem incAt_apply_ne (x : Fin n → ℕ) {i j : Fin n} (h : j ≠ i) :
    incAt x i j = x j := by
  simp [incAt, Pi.single_eq_of_ne h]

theorem le_incAt (x : Fin n → ℕ) (i : Fin n) : x ≤ incAt x i := by
  intro j
  by_cases h : j = i
  · subst h
    simp [incAt]
  · simp [incAt, Pi.single_eq_of_ne h]

theorem incAt_ne_zero (x : Fin n → ℕ) (i : Fin n) : incAt x i ≠ 0 := by
  intro h
  have hi := congrFun h i
  simp [incAt] at hi

theorem sum_incAt (x : Fin n → ℕ) (i : Fin n) :
    (∑ j : Fin n, incAt x i j) = (∑ j : Fin n, x j) + 1 := by
  simp only [incAt, Pi.add_apply, Finset.sum_add_distrib]
  have h1 : (∑ j : Fin n, (Pi.single i (1 : ℕ) : Fin n → ℕ) j) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [h1]

/-- Equivalence between Equation (1) (`eq:lindioph`), Equation (2) (`eq:lindioph2`), and
Equation (3) (`eq:lindioph3`, `main.tex:114-177`) with `w_i = a_i - b_i`. -/
theorem isLdeSolution_iff_isWeightSolution (a b x : Fin n → ℕ) :
    IsLdeSolution a b x ↔ IsWeightSolution (fun i ↦ (a i : ℤ) - (b i : ℤ)) x := by
  simp only [IsLdeSolution, IsWeightSolution, defect, sub_mul, Finset.sum_sub_distrib, sub_eq_zero]
  constructor
  · intro h
    have hz : ((∑ i : Fin n, a i * x i : ℕ) : ℤ) = ((∑ i : Fin n, b i * x i : ℕ) : ℤ) :=
      congrArg (Nat.cast (R := ℤ)) h
    simpa [Nat.cast_sum, Nat.cast_mul] using hz
  · intro h
    have hz : ((∑ i : Fin n, a i * x i : ℕ) : ℤ) = ((∑ i : Fin n, b i * x i : ℕ) : ℤ) := by
      simpa [Nat.cast_sum, Nat.cast_mul] using h
    exact Nat.cast_injective hz

@[simp]
theorem splitWeights_castAdd (a : Fin l → ℕ) (b : Fin k → ℕ) (i : Fin l) :
    splitWeights a b (Fin.castAdd k i) = (a i : ℤ) :=
  Fin.addCases_left i

@[simp]
theorem splitWeights_natAdd (a : Fin l → ℕ) (b : Fin k → ℕ) (j : Fin k) :
    splitWeights a b (Fin.natAdd l j) = -(b j : ℤ) :=
  Fin.addCases_right j

@[simp]
theorem splitVec_castAdd (x : Fin l → ℕ) (y : Fin k → ℕ) (i : Fin l) :
    splitVec x y (Fin.castAdd k i) = x i :=
  Fin.addCases_left i

@[simp]
theorem splitVec_natAdd (x : Fin l → ℕ) (y : Fin k → ℕ) (j : Fin k) :
    splitVec x y (Fin.natAdd l j) = y j :=
  Fin.addCases_right j

/-- Defect of a split vector under `splitWeights`. -/
theorem defect_splitWeights (a : Fin l → ℕ) (b : Fin k → ℕ)
    (x : Fin l → ℕ) (y : Fin k → ℕ) :
    defect (splitWeights a b) (splitVec x y) =
      ((∑ i : Fin l, a i * x i : ℕ) : ℤ) - ((∑ j : Fin k, b j * y j : ℕ) : ℤ) := by
  simp only [defect, Fin.sum_univ_add, splitWeights_castAdd, splitWeights_natAdd,
    splitVec_castAdd, splitVec_natAdd, neg_mul, Finset.sum_neg_distrib, Nat.cast_sum, Nat.cast_mul]
  ring

/-- Equivalence between the separated homogeneous equation `∑ a_i x_i = ∑ b_j y_j` and
Equation (3) (`eq:lindioph3`) under `splitWeights`. -/
theorem isSplitLdeSolution_iff_isWeightSolution (a : Fin l → ℕ) (b : Fin k → ℕ)
    (x : Fin l → ℕ) (y : Fin k → ℕ) :
    IsSplitLdeSolution a b x y ↔ IsWeightSolution (splitWeights a b) (splitVec x y) := by
  rw [IsSplitLdeSolution, IsWeightSolution, defect_splitWeights, sub_eq_zero]
  exact Nat.cast_inj.symm

theorem isWeightSolution_zero (w : Fin n → ℤ) : IsWeightSolution w 0 := by
  simp [IsWeightSolution]

theorem isWeightSolution_add {w : Fin n → ℤ} {x y : Fin n → ℕ}
    (hx : IsWeightSolution w x) (hy : IsWeightSolution w y) :
    IsWeightSolution w (x + y) := by
  rw [IsWeightSolution] at hx hy ⊢
  simp [hx, hy]

theorem isWeightSolution_sub_of_le {w : Fin n → ℤ} {x y : Fin n → ℕ}
    (hx : IsWeightSolution w x) (hy : IsWeightSolution w y) (hyx : y ≤ x) :
    IsWeightSolution w (x - y) := by
  rw [IsWeightSolution] at hx hy ⊢
  simp [defect_sub_of_le w hyx, hx, hy]

/-- The additive submonoid of all natural solutions to `∑ i, w_i x_i = 0`. -/
def solutionSubmonoid (w : Fin n → ℤ) : AddSubmonoid (Fin n → ℕ) where
  carrier := {x | IsWeightSolution w x}
  zero_mem' := isWeightSolution_zero w
  add_mem' hx hy := isWeightSolution_add hx hy

@[simp]
theorem mem_solutionSubmonoid_iff (w : Fin n → ℤ) (x : Fin n → ℕ) :
    x ∈ solutionSubmonoid w ↔ IsWeightSolution w x :=
  Iff.rfl

/-- A nonzero natural solution of Equation (3). -/
def IsNonzeroSolution (w : Fin n → ℤ) (x : Fin n → ℕ) : Prop :=
  IsWeightSolution w x ∧ x ≠ 0

theorem isNonzeroSolution_iff (w : Fin n → ℤ) (x : Fin n → ℕ) :
    IsNonzeroSolution w x ↔ IsWeightSolution w x ∧ x ≠ 0 := by
  rfl

theorem IsNonzeroSolution.isSolution {w : Fin n → ℤ} {x : Fin n → ℕ}
    (hx : IsNonzeroSolution w x) : IsWeightSolution w x := by
  exact hx.1

theorem IsNonzeroSolution.ne_zero {w : Fin n → ℤ} {x : Fin n → ℕ}
    (hx : IsNonzeroSolution w x) : x ≠ 0 := by
  exact hx.2

theorem IsNonzeroSolution.mk {w : Fin n → ℤ} {x : Fin n → ℕ}
    (hsol : IsWeightSolution w x) (hne : x ≠ 0) : IsNonzeroSolution w x := by
  exact ⟨hsol, hne⟩

/-- Decidability of `IsNonzeroSolution`. -/
instance instDecidableIsNonzeroSolution (w : Fin n → ℤ) (x : Fin n → ℕ) :
    Decidable (IsNonzeroSolution w x) :=
  inferInstanceAs (Decidable (IsWeightSolution w x ∧ x ≠ 0))

/-- A minimal (nonzero) natural solution of Equation (3), defined via Mathlib's `Minimal`
(`main.tex:144-148`). -/
def IsMinimalSolution (w : Fin n → ℤ) (x : Fin n → ℕ) : Prop :=
  Minimal (IsNonzeroSolution w) x

/-- Characterization of `IsMinimalSolution` in terms of pointwise dominance. -/
theorem isMinimalSolution_iff (w : Fin n → ℤ) (x : Fin n → ℕ) :
    IsMinimalSolution w x ↔
      IsNonzeroSolution w x ∧ ∀ y, IsNonzeroSolution w y → y ≤ x → y = x := by
  constructor
  · intro hx
    exact ⟨hx.prop, fun y hy hyx ↦ le_antisymm hyx (hx.le_of_le hy hyx)⟩
  · rintro ⟨hx, hmin⟩
    exact ⟨hx, fun y hy hyx ↦ le_of_eq (hmin y hy hyx).symm⟩

/-- Characterization matching the paper's wording (`main.tex:144-147`): `x` is minimal iff it is
a nonzero solution and there is no distinct nonzero solution `y` with `y i ≤ x i` for all `i`. -/
theorem isMinimalSolution_iff_not_exists_lt (w : Fin n → ℤ) (x : Fin n → ℕ) :
    IsMinimalSolution w x ↔
      IsNonzeroSolution w x ∧ ¬∃ y, IsNonzeroSolution w y ∧ (∀ i, y i ≤ x i) ∧ y ≠ x := by
  rw [isMinimalSolution_iff]
  constructor
  · rintro ⟨hx, hmin⟩
    refine ⟨hx, ?_⟩
    rintro ⟨y, hy, hyx, hne⟩
    exact hne (hmin y hy hyx)
  · rintro ⟨hx, hnot⟩
    refine ⟨hx, fun y hy hyx ↦ ?_⟩
    by_contra hne
    exact hnot ⟨y, hy, hyx, hne⟩

theorem IsMinimalSolution.isNonzero {w : Fin n → ℤ} {x : Fin n → ℕ}
    (hx : IsMinimalSolution w x) : IsNonzeroSolution w x :=
  hx.prop

theorem IsMinimalSolution.isSolution {w : Fin n → ℤ} {x : Fin n → ℕ}
    (hx : IsMinimalSolution w x) : IsWeightSolution w x :=
  hx.prop.1

theorem IsMinimalSolution.ne_zero {w : Fin n → ℤ} {x : Fin n → ℕ}
    (hx : IsMinimalSolution w x) : x ≠ 0 :=
  hx.prop.2

theorem IsMinimalSolution.eq_of_le {w : Fin n → ℤ} {x y : Fin n → ℕ}
    (hx : IsMinimalSolution w x) (hy : IsNonzeroSolution w y) (hyx : y ≤ x) : y = x :=
  ((isMinimalSolution_iff w x).mp hx).2 y hy hyx

theorem IsMinimalSolution.not_lt {w : Fin n → ℤ} {x y : Fin n → ℕ}
    (hx : IsMinimalSolution w x) (hy : IsNonzeroSolution w y) : ¬(y < x) :=
  fun hlt ↦ hlt.ne (hx.eq_of_le hy hlt.le)

/-- A single coordinate `i` with `w i = 0` yields the minimal solution `Pi.single i 1`. -/
theorem isMinimalSolution_single_of_weight_zero {w : Fin n → ℤ} {i : Fin n} (hw : w i = 0) :
    IsMinimalSolution w (Pi.single i 1) := by
  rw [isMinimalSolution_iff]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [IsWeightSolution, hw]
  · intro h
    have hi := congrFun h i
    simp at hi
  · intro y hy hyx
    ext j
    by_cases hji : j = i
    · subst hji
      simp only [Pi.single_eq_same]
      have hle : y j ≤ 1 := by simpa using hyx j
      by_contra hne
      have hyj0 : y j = 0 := by omega
      apply hy.2
      ext r
      by_cases hr : r = j
      · subst hr; exact hyj0
      · have hler : y r ≤ 0 := by simpa [Pi.single_eq_of_ne hr] using hyx r
        exact Nat.le_zero.mp hler
    · have hlej : y j ≤ 0 := by simpa [Pi.single_eq_of_ne hji] using hyx j
      simp [Pi.single_eq_of_ne hji, Nat.le_zero.mp hlej]

end DefectAndEquations

section WeightsAndProposals

variable {n l k : ℕ}

/-- Maximum positive weight `max({0} ∪ {w_i | w_i > 0})`, corresponding to `max(a)`. -/
def maxPosWeight (w : Fin n → ℤ) : ℕ :=
  Finset.univ.sup fun i ↦ (w i).toNat

/-- Maximum negative weight magnitude `max({0} ∪ {-w_i | w_i < 0})`, corresponding to `max(b)`. -/
def maxNegWeight (w : Fin n → ℤ) : ℕ :=
  Finset.univ.sup fun i ↦ (-w i).toNat

/-- Sum of coordinates at positive-weight indices (`∑_{w_i > 0} x_i`). -/
def posCoordSum (w : Fin n → ℤ) (x : Fin n → ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ 0 < w i), x i

/-- Sum of coordinates at negative-weight indices (`∑_{w_i < 0} x_i`). -/
def negCoordSum (w : Fin n → ℤ) (x : Fin n → ℕ) : ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ w i < 0), x i

theorem weight_le_maxPosWeight (w : Fin n → ℤ) (i : Fin n) :
    w i ≤ (maxPosWeight w : ℤ) := by
  have h : (w i).toNat ≤ maxPosWeight w :=
    Finset.le_sup (f := fun j ↦ (w j).toNat) (Finset.mem_univ i)
  omega

theorem neg_weight_le_maxNegWeight (w : Fin n → ℤ) (i : Fin n) :
    -w i ≤ (maxNegWeight w : ℤ) := by
  have h : (-w i).toNat ≤ maxNegWeight w :=
    Finset.le_sup (f := fun j ↦ (-w j).toNat) (Finset.mem_univ i)
  omega

theorem neg_maxNegWeight_le_weight (w : Fin n → ℤ) (i : Fin n) :
    -(maxNegWeight w : ℤ) ≤ w i := by
  have := neg_weight_le_maxNegWeight w i
  omega

theorem maxPosWeight_splitWeights (a : Fin l → ℕ) (b : Fin k → ℕ) :
    maxPosWeight (splitWeights a b) = Finset.univ.sup a := by
  apply le_antisymm
  · refine Finset.sup_le fun idx _ ↦ ?_
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · simp only [splitWeights_castAdd, Int.toNat_natCast]
      exact Finset.le_sup (Finset.mem_univ i)
    · simp only [splitWeights_natAdd]
      have h0 : (-(b j : ℤ)).toNat = 0 := by omega
      rw [h0]
      exact Nat.zero_le _
  · refine Finset.sup_le fun i _ ↦ ?_
    have h : (splitWeights a b (Fin.castAdd k i)).toNat ≤ maxPosWeight (splitWeights a b) :=
      Finset.le_sup (f := fun j ↦ (splitWeights a b j).toNat) (Finset.mem_univ (Fin.castAdd k i))
    simpa [splitWeights_castAdd] using h

theorem maxNegWeight_splitWeights (a : Fin l → ℕ) (b : Fin k → ℕ) :
    maxNegWeight (splitWeights a b) = Finset.univ.sup b := by
  apply le_antisymm
  · refine Finset.sup_le fun idx _ ↦ ?_
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · simp only [splitWeights_castAdd]
      have h0 : (-(a i : ℤ)).toNat = 0 := by omega
      rw [h0]
      exact Nat.zero_le _
    · simp only [splitWeights_natAdd, neg_neg, Int.toNat_natCast]
      exact Finset.le_sup (Finset.mem_univ j)
  · refine Finset.sup_le fun j _ ↦ ?_
    have h : (-splitWeights a b (Fin.natAdd l j)).toNat ≤ maxNegWeight (splitWeights a b) :=
      Finset.le_sup (f := fun r ↦ (-splitWeights a b r).toNat) (Finset.mem_univ (Fin.natAdd l j))
    simpa [splitWeights_natAdd] using h

theorem coord_le_posCoordSum {w : Fin n → ℤ} (x : Fin n → ℕ) {i : Fin n} (hw : 0 < w i) :
    x i ≤ posCoordSum w x :=
  Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) (by simp [hw])

theorem coord_le_negCoordSum {w : Fin n → ℤ} (x : Fin n → ℕ) {i : Fin n} (hw : w i < 0) :
    x i ≤ negCoordSum w x :=
  Finset.single_le_sum (f := x) (fun _ _ ↦ Nat.zero_le _) (by simp [hw])

@[simp]
theorem posCoordSum_zero (w : Fin n → ℤ) : posCoordSum w 0 = 0 := by
  simp [posCoordSum]

@[simp]
theorem negCoordSum_zero (w : Fin n → ℤ) : negCoordSum w 0 = 0 := by
  simp [negCoordSum]

@[simp]
theorem posCoordSum_add (w : Fin n → ℤ) (x y : Fin n → ℕ) :
    posCoordSum w (x + y) = posCoordSum w x + posCoordSum w y := by
  simp [posCoordSum, Finset.sum_add_distrib]

@[simp]
theorem negCoordSum_add (w : Fin n → ℤ) (x y : Fin n → ℕ) :
    negCoordSum w (x + y) = negCoordSum w x + negCoordSum w y := by
  simp [negCoordSum, Finset.sum_add_distrib]

/-- Positive-weight coordinate sum vanishes on `Fin 0`. -/
theorem posCoordSum_fin_zero (w : Fin 0 → ℤ) (x : Fin 0 → ℕ) : posCoordSum w x = 0 := by
  simp [posCoordSum]

/-- Negative-weight coordinate sum vanishes on `Fin 0`. -/
theorem negCoordSum_fin_zero (w : Fin 0 → ℤ) (x : Fin 0 → ℕ) : negCoordSum w x = 0 := by
  simp [negCoordSum]

/-- Splitting `posCoordSum` along `Fin.cons`. -/
theorem posCoordSum_cons {m : ℕ} (w : Fin (m + 1) → ℤ) (v : ℕ) (u : Fin m → ℕ) :
    posCoordSum w (Fin.cons v u) =
      (if 0 < w 0 then v else 0) + posCoordSum (fun i ↦ w i.succ) u := by
  simp only [posCoordSum, Finset.sum_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- Splitting `negCoordSum` along `Fin.cons`. -/
theorem negCoordSum_cons {m : ℕ} (w : Fin (m + 1) → ℤ) (v : ℕ) (u : Fin m → ℕ) :
    negCoordSum w (Fin.cons v u) =
      (if w 0 < 0 then v else 0) + negCoordSum (fun i ↦ w i.succ) u := by
  simp only [negCoordSum, Finset.sum_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- When every weight is nonzero, the total `L^1`-norm splits into positive and negative
coordinate sums. -/
theorem sum_eq_posCoordSum_add_negCoordSum {w : Fin n → ℤ} (hwnz : ∀ i : Fin n, w i ≠ 0)
    (x : Fin n → ℕ) :
    (∑ i : Fin n, x i) = posCoordSum w x + negCoordSum w x := by
  rw [posCoordSum, negCoordSum]
  have hpart := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ 0 < w i) x).symm
  rw [hpart]
  congr 1
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have := hwnz i
  omega

theorem posCoordSum_incAt_of_pos {w : Fin n → ℤ} (x : Fin n → ℕ) {i : Fin n} (hw : 0 < w i) :
    posCoordSum w (incAt x i) = posCoordSum w x + 1 := by
  simp only [incAt, posCoordSum_add]
  congr 1
  simp only [posCoordSum]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    simp [hw] at hi

theorem posCoordSum_incAt_of_nonpos {w : Fin n → ℤ} (x : Fin n → ℕ) {i : Fin n} (hw : w i ≤ 0) :
    posCoordSum w (incAt x i) = posCoordSum w x := by
  simp only [incAt, posCoordSum_add]
  have h0 : posCoordSum w (Pi.single i 1) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjw : 0 < w j := (Finset.mem_filter.mp hj).2
    have hji : j ≠ i := fun h ↦ by subst h; omega
    simp [Pi.single_eq_of_ne hji]
  omega

theorem negCoordSum_incAt_of_neg {w : Fin n → ℤ} (x : Fin n → ℕ) {i : Fin n} (hw : w i < 0) :
    negCoordSum w (incAt x i) = negCoordSum w x + 1 := by
  simp only [incAt, negCoordSum_add]
  congr 1
  simp only [negCoordSum]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · intro hi
    simp [hw] at hi

theorem negCoordSum_incAt_of_nonneg {w : Fin n → ℤ} (x : Fin n → ℕ) {i : Fin n} (hw : 0 ≤ w i) :
    negCoordSum w (incAt x i) = negCoordSum w x := by
  simp only [incAt, negCoordSum_add]
  have h0 : negCoordSum w (Pi.single i 1) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjw : w j < 0 := (Finset.mem_filter.mp hj).2
    have hji : j ≠ i := fun h ↦ by subst h; omega
    simp [Pi.single_eq_of_ne hji]
  omega

theorem posCoordSum_splitWeights {a : Fin l → ℕ} {b : Fin k → ℕ}
    (ha : ∀ i, 0 < a i) (x : Fin l → ℕ) (y : Fin k → ℕ) :
    posCoordSum (splitWeights a b) (splitVec x y) = ∑ i : Fin l, x i := by
  simp only [posCoordSum, Finset.sum_filter, Fin.sum_univ_add, splitWeights_castAdd,
    splitWeights_natAdd, splitVec_castAdd, splitVec_natAdd]
  have hleft : (∑ i : Fin l, if (0 : ℤ) < (a i : ℤ) then x i else 0) = ∑ i : Fin l, x i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpos : (0 : ℤ) < (a i : ℤ) := Nat.cast_pos.mpr (ha i)
    exact ite_eq_left_iff.mpr fun h ↦ absurd hpos h
  have hright : (∑ j : Fin k, if (0 : ℤ) < -(b j : ℤ) then y j else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hneg : ¬((0 : ℤ) < -(b j : ℤ)) := by omega
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hneg
  rw [hleft, hright, add_zero]

theorem negCoordSum_splitWeights {a : Fin l → ℕ} {b : Fin k → ℕ}
    (hb : ∀ j, 0 < b j) (x : Fin l → ℕ) (y : Fin k → ℕ) :
    negCoordSum (splitWeights a b) (splitVec x y) = ∑ j : Fin k, y j := by
  simp only [negCoordSum, Finset.sum_filter, Fin.sum_univ_add, splitWeights_castAdd,
    splitWeights_natAdd, splitVec_castAdd, splitVec_natAdd]
  have hleft : (∑ i : Fin l, if (a i : ℤ) < 0 then x i else 0) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hnonneg : ¬((a i : ℤ) < 0) := by omega
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hnonneg
  have hright : (∑ j : Fin k, if -(b j : ℤ) < 0 then y j else 0) = ∑ j : Fin k, y j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpos : -(b j : ℤ) < 0 := by have := hb j; omega
    exact ite_eq_left_iff.mpr fun h ↦ absurd hpos h
  rw [hleft, hright, zero_add]

/-- A proposal `p` for Equation (3), characterized by `-max(b) ≤ d(p) ≤ max(a)`
(`main.tex:219-221`). -/
def IsProposal (w : Fin n → ℤ) (p : Fin n → ℕ) : Prop :=
  -(maxNegWeight w : ℤ) ≤ defect w p ∧ defect w p ≤ (maxPosWeight w : ℤ)

/-- An irreducible (minimal) proposal is a proposal not dominating any nonzero solution
(`main.tex:228-230`). -/
def IsIrreducibleProposal (w : Fin n → ℤ) (p : Fin n → ℕ) : Prop :=
  IsProposal w p ∧ ∀ s, IsNonzeroSolution w s → ¬(s ≤ p)

theorem isProposal_iff (w : Fin n → ℤ) (p : Fin n → ℕ) :
    IsProposal w p ↔ -(maxNegWeight w : ℤ) ≤ defect w p ∧ defect w p ≤ (maxPosWeight w : ℤ) := by
  rfl

theorem isIrreducibleProposal_iff (w : Fin n → ℤ) (p : Fin n → ℕ) :
    IsIrreducibleProposal w p ↔ IsProposal w p ∧ ∀ s, IsNonzeroSolution w s → ¬(s ≤ p) := by
  rfl

theorem isProposal_zero (w : Fin n → ℤ) : IsProposal w 0 := by
  simp [IsProposal]

theorem isProposal_single (w : Fin n → ℤ) (i : Fin n) :
    IsProposal w (Pi.single i 1) := by
  refine ⟨?_, ?_⟩
  · simpa [defect_single] using neg_maxNegWeight_le_weight w i
  · simpa [defect_single] using weight_le_maxPosWeight w i

theorem isWeightSolution_iff_isProposal_and_defect_zero (w : Fin n → ℤ) (p : Fin n → ℕ) :
    IsWeightSolution w p ↔ IsProposal w p ∧ defect w p = 0 := by
  constructor
  · intro h
    rw [IsWeightSolution] at h
    refine ⟨⟨?_, ?_⟩, h⟩ <;> omega
  · exact And.right

end WeightsAndProposals

end Papers.arxiv_2104_05200
