module

/- Source paper attribution (adapted work):
   Adapted from: Guoce Xin and Yingrui Zhang, "The q,t-symmetry of the generalized q,t-Catalan
   number C_{(k_1,k_2,k_3)}(q,t) and C_{(k,k,k,k)}(q,t)", arXiv:2104.04338 (v2),
   https://arxiv.org/abs/2104.04338. Copyright (c) 2021-2022 Guoce Xin and Yingrui Zhang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors is implied.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Rat.Floor

import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Generalized $\vec{k}$-Dyck Paths, Area and Bounce Statistics, and $q,t$-Catalan Polynomials

This module formalizes the combinatorial carriers, path statistics, and generalized $q,t$-Catalan
polynomials studied by Xin and Zhang (`arXiv:2104.04338v2`):

- **$\vec{k}$-Dyck paths (`Papers.arxiv_2104_04338.KDyckPath`)**: Alternating red up-steps
  `(1, k i)` and `blueSteps i` blue down-steps `(1, -1)` staying on or above `y = 0` and returning
  to `y = 0`, with constructive `Fintype`, bottom path `KDyckPath.bottom`, and injective lattice
  step-word realization `KDyckPath.toSteps` validated by `KDyckStep.runHeight?`.
- **Red ranks and area (`KDyckPath.redRank`, `KDyckPath.area`)**: Starting lattice heights $r_m(D)$
  and $\mathrm{area}(D) = \sum_{m=0}^{n-1} r_m(D)$.
- **Combinatorial $\vec{k}$-bounce (`bounceAux`, `KDyckPath.bounce`)**: Capacity-depletion bounce
  recurrence on sorted blue-column indices `KDyckPath.blueCols` for all $n$ and $\vec{k}$, with
  prefix-capacity invariant `IsBounceState` and boundary laws.
- **Generalized $q,t$-Catalan polynomials (`qtCatalanVec`, `qtCatalanUnif`, `qtCatalanPartition`)**:
  Generating sums $C_{\vec{k}}(q, t)$, $C_{k^n}(q, t)$, $C_\lambda(q, t)$, universal polynomial
  `qtCatalanVecPoly`, and symmetry transfer `qtCatalanVec_symm_of_poly`.
- **Length-$3$ and length-$4$ parameterizations and formulas**: Equivalences `redRankEquiv3`,
  `blueStepsEquiv3`, `blueStepsEquiv4`, closed-form area identities, and proved rational-ceiling
  bounce formulas `bounce3RedRankFormula` and `bounce3BlueStepsFormula`.

## Main declarations

- `Papers.arxiv_2104_04338.KDyckPath`, `Papers.arxiv_2104_04338.KDyckPath.bottom`,
  `Papers.arxiv_2104_04338.KDyckStep`, `Papers.arxiv_2104_04338.KDyckPath.toSteps`,
  `Papers.arxiv_2104_04338.KDyckPath.redRank`, `Papers.arxiv_2104_04338.KDyckPath.area`
- `Papers.arxiv_2104_04338.KDyckPath.blueCols`, `Papers.arxiv_2104_04338.bounceAux`,
  `Papers.arxiv_2104_04338.IsBounceState`, `Papers.arxiv_2104_04338.KDyckPath.bounce`
- `Papers.arxiv_2104_04338.qtCatalanVec`, `Papers.arxiv_2104_04338.qtCatalanUnif`,
  `Papers.arxiv_2104_04338.qtCatalanPartition`, `Papers.arxiv_2104_04338.qtCatalanVecPoly`,
  `Papers.arxiv_2104_04338.qtCatalanVec_symm_of_poly`
- `Papers.arxiv_2104_04338.redRankEquiv3`, `Papers.arxiv_2104_04338.blueStepsEquiv3`,
  `Papers.arxiv_2104_04338.blueStepsEquiv4`, `Papers.arxiv_2104_04338.bounce3RedRankFormula`,
  `Papers.arxiv_2104_04338.bounce3BlueStepsFormula`,
  `Papers.arxiv_2104_04338.area_three_eq_redRank`,
  `Papers.arxiv_2104_04338.area_three_eq_blueSteps`,
  `Papers.arxiv_2104_04338.area_four_eq`, `Papers.arxiv_2104_04338.bounce_three_eq_redRank`,
  `Papers.arxiv_2104_04338.bounce_three_eq_blueSteps`

## Source correspondence

Source preprint: Guoce Xin and Yingrui Zhang, `arXiv:2104.04338v2` (`Qtsym34K2.tex`), Section 1
(pp. 1--3), Section 2.1 (p. 3), Section 3 (p. 5), and Section 4 (p. 11).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2104_04338

/-! ### $\vec{k}$-Dyck Paths and Finite Enumeration -/

/-- A $\vec{k}$-Dyck path for `k : Fin n → ℕ`: alternating red up-steps `(1, k i)` and `blueSteps i`
blue down-steps `(1, -1)` staying on or above `y = 0` at every prefix and returning to `y = 0`. -/
@[ext]
structure KDyckPath {n : ℕ} (k : Fin n → ℕ) where
  /-- Number of blue down-steps `(1, -1)` immediately following the `i`-th red up-step
  `(1, k i)`. -/
  blueSteps : Fin n → ℕ
  /-- Prefix nonnegativity: after each run of blue steps, the path stays on or above `y = 0`. -/
  prefix_le : ∀ m : Fin n, (∑ i ∈ Finset.Iic m, blueSteps i) ≤ ∑ i ∈ Finset.Iic m, k i
  /-- Total balance: the path returns to height `0` at the end. -/
  sum_eq : (∑ i, blueSteps i) = ∑ i, k i
  deriving DecidableEq

/-- Every run of blue down-steps in a $\vec{k}$-Dyck path has length at most `∑ j, k j`. -/
theorem KDyckPath.blueSteps_le_sum {n : ℕ} {k : Fin n → ℕ} (D : KDyckPath k) (i : Fin n) :
    D.blueSteps i ≤ ∑ j, k j :=
  (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq D.sum_eq

/-- Equivalence between `KDyckPath k` and bounded functions `Fin n → Fin ((∑ j, k j) + 1)`
satisfying the prefix and total-balance conditions. -/
def KDyckPath.equivBoundedFn {n : ℕ} (k : Fin n → ℕ) :
    KDyckPath k ≃
      { f : Fin n → Fin ((∑ j, k j) + 1) //
        (∀ m : Fin n, (∑ i ∈ Finset.Iic m, (f i : ℕ)) ≤ ∑ i ∈ Finset.Iic m, k i) ∧
          (∑ i, (f i : ℕ)) = ∑ i, k i } where
  toFun D := ⟨fun i ↦ ⟨D.blueSteps i, Nat.lt_succ_of_le (D.blueSteps_le_sum i)⟩,
    ⟨D.prefix_le, D.sum_eq⟩⟩
  invFun f := ⟨fun i ↦ (f.1 i : ℕ), f.2.1, f.2.2⟩
  left_inv _ := by ext; rfl
  right_inv _ := by ext; rfl

/-- Constructive finite enumeration of $\vec{k}$-Dyck paths via bounded step-count vectors. -/
instance KDyckPath.instFintype {n : ℕ} (k : Fin n → ℕ) : Fintype (KDyckPath k) :=
  Fintype.ofEquiv _ (KDyckPath.equivBoundedFn k).symm

/-- The bottom $\vec{k}$-Dyck path, in which each red up-step `(1, k i)` is immediately followed
by `k i` blue down-steps back to height `0`. -/
def KDyckPath.bottom {n : ℕ} (k : Fin n → ℕ) : KDyckPath k := ⟨k, fun _ ↦ le_rfl, rfl⟩
/-- Explicit constructor equation for `KDyckPath.bottom`. -/
theorem KDyckPath.bottom_def {n : ℕ} (k : Fin n → ℕ) :
    KDyckPath.bottom k = ⟨k, fun _ ↦ le_rfl, rfl⟩ := rfl
/-- The blue-step vector of `KDyckPath.bottom k` equals `k`. -/
@[simp, grind =] theorem KDyckPath.bottom_blueSteps {n : ℕ} (k : Fin n → ℕ) :
    (KDyckPath.bottom k).blueSteps = k := rfl
/-- `KDyckPath k` is inhabited by `KDyckPath.bottom k`. -/
instance KDyckPath.instInhabited {n : ℕ} (k : Fin n → ℕ) : Inhabited (KDyckPath k) :=
  ⟨KDyckPath.bottom k⟩

/-! ### Red Ranks and the Area Statistic -/

/-- The red rank $r_m(D)$ of the $m$-th red up-step of a $\vec{k}$-Dyck path. -/
def KDyckPath.redRank {n : ℕ} {k : Fin n → ℕ} (D : KDyckPath k) (m : Fin n) : ℕ :=
  (∑ i ∈ Finset.Iio m, k i) - ∑ i ∈ Finset.Iio m, D.blueSteps i
/-- Definitional formula for `KDyckPath.redRank`. -/
theorem KDyckPath.redRank_def {n : ℕ} {k : Fin n → ℕ} (D : KDyckPath k) (m : Fin n) :
    D.redRank m = (∑ i ∈ Finset.Iio m, k i) - ∑ i ∈ Finset.Iio m, D.blueSteps i := rfl
/-- Before step `m`, cumulative blue down-steps do not exceed cumulative red up-step height. -/
theorem KDyckPath.sum_Iio_blueSteps_le {n : ℕ} {k : Fin n → ℕ} (D : KDyckPath k) (m : Fin n) :
    (∑ i ∈ Finset.Iio m, D.blueSteps i) ≤ ∑ i ∈ Finset.Iio m, k i := by
  rcases Nat.eq_zero_or_pos m.1 with hm | hm
  · have hEmpty : Finset.Iio m = ∅ := by
      ext i; simp only [Finset.mem_Iio, Fin.lt_def, hm, Finset.notMem_empty, iff_false]
      exact Nat.not_lt_zero i.1
    simp [hEmpty]
  · let prev : Fin n := ⟨m.1 - 1, by omega⟩
    have hEq : Finset.Iio m = Finset.Iic prev := by
      ext i; simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def, prev]; omega
    exact hEq ▸ D.prefix_le prev
/-- Integer cast of `KDyckPath.redRank` as an exact difference of prefix sums without truncation. -/
theorem KDyckPath.coe_redRank {n : ℕ} {k : Fin n → ℕ} (D : KDyckPath k) (m : Fin n) :
    (D.redRank m : ℤ) =
      (∑ i ∈ Finset.Iio m, (k i : ℤ)) - ∑ i ∈ Finset.Iio m, (D.blueSteps i : ℤ) := by
  rw [KDyckPath.redRank, Nat.cast_sub (D.sum_Iio_blueSteps_le m), Nat.cast_sum, Nat.cast_sum]
/-- The initial red rank `D.redRank 0` is `0`. -/
@[simp, grind =] theorem KDyckPath.redRank_zero {n : ℕ} [NeZero n] {k : Fin n → ℕ}
    (D : KDyckPath k) : D.redRank 0 = 0 := by
  have hEmpty : Finset.Iio (0 : Fin n) = ∅ := by ext i; simp
  simp [KDyckPath.redRank, hEmpty]
/-- The initial red rank at index `⟨0, hn⟩` is `0`. -/
theorem KDyckPath.redRank_mk_zero {n : ℕ} {k : Fin n → ℕ} (D : KDyckPath k) (hn : 0 < n) :
    D.redRank ⟨0, hn⟩ = 0 := by
  have hEmpty : Finset.Iio (⟨0, hn⟩ : Fin n) = ∅ := by ext i; simp [Fin.lt_def]
  simp [KDyckPath.redRank, hEmpty]
private lemma finset_Iio_succ_eq_insert {n m : ℕ} (hm : m + 1 < n) :
    Finset.Iio (⟨m + 1, hm⟩ : Fin n) =
      insert (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin n) (Finset.Iio ⟨m, Nat.lt_of_succ_lt hm⟩) := by
  ext i; simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff]; omega
private lemma finset_Iio_succ_eq_Iic {n m : ℕ} (hm : m + 1 < n) :
    Finset.Iio (⟨m + 1, hm⟩ : Fin n) = Finset.Iic ⟨m, Nat.lt_of_succ_lt hm⟩ := by
  ext i; simp only [Finset.mem_Iio, Finset.mem_Iic, Fin.lt_def, Fin.le_def]; omega
/-- Step recurrence relating `D.redRank ⟨m + 1, hm⟩` and `D.redRank ⟨m, _⟩`. -/
theorem KDyckPath.redRank_succ {n m : ℕ} {k : Fin n → ℕ} (D : KDyckPath k) (hm : m + 1 < n) :
    D.redRank ⟨m + 1, hm⟩ + D.blueSteps ⟨m, Nat.lt_of_succ_lt hm⟩ =
      D.redRank ⟨m, Nat.lt_of_succ_lt hm⟩ + k ⟨m, Nat.lt_of_succ_lt hm⟩ := by
  have hpre := D.prefix_le ⟨m, Nat.lt_of_succ_lt hm⟩
  rw [← finset_Iio_succ_eq_Iic hm, finset_Iio_succ_eq_insert hm] at hpre
  have hnotmem : (⟨m, Nat.lt_of_succ_lt hm⟩ : Fin n) ∉ Finset.Iio ⟨m, Nat.lt_of_succ_lt hm⟩ := by
    simp
  rw [Finset.sum_insert hnotmem, Finset.sum_insert hnotmem] at hpre
  have hle := D.sum_Iio_blueSteps_le ⟨m, Nat.lt_of_succ_lt hm⟩
  rw [KDyckPath.redRank, KDyckPath.redRank, finset_Iio_succ_eq_insert hm,
    Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]; omega
/-- Each run of blue down-steps at `m` (with `m + 1 < n`) is at most `D.redRank + k`. -/
theorem KDyckPath.blueSteps_le_redRank_add {n m : ℕ} {k : Fin n → ℕ} (D : KDyckPath k)
    (hm : m + 1 < n) : D.blueSteps ⟨m, Nat.lt_of_succ_lt hm⟩ ≤
      D.redRank ⟨m, Nat.lt_of_succ_lt hm⟩ + k ⟨m, Nat.lt_of_succ_lt hm⟩ := by
  have h := D.redRank_succ hm; omega

/-- At the final column `n - 1`, `D.blueSteps` equals `D.redRank + k`. -/
theorem KDyckPath.blueSteps_last_eq {n : ℕ} {k : Fin n → ℕ} (D : KDyckPath k) (hn : n - 1 < n) :
    D.blueSteps ⟨n - 1, hn⟩ = D.redRank ⟨n - 1, hn⟩ + k ⟨n - 1, hn⟩ := by
  have huniv : (Finset.univ : Finset (Fin n)) = insert ⟨n - 1, hn⟩ (Finset.Iio ⟨n - 1, hn⟩) := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_Iio, Fin.ext_iff, Fin.lt_def,
      true_iff]; omega
  have hnotmem : (⟨n - 1, hn⟩ : Fin n) ∉ Finset.Iio ⟨n - 1, hn⟩ := by simp
  have hsum := D.sum_eq; rw [huniv, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem] at hsum
  have hle := D.sum_Iio_blueSteps_le ⟨n - 1, hn⟩; rw [KDyckPath.redRank]; omega

/-- The area statistic $\mathrm{area}(D) = \sum_{i=0}^{n-1} r_i(D)$ of a $\vec{k}$-Dyck path. -/
def KDyckPath.area {n : ℕ} {k : Fin n → ℕ} (D : KDyckPath k) : ℕ := ∑ i : Fin n, D.redRank i
/-- Definitional formula for `KDyckPath.area`. -/
theorem KDyckPath.area_def {n : ℕ} {k : Fin n → ℕ} (D : KDyckPath k) :
    D.area = ∑ i : Fin n, D.redRank i := rfl
/-- Every red rank of `KDyckPath.bottom k` is `0`. -/
@[simp, grind =] theorem KDyckPath.redRank_bottom {n : ℕ} (k : Fin n → ℕ) (m : Fin n) :
    (KDyckPath.bottom k).redRank m = 0 := by simp [KDyckPath.redRank]
/-- The area of `KDyckPath.bottom k` is `0`. -/
@[simp, grind =] theorem KDyckPath.area_bottom {n : ℕ} (k : Fin n → ℕ) :
    (KDyckPath.bottom k).area = 0 := by simp [KDyckPath.area]

/-! ### Lattice Step-Word Realization -/

/-- Elementary lattice step of a $\vec{k}$-Dyck path: red `up h` or blue `down`. -/
inductive KDyckStep : Type
  /-- Red up-step `(1, h)` increasing lattice height by `h`. -/
  | up (h : ℕ)
  /-- Blue down-step `(1, -1)` decreasing lattice height by `1`. -/
  | down
  deriving DecidableEq, Repr

/-- Partial transition of the nonnegative lattice height `y` under a single `KDyckStep`. -/
def KDyckStep.nextHeight? (y : ℕ) : KDyckStep → Option ℕ
  | .up h => some (y + h)
  | .down => match y with | 0 => none | y' + 1 => some y'
/-- Height transition of a red up-step `up h` from height `y`. -/
@[simp, grind =] theorem KDyckStep.nextHeight?_up (y h : ℕ) :
    KDyckStep.nextHeight? y (.up h) = some (y + h) := rfl
/-- A blue down-step from height `0` returns `none`. -/
@[simp, grind =] theorem KDyckStep.nextHeight?_down_zero :
    KDyckStep.nextHeight? 0 .down = none := rfl
/-- A blue down-step from height `y + 1` transitions to `some y`. -/
@[simp, grind =] theorem KDyckStep.nextHeight?_down_succ (y : ℕ) :
    KDyckStep.nextHeight? (y + 1) .down = some y := rfl

/-- Validated execution of a list of lattice steps starting from height `y : ℕ`. -/
def KDyckStep.runHeight? (y : ℕ) : List KDyckStep → Option ℕ
  | [] => some y
  | s :: rest => match s.nextHeight? y with | none => none | some y' => KDyckStep.runHeight? y' rest
/-- Executing the empty step word from height `y` returns `some y`. -/
@[simp, grind =] theorem KDyckStep.runHeight?_nil (y : ℕ) :
    KDyckStep.runHeight? y [] = some y := rfl
/-- Monadic step-unfolding of `KDyckStep.runHeight?` on `s :: rest`. -/
@[simp, grind =] theorem KDyckStep.runHeight?_cons (y : ℕ) (s : KDyckStep) (rest : List KDyckStep) :
    KDyckStep.runHeight? y (s :: rest) =
      (s.nextHeight? y).bind (fun y' ↦ KDyckStep.runHeight? y' rest) := by
  rw [runHeight?]; cases s.nextHeight? y <;> rfl
/-- Concatenation law for `KDyckStep.runHeight?`. -/
theorem KDyckStep.runHeight?_append (y : ℕ) (l₁ l₂ : List KDyckStep) :
    KDyckStep.runHeight? y (l₁ ++ l₂) =
      (KDyckStep.runHeight? y l₁).bind (fun y' ↦ KDyckStep.runHeight? y' l₂) := by
  induction l₁ generalizing y with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.cons_append, runHeight?_cons]
    cases s.nextHeight? y with | none => rfl | some y' => exact ih y'

private lemma runHeight?_replicate_down {y b : ℕ} (hb : b ≤ y) :
    KDyckStep.runHeight? y (List.replicate b .down) = some (y - b) := by
  induction b generalizing y with
  | zero => simp
  | succ b ih =>
    obtain ⟨y', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : y ≠ 0)
    simp only [List.replicate_succ, KDyckStep.runHeight?_cons, KDyckStep.nextHeight?_down_succ,
      Option.bind_some]
    rw [ih (by omega)]; congr 1; omega

/-- Sequence of red up-step heights occurring in a step word. -/
def KDyckStep.upHeights : List KDyckStep → List ℕ
  | [] => []
  | .up h :: rest => h :: KDyckStep.upHeights rest
  | .down :: rest => KDyckStep.upHeights rest
/-- The empty step word has no red up-steps. -/
@[simp, grind =] theorem KDyckStep.upHeights_nil : KDyckStep.upHeights [] = [] := rfl
/-- `KDyckStep.upHeights` records the height `h` of a leading `up h` step. -/
@[simp, grind =] theorem KDyckStep.upHeights_cons_up (h : ℕ) (rest : List KDyckStep) :
    KDyckStep.upHeights (.up h :: rest) = h :: KDyckStep.upHeights rest := rfl
/-- `KDyckStep.upHeights` skips a leading `down` step. -/
@[simp, grind =] theorem KDyckStep.upHeights_cons_down (rest : List KDyckStep) :
    KDyckStep.upHeights (.down :: rest) = KDyckStep.upHeights rest := rfl
/-- `KDyckStep.upHeights` distributes over list concatenation. -/
theorem KDyckStep.upHeights_append (l₁ l₂ : List KDyckStep) :
    KDyckStep.upHeights (l₁ ++ l₂) = KDyckStep.upHeights l₁ ++ KDyckStep.upHeights l₂ := by
  induction l₁ with | nil => rfl | cons s rest ih => cases s <;> simp [ih]

private lemma upHeights_replicate_down (b : ℕ) :
    KDyckStep.upHeights (List.replicate b .down) = [] := by
  induction b with | zero => rfl | succ b ih => simp [List.replicate_succ, ih]

/-- Explicit lattice step-word representation of a $\vec{k}$-Dyck path `D`. -/
def KDyckPath.toSteps {n : ℕ} {k : Fin n → ℕ} (D : KDyckPath k) : List KDyckStep :=
  (List.finRange n).flatMap (fun i ↦ KDyckStep.up (k i) :: List.replicate (D.blueSteps i) .down)
/-- Definitional formula for `KDyckPath.toSteps`. -/
theorem KDyckPath.toSteps_def {n : ℕ} {k : Fin n → ℕ} (D : KDyckPath k) :
    D.toSteps = (List.finRange n).flatMap
      (fun i ↦ KDyckStep.up (k i) :: List.replicate (D.blueSteps i) .down) := rfl

private lemma runHeight?_take_toSteps {n : ℕ} {k : Fin n → ℕ} (D : KDyckPath k) :
    ∀ m : ℕ, (hm : m < n) →
      KDyckStep.runHeight? 0 (((List.finRange n).take m).flatMap
        (fun i ↦ KDyckStep.up (k i) :: List.replicate (D.blueSteps i) .down)) =
        some (D.redRank ⟨m, hm⟩)
  | 0, hm => by simp [D.redRank_mk_zero hm]
  | m + 1, hm => by
    have hm' : m < n := Nat.lt_of_succ_lt hm
    have htake : (List.finRange n).take (m + 1) = (List.finRange n).take m ++ [⟨m, hm'⟩] := by
      rw [List.take_add_one]; simp [hm']
    rw [htake, List.flatMap_append, KDyckStep.runHeight?_append, runHeight?_take_toSteps D m hm']
    simp only [Option.bind_some, List.flatMap_singleton, KDyckStep.runHeight?_cons,
      KDyckStep.nextHeight?_up]
    rw [runHeight?_replicate_down (D.blueSteps_le_redRank_add hm)]
    have hrec := D.redRank_succ hm; congr 1; omega

/-- Executing `D.toSteps` from height `0` stays nonnegative and terminates at height `0`. -/
theorem KDyckPath.runHeight?_toSteps {n : ℕ} {k : Fin n → ℕ} (D : KDyckPath k) :
    KDyckStep.runHeight? 0 D.toSteps = some 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [KDyckPath.toSteps]
  · have hn1 : n - 1 < n := Nat.sub_lt hn Nat.one_pos
    have htake := List.take_add_one (l := List.finRange n) (i := n - 1)
    have hn_eq : n - 1 + 1 = n := by omega
    rw [hn_eq, List.take_of_length_le (by simp)] at htake
    have hsplit : List.finRange n = (List.finRange n).take (n - 1) ++ [⟨n - 1, hn1⟩] := by
      simpa [hn1] using htake
    rw [KDyckPath.toSteps, hsplit, List.flatMap_append, KDyckStep.runHeight?_append,
      runHeight?_take_toSteps D (n - 1) hn1]
    simp only [Option.bind_some, List.flatMap_singleton, KDyckStep.runHeight?_cons,
      KDyckStep.nextHeight?_up]
    have hlast := D.blueSteps_last_eq hn1
    rw [runHeight?_replicate_down (by omega)]; congr 1; omega

/-- The sequence of red up-step heights of `D.toSteps` recovers `List.ofFn k`. -/
theorem KDyckPath.upHeights_toSteps {n : ℕ} {k : Fin n → ℕ} (D : KDyckPath k) :
    KDyckStep.upHeights D.toSteps = List.ofFn k := by
  have haux : ∀ l : List (Fin n),
      KDyckStep.upHeights
        (l.flatMap (fun i ↦ KDyckStep.up (k i) :: List.replicate (D.blueSteps i) .down)) =
        l.map k := fun l ↦ by
    induction l with
    | nil => rfl
    | cons i rest ih =>
      simp [List.flatMap_cons, KDyckStep.upHeights_append, upHeights_replicate_down, ih]
  rw [KDyckPath.toSteps, haux, List.ofFn_eq_map]

private lemma replicate_down_append_inj {b₁ b₂ : ℕ} {t₁ t₂ : List KDyckStep}
    (ht₁ : t₁.head? ≠ some .down) (ht₂ : t₂.head? ≠ some .down)
    (h : List.replicate b₁ KDyckStep.down ++ t₁ = List.replicate b₂ KDyckStep.down ++ t₂) :
    b₁ = b₂ ∧ t₁ = t₂ := by
  induction b₁ generalizing b₂ with
  | zero =>
    rcases b₂ with _ | b₂
    · exact ⟨rfl, by simpa using h⟩
    · simp only [List.replicate_zero, List.nil_append, List.replicate_succ, List.cons_append] at h
      exact absurd (h ▸ rfl) ht₁
  | succ b₁ ih =>
    rcases b₂ with _ | b₂
    · simp only [List.replicate_succ, List.cons_append, List.replicate_zero, List.nil_append] at h
      exact absurd (h.symm ▸ rfl) ht₂
    · simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      exact ⟨congrArg Nat.succ (ih h).1, (ih h).2⟩

private lemma flatMap_up_replicate_down_inj {α : Type*} (f g₁ g₂ : α → ℕ) :
    ∀ l : List α, l.flatMap (fun i ↦ KDyckStep.up (f i) :: List.replicate (g₁ i) .down) =
      l.flatMap (fun i ↦ KDyckStep.up (f i) :: List.replicate (g₂ i) .down) → ∀ i ∈ l, g₁ i = g₂ i
  | [], _, _, hi => absurd hi List.not_mem_nil
  | _ :: rest, h, i, hi => by
    simp only [List.flatMap_cons, List.cons_append, List.cons.injEq, true_and] at h
    have hhead (g : α → ℕ) :
        (rest.flatMap (fun j ↦ KDyckStep.up (f j) :: List.replicate (g j) .down)).head? ≠
          some .down := by cases rest <;> simp
    obtain ⟨ha, hrest⟩ := replicate_down_append_inj (hhead g₁) (hhead g₂) h
    rcases List.mem_cons.mp hi with rfl | hmem
    · exact ha
    · exact flatMap_up_replicate_down_inj f g₁ g₂ rest hrest i hmem

/-- A $\vec{k}$-Dyck path is uniquely determined by its lattice step word `D.toSteps`. -/
theorem KDyckPath.toSteps_injective {n : ℕ} {k : Fin n → ℕ} :
    Function.Injective (@KDyckPath.toSteps n k) := fun D₁ D₂ h ↦
  KDyckPath.ext <| funext fun i ↦ flatMap_up_replicate_down_inj k D₁.blueSteps D₂.blueSteps
    (List.finRange n) h i (List.mem_finRange i)

/-! ### Combinatorial $\vec{k}$-Bounce Statistic and Prefix-Capacity Invariant -/

/-- Nondecreasing list of column indices of all blue down-steps of `D`. -/
def KDyckPath.blueCols {n : ℕ} {k : Fin n → ℕ} (D : KDyckPath k) : List (Fin n) :=
  (List.finRange n).flatMap (fun i ↦ List.replicate (D.blueSteps i) i)
/-- Definitional formula for `KDyckPath.blueCols`. -/
theorem KDyckPath.blueCols_def {n : ℕ} {k : Fin n → ℕ} (D : KDyckPath k) :
    D.blueCols = (List.finRange n).flatMap (fun i ↦ List.replicate (D.blueSteps i) i) := rfl

/-- Xin--Zhang capacity-depletion recurrence computing the $\vec{k}$-bounce contribution from a
remaining red-capacity vector `u : Fin n → ℕ` and remaining sorted blue-column list. -/
def bounceAux {n : ℕ} (u : Fin n → ℕ) : List (Fin n) → ℕ
  | [] => 0
  | i :: rest =>
    let active := Finset.univ.filter (fun j : Fin n ↦ j ≤ i ∧ 0 < u j)
    let u' : Fin n → ℕ := fun j ↦ if j ≤ i ∧ 0 < u j then u j - 1 else u j
    if h : 0 < active.card then (n - 1 - i.1) + bounceAux u' ((i :: rest).drop active.card) else 0
termination_by l => l.length
decreasing_by rw [List.length_drop]; exact Nat.sub_lt (Nat.succ_pos _) h

/-- The combinatorial bounce statistic $\mathrm{bounce}(D)$ of a $\vec{k}$-Dyck path. -/
def KDyckPath.bounce {n : ℕ} {k : Fin n → ℕ} (D : KDyckPath k) : ℕ := bounceAux k D.blueCols
/-- Definitional formula for `KDyckPath.bounce`. -/
theorem KDyckPath.bounce_def {n : ℕ} {k : Fin n → ℕ} (D : KDyckPath k) :
    D.bounce = bounceAux k D.blueCols := rfl
/-- Base case `bounceAux u [] = 0`. -/
@[simp, grind =] theorem bounceAux_nil {n : ℕ} (u : Fin n → ℕ) : bounceAux u [] = 0 := by
  rw [bounceAux.eq_1]

/-- Single-step unfolding of `bounceAux` when at least one active red capacity is available. -/
theorem bounceAux_cons_of_pos {n : ℕ} (u : Fin n → ℕ) (i : Fin n) (rest : List (Fin n))
    (h : 0 < (Finset.univ.filter (fun j : Fin n ↦ j ≤ i ∧ 0 < u j)).card) :
    bounceAux u (i :: rest) = (n - 1 - i.1) +
      bounceAux (fun j ↦ if j ≤ i ∧ 0 < u j then u j - 1 else u j)
        ((i :: rest).drop (Finset.univ.filter (fun j : Fin n ↦ j ≤ i ∧ 0 < u j)).card) := by
  rw [bounceAux.eq_2]; simp [h]

/-- Prefix-capacity state invariant for `(u, l)` during the $\vec{k}$-bounce recurrence. -/
def IsBounceState {n : ℕ} (u : Fin n → ℕ) (l : List (Fin n)) : Prop :=
  l.Pairwise (· ≤ ·) ∧ l.length = ∑ j : Fin n, u j ∧
    ∀ m : Fin n, l.countP (fun x ↦ decide (x ≤ m)) ≤ ∑ j ∈ Finset.Iic m, u j

/-- Unfolding characterization of `IsBounceState`. -/
@[simp, grind =] theorem isBounceState_iff {n : ℕ} (u : Fin n → ℕ) (l : List (Fin n)) :
    IsBounceState u l ↔ l.Pairwise (· ≤ ·) ∧ l.length = ∑ j : Fin n, u j ∧
      ∀ m : Fin n, l.countP (fun x ↦ decide (x ≤ m)) ≤ ∑ j ∈ Finset.Iic m, u j := Iff.rfl

private lemma pairwise_le_flatMap_replicate {n : ℕ} (b : Fin n → ℕ) :
    ∀ l : List (Fin n), l.Pairwise (· < ·) →
      (l.flatMap (fun i ↦ List.replicate (b i) i)).Pairwise (· ≤ ·)
  | [], _ => List.Pairwise.nil
  | i :: rest, h => by
    rw [List.pairwise_cons] at h; rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr le_rfl),
      pairwise_le_flatMap_replicate b rest h.2, fun x hx y hy ↦ ?_⟩
    obtain ⟨j, hj, hyj⟩ := List.mem_flatMap.mp hy
    exact (List.mem_replicate.mp hx).2 ▸ (List.mem_replicate.mp hyj).2 ▸ le_of_lt (h.1 j hj)

/-- Every $\vec{k}$-Dyck path initializes `(k, D.blueCols)` in a valid bounce state. -/
theorem KDyckPath.isBounceState_blueCols {n : ℕ} {k : Fin n → ℕ} (D : KDyckPath k) :
    IsBounceState k D.blueCols := by
  refine ⟨pairwise_le_flatMap_replicate D.blueSteps (List.finRange n) (List.pairwise_lt_finRange n),
    ?_, fun m ↦ ?_⟩
  · have hlen : D.blueCols.length = ((List.finRange n).map D.blueSteps).sum := by
      simp [KDyckPath.blueCols, List.length_flatMap]
    rw [hlen, ← Fin.sum_univ_def, D.sum_eq]
  · have hcount : ∀ l : List (Fin n),
        (l.flatMap (fun i ↦ List.replicate (D.blueSteps i) i)).countP (fun x ↦ decide (x ≤ m)) =
          (l.map (fun i ↦ if i ≤ m then D.blueSteps i else 0)).sum := fun l ↦ by
      induction l with
      | nil => simp
      | cons i rest ih =>
        rw [List.flatMap_cons, List.countP_append, ih, List.map_cons, List.sum_cons,
          List.countP_replicate]; simp
    rw [KDyckPath.blueCols, hcount (List.finRange n), ← Fin.sum_univ_def, ← Finset.sum_filter]
    have hfilter : Finset.univ.filter (fun i : Fin n ↦ i ≤ m) = Finset.Iic m := by ext i; simp
    exact hfilter ▸ D.prefix_le m

/-- At every nonempty step of a valid bounce state `(u, i :: rest)`, the active set of positive
capacities at or before column `i` is strictly nonempty. -/
theorem IsBounceState.card_active_pos {n : ℕ} {u : Fin n → ℕ} {i : Fin n} {rest : List (Fin n)}
    (h : IsBounceState u (i :: rest)) :
    0 < (Finset.univ.filter (fun j : Fin n ↦ j ≤ i ∧ 0 < u j)).card := by
  have h1 : 1 ≤ (i :: rest).countP (fun x ↦ decide (x ≤ i)) := by simp
  have hsum : 0 < ∑ j ∈ Finset.Iic i, u j := lt_of_lt_of_le Nat.one_pos (h1.trans (h.2.2 i))
  obtain ⟨j, hjIic, huj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.pos_iff_ne_zero.mp hsum)
  exact Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
    ⟨Finset.mem_univ j, Finset.mem_Iic.mp hjIic, Nat.pos_of_ne_zero huj⟩⟩

/-- At every nonempty step of a valid bounce state `(u, i :: rest)`, the number of active columns
does not exceed `(i :: rest).length`. -/
theorem IsBounceState.card_active_le_length {n : ℕ} {u : Fin n → ℕ} {i : Fin n}
    {rest : List (Fin n)} (h : IsBounceState u (i :: rest)) :
    (Finset.univ.filter (fun j : Fin n ↦ j ≤ i ∧ 0 < u j)).card ≤ (i :: rest).length := by
  let active := Finset.univ.filter (fun j : Fin n ↦ j ≤ i ∧ 0 < u j)
  calc active.card = ∑ _j ∈ active, 1 := by simp
    _ ≤ ∑ j ∈ active, u j := Finset.sum_le_sum fun j hj ↦ (Finset.mem_filter.mp hj).2.2
    _ ≤ ∑ j : Fin n, u j := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = (i :: rest).length := h.2.1.symm

/-- `IsBounceState` is preserved by `(u, i :: rest) ↦ (u', drop active.card)`. -/
theorem IsBounceState.step {n : ℕ} {u : Fin n → ℕ} {i : Fin n} {rest : List (Fin n)}
    (h : IsBounceState u (i :: rest)) :
    let active := Finset.univ.filter (fun j : Fin n ↦ j ≤ i ∧ 0 < u j)
    let u' : Fin n → ℕ := fun j ↦ if j ≤ i ∧ 0 < u j then u j - 1 else u j
    IsBounceState u' ((i :: rest).drop active.card) := by
  intro active u'
  have hle : active.card ≤ (i :: rest).length := h.card_active_le_length
  have hu_split (s : Finset (Fin n)) :
      (∑ j ∈ s, u' j) + (s.filter (fun j ↦ j ≤ i ∧ 0 < u j)).card = ∑ j ∈ s, u j := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp [u']; split_ifs with hj <;> omega
  refine ⟨h.1.sublist (List.drop_sublist _ _), ?_, fun m ↦ ?_⟩
  · rw [List.length_drop]; have htot := hu_split Finset.univ
    change (∑ j : Fin n, u' j) + active.card = ∑ j : Fin n, u j at htot; rw [← h.2.1] at htot; omega
  · by_cases hall : ∀ x ∈ (i :: rest).take active.card, x ≤ m
    · obtain ⟨c, hc⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp h.card_active_pos)
      have him : i ≤ m := hall i (by rw [hc, List.take_succ_cons]; simp)
      have htake_count : ((i :: rest).take active.card).countP (fun x ↦ decide (x ≤ m)) =
          active.card := by
        rw [List.countP_eq_length.mpr (fun x hx ↦ decide_eq_true (hall x hx)),
          List.length_take_of_le hle]
      have hcount_tot := h.2.2 m
      rw [← List.take_append_drop active.card (i :: rest), List.countP_append,
        htake_count] at hcount_tot
      have hsub : (Finset.Iic m).filter (fun j ↦ j ≤ i ∧ 0 < u j) = active := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Iic, Finset.mem_univ, true_and, active]
        exact ⟨fun hj ↦ hj.2, fun hj ↦ ⟨hj.1.trans him, hj⟩⟩
      have hsum_m := hu_split (Finset.Iic m); rw [hsub] at hsum_m; omega
    · push Not at hall; obtain ⟨x₀, hx₀, hmx₀⟩ := hall
      have hp : ((i :: rest).take active.card ++ (i :: rest).drop active.card).Pairwise (· ≤ ·) :=
        by simpa only [List.take_append_drop] using h.1
      rw [List.pairwise_append] at hp
      have hzero : ((i :: rest).drop active.card).countP (fun x ↦ decide (x ≤ m)) = 0 := by
        rw [List.countP_eq_zero]; intro y hy; simp only [decide_eq_true_eq]
        exact fun hym ↦ not_le_of_gt hmx₀ ((hp.2.2 x₀ hx₀ y hy).trans hym)
      exact hzero ▸ Nat.zero_le _
/-- On any reachable bounce state `(u, i :: rest)`, `bounceAux` strictly takes the active branch. -/
theorem bounceAux_cons_of_isBounceState {n : ℕ} {u : Fin n → ℕ} {i : Fin n} {rest : List (Fin n)}
    (h : IsBounceState u (i :: rest)) : bounceAux u (i :: rest) = (n - 1 - i.1) +
      bounceAux (fun j ↦ if j ≤ i ∧ 0 < u j then u j - 1 else u j)
        ((i :: rest).drop (Finset.univ.filter (fun j : Fin n ↦ j ≤ i ∧ 0 < u j)).card) :=
  bounceAux_cons_of_pos u i rest h.card_active_pos
/-- Processing `b ≤ u i` blue steps in column `i` when earlier columns `< i` have zero capacity. -/
theorem bounceAux_replicate_append_of_forall_lt_eq_zero {n : ℕ} (u : Fin n → ℕ) (i : Fin n)
    (hu : ∀ j : Fin n, j < i → u j = 0) {b : ℕ} (hb : b ≤ u i) (rest : List (Fin n)) :
    bounceAux u (List.replicate b i ++ rest) =
      b * (n - 1 - i.1) + bounceAux (Function.update u i (u i - b)) rest := by
  induction b generalizing u with
  | zero => simp [Function.update_eq_self]
  | succ b ih =>
    have hui : 0 < u i := by omega
    have hact : Finset.univ.filter (fun j : Fin n ↦ j ≤ i ∧ 0 < u j) = {i} := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun ⟨hji, huj⟩ ↦ ?_, ?_⟩
      · rcases lt_or_eq_of_le hji with hlt | rfl
        · exact absurd (hu j hlt ▸ huj) (lt_irrefl 0)
        · rfl
      · rintro rfl; exact ⟨le_rfl, hui⟩
    have hu' : (fun j : Fin n ↦ if j ≤ i ∧ 0 < u j then u j - 1 else u j) =
        Function.update u i (u i - 1) := by
      ext j; by_cases hji : j = i
      · subst hji; simp [hui]
      · simp only [Function.update_of_ne hji]; split_ifs with hcond
        · exact absurd (hu j (lt_of_le_of_ne hcond.1 hji) ▸ hcond.2) (lt_irrefl 0)
        · rfl
    rw [List.replicate_succ, List.cons_append, bounceAux_cons_of_pos _ _ _ (by rw [hact]; simp),
      hact, Finset.card_singleton, List.drop_succ_cons, List.drop_zero, hu']
    have hu_lt (j : Fin n) (hj : j < i) : Function.update u i (u i - 1) j = 0 := by
      rw [Function.update_of_ne (ne_of_lt hj)]; exact hu j hj
    have hb' : b ≤ Function.update u i (u i - 1) i := by rw [Function.update_self]; omega
    rw [ih (Function.update u i (u i - 1)) hu_lt hb']
    have hupd : Function.update (Function.update u i (u i - 1)) i
        (Function.update u i (u i - 1) i - b) = Function.update u i (u i - (b + 1)) := by
      rw [Function.update_self, Function.update_idem]; congr 1; omega
    rw [hupd]; ring
/-- Processing `b ≤ u ⟨0, hn⟩` blue steps in column `0` adds `b * (n - 1)` to `bounceAux`. -/
theorem bounceAux_col_zero {n : ℕ} {hn : 0 < n} (u : Fin n → ℕ) {b : ℕ} (hb : b ≤ u ⟨0, hn⟩)
    (rest : List (Fin n)) : bounceAux u (List.replicate b ⟨0, hn⟩ ++ rest) =
      b * (n - 1) + bounceAux (Function.update u ⟨0, hn⟩ (u ⟨0, hn⟩ - b)) rest := by
  simpa using bounceAux_replicate_append_of_forall_lt_eq_zero u ⟨0, hn⟩
    (fun j hj ↦ absurd hj (Nat.not_lt_zero j.1)) hb rest

/-- Blue steps in the final column `n - 1` contribute `0` to `bounceAux`. -/
@[simp, grind =] theorem bounceAux_col_last {n : ℕ} {hn : n - 1 < n} (u : Fin n → ℕ) (d : ℕ) :
    bounceAux u (List.replicate d ⟨n - 1, hn⟩) = 0 := by
  let ilast : Fin n := ⟨n - 1, hn⟩
  change bounceAux u (List.replicate d ilast) = 0
  induction d using Nat.strong_induction_on generalizing u with
  | ind d ih =>
    rcases d with _ | d'
    · simp
    · rw [List.replicate_succ, bounceAux.eq_2]; split_ifs with hpos
      · let c := (Finset.univ.filter (fun j : Fin n ↦ j ≤ ilast ∧ 0 < u j)).card
        have hdrop : (ilast :: List.replicate d' ilast).drop c =
            List.replicate (d' + 1 - c) ilast := by rw [← List.replicate_succ, List.drop_replicate]
        rw [hdrop, ih _ (by omega)]; simp [ilast]
      · rfl

/-- Blue steps in any column `i : Fin n` with `i.1 = n - 1` contribute `0` to `bounceAux`. -/
theorem bounceAux_replicate_eq_zero_of_val {n : ℕ} (u : Fin n → ℕ) (i : Fin n) (hi : i.1 = n - 1)
    (d : ℕ) : bounceAux u (List.replicate d i) = 0 := by
  have hn : n - 1 < n := hi ▸ i.2
  have hi_eq : i = ⟨n - 1, hn⟩ := Fin.ext hi
  exact hi_eq ▸ bounceAux_col_last u d

private lemma bounceAux_bottom_list {n : ℕ} (k : Fin n → ℕ) :
    ∀ (l : List (Fin n)) (u : Fin n → ℕ), l.Pairwise (· < ·) →
      (∀ j : Fin n, j ∉ l → u j = 0) → (∀ i ∈ l, u i = k i) →
      bounceAux u (l.flatMap (fun i ↦ List.replicate (k i) i)) =
        (l.map (fun i ↦ k i * (n - 1 - i.1))).sum
  | [], _, _, _, _ => by simp
  | i :: rest, u, hp, hu0, huk => by
    rw [List.pairwise_cons] at hp
    have hu_lt : ∀ j : Fin n, j < i → u j = 0 := fun j hj ↦
      hu0 j (List.not_mem_cons_of_ne_of_not_mem (ne_of_lt hj)
        (fun hmem ↦ absurd (hp.1 j hmem) (not_lt_of_gt hj)))
    have hui : u i = k i := huk i List.mem_cons_self
    rw [List.flatMap_cons, List.map_cons, List.sum_cons,
      bounceAux_replicate_append_of_forall_lt_eq_zero u i hu_lt (le_of_eq hui.symm), hui,
      Nat.sub_self, bounceAux_bottom_list k rest _ hp.2]
    · intro j hj; by_cases hji : j = i
      · subst hji; simp
      · rw [Function.update_of_ne hji]; exact hu0 j (List.not_mem_cons_of_ne_of_not_mem hji hj)
    · intro x hx
      rw [Function.update_of_ne (ne_of_gt (hp.1 x hx))]; exact huk x (List.mem_cons_of_mem i hx)

/-- The bounce of `KDyckPath.bottom k` equals `∑ i, k i * (n - 1 - i.1)`. -/
@[simp, grind =] theorem KDyckPath.bounce_bottom {n : ℕ} (k : Fin n → ℕ) :
    (KDyckPath.bottom k).bounce = ∑ i : Fin n, k i * (n - 1 - i.1) := by
  rw [KDyckPath.bounce, KDyckPath.blueCols, KDyckPath.bottom_blueSteps,
    bounceAux_bottom_list k (List.finRange n) k (List.pairwise_lt_finRange n)
      (fun j hj ↦ absurd (List.mem_finRange j) hj) (fun _ _ ↦ rfl), ← Fin.sum_univ_def]

/-! ### Generalized $q,t$-Catalan Polynomials and Universal Polynomial Bridge -/

/-- The generalized $q,t$-Catalan polynomial $C_{\vec{k}}(q, t)$ for `k : Fin n → ℕ`. -/
def qtCatalanVec {n : ℕ} (k : Fin n → ℕ) {R : Type*} [CommSemiring R] (q t : R) : R :=
  ∑ D : KDyckPath k, q ^ D.area * t ^ D.bounce
/-- Definitional sum formula for `qtCatalanVec`. -/
theorem qtCatalanVec_def {n : ℕ} (k : Fin n → ℕ) {R : Type*} [CommSemiring R] (q t : R) :
    qtCatalanVec k q t = ∑ D : KDyckPath k, q ^ D.area * t ^ D.bounce := rfl
/-- Semiring homomorphisms commute with `qtCatalanVec`. -/
theorem map_qtCatalanVec {n : ℕ} (k : Fin n → ℕ) {R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (q t : R) : f (qtCatalanVec k q t) = qtCatalanVec k (f q) (f t) := by
  simp [qtCatalanVec, map_sum, map_mul, map_pow]

/-- The uniform generalized $q,t$-Catalan polynomial $C_{k^n}(q, t)$ for `(k, ..., k)`. -/
def qtCatalanUnif (n k : ℕ) {R : Type*} [CommSemiring R] (q t : R) : R :=
  qtCatalanVec (fun _ : Fin n ↦ k) q t
/-- Definitional formula for `qtCatalanUnif`. -/
theorem qtCatalanUnif_def (n k : ℕ) {R : Type*} [CommSemiring R] (q t : R) :
    qtCatalanUnif n k q t = qtCatalanVec (fun _ : Fin n ↦ k) q t := rfl

/-- The partition-indexed generalized $q,t$-Catalan polynomial $C_\lambda(q, t)$. -/
def qtCatalanPartition {N : ℕ} (lam : Nat.Partition N) {R : Type*} [CommSemiring R] (q t : R) : R :=
  ∑ c : { c : Composition N // Nat.Partition.ofComposition N c = lam },
    qtCatalanVec c.1.blocksFun q t
/-- Definitional sum formula for `qtCatalanPartition`. -/
theorem qtCatalanPartition_def {N : ℕ} (lam : Nat.Partition N) {R : Type*} [CommSemiring R]
    (q t : R) : qtCatalanPartition lam q t =
      ∑ c : { c : Composition N // Nat.Partition.ofComposition N c = lam },
        qtCatalanVec c.1.blocksFun q t := rfl

/-- Every composition inducing an integer partition `lam` has length equal to `lam.parts.card`. -/
theorem composition_length_eq_parts_card {N : ℕ} {c : Composition N} {lam : Nat.Partition N}
    (h : Nat.Partition.ofComposition N c = lam) : c.length = lam.parts.card := by
  have hparts : (c.blocks : Multiset ℕ) = lam.parts := by
    simpa [Nat.Partition.ofComposition] using congrArg Nat.Partition.parts h
  simpa using congrArg Multiset.card hparts

/-- Reindexing `Fin m` along `finCongr h` preserves `qtCatalanVec`. -/
theorem qtCatalanVec_congr_finCongr {m n : ℕ} (h : m = n) (k : Fin n → ℕ)
    {R : Type*} [CommSemiring R] (q t : R) :
    qtCatalanVec (k ∘ finCongr h) q t = qtCatalanVec k q t := by subst h; rfl
/-- Universal bivariate polynomial $C_{\vec{k}}(X_0, X_1) \in \mathbb{Z}[X_0, X_1]$. -/
noncomputable def qtCatalanVecPoly {n : ℕ} (k : Fin n → ℕ) : MvPolynomial (Fin 2) ℤ :=
  qtCatalanVec k (MvPolynomial.X 0) (MvPolynomial.X 1)
/-- Definitional formula for `qtCatalanVecPoly`. -/
theorem qtCatalanVecPoly_def {n : ℕ} (k : Fin n → ℕ) :
    qtCatalanVecPoly k = qtCatalanVec k (MvPolynomial.X 0) (MvPolynomial.X 1) := rfl
/-- Universal symmetry transfer: if $C_{\vec{k}}(X_0, X_1) = C_{\vec{k}}(X_1, X_0)$ in
`MvPolynomial (Fin 2) ℤ`, then $C_{\vec{k}}(q, t) = C_{\vec{k}}(t, q)$ in any `CommSemiring R`. -/
theorem qtCatalanVec_symm_of_poly {n : ℕ} {k : Fin n → ℕ}
    (h : qtCatalanVec k (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 1) =
      qtCatalanVec k (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) (MvPolynomial.X 0))
    {R : Type*} [CommSemiring R] (q t : R) : qtCatalanVec k q t = qtCatalanVec k t q := by
  have hnat : qtCatalanVec k (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℕ) (MvPolynomial.X 1) =
      qtCatalanVec k (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℕ) (MvPolynomial.X 0) := by
    apply MvPolynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
    simpa [map_qtCatalanVec] using h
  let ev : MvPolynomial (Fin 2) ℕ →+* R := MvPolynomial.eval₂Hom (Nat.castRingHom R) ![q, t]
  have hq : ev (MvPolynomial.X 0) = q := by simp [ev]
  have ht : ev (MvPolynomial.X 1) = t := by simp [ev]
  simpa [map_qtCatalanVec, hq, ht] using congrArg ev hnat

/-! ### Length-$3$ and Length-$4$ Parameterizations -/

private lemma sum_Iic_fin3 (f : Fin 3 → ℕ) :
    (∑ i ∈ Finset.Iic (0 : Fin 3), f i) = f 0 ∧ (∑ i ∈ Finset.Iic (1 : Fin 3), f i) = f 0 + f 1 ∧
      (∑ i ∈ Finset.Iic (2 : Fin 3), f i) = f 0 + f 1 + f 2 := by
  have h0 : Finset.Iic (0 : Fin 3) = {0} := by decide
  have h1 : Finset.Iic (1 : Fin 3) = {0, 1} := by decide
  have h2 : Finset.Iic (2 : Fin 3) = Finset.univ := by decide
  exact ⟨by rw [h0, Finset.sum_singleton], by rw [h1, Finset.sum_pair (by decide)],
    by rw [h2, Fin.sum_univ_three]⟩
private lemma prefix_fin3_iff (f g : Fin 3 → ℕ) :
    (∀ m : Fin 3, (∑ i ∈ Finset.Iic m, f i) ≤ ∑ i ∈ Finset.Iic m, g i) ↔
      f 0 ≤ g 0 ∧ f 0 + f 1 ≤ g 0 + g 1 ∧ f 0 + f 1 + f 2 ≤ g 0 + g 1 + g 2 := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  change ((∑ i ∈ Finset.Iic (0 : Fin 3), f i) ≤ ∑ i ∈ Finset.Iic (0 : Fin 3), g i) ∧
    ((∑ i ∈ Finset.Iic (1 : Fin 3), f i) ≤ ∑ i ∈ Finset.Iic (1 : Fin 3), g i) ∧
    ((∑ i ∈ Finset.Iic (2 : Fin 3), f i) ≤ ∑ i ∈ Finset.Iic (2 : Fin 3), g i) ↔ _
  rw [(sum_Iic_fin3 f).1, (sum_Iic_fin3 g).1, (sum_Iic_fin3 f).2.1, (sum_Iic_fin3 g).2.1,
    (sum_Iic_fin3 f).2.2, (sum_Iic_fin3 g).2.2]
/-- Explicit prefix bounds and total-balance identity for any length-$3$ $\vec{k}$-Dyck path. -/
theorem KDyckPath.blueSteps_three_bounds {k₁ k₂ k₃ : ℕ} (D : KDyckPath ![k₁, k₂, k₃]) :
    D.blueSteps 0 ≤ k₁ ∧ D.blueSteps 0 + D.blueSteps 1 ≤ k₁ + k₂ ∧
      D.blueSteps 0 + D.blueSteps 1 + D.blueSteps 2 = k₁ + k₂ + k₃ := by
  have hp := (prefix_fin3_iff D.blueSteps ![k₁, k₂, k₃]).mp D.prefix_le
  have hs := D.sum_eq; rw [Fin.sum_univ_three, Fin.sum_univ_three] at hs; exact ⟨hp.1, hp.2.1, hs⟩
/-- Explicit formulas for `(D.redRank 1, D.redRank 2)` of a length-$3$ $\vec{k}$-Dyck path. -/
theorem KDyckPath.redRank_three_eq {k₁ k₂ k₃ : ℕ} (D : KDyckPath ![k₁, k₂, k₃]) :
    D.redRank 1 = k₁ - D.blueSteps 0 ∧
      D.redRank 2 = k₁ + k₂ - (D.blueSteps 0 + D.blueSteps 1) := by
  have h0 : D.redRank 1 + D.blueSteps 0 = D.redRank 0 + k₁ := by
    simpa using D.redRank_succ (by decide : 0 + 1 < 3)
  have h1 : D.redRank 2 + D.blueSteps 1 = D.redRank 1 + k₂ := by
    simpa using D.redRank_succ (by decide : 1 + 1 < 3)
  have hz : D.redRank 0 = 0 := D.redRank_zero; omega
/-- Criteria for a triple `![b₀, b₁, b₂]` to form a valid length-$3$ $\vec{k}$-Dyck path. -/
theorem KDyckPath.prefix_and_sum_three {k₁ k₂ k₃ b₀ b₁ b₂ : ℕ} (h₀ : b₀ ≤ k₁)
    (h₁ : b₀ + b₁ ≤ k₁ + k₂) (hs : b₀ + b₁ + b₂ = k₁ + k₂ + k₃) :
    (∀ m : Fin 3, (∑ i ∈ Finset.Iic m, (![b₀, b₁, b₂] : Fin 3 → ℕ) i) ≤
      ∑ i ∈ Finset.Iic m, (![k₁, k₂, k₃] : Fin 3 → ℕ) i) ∧
      (∑ i : Fin 3, (![b₀, b₁, b₂] : Fin 3 → ℕ) i) = ∑ i : Fin 3, (![k₁, k₂, k₃] : Fin 3 → ℕ) i :=
  ⟨(prefix_fin3_iff ![b₀, b₁, b₂] ![k₁, k₂, k₃]).mpr ⟨h₀, h₁, le_of_eq hs⟩,
   by simpa [Fin.sum_univ_three] using hs⟩

/-- Equivalence between length-$3$ $\vec{k}$-Dyck paths for `![k₁, k₂, k₃]` and pairs `(r₂, r₃)` of
red ranks satisfying `r₂ ≤ k₁` and `r₃ ≤ r₂ + k₂`. -/
def redRankEquiv3 (k₁ k₂ k₃ : ℕ) :
    KDyckPath ![k₁, k₂, k₃] ≃ { r : ℕ × ℕ // r.1 ≤ k₁ ∧ r.2 ≤ r.1 + k₂ } where
  toFun D := ⟨(D.redRank 1, D.redRank 2), by
    obtain ⟨hb0, hb01, _⟩ := D.blueSteps_three_bounds
    obtain ⟨hr1, hr2⟩ := D.redRank_three_eq; omega⟩
  invFun r := ⟨![k₁ - r.1.1, r.1.1 + k₂ - r.1.2, r.1.2 + k₃],
    (KDyckPath.prefix_and_sum_three (by omega) (by omega) (by omega)).1,
    (KDyckPath.prefix_and_sum_three (by omega) (by omega) (by omega)).2⟩
  left_inv D := by
    obtain ⟨hb0, hb01, hsum⟩ := D.blueSteps_three_bounds
    obtain ⟨hr1, hr2⟩ := D.redRank_three_eq; ext i; fin_cases i <;> dsimp <;> omega
  right_inv r := by
    let D' : KDyckPath ![k₁, k₂, k₃] := ⟨![k₁ - r.1.1, r.1.1 + k₂ - r.1.2, r.1.2 + k₃],
      (KDyckPath.prefix_and_sum_three (by omega) (by omega) (by omega)).1,
      (KDyckPath.prefix_and_sum_three (by omega) (by omega) (by omega)).2⟩
    obtain ⟨hr1, hr2⟩ := D'.redRank_three_eq
    change (⟨(D'.redRank 1, D'.redRank 2), _⟩ : { r : ℕ × ℕ // r.1 ≤ k₁ ∧ r.2 ≤ r.1 + k₂ }) = r
    ext <;> dsimp [D'] at hr1 hr2 ⊢ <;> omega
/-- Forward evaluation of `redRankEquiv3` on a length-$3$ $\vec{k}$-Dyck path. -/
@[simp, grind =] theorem redRankEquiv3_apply (k₁ k₂ k₃ : ℕ) (D : KDyckPath ![k₁, k₂, k₃]) :
    (redRankEquiv3 k₁ k₂ k₃ D : ℕ × ℕ) = (D.redRank 1, D.redRank 2) := rfl
/-- Inverse evaluation of `redRankEquiv3` recovering `blueSteps` from `(r₂, r₃)`. -/
@[simp, grind =] theorem redRankEquiv3_symm_apply (k₁ k₂ k₃ : ℕ)
    (r : { r : ℕ × ℕ // r.1 ≤ k₁ ∧ r.2 ≤ r.1 + k₂ }) : ((redRankEquiv3 k₁ k₂ k₃).symm r).blueSteps =
      ![k₁ - r.1.1, r.1.1 + k₂ - r.1.2, r.1.2 + k₃] := rfl

/-- Equivalence between length-$3$ $\vec{k}$-Dyck paths for `![a, c, e]` and pairs `(b, d)` of the
first two blue-step counts satisfying `b ≤ a` and `d ≤ a - b + c`. -/
def blueStepsEquiv3 (a c e : ℕ) :
    KDyckPath ![a, c, e] ≃ { bd : ℕ × ℕ // bd.1 ≤ a ∧ bd.2 ≤ a - bd.1 + c } where
  toFun D := ⟨(D.blueSteps 0, D.blueSteps 1), by
    obtain ⟨hb0, hb01, _⟩ := D.blueSteps_three_bounds; omega⟩
  invFun bd := ⟨![bd.1.1, bd.1.2, a + c + e - bd.1.1 - bd.1.2],
    (KDyckPath.prefix_and_sum_three bd.2.1 (by omega) (by omega)).1,
    (KDyckPath.prefix_and_sum_three bd.2.1 (by omega) (by omega)).2⟩
  left_inv D := by
    obtain ⟨hb0, hb01, hsum⟩ := D.blueSteps_three_bounds; ext i; fin_cases i <;> dsimp; omega
  right_inv _ := Subtype.ext rfl
/-- Forward evaluation of `blueStepsEquiv3` extracting `(D.blueSteps 0, D.blueSteps 1)`. -/
@[simp, grind =] theorem blueStepsEquiv3_apply (a c e : ℕ) (D : KDyckPath ![a, c, e]) :
    (blueStepsEquiv3 a c e D : ℕ × ℕ) = (D.blueSteps 0, D.blueSteps 1) := rfl
/-- Inverse evaluation of `blueStepsEquiv3` reconstructing `blueSteps` from `(b, d)`. -/
@[simp, grind =] theorem blueStepsEquiv3_symm_apply (a c e : ℕ)
    (bd : { bd : ℕ × ℕ // bd.1 ≤ a ∧ bd.2 ≤ a - bd.1 + c }) :
    ((blueStepsEquiv3 a c e).symm bd).blueSteps =
      ![bd.1.1, bd.1.2, a + c + e - bd.1.1 - bd.1.2] := rfl

private lemma sum_Iic_fin4 (f : Fin 4 → ℕ) :
    (∑ i ∈ Finset.Iic (0 : Fin 4), f i) = f 0 ∧ (∑ i ∈ Finset.Iic (1 : Fin 4), f i) = f 0 + f 1 ∧
      (∑ i ∈ Finset.Iic (2 : Fin 4), f i) = f 0 + f 1 + f 2 ∧
      (∑ i ∈ Finset.Iic (3 : Fin 4), f i) = f 0 + f 1 + f 2 + f 3 := by
  have h0 : Finset.Iic (0 : Fin 4) = {0} := by decide
  have h1 : Finset.Iic (1 : Fin 4) = {0, 1} := by decide
  have h2 : Finset.Iic (2 : Fin 4) = insert 0 {1, 2} := by decide
  have h3 : Finset.Iic (3 : Fin 4) = Finset.univ := by decide
  exact ⟨by rw [h0, Finset.sum_singleton], by rw [h1, Finset.sum_pair (by decide)],
    by rw [h2, Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc],
    by rw [h3, Fin.sum_univ_four]⟩
private lemma prefix_fin4_iff (f g : Fin 4 → ℕ) :
    (∀ m : Fin 4, (∑ i ∈ Finset.Iic m, f i) ≤ ∑ i ∈ Finset.Iic m, g i) ↔
      f 0 ≤ g 0 ∧ f 0 + f 1 ≤ g 0 + g 1 ∧ f 0 + f 1 + f 2 ≤ g 0 + g 1 + g 2 ∧
        f 0 + f 1 + f 2 + f 3 ≤ g 0 + g 1 + g 2 + g 3 := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  change ((∑ i ∈ Finset.Iic (0 : Fin 4), f i) ≤ ∑ i ∈ Finset.Iic (0 : Fin 4), g i) ∧
    ((∑ i ∈ Finset.Iic (1 : Fin 4), f i) ≤ ∑ i ∈ Finset.Iic (1 : Fin 4), g i) ∧
    ((∑ i ∈ Finset.Iic (2 : Fin 4), f i) ≤ ∑ i ∈ Finset.Iic (2 : Fin 4), g i) ∧
    ((∑ i ∈ Finset.Iic (3 : Fin 4), f i) ≤ ∑ i ∈ Finset.Iic (3 : Fin 4), g i) ↔ _
  rw [(sum_Iic_fin4 f).1, (sum_Iic_fin4 g).1, (sum_Iic_fin4 f).2.1, (sum_Iic_fin4 g).2.1,
    (sum_Iic_fin4 f).2.2.1, (sum_Iic_fin4 g).2.2.1, (sum_Iic_fin4 f).2.2.2, (sum_Iic_fin4 g).2.2.2]
/-- Explicit prefix bounds and total-balance identity for any $k^4$-Dyck path. -/
theorem KDyckPath.blueSteps_four_bounds {k : ℕ} (D : KDyckPath ![k, k, k, k]) :
    D.blueSteps 0 ≤ k ∧ D.blueSteps 0 + D.blueSteps 1 ≤ 2 * k ∧
      D.blueSteps 0 + D.blueSteps 1 + D.blueSteps 2 ≤ 3 * k ∧
      D.blueSteps 0 + D.blueSteps 1 + D.blueSteps 2 + D.blueSteps 3 = 4 * k := by
  have hp := (prefix_fin4_iff D.blueSteps ![k, k, k, k]).mp D.prefix_le
  have hs := D.sum_eq; rw [Fin.sum_univ_four, Fin.sum_univ_four] at hs; dsimp at hp hs; omega
/-- Criteria for a quadruple `![a, b, c, d]` to form a valid $k^4$-Dyck path. -/
theorem KDyckPath.prefix_and_sum_four {k a b c d : ℕ} (h₀ : a ≤ k) (h₁ : a + b ≤ 2 * k)
    (h₂ : a + b + c ≤ 3 * k) (hs : a + b + c + d = 4 * k) :
    (∀ m : Fin 4, (∑ i ∈ Finset.Iic m, (![a, b, c, d] : Fin 4 → ℕ) i) ≤
      ∑ i ∈ Finset.Iic m, (![k, k, k, k] : Fin 4 → ℕ) i) ∧
      (∑ i : Fin 4, (![a, b, c, d] : Fin 4 → ℕ) i) = ∑ i : Fin 4, (![k, k, k, k] : Fin 4 → ℕ) i :=
  ⟨(prefix_fin4_iff ![a, b, c, d] ![k, k, k, k]).mpr (by dsimp; omega),
   by rw [Fin.sum_univ_four, Fin.sum_univ_four]; dsimp; omega⟩

/-- Equivalence between $k^4$-Dyck paths and triples `(a, b, c)` of the first three blue-step
counts satisfying `a ≤ k`, `b ≤ 2 * k - a`, and `c ≤ 3 * k - a - b`. -/
def blueStepsEquiv4 (k : ℕ) : KDyckPath ![k, k, k, k] ≃
    { abc : ℕ × ℕ × ℕ // abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1 }
    where
  toFun D := ⟨(D.blueSteps 0, D.blueSteps 1, D.blueSteps 2), by
    obtain ⟨h0, h1, h2, _⟩ := D.blueSteps_four_bounds; dsimp only; omega⟩
  invFun abc := ⟨![abc.1.1, abc.1.2.1, abc.1.2.2, 4 * k - abc.1.1 - abc.1.2.1 - abc.1.2.2],
    (KDyckPath.prefix_and_sum_four abc.2.1 (by omega) (by omega) (by omega)).1,
    (KDyckPath.prefix_and_sum_four abc.2.1 (by omega) (by omega) (by omega)).2⟩
  left_inv D := by
    obtain ⟨h0, h1, h2, hs⟩ := D.blueSteps_four_bounds; ext i; fin_cases i <;> dsimp; omega
  right_inv _ := Subtype.ext rfl
/-- Forward evaluation of `blueStepsEquiv4` extracting the first three blue-step counts. -/
@[simp, grind =] theorem blueStepsEquiv4_apply (k : ℕ) (D : KDyckPath ![k, k, k, k]) :
    (blueStepsEquiv4 k D : ℕ × ℕ × ℕ) = (D.blueSteps 0, D.blueSteps 1, D.blueSteps 2) := rfl
/-- Inverse evaluation of `blueStepsEquiv4` reconstructing `blueSteps` from `(a, b, c)`. -/
@[simp, grind =] theorem blueStepsEquiv4_symm_apply (k : ℕ)
    (abc : { abc : ℕ × ℕ × ℕ //
      abc.1 ≤ k ∧ abc.2.1 ≤ 2 * k - abc.1 ∧ abc.2.2 ≤ 3 * k - abc.1 - abc.2.1 }) :
    ((blueStepsEquiv4 k).symm abc).blueSteps =
      ![abc.1.1, abc.1.2.1, abc.1.2.2, 4 * k - abc.1.1 - abc.1.2.1 - abc.1.2.2] := rfl
/-- Closed-form area formula $\mathrm{area}(D) = 6k - 3a - 2b - c$ for a $k^4$-Dyck path `D`. -/
theorem area_four_eq (k : ℕ) (D : KDyckPath ![k, k, k, k]) :
    (D.area : ℤ) =
      6 * (k : ℤ) - 3 * (D.blueSteps 0 : ℤ) - 2 * (D.blueSteps 1 : ℤ) - (D.blueSteps 2 : ℤ) := by
  have ha : D.area = D.redRank 0 + D.redRank 1 + D.redRank 2 + D.redRank 3 := by
    rw [KDyckPath.area, Fin.sum_univ_four]
  have hz : D.redRank 0 = 0 := D.redRank_zero
  have h0 : D.redRank 1 + D.blueSteps 0 = D.redRank 0 + k := by
    simpa using D.redRank_succ (by decide : 0 + 1 < 4)
  have h1 : D.redRank 2 + D.blueSteps 1 = D.redRank 1 + k := by
    simpa using D.redRank_succ (by decide : 1 + 1 < 4)
  have h2 : D.redRank 3 + D.blueSteps 2 = D.redRank 2 + k := by
    simpa using D.redRank_succ (by decide : 2 + 1 < 4)
  omega

/-! ### Closed-Form Area and Bounce Formulas for Length-$3$ $\vec{k}$-Dyck Paths -/

/-- Closed-form area formula $\mathrm{area}(D) = r_2 + r_3$ for a length-$3$ $\vec{k}$-Dyck path. -/
theorem area_three_eq_redRank (k₁ k₂ k₃ : ℕ) (D : KDyckPath ![k₁, k₂, k₃]) :
    D.area = D.redRank 1 + D.redRank 2 := by simp [KDyckPath.area, Fin.sum_univ_three]
/-- Closed-form area formula $\mathrm{area}(D) = 2a - 2b + c - d$ for `D : KDyckPath ![a, c, e]`. -/
theorem area_three_eq_blueSteps (a c e : ℕ) (D : KDyckPath ![a, c, e]) :
    (D.area : ℤ) =
      2 * (a : ℤ) - 2 * (D.blueSteps 0 : ℤ) + (c : ℤ) - (D.blueSteps 1 : ℤ) := by
  have ha := area_three_eq_redRank a c e D
  obtain ⟨hb0, hb01, _⟩ := D.blueSteps_three_bounds
  obtain ⟨hr1, hr2⟩ := D.redRank_three_eq; omega
/-- Piecewise-linear rational-ceiling formula $b(r_2, r_3)$ for length-$3$ bounce. -/
def bounce3RedRankFormula (k₁ k₂ r₂ r₃ : ℤ) : ℤ :=
  if 2 * min r₂ k₂ ≤ r₂ + k₂ - r₃ then 2 * (k₁ - r₂) + r₂ + k₂ - r₃ - min r₂ k₂
  else 2 * (k₁ - r₂) + ⌈((r₂ + k₂ - r₃ : ℤ) : ℚ) / 2⌉
/-- Definitional formula for `bounce3RedRankFormula`. -/
theorem bounce3RedRankFormula_def (k₁ k₂ r₂ r₃ : ℤ) :
    bounce3RedRankFormula k₁ k₂ r₂ r₃ =
      if 2 * min r₂ k₂ ≤ r₂ + k₂ - r₃ then 2 * (k₁ - r₂) + r₂ + k₂ - r₃ - min r₂ k₂
      else 2 * (k₁ - r₂) + ⌈((r₂ + k₂ - r₃ : ℤ) : ℚ) / 2⌉ := rfl
/-- Piecewise-linear rational-ceiling formula $B(b, d)$ for length-$3$ bounce. -/
def bounce3BlueStepsFormula (a c b d : ℤ) : ℤ :=
  if 2 * min (a - b) c ≤ d then 2 * b + d - min (a - b) c else 2 * b + ⌈(d : ℚ) / 2⌉
/-- Definitional formula for `bounce3BlueStepsFormula`. -/
theorem bounce3BlueStepsFormula_def (a c b d : ℤ) :
    bounce3BlueStepsFormula a c b d =
      if 2 * min (a - b) c ≤ d then 2 * b + d - min (a - b) c else 2 * b + ⌈(d : ℚ) / 2⌉ := rfl

private lemma bounceAux_fin3_col_one_pair {r c e : ℕ} (hr : 0 < r) (hc : 0 < c)
    (rest : List (Fin 3)) : bounceAux ![r, c, e] ((1 : Fin 3) :: rest) =
      1 + bounceAux ![r - 1, c - 1, e] ((1 :: rest).drop 2) := by
  have hact :
      Finset.univ.filter (fun j : Fin 3 ↦ j ≤ 1 ∧ 0 < (![r, c, e] : Fin 3 → ℕ) j) = {0, 1} := by
    ext j; fin_cases j <;> simp [hr, hc]
  have hcard : (Finset.univ.filter
      (fun j : Fin 3 ↦ j ≤ 1 ∧ 0 < (![r, c, e] : Fin 3 → ℕ) j)).card = 2 := by rw [hact]; decide
  have hu' : (fun j : Fin 3 ↦
      if j ≤ 1 ∧ 0 < (![r, c, e] : Fin 3 → ℕ) j then (![r, c, e] : Fin 3 → ℕ) j - 1
      else (![r, c, e] : Fin 3 → ℕ) j) = ![r - 1, c - 1, e] := by
    ext j; fin_cases j <;> simp [hr, hc]
  rw [bounceAux_cons_of_pos _ _ _ (by rw [hcard]; decide), hcard, hu']; rfl
private lemma bounceAux_fin3_col_one_zero_right {r e d f : ℕ} (hd : d ≤ r) :
    bounceAux ![r, 0, e] (List.replicate d (1 : Fin 3) ++ List.replicate f (2 : Fin 3)) = d := by
  induction d generalizing r with
  | zero => simpa using bounceAux_col_last (hn := by decide) ![r, 0, e] f
  | succ d ih =>
    have hr : 0 < r := by omega
    have hact :
        Finset.univ.filter (fun j : Fin 3 ↦ j ≤ 1 ∧ 0 < (![r, 0, e] : Fin 3 → ℕ) j) = {0} := by
      ext j; fin_cases j <;> simp [hr]
    have hu' : (fun j : Fin 3 ↦
        if j ≤ 1 ∧ 0 < (![r, 0, e] : Fin 3 → ℕ) j then (![r, 0, e] : Fin 3 → ℕ) j - 1
        else (![r, 0, e] : Fin 3 → ℕ) j) = ![r - 1, 0, e] := by ext j; fin_cases j <;> simp [hr]
    rw [List.replicate_succ, List.cons_append, bounceAux_cons_of_pos _ _ _ (by rw [hact]; simp),
      hact, Finset.card_singleton, List.drop_succ_cons, List.drop_zero, hu', ih (by omega)]
    change 1 + d = d + 1; omega
private lemma bounceAux_fin3_col_one_ge (r c e d f : ℕ) (hd_le : d ≤ r + c)
    (hd_ge : 2 * min r c ≤ d) :
    bounceAux ![r, c, e] (List.replicate d (1 : Fin 3) ++ List.replicate f (2 : Fin 3)) =
      d - min r c := by
  obtain ⟨m, hm⟩ : ∃ m, m = min r c := ⟨min r c, rfl⟩
  induction m generalizing r c d with
  | zero =>
    have hrc : r = 0 ∨ c = 0 := by rw [Nat.min_def] at hm; split_ifs at hm <;> omega
    rcases hrc with rfl | rfl
    · have hu_lt (j : Fin 3) (hj : j < 1) : (![0, c, e] : Fin 3 → ℕ) j = 0 := by
        fin_cases j
        · rfl
        · exact absurd hj (by decide)
        · exact absurd hj (by decide)
      rw [bounceAux_replicate_append_of_forall_lt_eq_zero ![0, c, e] 1 hu_lt (by simpa using hd_le),
        bounceAux_replicate_eq_zero_of_val _ 2 rfl]; simp
    · rw [bounceAux_fin3_col_one_zero_right (by omega)]; simp
  | succ m ih =>
    have hmr : m + 1 ≤ r := hm ▸ Nat.min_le_left r c
    have hmc : m + 1 ≤ c := hm ▸ Nat.min_le_right r c
    have hd2 : 2 * (m + 1) ≤ d := hm ▸ hd_ge
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 2 := ⟨d - 2, by omega⟩
    rw [show d' + 2 = (d' + 1) + 1 by ring, List.replicate_succ, List.replicate_succ,
      List.cons_append, List.cons_append, bounceAux_fin3_col_one_pair (by omega) (by omega),
      List.drop_succ_cons, List.drop_succ_cons, List.drop_zero]
    have hm' : m = min (r - 1) (c - 1) := by
      rw [Nat.min_def] at hm ⊢; split_ifs at hm ⊢ <;> omega
    rw [ih (r - 1) (c - 1) d' (by omega) (by rw [← hm']; omega) hm', ← hm, ← hm']; omega
private lemma ceil_add_two_div_two (d : ℕ) :
    ⌈(((d + 2 : ℕ) : ℚ) / 2)⌉ = 1 + ⌈((d : ℚ) / 2)⌉ := by
  have hq : (((d + 2 : ℕ) : ℚ) / 2) = (d : ℚ) / 2 + (1 : ℤ) := by push_cast; ring
  rw [hq, Int.ceil_add_intCast]; ring
private lemma bounceAux_fin3_col_one_lt (r c e d f : ℕ) (hd_lt : d < 2 * min r c) :
    (bounceAux ![r, c, e] (List.replicate d (1 : Fin 3) ++ List.replicate f (2 : Fin 3)) : ℤ) =
      ⌈((d : ℚ) / 2)⌉ := by
  induction d using Nat.strong_induction_on generalizing r c with
  | ind d ih =>
    have hmr : min r c ≤ r := Nat.min_le_left r c
    have hmc : min r c ≤ c := Nat.min_le_right r c
    have hm_pos : ∀ k, k < 2 * min r c → 0 < min r c := fun _ _ ↦ by omega
    rcases d with _ | _ | d'
    · rw [List.replicate_zero, List.nil_append, bounceAux_replicate_eq_zero_of_val _ 2 rfl]; simp
    · have hm0 := hm_pos 1 hd_lt
      rw [List.replicate_one, List.singleton_append,
        bounceAux_fin3_col_one_pair (by omega) (by omega), List.drop_succ_cons,
        List.drop_replicate, bounceAux_replicate_eq_zero_of_val _ 2 rfl]
      change ((1 + 0 : ℕ) : ℤ) = ⌈((1 : ℕ) : ℚ) / 2⌉
      push_cast; symm; rw [Int.ceil_eq_iff]; norm_num
    · have hm0 := hm_pos (d' + 2) hd_lt
      rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.cons_append,
        bounceAux_fin3_col_one_pair (by omega) (by omega), List.drop_succ_cons,
        List.drop_succ_cons, List.drop_zero]
      have hd'_lt : d' < 2 * min (r - 1) (c - 1) := by
        rw [Nat.min_def] at hd_lt ⊢; split_ifs at hd_lt ⊢ <;> omega
      rw [Nat.cast_add, Nat.cast_one, ih d' (by omega) (r - 1) (c - 1) hd'_lt,
        show d' + 1 + 1 = d' + 2 from rfl, ceil_add_two_div_two d']
/-- Closed-form bounce formula $\mathrm{bounce}(D) = B(b, d)$ for `D : KDyckPath ![a, c, e]`. -/
theorem bounce_three_eq_blueSteps (a c e : ℕ) (D : KDyckPath ![a, c, e]) :
    (D.bounce : ℤ) =
      bounce3BlueStepsFormula (a : ℤ) (c : ℤ) (D.blueSteps 0 : ℤ) (D.blueSteps 1 : ℤ) := by
  let b := D.blueSteps 0; let d := D.blueSteps 1; let f := D.blueSteps 2
  obtain ⟨hb, h01, _⟩ := D.blueSteps_three_bounds
  have hd : d ≤ (a - b) + c := by omega
  have hcols : D.blueCols = List.replicate b (0 : Fin 3) ++
      (List.replicate d (1 : Fin 3) ++ List.replicate f (2 : Fin 3)) := by
    have hfr : List.finRange 3 = [0, 1, 2] := by decide
    simp [KDyckPath.blueCols, hfr, b, d, f]
  let c0 : Fin 3 := ⟨0, Nat.zero_lt_succ 2⟩
  have hcol0 : bounceAux ![a, c, e] D.blueCols = 2 * b +
      bounceAux ![a - b, c, e] (List.replicate d (1 : Fin 3) ++ List.replicate f (2 : Fin 3)) := by
    rw [hcols]
    have hz := bounceAux_col_zero (hn := Nat.zero_lt_succ 2) ![a, c, e] (b := b)
      (by simpa using hb) (List.replicate d (1 : Fin 3) ++ List.replicate f (2 : Fin 3))
    have hupd : Function.update (![a, c, e] : Fin 3 → ℕ) c0
        ((![a, c, e] : Fin 3 → ℕ) c0 - b) = ![a - b, c, e] := by ext j; fin_cases j <;> rfl
    change bounceAux ![a, c, e] (List.replicate b c0 ++ _) = _; rw [hz, hupd]; ring
  rw [KDyckPath.bounce, hcol0, bounce3BlueStepsFormula]
  change ((2 * b + bounceAux ![a - b, c, e] _) : ℤ) =
    if 2 * min ((a : ℤ) - b) c ≤ d then 2 * (b : ℤ) + d - min ((a : ℤ) - b) c
    else 2 * (b : ℤ) + ⌈((d : ℤ) : ℚ) / 2⌉
  have hmin : ((min (a - b) c : ℕ) : ℤ) = min ((a : ℤ) - b) c := by
    rw [Nat.cast_min, Nat.cast_sub hb]
  split_ifs with hcondZ
  · have hcond : 2 * min (a - b) c ≤ d := by rw [← hmin] at hcondZ; exact_mod_cast hcondZ
    rw [bounceAux_fin3_col_one_ge (a - b) c e d f hd hcond]
    have hle_d : min (a - b) c ≤ d := by omega
    push_cast [Nat.cast_sub hle_d]; rw [Nat.cast_sub hb]; ring
  · have hcond : ¬ 2 * min (a - b) c ≤ d := by rw [← hmin] at hcondZ; exact_mod_cast hcondZ
    rw [bounceAux_fin3_col_one_lt (a - b) c e d f (Nat.lt_of_not_ge hcond)]; push_cast; ring
/-- Closed-form bounce formula $\mathrm{bounce}(D) = b(r_2, r_3)$ for length-$3$ $\vec{k}$-Dyck
paths `D : KDyckPath ![k₁, k₂, k₃]`. -/
theorem bounce_three_eq_redRank (k₁ k₂ k₃ : ℕ) (D : KDyckPath ![k₁, k₂, k₃]) :
    (D.bounce : ℤ) =
      bounce3RedRankFormula (k₁ : ℤ) (k₂ : ℤ) (D.redRank 1 : ℤ) (D.redRank 2 : ℤ) := by
  rw [bounce_three_eq_blueSteps k₁ k₂ k₃ D]
  obtain ⟨hb0, hb01, _⟩ := D.blueSteps_three_bounds
  obtain ⟨hr1', hr2'⟩ := D.redRank_three_eq
  have hr1 : (D.redRank 1 : ℤ) = (k₁ : ℤ) - (D.blueSteps 0 : ℤ) := by omega
  have hr2 : (D.redRank 2 : ℤ) =
      (k₁ : ℤ) + (k₂ : ℤ) - (D.blueSteps 0 : ℤ) - (D.blueSteps 1 : ℤ) := by omega
  rw [bounce3BlueStepsFormula, bounce3RedRankFormula, hr1, hr2]
  have hsub1 : (k₁ : ℤ) - ((k₁ : ℤ) - (D.blueSteps 0 : ℤ)) = (D.blueSteps 0 : ℤ) := by ring
  have hsub2 : ((k₁ : ℤ) - (D.blueSteps 0 : ℤ)) + (k₂ : ℤ) -
      ((k₁ : ℤ) + (k₂ : ℤ) - (D.blueSteps 0 : ℤ) - (D.blueSteps 1 : ℤ)) =
      (D.blueSteps 1 : ℤ) := by ring
  rw [hsub1, hsub2]; split_ifs <;> ring

end Papers.arxiv_2104_04338
