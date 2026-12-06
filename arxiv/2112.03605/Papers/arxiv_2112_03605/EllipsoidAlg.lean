module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raymond Devillers, Ronny Tredup, "Some
   Basic Techniques allowing Petri Net Synthesis: Complexity and Algorithmic Issues",
   arXiv:2112.03605, https://arxiv.org/abs/2112.03605. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.LinearProgramming
public import CslibFrontier.Computability.PolyTime.Int.Table
public import Papers.arxiv_2112_03605.EllipsoidGeom
import CslibFrontier.Foundations.Algebra.BigOperators.Fin
import CslibFrontier.Foundations.Data.List.DotProduct
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.List.GetD

/-!
# Khachiyan's Finite-Precision Ellipsoid Algorithm: Exactness and State Bounds

Defines the fixed-point integer central-cut ellipsoid algorithm `lpFeasible` for
`Cslib.Complexity.LPFeasibility` and proves:

1. Exact soundness and completeness (`lpFeasible_eq_true_iff`).
2. Uniform entry-size bounds across all iterations (`run_iter_entry_bounds` and
   `run_iter_zero_width`), feeding directly into the multi-tape polynomial-time certificate in
   `Papers.arxiv_2112_03605.EllipsoidLP`.

## Main definitions

* `Papers.arxiv_2112_03605.EllipsoidLP.EllipsoidParam`, `EllipsoidState`,
  `encEllipsoidParam`, `encEllipsoidState`.
* `Papers.arxiv_2112_03605.EllipsoidLP.lpFeasible`: integer finite-precision ellipsoid decider.

## Main results

* `Papers.arxiv_2112_03605.EllipsoidLP.lpFeasible_eq_true_iff`: exact correctness of
  `lpFeasible`.
* `Papers.arxiv_2112_03605.EllipsoidLP.run_iter_entry_bounds`: uniform bit-size invariant on all
  intermediate ellipsoid centers and shape matrices.
-/

public section

namespace Papers.arxiv_2112_03605

namespace EllipsoidLP

open Cslib Cslib.Complexity Matrix MeasureTheory Finset
open Turing.MultiTapeTM Mathlib.Tactic.Matrix
open EllipsoidGeom

/-! ### Preprocessing and parameter schedules -/

/-- Test whether all listed coefficients of a linear inequality are zero. -/
@[expose] def isZeroRow (c : LinearInequality) : Bool :=
  c.coeffs.all fun z => decide (z = 0)

/-- Test whether a system contains an unsatisfiable all-zero inequality `0 ≤ t` with `t < 0`. -/
@[expose] def hasBadZeroRow (C : List LinearInequality) : Bool :=
  C.any fun c => isZeroRow c && decide (c.bound < 0)

/-- Retain only rows that have at least one nonzero coefficient. -/
@[expose] def nonZeroRows (C : List LinearInequality) : List LinearInequality :=
  C.filter fun c => !isZeroRow c

/-- Maximum of a list of natural numbers (or `0` on `[]`). -/
@[expose] def listMaxNat (l : List ℕ) : ℕ :=
  l.foldl max 0

/-- Maximum row length of a linear inequality system. -/
@[expose] def maxWidth (C : List LinearInequality) : ℕ :=
  listMaxNat (C.map fun c => c.coeffs.length)

/-- Maximum binary bit-size among all coefficients and right-hand sides of `C`. -/
@[expose] def maxBits (C : List LinearInequality) : ℕ :=
  listMaxNat (C.map fun c =>
    max c.bound.natAbs.size (listMaxNat (c.coeffs.map fun z => z.natAbs.size)))

/-- Combined unary size parameter `S = m + n + b + 1`. -/
@[expose] def sizeParam (C : List LinearInequality) : ℕ :=
  C.length + maxWidth C + maxBits C + 1

/-- Exponent `E = (3S + 3)(6S)` bounding basic solutions and Farkas certificates. -/
@[expose] def expE (S : ℕ) : ℕ := (3 * S + 3) * (6 * S)

/-- Perturbation precision `q = E + S + 2`. -/
@[expose] def expQ (S : ℕ) : ℕ := expE S + S + 2

/-- Initial ball radius exponent `R = 2^(E + S + 1)`. -/
@[expose] def expR (S : ℕ) : ℕ := expE S + S + 1

/-- Number of ellipsoid iterations `N = 4 n (n + 1) (2E + 4S + 3) + 1`. -/
@[expose] def numSteps (n S : ℕ) : ℕ := 4 * n * (n + 1) * (2 * expE S + 4 * S + 3) + 1

/-- Half fixed-point precision `h = N + 2S + 4` (scale factor `2^(2h)`). -/
@[expose] def expH (n S : ℕ) : ℕ := numSteps n S + 2 * S + 4

/-- Extra square-root precision `t = E + S + N + 2h + 4`. -/
@[expose] def expT (n S : ℕ) : ℕ := expE S + S + numSteps n S + 2 * expH n S + 4

theorem sizeParam_eq (C : List LinearInequality) :
    sizeParam C = C.length + maxWidth C + maxBits C + 1 := rfl

theorem expE_eq (S : ℕ) : expE S = (3 * S + 3) * (6 * S) := rfl

theorem expR_eq (S : ℕ) : expR S = expE S + S + 1 := rfl

theorem numSteps_eq (n S : ℕ) :
    numSteps n S = 4 * n * (n + 1) * (2 * expE S + 4 * S + 3) + 1 := rfl

theorem expH_eq (n S : ℕ) : expH n S = numSteps n S + 2 * S + 4 := rfl

/-! ### Fixed-point state, parameters, and step function -/

/-- Precomputed fixed-point parameters shared across all ellipsoid iterations. -/
structure EllipsoidParam where
  /-- Filtered non-zero linear inequalities of the LP system. -/
  rows : List LinearInequality
  /-- Ambient dimension `n` of the LP variables. -/
  n : ℕ
  /-- Fixed-point scale `2^(2h)`. -/
  p2 : ℤ
  /-- Slack perturbation `2^(2h - q)` for strict-to-weak feasibility reduction. -/
  pq : ℤ
  /-- Bounding-box threshold `(2^E + 1) * 2^(2h)`. -/
  boxLim : ℤ
  /-- Precision shift `2^(h + t)` for rational rounding. -/
  shiftHT : ℤ
  /-- Denominator shift `2^(2t)` for shape-matrix updates. -/
  shift2T : ℕ

/-- Encoding of `EllipsoidParam`. -/
enc_structure encEllipsoidParam : EllipsoidParam where
  rows : LPFeasibility.encSystem,
  n : encUnary,
  p2 : encIntBin,
  pq : encIntBin,
  boxLim : encIntBin,
  shiftHT : encIntBin,
  shift2T : encNat

/-- Fixed-point state `(found, center, shape)` of the ellipsoid method. -/
structure EllipsoidState where
  /-- Whether a feasible center has already been detected. -/
  found : Bool
  /-- Scaled center vector `x ∈ ℤ^n`. -/
  center : List ℤ
  /-- Scaled positive-definite shape matrix `A ∈ ℤ^{n × n}`. -/
  shape : List (List ℤ)

/-- Encoding of `EllipsoidState`. -/
enc_structure encEllipsoidState : EllipsoidState where
  found : encBool,
  center : (encList encIntBin),
  shape : encIntTable

/-- Precompute the fixed-point parameters for a filtered system `C'`. -/
@[expose] def makeParamOf (C' : List LinearInequality) : EllipsoidParam :=
  let n := maxWidth C'
  let S := sizeParam C'
  let E := expE S
  let q := expQ S
  let h := expH n S
  let t := expT n S
  let p2 : ℤ := ((2 ^ (2 * h) : ℕ) : ℤ)
  { rows := C'
    n := n
    p2 := p2
    pq := ((2 ^ (2 * h - q) : ℕ) : ℤ)
    boxLim := (((2 ^ E + 1 : ℕ) : ℤ) * p2)
    shiftHT := ((2 ^ (h + t) : ℕ) : ℤ)
    shift2T := 2 ^ (2 * t) }

/-- Initial diagonal entry `2^(2 * expR S + 2 * expH n S)` for a filtered system `C'`. -/
@[expose] def initDiagOf (C' : List LinearInequality) : ℤ :=
  ((2 ^ (2 * expR (sizeParam C') + 2 * expH (maxWidth C') (sizeParam C')) : ℕ) : ℤ)

/-- Initial fixed-point ellipsoid `E(R² • 1, 0)` scaled by `2^(2h)`. -/
@[expose] def initStateOf (C' : List LinearInequality) : EllipsoidState :=
  let n := maxWidth C'
  { found := false
    center := List.replicate n 0
    shape := tabulateTable n n fun i j => if i == j then initDiagOf C' else 0 }

/-- Iteration count for a filtered system `C'`. -/
@[expose] def stepCountOf (C' : List LinearInequality) : ℕ :=
  numSteps (maxWidth C') (sizeParam C')

/-- Integer separation oracle for `perturbedPolytope` at scaled center `center / 2^(2h)`. -/
@[expose] def findSeparator (par : EllipsoidParam) (center : List ℤ) : Option (List ℤ) :=
  let badRow := par.rows.find? fun c =>
    decide (par.p2 * c.bound + par.pq < ListMatrix.dotProduct par.n c.coeffs center)
  badRow.elim
    (let badHi := (List.range par.n).find? fun j => decide (par.boxLim < center.getD j 0)
     badHi.elim
      (let badLo := (List.range par.n).find? fun j => decide (center.getD j 0 < -par.boxLim)
       badLo.elim none fun j =>
         some ((List.range par.n).map fun k => if k == j then (-1 : ℤ) else 0))
      fun j => some ((List.range par.n).map fun k => if k == j then (1 : ℤ) else 0))
    fun c => some ((List.range par.n).map fun j => c.coeffs.getD j 0)

/-- One fixed-point rounded central-cut ellipsoid update. -/
@[expose] def ellipsoidStep (par : EllipsoidParam) (st : EllipsoidState) : EllipsoidState :=
  if st.found then st
  else
    (findSeparator par st.center).elim
      { st with found := true }
      fun a =>
        let u : List ℤ := (List.range par.n).map fun i =>
          ListMatrix.dotProduct par.n (st.shape.getD i []) a
        let s : ℤ := ListMatrix.dotProduct par.n a u
        if decide (s ≤ 0) then st
        else
          let r_s : ℕ := Nat.sqrt (s.toNat * par.shift2T)
          let newCenter : List ℤ := (List.range par.n).map fun i =>
            st.center.getD i 0 - intDivNat (u.getD i 0 * par.shiftHT) ((par.n + 1) * r_s)
          let newShape : List (List ℤ) :=
            if decide (par.n ≤ 1) then
              tabulateTable par.n par.n fun i j => intDivNat (19 * rowEntry st.shape i j) 64
            else
              let nZ : ℤ := (par.n : ℤ)
              let factor : ℤ := (8 * nZ * (nZ + 1) + 3) * (nZ * nZ)
              let den : ℕ :=
                8 * par.n * (par.n + 1) * (par.n * par.n - 1) * (par.n + 1) * s.toNat
              tabulateTable par.n par.n fun i j =>
                intDivNat
                  (factor * ((nZ + 1) * s * rowEntry st.shape i j -
                    2 * u.getD i 0 * u.getD j 0))
                  den
          ⟨false, newCenter, newShape⟩

/-- Execute `stepCountOf (nonZeroRows C)` finite-precision ellipsoid iterations. -/
@[expose] def runEllipsoid (C : List LinearInequality) : EllipsoidState :=
  let C' := nonZeroRows C
  (ellipsoidStep (makeParamOf C'))^[stepCountOf C'] (initStateOf C')

/-- Polynomial-time decider for rational LP feasibility via Khachiyan's ellipsoid method. -/
@[expose] def lpFeasible (C : List LinearInequality) : Bool :=
  if hasBadZeroRow C then false
  else if decide (maxWidth (nonZeroRows C) = 0) then true
  else (runEllipsoid C).found

/-! ### Accessor lemmas (preventing WHNF reduction of large powers of two) -/

private lemma makeParamOf_rows (C' : List LinearInequality) : (makeParamOf C').rows = C' := rfl
private lemma makeParamOf_n (C' : List LinearInequality) : (makeParamOf C').n = maxWidth C' := rfl
private lemma makeParamOf_p2 (C' : List LinearInequality) :
    (makeParamOf C').p2 = ((2 ^ (2 * expH (maxWidth C') (sizeParam C')) : ℕ) : ℤ) := rfl
private lemma makeParamOf_pq (C' : List LinearInequality) :
    (makeParamOf C').pq =
      ((2 ^ (2 * expH (maxWidth C') (sizeParam C') - expQ (sizeParam C')) : ℕ) : ℤ) := rfl
private lemma makeParamOf_boxLim (C' : List LinearInequality) :
    (makeParamOf C').boxLim =
      ((2 ^ expE (sizeParam C') + 1 : ℕ) : ℤ) *
        ((2 ^ (2 * expH (maxWidth C') (sizeParam C')) : ℕ) : ℤ) := rfl
private lemma makeParamOf_shiftHT (C' : List LinearInequality) :
    (makeParamOf C').shiftHT =
      ((2 ^ (expH (maxWidth C') (sizeParam C') + expT (maxWidth C') (sizeParam C')) : ℕ) : ℤ) := rfl
private lemma makeParamOf_shift2T (C' : List LinearInequality) :
    (makeParamOf C').shift2T = 2 ^ (2 * expT (maxWidth C') (sizeParam C')) := rfl

private lemma initStateOf_found (C' : List LinearInequality) :
    (initStateOf C').found = false := rfl
private lemma initStateOf_center (C' : List LinearInequality) :
    (initStateOf C').center = List.replicate (maxWidth C') 0 := rfl
private lemma initStateOf_shape (C' : List LinearInequality) :
    (initStateOf C').shape =
      tabulateTable (maxWidth C') (maxWidth C') fun i j => if i == j then initDiagOf C' else 0 :=
  rfl

/-! ### List maximum and preprocessing properties -/

private lemma foldl_max_ge_init (l : List ℕ) (a : ℕ) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons x xs ih => exact (Nat.le_max_left a x).trans (ih (max a x))

private lemma le_foldl_max_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) (a : ℕ) :
    x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · exact (Nat.le_max_right a x).trans (foldl_max_ge_init ys (max a x))
    · exact ih hmem (max a y)

private lemma foldl_max_le {l : List ℕ} {a B : ℕ} (ha : a ≤ B) (hl : ∀ x ∈ l, x ≤ B) :
    l.foldl max a ≤ B := by
  induction l generalizing a with
  | nil => exact ha
  | cons y ys ih =>
    exact ih (max_le ha (hl y (List.mem_cons_self ..)))
      fun x hx => hl x (List.mem_cons_of_mem _ hx)

lemma le_listMaxNat_of_mem {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ listMaxNat l :=
  le_foldl_max_of_mem hx 0

lemma listMaxNat_le {l : List ℕ} {B : ℕ} (hl : ∀ x ∈ l, x ≤ B) : listMaxNat l ≤ B :=
  foldl_max_le (Nat.zero_le B) hl

private lemma coeffs_length_le_maxWidth {C : List LinearInequality} {c : LinearInequality}
    (hc : c ∈ C) : c.coeffs.length ≤ maxWidth C :=
  le_listMaxNat_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩)

private lemma abs_coeff_le_two_pow_maxBits {C : List LinearInequality} {c : LinearInequality}
    (hc : c ∈ C) {z : ℤ} (hz : z ∈ c.coeffs) :
    |z| ≤ ((2 ^ maxBits C : ℕ) : ℤ) := by
  have h1 : z.natAbs.size ≤ maxBits C := by
    have hmem : z.natAbs.size ∈ c.coeffs.map (fun w => w.natAbs.size) :=
      List.mem_map.mpr ⟨z, hz, rfl⟩
    have h2 : z.natAbs.size ≤ listMaxNat (c.coeffs.map fun w => w.natAbs.size) :=
      le_listMaxNat_of_mem hmem
    have h3 : max c.bound.natAbs.size (listMaxNat (c.coeffs.map fun w => w.natAbs.size)) ≤
        maxBits C :=
      le_listMaxNat_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩)
    exact (h2.trans (Nat.le_max_right _ _)).trans h3
  have hlt : z.natAbs < 2 ^ z.natAbs.size := Nat.lt_size_self _
  have hpow : 2 ^ z.natAbs.size ≤ 2 ^ maxBits C := Nat.pow_le_pow_right (by norm_num) h1
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (hlt.trans_le hpow).le

private lemma abs_bound_le_two_pow_maxBits {C : List LinearInequality} {c : LinearInequality}
    (hc : c ∈ C) : |c.bound| ≤ ((2 ^ maxBits C : ℕ) : ℤ) := by
  have h1 : c.bound.natAbs.size ≤ maxBits C := by
    have h3 : max c.bound.natAbs.size (listMaxNat (c.coeffs.map fun w => w.natAbs.size)) ≤
        maxBits C :=
      le_listMaxNat_of_mem (List.mem_map.mpr ⟨c, hc, rfl⟩)
    exact (Nat.le_max_left _ _).trans h3
  have hlt : c.bound.natAbs < 2 ^ c.bound.natAbs.size := Nat.lt_size_self _
  have hpow : 2 ^ c.bound.natAbs.size ≤ 2 ^ maxBits C := Nat.pow_le_pow_right (by norm_num) h1
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (hlt.trans_le hpow).le

private lemma abs_matrix_le_maxBits (C : List LinearInequality) (i : Fin C.length)
    (j : Fin (maxWidth C)) :
    |LPFeasibility.matrix C (maxWidth C) i j| ≤ ((2 ^ maxBits C : ℕ) : ℤ) := by
  simp only [LPFeasibility.matrix, of_apply]
  by_cases hj : (j : ℕ) < C[i.1].coeffs.length
  · exact abs_coeff_le_two_pow_maxBits (List.getElem_mem i.2) (List.getD_mem 0 hj)
  · rw [List.getD_eq_default _ _ (not_lt.1 hj), abs_zero]
    positivity

private lemma abs_rhs_le_maxBits (C : List LinearInequality) (i : Fin C.length) :
    |LPFeasibility.rhs C i| ≤ ((2 ^ maxBits C : ℕ) : ℤ) :=
  abs_bound_le_two_pow_maxBits (List.getElem_mem i.2)

private lemma isZeroRow_eq_true_iff (c : LinearInequality) :
    isZeroRow c = true ↔ ∀ j < c.coeffs.length, c.coeffs.getD j 0 = 0 := by
  simp only [isZeroRow, List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h j hj
    rw [List.getD_eq_getElem _ _ hj]
    exact h _ (List.getElem_mem hj)
  · intro h z hz
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    have h1 := h j hj
    rwa [List.getD_eq_getElem _ _ hj] at h1

private lemma sum_eq_zero_of_isZeroRow {c : LinearInequality} (hc : isZeroRow c = true)
    (x : ℕ → ℚ) :
    ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * x j = 0 := by
  refine Finset.sum_eq_zero fun j hj => ?_
  rw [(isZeroRow_eq_true_iff c).mp hc j (Finset.mem_range.mp hj), Int.cast_zero, zero_mul]

private lemma not_mem_of_hasBadZeroRow {C : List LinearInequality} (h : hasBadZeroRow C = true) :
    C ∉ LPFeasibility := by
  simp only [hasBadZeroRow, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨c, hcC, hz, hneg⟩ := h
  rintro ⟨x, hx⟩
  have h1 := hx c hcC
  rw [sum_eq_zero_of_isZeroRow hz x] at h1
  have h2 : (c.bound : ℚ) < 0 := by exact_mod_cast hneg
  linarith

private lemma mem_iff_nonZeroRows {C : List LinearInequality} (h : hasBadZeroRow C = false) :
    C ∈ LPFeasibility ↔ nonZeroRows C ∈ LPFeasibility := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, fun c hc => hx c (List.mem_of_mem_filter hc)⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, fun c hc => ?_⟩
    by_cases hz : isZeroRow c = true
    · rw [sum_eq_zero_of_isZeroRow hz x]
      have hnb : ¬ (c.bound < 0) := by
        intro hlt
        have htrue : hasBadZeroRow C = true := by
          simp only [hasBadZeroRow, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨c, hc, hz, hlt⟩
        rw [htrue] at h
        cases h
      exact_mod_cast (not_lt.mp hnb)
    · exact hx c (List.mem_filter.mpr ⟨hc, by simp [hz]⟩)

private lemma mem_of_maxWidth_nonZeroRows_eq_zero {C : List LinearInequality}
    (hbad : hasBadZeroRow C = false) (h0 : maxWidth (nonZeroRows C) = 0) :
    C ∈ LPFeasibility := by
  rw [mem_iff_nonZeroRows hbad]
  refine ⟨fun _ => 0, fun c hc => ?_⟩
  have hlen : c.coeffs.length = 0 := Nat.eq_zero_of_le_zero (h0 ▸ coeffs_length_le_maxWidth hc)
  have hz : isZeroRow c = true := by
    rw [isZeroRow_eq_true_iff]
    intro j hj
    omega
  have hfilt := (List.mem_filter.mp hc).2
  simp [hz] at hfilt

/-! ### Real interpretation and separation oracle correctness -/

private noncomputable def toVec (n h : ℕ) (c : List ℤ) : Fin n → ℝ :=
  fun j => (c.getD j.1 0 : ℝ) / (2 : ℝ) ^ (2 * h)

private noncomputable def toMat (n h : ℕ) (M : List (List ℤ)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (rowEntry M i.1 j.1 : ℝ) / (2 : ℝ) ^ (2 * h)

private lemma sum_map_range_eq_fin_sum {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ∀ n : ℕ, (List.map f (List.range n)).sum = ∑ j : Fin n, f j.1
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      sum_map_range_eq_fin_sum f n, Fin.sum_univ_castSucc]
    rfl

private lemma listDotProduct_eq_fin_sum {n : ℕ} (a b : List ℤ) :
    ListMatrix.dotProduct n a b = ∑ j : Fin n, a.getD j.1 0 * b.getD j.1 0 := by
  rw [ListMatrix.dotProduct_eq_sum_map_range, sum_map_range_eq_fin_sum]

private lemma expQ_le_two_mul_expH {n S : ℕ} (hn : 1 ≤ n) : expQ S ≤ 2 * expH n S := by
  unfold expQ expH numSteps
  have h1 : 1 ≤ n * (n + 1) := by nlinarith
  nlinarith

private lemma param_real_identities (C' : List LinearInequality) (hn : 1 ≤ maxWidth C') :
    let n := maxWidth C'
    let S := sizeParam C'
    let h := expH n S
    let E := expE S
    let q := expQ S
    let par := makeParamOf C'
    (par.p2 : ℝ) = (2 : ℝ) ^ (2 * h) ∧
    (par.pq : ℝ) / (2 : ℝ) ^ (2 * h) = (1 : ℝ) / (2 : ℝ) ^ q ∧
    (par.boxLim : ℝ) = ((2 : ℝ) ^ E + 1) * (2 : ℝ) ^ (2 * h) := by
  intro n S h E q par
  have hq_le : q ≤ 2 * h := expQ_le_two_mul_expH hn
  have h22h_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * h) := by positivity
  have hp2 : (par.p2 : ℝ) = (2 : ℝ) ^ (2 * h) := by
    rw [show par = makeParamOf C' from rfl, makeParamOf_p2]
    push_cast; rfl
  have hpq : (par.pq : ℝ) / (2 : ℝ) ^ (2 * h) = (1 : ℝ) / (2 : ℝ) ^ q := by
    rw [show par = makeParamOf C' from rfl, makeParamOf_pq]
    push_cast
    change (2 : ℝ) ^ (2 * h - q) / (2 : ℝ) ^ (2 * h) = (1 : ℝ) / (2 : ℝ) ^ q
    rw [show (2 : ℝ) ^ (2 * h) = (2 : ℝ) ^ (2 * h - q) * (2 : ℝ) ^ q by
      rw [← pow_add, Nat.sub_add_cancel hq_le]]
    field_simp
  have hbox : (par.boxLim : ℝ) = ((2 : ℝ) ^ E + 1) * (2 : ℝ) ^ (2 * h) := by
    rw [show par = makeParamOf C' from rfl, makeParamOf_boxLim]
    push_cast; rfl
  exact ⟨hp2, hpq, hbox⟩

private lemma findSeparator_eq_none_iff (C' : List LinearInequality) (center : List ℤ)
    (hn : 1 ≤ maxWidth C') :
    let n := maxWidth C'
    let S := sizeParam C'
    findSeparator (makeParamOf C') center = none ↔
      toVec n (expH n S) center ∈
        perturbedPolytope (LPFeasibility.matrix C' n) (LPFeasibility.rhs C') (expE S) (expQ S) := by
  intro n S
  set par := makeParamOf C'
  set h := expH n S
  set E := expE S
  set q := expQ S
  have h22h_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * h) := by positivity
  obtain ⟨hp2_eq, hpq_eq, hbox_eq⟩ := param_real_identities C' hn
  have hpar_rows : par.rows = C' := makeParamOf_rows C'
  have hpar_n : par.n = n := makeParamOf_n C'
  unfold findSeparator
  rw [hpar_rows, hpar_n]
  cases hrow : C'.find? (fun c =>
      decide (par.p2 * c.bound + par.pq < ListMatrix.dotProduct n c.coeffs center)) with
  | some c =>
    simp only [Option.elim_some, reduceCtorEq, false_iff]
    have hc_mem : c ∈ C' := List.mem_of_find?_eq_some hrow
    have hc_bad : par.p2 * c.bound + par.pq < ListMatrix.dotProduct n c.coeffs center := by
      simpa only [decide_eq_true_eq] using List.find?_some hrow
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc_mem
    rintro ⟨hfeas, _⟩
    have hfi := hfeas ⟨i, hi⟩
    have hdot : ((LPFeasibility.matrix C' n).map (Int.cast : ℤ → ℝ) *ᵥ
        toVec n h center) ⟨i, hi⟩ =
        ((ListMatrix.dotProduct n C'[i].coeffs center : ℤ) : ℝ) / (2 : ℝ) ^ (2 * h) := by
      rw [listDotProduct_eq_fin_sum]
      simp only [mulVec, dotProduct, map_apply, LPFeasibility.matrix, of_apply, toVec,
        Int.cast_sum, Int.cast_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hbadR : (C'[i].bound : ℝ) + (1 : ℝ) / (2 : ℝ) ^ q <
        ((ListMatrix.dotProduct n C'[i].coeffs center : ℤ) : ℝ) / (2 : ℝ) ^ (2 * h) := by
      have h1 : ((par.p2 * C'[i].bound + par.pq : ℤ) : ℝ) <
          ((ListMatrix.dotProduct n C'[i].coeffs center : ℤ) : ℝ) := by exact_mod_cast hc_bad
      rw [lt_div_iff₀ h22h_pos]
      have h2 : ((C'[i].bound : ℝ) + (1 : ℝ) / (2 : ℝ) ^ q) * (2 : ℝ) ^ (2 * h) =
          ((par.p2 * C'[i].bound + par.pq : ℤ) : ℝ) := by
        rw [← hpq_eq, add_mul, div_mul_cancel₀ _ h22h_pos.ne', ← hp2_eq]
        push_cast; ring
      linarith
    have hfi' : ((ListMatrix.dotProduct n C'[i].coeffs center : ℤ) : ℝ) / (2 : ℝ) ^ (2 * h) ≤
        (C'[i].bound : ℝ) + (1 : ℝ) / (2 : ℝ) ^ q := by
      simpa only [LPFeasibility.rhs, hdot] using hfi
    linarith
  | none =>
    simp only [Option.elim_none]
    cases hhi : (List.range n).find? (fun j => decide (par.boxLim < center.getD j 0)) with
    | some j =>
      simp only [Option.elim_some, reduceCtorEq, false_iff]
      have hj_lt : j < n := List.mem_range.mp (List.mem_of_find?_eq_some hhi)
      have hj_bad : par.boxLim < center.getD j 0 := by
        simpa only [decide_eq_true_eq] using List.find?_some hhi
      rintro ⟨_, hbox⟩
      have hbj := (abs_le.mp (hbox ⟨j, hj_lt⟩)).2
      have h1 : (par.boxLim : ℝ) < (center.getD j 0 : ℝ) := by exact_mod_cast hj_bad
      have h2 : (center.getD j 0 : ℝ) ≤ ((2 : ℝ) ^ E + 1) * (2 : ℝ) ^ (2 * h) := by
        have := (div_le_iff₀ h22h_pos).mp hbj
        simpa only [toVec] using this
      linarith
    | none =>
      simp only [Option.elim_none]
      cases hlo : (List.range n).find? (fun j => decide (center.getD j 0 < -par.boxLim)) with
      | some j =>
        simp only [Option.elim_some, reduceCtorEq, false_iff]
        have hj_lt : j < n := List.mem_range.mp (List.mem_of_find?_eq_some hlo)
        have hj_bad : center.getD j 0 < -par.boxLim := by
          simpa only [decide_eq_true_eq] using List.find?_some hlo
        rintro ⟨_, hbox⟩
        have hbj := (abs_le.mp (hbox ⟨j, hj_lt⟩)).1
        have h1 : (center.getD j 0 : ℝ) < -(par.boxLim : ℝ) := by exact_mod_cast hj_bad
        have h2 : -(((2 : ℝ) ^ E + 1) * (2 : ℝ) ^ (2 * h)) ≤ (center.getD j 0 : ℝ) := by
          have := (le_div_iff₀ h22h_pos).mp hbj
          simpa only [toVec, neg_mul] using this
        linarith
      | none =>
        simp only [Option.elim_none, true_iff]
        refine ⟨fun i => ?_, fun j => ?_⟩
        · have hnot := List.find?_eq_none.mp hrow C'[i.1] (List.getElem_mem i.2)
          simp only [decide_eq_true_eq, not_lt] at hnot
          have hdot : ((LPFeasibility.matrix C' n).map (Int.cast : ℤ → ℝ) *ᵥ
              toVec n h center) i =
              ((ListMatrix.dotProduct n C'[i.1].coeffs center : ℤ) : ℝ) / (2 : ℝ) ^ (2 * h) := by
            rw [listDotProduct_eq_fin_sum]
            simp only [mulVec, dotProduct, map_apply, LPFeasibility.matrix, of_apply, toVec,
              Int.cast_sum, Int.cast_mul, Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
          rw [hdot, div_le_iff₀ h22h_pos]
          have h1 : ((ListMatrix.dotProduct n C'[i.1].coeffs center : ℤ) : ℝ) ≤
              ((par.p2 * C'[i.1].bound + par.pq : ℤ) : ℝ) := by exact_mod_cast hnot
          have h2 : ((par.p2 * C'[i.1].bound + par.pq : ℤ) : ℝ) =
              ((LPFeasibility.rhs C' i : ℝ) + (1 : ℝ) / (2 : ℝ) ^ q) * (2 : ℝ) ^ (2 * h) := by
            rw [← hpq_eq, add_mul, div_mul_cancel₀ _ h22h_pos.ne', ← hp2_eq]
            simp only [LPFeasibility.rhs]
            push_cast; ring
          linarith
        · have hnot_hi := List.find?_eq_none.mp hhi j.1 (List.mem_range.mpr j.2)
          have hnot_lo := List.find?_eq_none.mp hlo j.1 (List.mem_range.mpr j.2)
          simp only [decide_eq_true_eq, not_lt] at hnot_hi hnot_lo
          rw [abs_le]
          constructor
          · rw [toVec, le_div_iff₀ h22h_pos]
            have h1 : -(par.boxLim : ℝ) ≤ (center.getD j.1 0 : ℝ) := by exact_mod_cast hnot_lo
            linarith
          · rw [toVec, div_le_iff₀ h22h_pos]
            have h1 : (center.getD j.1 0 : ℝ) ≤ (par.boxLim : ℝ) := by exact_mod_cast hnot_hi
            linarith

private lemma findSeparator_eq_some_spec (C' : List LinearInequality)
    (hC'_nz : ∀ c ∈ C', isZeroRow c = false) (center a : List ℤ)
    (hn : 1 ≤ maxWidth C')
    (hsep : findSeparator (makeParamOf C') center = some a) :
    let n := maxWidth C'
    let S := sizeParam C'
    let aR : Fin n → ℝ := fun j => (a.getD j.1 0 : ℝ)
    a.length = n ∧ aR ≠ 0 ∧
      ∀ x ∈ perturbedPolytope (LPFeasibility.matrix C' n) (LPFeasibility.rhs C') (expE S) (expQ S),
        aR ⬝ᵥ x < aR ⬝ᵥ toVec n (expH n S) center := by
  intro n S aR
  set par := makeParamOf C'
  set h := expH n S
  set E := expE S
  set q := expQ S
  have h22h_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * h) := by positivity
  obtain ⟨hp2_eq, hpq_eq, hbox_eq⟩ := param_real_identities C' hn
  have hpar_rows : par.rows = C' := makeParamOf_rows C'
  have hpar_n : par.n = n := makeParamOf_n C'
  unfold findSeparator at hsep
  rw [hpar_rows, hpar_n] at hsep
  cases hrow : C'.find? (fun c =>
      decide (par.p2 * c.bound + par.pq < ListMatrix.dotProduct n c.coeffs center)) with
  | some c =>
    simp only [hrow, Option.elim_some, Option.some.injEq] at hsep
    subst hsep
    have hc_mem : c ∈ C' := List.mem_of_find?_eq_some hrow
    have hc_bad : par.p2 * c.bound + par.pq < ListMatrix.dotProduct n c.coeffs center := by
      simpa only [decide_eq_true_eq] using List.find?_some hrow
    have ha_get (j : Fin n) : aR j = (c.coeffs.getD j.1 0 : ℝ) := by
      simp only [aR]
      rw [List.getD_eq_getElem _ _ (by simp [j.2])]
      simp
    refine ⟨by simp, ?_, ?_⟩
    · intro hzero
      have hnz : isZeroRow c = false := hC'_nz c hc_mem
      have htrue : isZeroRow c = true := by
        rw [isZeroRow_eq_true_iff]
        intro j hj
        have hlt : j < n := hj.trans_le (coeffs_length_le_maxWidth hc_mem)
        have hzj : aR ⟨j, hlt⟩ = 0 := congrFun hzero ⟨j, hlt⟩
        rw [ha_get ⟨j, hlt⟩] at hzj
        exact_mod_cast hzj
      rw [htrue] at hnz
      cases hnz
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc_mem
      have hxi : aR ⬝ᵥ x ≤ (C'[i].bound : ℝ) + (1 : ℝ) / (2 : ℝ) ^ q := by
        have h1 := hx.1 ⟨i, hi⟩
        have hax : aR ⬝ᵥ x =
            ((LPFeasibility.matrix C' n).map (Int.cast : ℤ → ℝ) *ᵥ x) ⟨i, hi⟩ := by
          simp only [dotProduct, mulVec, map_apply, LPFeasibility.matrix, of_apply]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ha_get j]
        simpa only [LPFeasibility.rhs, hax] using h1
      have hdot : aR ⬝ᵥ toVec n h center =
          ((ListMatrix.dotProduct n C'[i].coeffs center : ℤ) : ℝ) / (2 : ℝ) ^ (2 * h) := by
        rw [listDotProduct_eq_fin_sum]
        simp only [dotProduct, toVec, Int.cast_sum, Int.cast_mul, Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [ha_get j]; ring
      have hbadR : (C'[i].bound : ℝ) + (1 : ℝ) / (2 : ℝ) ^ q < aR ⬝ᵥ toVec n h center := by
        rw [hdot, lt_div_iff₀ h22h_pos]
        have h1 : ((par.p2 * C'[i].bound + par.pq : ℤ) : ℝ) <
            ((ListMatrix.dotProduct n C'[i].coeffs center : ℤ) : ℝ) := by exact_mod_cast hc_bad
        have h2 : ((C'[i].bound : ℝ) + (1 : ℝ) / (2 : ℝ) ^ q) * (2 : ℝ) ^ (2 * h) =
            ((par.p2 * C'[i].bound + par.pq : ℤ) : ℝ) := by
          rw [← hpq_eq, add_mul, div_mul_cancel₀ _ h22h_pos.ne', ← hp2_eq]
          push_cast; ring
        linarith
      linarith
  | none =>
    simp only [hrow, Option.elim_none] at hsep
    cases hhi : (List.range n).find? (fun j => decide (par.boxLim < center.getD j 0)) with
    | some j =>
      simp only [hhi, Option.elim_some, Option.some.injEq] at hsep
      subst hsep
      have hj_lt : j < n := List.mem_range.mp (List.mem_of_find?_eq_some hhi)
      have hj_bad : par.boxLim < center.getD j 0 := by
        simpa only [decide_eq_true_eq] using List.find?_some hhi
      have ha_get (k : Fin n) : aR k = if k = ⟨j, hj_lt⟩ then 1 else 0 := by
        simp only [aR]
        rw [List.getD_eq_getElem _ _ (by simp [k.2])]
        simp only [List.getElem_map, List.getElem_range]
        by_cases hkj : k = ⟨j, hj_lt⟩
        · subst hkj; simp
        · have hne : k.1 ≠ j := fun h => hkj (Fin.ext h)
          simp [hkj, hne]
      refine ⟨by simp, ?_, ?_⟩
      · intro hzero
        have h1 : aR ⟨j, hj_lt⟩ = 0 := congrFun hzero ⟨j, hj_lt⟩
        rw [ha_get ⟨j, hj_lt⟩] at h1
        norm_num at h1
      · intro x hx
        have hax : aR ⬝ᵥ x = x ⟨j, hj_lt⟩ := by
          simp [dotProduct, ha_get]
        have hac : aR ⬝ᵥ toVec n h center = (center.getD j 0 : ℝ) / (2 : ℝ) ^ (2 * h) := by
          simp [dotProduct, ha_get, toVec]
        have hxj : x ⟨j, hj_lt⟩ ≤ (2 : ℝ) ^ E + 1 := (abs_le.mp (hx.2 ⟨j, hj_lt⟩)).2
        have h1 : (par.boxLim : ℝ) < (center.getD j 0 : ℝ) := by exact_mod_cast hj_bad
        have h2 : (2 : ℝ) ^ E + 1 < (center.getD j 0 : ℝ) / (2 : ℝ) ^ (2 * h) := by
          rw [lt_div_iff₀ h22h_pos]; linarith
        linarith
    | none =>
      simp only [hhi, Option.elim_none] at hsep
      cases hlo : (List.range n).find? (fun j => decide (center.getD j 0 < -par.boxLim)) with
      | some j =>
        simp only [hlo, Option.elim_some, Option.some.injEq] at hsep
        subst hsep
        have hj_lt : j < n := List.mem_range.mp (List.mem_of_find?_eq_some hlo)
        have hj_bad : center.getD j 0 < -par.boxLim := by
          simpa only [decide_eq_true_eq] using List.find?_some hlo
        have ha_get (k : Fin n) : aR k = if k = ⟨j, hj_lt⟩ then -1 else 0 := by
          simp only [aR]
          rw [List.getD_eq_getElem _ _ (by simp [k.2])]
          simp only [List.getElem_map, List.getElem_range]
          by_cases hkj : k = ⟨j, hj_lt⟩
          · subst hkj; simp
          · have hne : k.1 ≠ j := fun h => hkj (Fin.ext h)
            simp [hkj, hne]
        refine ⟨by simp, ?_, ?_⟩
        · intro hzero
          have h1 : aR ⟨j, hj_lt⟩ = 0 := congrFun hzero ⟨j, hj_lt⟩
          rw [ha_get ⟨j, hj_lt⟩] at h1
          norm_num at h1
        · intro x hx
          have hax : aR ⬝ᵥ x = -x ⟨j, hj_lt⟩ := by
            simp [dotProduct, ha_get]
          have hac : aR ⬝ᵥ toVec n h center = -((center.getD j 0 : ℝ) / (2 : ℝ) ^ (2 * h)) := by
            simp [dotProduct, ha_get, toVec]
          have hxj : -((2 : ℝ) ^ E + 1) ≤ x ⟨j, hj_lt⟩ := (abs_le.mp (hx.2 ⟨j, hj_lt⟩)).1
          have h1 : (center.getD j 0 : ℝ) < -(par.boxLim : ℝ) := by exact_mod_cast hj_bad
          have h2 : (center.getD j 0 : ℝ) / (2 : ℝ) ^ (2 * h) < -((2 : ℝ) ^ E + 1) := by
            rw [div_lt_iff₀ h22h_pos]; linarith
          linarith
      | none =>
        rw [hlo] at hsep
        cases hsep

/-! ### Main loop invariant for Khachiyan's finite-precision ellipsoid method -/

/-- Loop invariant holding at step `k ≤ stepCountOf C'` when `maxWidth C' ≥ 1`. -/
private def EllipsoidInv (C' : List LinearInequality) (k : ℕ) (st : EllipsoidState) : Prop :=
  let n := maxWidth C'
  let S := sizeParam C'
  let h := expH n S
  let R : ℝ := (2 : ℝ) ^ expR S
  let A_mat := toMat n h st.shape
  let c_vec := toVec n h st.center
  let P := perturbedPolytope (LPFeasibility.matrix C' n) (LPFeasibility.rhs C') (expE S) (expQ S)
  st.center.length = n ∧
  IsTableShape n n st.shape ∧
  A_mat.IsSymm ∧
  A_mat.PosDef ∧
  ShapeLe ((R ^ 2 / (4 : ℝ) ^ k) • (1 : Matrix (Fin n) (Fin n) ℝ)) A_mat ∧
  ShapeLe A_mat ((R ^ 2 * (4 : ℝ) ^ k) • (1 : Matrix (Fin n) (Fin n) ℝ)) ∧
  (∀ j : Fin n, |c_vec j| ≤ 2 * R * (2 : ℝ) ^ k) ∧
  P ⊆ ellipsoid A_mat c_vec ∧
  ((st.found = true ∧ c_vec ∈ P) ∨
    (st.found = false ∧
      volume (ellipsoid A_mat c_vec) ≤
        ENNReal.ofReal (Real.exp (-(k : ℝ) / (4 * ((n : ℝ) + 1)))) *
          volume (ellipsoid ((R ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) 0)))

private lemma ellipsoidInv_zero (C' : List LinearInequality) (_hn : 1 ≤ maxWidth C') :
    EllipsoidInv C' 0 (initStateOf C') := by
  set n := maxWidth C'
  set S := sizeParam C'
  set h := expH n S
  set R : ℝ := (2 : ℝ) ^ expR S
  have hnS : n ≤ S := by unfold n S sizeParam; omega
  have h22h_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * h) := by positivity
  have hdiag_real : (initDiagOf C' : ℝ) / (2 : ℝ) ^ (2 * h) = R ^ 2 := by
    rw [initDiagOf]
    push_cast
    change (2 : ℝ) ^ (2 * expR S + 2 * h) / (2 : ℝ) ^ (2 * h) = R ^ 2
    rw [pow_add, mul_div_cancel_right₀ _ h22h_pos.ne', show R = (2 : ℝ) ^ expR S from rfl,
      ← pow_mul, mul_comm 2]
  have hmat_eq : toMat n h (initStateOf C').shape = (R ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    rw [initStateOf_shape]
    simp only [toMat, of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    rw [rowEntry_tabulateTable_of_lt _ i.2 j.2]
    by_cases hij : i = j
    · subst hij
      simp only [beq_self_eq_true, ↓reduceIte, mul_one]
      exact hdiag_real
    · have hne : (i.1 == j.1) = false := beq_false_of_ne (Fin.val_ne_of_ne hij)
      simp [hij, hne]
  have hvec_eq : toVec n h (initStateOf C').center = 0 := by
    ext j
    rw [toVec, initStateOf_center, Pi.zero_apply,
      List.getD_eq_getElem _ _ (by rw [List.length_replicate]; exact j.2), List.getElem_replicate]
    simp
  have hR_pos : (0 : ℝ) < R := by positivity
  have hpd : ((R ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := PosDef.sq_smul_one hR_pos.ne'
  refine ⟨by rw [initStateOf_center, List.length_replicate],
    by rw [initStateOf_shape]; exact isTableShape_tabulateTable n n _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmat_eq]; exact hpd.isHermitian.isSymm
  · rw [hmat_eq]; exact hpd
  · rw [hmat_eq, pow_zero, div_one]; exact ShapeLe.refl _
  · rw [hmat_eq, pow_zero, mul_one]; exact ShapeLe.refl _
  · intro j; rw [hvec_eq]; simp only [Pi.zero_apply, abs_zero]; positivity
  · rw [hmat_eq, hvec_eq, ellipsoid_sq_smul_one hR_pos.ne']
    intro x hx
    rw [Set.mem_ofPred_eq, sub_zero]
    have hcoord (j : Fin n) : (x j) ^ 2 ≤ ((2 : ℝ) ^ (expE S + 1)) ^ 2 := by
      have h1 : |x j| ≤ (2 : ℝ) ^ (expE S + 1) := by
        have h2E : (1 : ℝ) ≤ (2 : ℝ) ^ expE S := one_le_pow₀ (by norm_num)
        have hxj := hx.2 j
        rw [pow_succ]; linarith
      exact sq_le_sq.mpr (by
        rw [abs_of_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (expE S + 1))]
        exact h1)
    calc x ⬝ᵥ x = ∑ j : Fin n, (x j) ^ 2 := by
            simp only [dotProduct]
            exact Finset.sum_congr rfl fun j _ => (sq (x j)).symm
      _ ≤ ∑ _j : Fin n, ((2 : ℝ) ^ (expE S + 1)) ^ 2 := Finset.sum_le_sum fun j _ => hcoord j
      _ = (n : ℝ) * ((2 : ℝ) ^ (expE S + 1)) ^ 2 := by simp
      _ ≤ (2 : ℝ) ^ (2 * S) * ((2 : ℝ) ^ (expE S + 1)) ^ 2 := by
          have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ (2 * S) := by
            exact_mod_cast ((hnS.trans (by omega : S ≤ 2 * S)).trans Nat.lt_two_pow_self.le)
          exact mul_le_mul_of_nonneg_right hn2 (sq_nonneg _)
      _ = R ^ 2 := by
          simp only [R, expR, ← pow_mul]
          rw [← pow_add]
          congr 1; omega
  · right
    rw [initStateOf_found, hmat_eq, hvec_eq]
    refine ⟨rfl, ?_⟩
    simp only [Nat.cast_zero, neg_zero, zero_div, Real.exp_zero, ENNReal.ofReal_one, one_mul]
    exact le_rfl

private lemma ellipsoidInv_step (C' : List LinearInequality)
    (hC'_nz : ∀ c ∈ C', isZeroRow c = false) (hn : 1 ≤ maxWidth C')
    {k : ℕ} (hk : k < stepCountOf C') {st : EllipsoidState} (hinv : EllipsoidInv C' k st) :
    EllipsoidInv C' (k + 1) (ellipsoidStep (makeParamOf C') st) := by
  set n := maxWidth C'
  set S := sizeParam C'
  set E := expE S
  set q := expQ S
  set N := numSteps n S
  set h := expH n S
  set t := expT n S
  set R : ℝ := (2 : ℝ) ^ expR S
  set par := makeParamOf C'
  set P := perturbedPolytope (LPFeasibility.matrix C' n) (LPFeasibility.rhs C') E q
  obtain ⟨hclen, hshape, hsym, hpd, hlow, hupp, hcbnd, hPsub, hdisj⟩ := hinv
  have hS : 1 ≤ S := by unfold S sizeParam; omega
  have hnS : n ≤ S := by unfold n S sizeParam; omega
  have hkN : k < N := hk
  have hR_pos : (0 : ℝ) < R := by positivity
  have h22h_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * h) := by positivity
  have hlmin_pos : (0 : ℝ) < R ^ 2 / (4 : ℝ) ^ k := by positivity
  have hlmax_pos : (0 : ℝ) < R ^ 2 * (4 : ℝ) ^ k := by positivity
  have hlow_mono : ShapeLe ((R ^ 2 / (4 : ℝ) ^ (k + 1)) • (1 : Matrix (Fin n) (Fin n) ℝ))
      (toMat n h st.shape) := by
    intro v
    have h1 := hlow v
    have hvv : 0 ≤ v ⬝ᵥ v := by
      simpa [one_mulVec] using
        (PosDef.one (n := Fin n) (R := ℝ)).posSemidef.dotProduct_mulVec_nonneg v
    have hle : R ^ 2 / (4 : ℝ) ^ (k + 1) ≤ R ^ 2 / (4 : ℝ) ^ k :=
      div_le_div_of_nonneg_left (sq_nonneg R) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
    simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h1 ⊢
    exact (mul_le_mul_of_nonneg_right hle hvv).trans h1
  have hupp_mono : ShapeLe (toMat n h st.shape)
      ((R ^ 2 * (4 : ℝ) ^ (k + 1)) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    intro v
    have h1 := hupp v
    have hvv : 0 ≤ v ⬝ᵥ v := by
      simpa [one_mulVec] using
        (PosDef.one (n := Fin n) (R := ℝ)).posSemidef.dotProduct_mulVec_nonneg v
    have hle : R ^ 2 * (4 : ℝ) ^ k ≤ R ^ 2 * (4 : ℝ) ^ (k + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) (sq_nonneg R)
    simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h1 ⊢
    exact h1.trans (mul_le_mul_of_nonneg_right hle hvv)
  have hcbnd_mono : ∀ j : Fin n, |toVec n h st.center j| ≤ 2 * R * (2 : ℝ) ^ (k + 1) := by
    intro j
    have h1 := hcbnd j
    rw [pow_succ]
    have hpos : 0 ≤ 2 * R * (2 : ℝ) ^ k := by positivity
    linarith only [h1, hpos]
  unfold ellipsoidStep
  by_cases hfound : st.found = true
  · simp only [hfound, ↓reduceIte]
    have hmem : toVec n h st.center ∈ P := by
      rcases hdisj with ⟨_, hm⟩ | ⟨hf, _⟩
      · exact hm
      · rw [hfound] at hf; cases hf
    exact ⟨hclen, hshape, hsym, hpd, hlow_mono, hupp_mono, hcbnd_mono, hPsub,
      Or.inl ⟨hfound, hmem⟩⟩
  · have hfound_false : st.found = false := Bool.eq_false_iff.mpr hfound
    simp only [hfound_false, Bool.false_eq_true, ↓reduceIte]
    have hvol_k : volume (ellipsoid (toMat n h st.shape) (toVec n h st.center)) ≤
        ENNReal.ofReal (Real.exp (-(k : ℝ) / (4 * ((n : ℝ) + 1)))) *
          volume (ellipsoid ((R ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) 0) := by
      rcases hdisj with ⟨ht, _⟩ | ⟨_, hv⟩
      · rw [hfound_false] at ht; cases ht
      · exact hv
    cases hsep : findSeparator par st.center with
    | none =>
      simp only [Option.elim_none]
      have hmem : toVec n h st.center ∈ P :=
        (findSeparator_eq_none_iff C' st.center hn).mp hsep
      exact ⟨hclen, hshape, hsym, hpd, hlow_mono, hupp_mono, hcbnd_mono, hPsub,
        Or.inl ⟨rfl, hmem⟩⟩
    | some a =>
      simp only [Option.elim_some]
      obtain ⟨halen, ha_ne, hasep⟩ := findSeparator_eq_some_spec C' hC'_nz st.center a hn hsep
      have hpar_n : par.n = n := makeParamOf_n C'
      have hpar_HT : par.shiftHT = ((2 ^ (h + t) : ℕ) : ℤ) := makeParamOf_shiftHT C'
      have hpar_2T : par.shift2T = 2 ^ (2 * t) := makeParamOf_shift2T C'
      rw [hpar_n, hpar_HT, hpar_2T]
      set aR : Fin n → ℝ := fun j => (a.getD j.1 0 : ℝ)
      set u : List ℤ := (List.range n).map fun i =>
        ListMatrix.dotProduct n (st.shape.getD i []) a
      set s : ℤ := ListMatrix.dotProduct n a u
      have hu_get (i : Fin n) : (u.getD i.1 0 : ℝ) / (2 : ℝ) ^ (2 * h) =
          (toMat n h st.shape *ᵥ aR) i := by
        have hgi : u.getD i.1 0 = ListMatrix.dotProduct n (st.shape.getD i.1 []) a := by
          simp only [u]
          rw [List.getD_eq_getElem _ _ (by simp [i.2]), List.getElem_map, List.getElem_range]
        rw [hgi, listDotProduct_eq_fin_sum]
        simp only [Int.cast_sum, Int.cast_mul, Finset.sum_div, mulVec, dotProduct, toMat, of_apply,
          rowEntry, aR]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      have hs_eq : (s : ℝ) / (2 : ℝ) ^ (2 * h) = aR ⬝ᵥ (toMat n h st.shape *ᵥ aR) := by
        simp only [s, listDotProduct_eq_fin_sum, Int.cast_sum, Int.cast_mul, Finset.sum_div]
        simp only [dotProduct, aR]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← hu_get i]; ring
      have hs_posR : 0 < aR ⬝ᵥ (toMat n h st.shape *ᵥ aR) := by
        simpa [star_trivial] using hpd.dotProduct_mulVec_pos ha_ne
      have hs_pos : 0 < s := by
        have h1 : (0 : ℝ) < (s : ℝ) := by
          have := mul_pos hs_posR h22h_pos
          rwa [← hs_eq, div_mul_cancel₀ _ h22h_pos.ne'] at this
        exact_mod_cast h1
      have hs_not_le : decide (s ≤ 0) = false := decide_eq_false (not_le.mpr hs_pos)
      have hs_toNat_pos : 0 < s.toNat := by omega
      have hs_toNat_eq : (s.toNat : ℤ) = s := Int.toNat_of_nonneg hs_pos.le
      have hs_toNat_R : (s.toNat : ℝ) = (s : ℝ) := by exact_mod_cast hs_toNat_eq
      change EllipsoidInv C' (k + 1) (if decide (s ≤ 0) = true then st else _)
      rw [hs_not_le, ite_eq_right (by decide)]
      set r_s : ℕ := Nat.sqrt (s.toNat * 2 ^ (2 * t))
      set newCenter : List ℤ := (List.range n).map fun i =>
        st.center.getD i 0 - intDivNat (u.getD i 0 * ((2 ^ (h + t) : ℕ) : ℤ)) ((n + 1) * r_s)
      set newShape : List (List ℤ) :=
        if decide (n ≤ 1) then
          tabulateTable n n fun i j => intDivNat (19 * rowEntry st.shape i j) 64
        else
          let nZ : ℤ := (n : ℤ)
          let factor : ℤ := (8 * nZ * (nZ + 1) + 3) * (nZ * nZ)
          let den : ℕ := 8 * n * (n + 1) * (n * n - 1) * (n + 1) * s.toNat
          tabulateTable n n fun i j =>
            intDivNat
              (factor * ((nZ + 1) * s * rowEntry st.shape i j - 2 * u.getD i 0 * u.getD j 0))
              den
      have hsym_int (i j : Fin n) : rowEntry st.shape j.1 i.1 = rowEntry st.shape i.1 j.1 := by
        have h1 := congrFun (congrFun hsym.eq i) j
        simp only [transpose_apply, toMat, of_apply] at h1
        have h2 : (rowEntry st.shape j.1 i.1 : ℝ) = (rowEntry st.shape i.1 j.1 : ℝ) :=
          (div_left_inj₀ h22h_pos.ne').mp h1
        exact_mod_cast h2
      have hnew_shape_wf : IsTableShape n n newShape := by
        dsimp only [newShape]
        split_ifs <;> exact isTableShape_tabulateTable n n _
      have hnew_sym : (toMat n h newShape).IsSymm := by
        ext i j
        simp only [transpose_apply, toMat, of_apply]
        refine congrArg (fun z : ℤ => (z : ℝ) / (2 : ℝ) ^ (2 * h)) ?_
        dsimp only [newShape]
        split_ifs
        · rw [rowEntry_tabulateTable_of_lt _ j.2 i.2, rowEntry_tabulateTable_of_lt _ i.2 j.2,
            hsym_int i j]
        · rw [rowEntry_tabulateTable_of_lt _ j.2 i.2, rowEntry_tabulateTable_of_lt _ i.2 j.2,
            hsym_int i j]
          refine congrArg (fun z : ℤ => intDivNat z _) ?_
          ring
      have hM_err : ∀ i j : Fin n,
          |toMat n h newShape i j -
            ((1 + 3 / (8 * (Fintype.card (Fin n) : ℝ) * ((Fintype.card (Fin n) : ℝ) + 1))) •
              centralCutShape (toMat n h st.shape) aR) i j| ≤
            (1 : ℝ) / (2 : ℝ) ^ (2 * h) := by
        intro i j
        simp only [Fintype.card_fin, Matrix.smul_apply, smul_eq_mul]
        change |(rowEntry newShape i.1 j.1 : ℝ) / (2 : ℝ) ^ (2 * h) -
          (1 + 3 / (8 * (n : ℝ) * ((n : ℝ) + 1))) *
            centralCutShape (toMat n h st.shape) aR i j| ≤ (1 : ℝ) / (2 : ℝ) ^ (2 * h)
        dsimp only [newShape]
        by_cases hn1 : n ≤ 1
        · have hn_eq : n = 1 := by omega
          rw [ite_eq_left (decide_eq_true hn1), rowEntry_tabulateTable_of_lt _ i.2 j.2]
          rw [centralCutShape_of_card_eq_one hpd ha_ne (by rw [Fintype.card_fin]; exact hn_eq)]
          simp only [Matrix.smul_apply, smul_eq_mul, toMat, of_apply, hn_eq, Nat.cast_one]
          have hdiv := abs_intDivNat_sub_div_lt_one (19 * rowEntry st.shape i.1 j.1)
            (by omega : 0 < 64)
          have hEq : (intDivNat (19 * rowEntry st.shape i.1 j.1) 64 : ℝ) / (2 : ℝ) ^ (2 * h) -
              (1 + 3 / (8 * 1 * (1 + 1))) * (1 / 4 * ((rowEntry st.shape i.1 j.1 : ℝ) /
                (2 : ℝ) ^ (2 * h))) =
              ((intDivNat (19 * rowEntry st.shape i.1 j.1) 64 : ℝ) -
                ((19 * rowEntry st.shape i.1 j.1 : ℤ) : ℝ) / (64 : ℕ)) / (2 : ℝ) ^ (2 * h) := by
            push_cast; field_simp; ring
          rw [hEq, abs_div, abs_of_pos h22h_pos]
          exact div_le_div_of_nonneg_right hdiv.le h22h_pos.le
        · have h2le : 2 ≤ n := by omega
          rw [ite_eq_right (by simp [hn1]), rowEntry_tabulateTable_of_lt _ i.2 j.2]
          rw [centralCutShape_of_two_le_card (toMat n h st.shape) aR
            (by rw [Fintype.card_fin]; exact h2le)]
          simp only [Fintype.card_fin, Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply,
            smul_eq_mul]
          have hdir (idx : Fin n) :
              centralCutDir (toMat n h st.shape) aR idx =
                (u.getD idx.1 0 : ℝ) / ((2 : ℝ) ^ (2 * h) *
                  Real.sqrt ((s : ℝ) / (2 : ℝ) ^ (2 * h))) := by
            simp only [centralCutDir, Pi.smul_apply, smul_eq_mul, ← hu_get idx, ← hs_eq]
            ring
          have hbb : centralCutDir (toMat n h st.shape) aR i *
              centralCutDir (toMat n h st.shape) aR j =
              ((u.getD i.1 0 : ℝ) * (u.getD j.1 0 : ℝ)) / ((s : ℝ) * (2 : ℝ) ^ (2 * h)) := by
            rw [hdir i, hdir j]
            have hsq : Real.sqrt ((s : ℝ) / (2 : ℝ) ^ (2 * h)) ^ 2 = (s : ℝ) / (2 : ℝ) ^ (2 * h) :=
              Real.sq_sqrt (by positivity)
            have hsR_ne : (s : ℝ) ≠ 0 := by exact_mod_cast hs_pos.ne'
            have hsqrt_ne : Real.sqrt ((s : ℝ) / (2 : ℝ) ^ (2 * h)) ≠ 0 :=
              Real.sqrt_ne_zero'.mpr (by positivity)
            field_simp [hsqrt_ne]
            rw [hsq]
            field_simp
          have hnn : 0 < n * n - 1 :=
            Nat.sub_pos_of_lt (by have := Nat.mul_le_mul h2le h2le; omega)
          have hden_pos : 0 < 8 * n * (n + 1) * (n * n - 1) * (n + 1) * s.toNat :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
              (by omega) (by omega)) (by omega)) hnn) (by omega)) hs_toNat_pos
          set nZ : ℤ := (n : ℤ)
          set factor : ℤ := (8 * nZ * (nZ + 1) + 3) * (nZ * nZ)
          set den : ℕ := 8 * n * (n + 1) * (n * n - 1) * (n + 1) * s.toNat
          set num : ℤ := factor * ((nZ + 1) * s * rowEntry st.shape i.1 j.1 -
            2 * u.getD i.1 0 * u.getD j.1 0)
          have hdiv := abs_intDivNat_sub_div_lt_one num hden_pos
          have hnn_cast : ((n * n - 1 : ℕ) : ℝ) = (n : ℝ) ^ 2 - 1 := by
            have hle1 : 1 ≤ n * n := by have := Nat.mul_le_mul h2le h2le; omega
            rw [Nat.cast_sub hle1, Nat.cast_mul, Nat.cast_one, sq]
          have hdenR : (den : ℝ) =
              8 * (n : ℝ) * ((n : ℝ) + 1) * ((n : ℝ) ^ 2 - 1) * ((n : ℝ) + 1) * (s : ℝ) := by
            simp only [den, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
              hnn_cast, hs_toNat_R]
          have hnumR : (num : ℝ) =
              (8 * (n : ℝ) * ((n : ℝ) + 1) + 3) * (n : ℝ) ^ 2 *
                (((n : ℝ) + 1) * (s : ℝ) * (rowEntry st.shape i.1 j.1 : ℝ) -
                  2 * (u.getD i.1 0 : ℝ) * (u.getD j.1 0 : ℝ)) := by
            simp only [num, factor, nZ]
            push_cast
            ring
          have hEq : (intDivNat num den : ℝ) / (2 : ℝ) ^ (2 * h) -
              (1 + 3 / (8 * (n : ℝ) * ((n : ℝ) + 1))) *
                ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) *
                  ((toMat n h st.shape i j) -
                    2 / ((n : ℝ) + 1) * (centralCutDir (toMat n h st.shape) aR i *
                      centralCutDir (toMat n h st.shape) aR j))) =
              ((intDivNat num den : ℝ) - (num : ℝ) / (den : ℝ)) / (2 : ℝ) ^ (2 * h) := by
            rw [hbb, hdenR, hnumR]
            simp only [toMat, of_apply]
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
            have hnn_ne : (n : ℝ) ^ 2 - 1 ≠ 0 := by
              have h2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2le
              have hsq4 : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith only [h2r]
              linarith only [hsq4]
            have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast hs_pos.ne'
            field_simp
          rw [hEq, abs_div, abs_of_pos h22h_pos]
          exact div_le_div_of_nonneg_right hdiv.le h22h_pos.le
      have hc_err : ∀ i : Fin n,
          |toVec n h newCenter i -
            centralCutCenter (toMat n h st.shape) (toVec n h st.center) aR i| ≤
            (2 : ℝ) / (2 : ℝ) ^ (2 * h) := by
        intro i
        have hstep := center_step_rounding_error (u := u.getD i.1 0) (s := s.toNat) (n := n)
          (h := h) (t := t) hs_toNat_pos hn
        dsimp only at hstep
        have hX_eq : ((u.getD i.1 0 : ℝ) / (2 : ℝ) ^ (2 * h)) /
            (((n : ℝ) + 1) * Real.sqrt ((s.toNat : ℝ) / (2 : ℝ) ^ (2 * h))) =
            (((Fintype.card (Fin n) : ℝ) + 1)⁻¹ * centralCutDir (toMat n h st.shape) aR i) := by
          rw [hs_toNat_R, hu_get i, hs_eq]
          simp only [Fintype.card_fin, centralCutDir, Pi.smul_apply, smul_eq_mul]
          rw [div_eq_mul_inv, mul_inv]
          ring
        have hdiff_eq : toVec n h newCenter i -
            centralCutCenter (toMat n h st.shape) (toVec n h st.center) aR i =
            -(((intDivNat (u.getD i.1 0 * ((2 ^ (h + t) : ℕ) : ℤ)) ((n + 1) * r_s) : ℝ) /
              (2 : ℝ) ^ (2 * h)) -
              ((u.getD i.1 0 : ℝ) / (2 : ℝ) ^ (2 * h)) /
                (((n : ℝ) + 1) * Real.sqrt ((s.toNat : ℝ) / (2 : ℝ) ^ (2 * h)))) := by
          rw [hX_eq]
          have hnc_i : newCenter.getD i.1 0 =
              st.center.getD i.1 0 -
                intDivNat (u.getD i.1 0 * ((2 ^ (h + t) : ℕ) : ℤ)) ((n + 1) * r_s) := by
            dsimp only [newCenter]
            rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; exact i.2),
              List.getElem_map, List.getElem_range]
          simp only [toVec, centralCutCenter, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hnc_i,
            Int.cast_sub, sub_div]
          ring
        rw [hdiff_eq, abs_neg]
        have hdir_bd := abs_centralCutDir_le hpd ha_ne hlmax_pos.le hupp i
        have hsqrt_lmax : Real.sqrt (R ^ 2 * (4 : ℝ) ^ k) = R * (2 : ℝ) ^ k := by
          rw [show R ^ 2 * (4 : ℝ) ^ k = (R * (2 : ℝ) ^ k) ^ 2 by
            rw [mul_pow, show (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 k, pow_mul]]]
          exact Real.sqrt_sq (by positivity)
        have hX_bd : |((u.getD i.1 0 : ℝ) / (2 : ℝ) ^ (2 * h)) /
            (((n : ℝ) + 1) * Real.sqrt ((s.toNat : ℝ) / (2 : ℝ) ^ (2 * h)))| ≤
            (2 : ℝ) ^ (E + S + N + 1) := by
          rw [hX_eq, abs_mul,
            abs_of_pos (by positivity : (0 : ℝ) < ((Fintype.card (Fin n) : ℝ) + 1)⁻¹)]
          have hinv1 : ((Fintype.card (Fin n) : ℝ) + 1)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by
              simp only [Fintype.card_fin]
              linarith only [Nat.cast_nonneg (α := ℝ) n])
          have h1 : ((Fintype.card (Fin n) : ℝ) + 1)⁻¹ *
              |centralCutDir (toMat n h st.shape) aR i| ≤ R * (2 : ℝ) ^ k := by
            calc _ ≤ 1 * Real.sqrt (R ^ 2 * (4 : ℝ) ^ k) :=
                  mul_le_mul hinv1 hdir_bd (abs_nonneg _) zero_le_one
              _ = R * (2 : ℝ) ^ k := by rw [one_mul, hsqrt_lmax]
          have h2 : R * (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (E + S + N + 1) := by
            simp only [R, expR, ← pow_add]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          exact h1.trans h2
        have hterm2 : |((u.getD i.1 0 : ℝ) / (2 : ℝ) ^ (2 * h)) /
            (((n : ℝ) + 1) * Real.sqrt ((s.toNat : ℝ) / (2 : ℝ) ^ (2 * h)))| / (2 : ℝ) ^ t ≤
            (1 : ℝ) / (2 : ℝ) ^ (2 * h) := by
          have ht_ge : E + S + N + 1 + 2 * h ≤ t := by unfold t expT; omega
          calc _ ≤ (2 : ℝ) ^ (E + S + N + 1) / (2 : ℝ) ^ t :=
                div_le_div_of_nonneg_right hX_bd (by positivity)
            _ ≤ (2 : ℝ) ^ (E + S + N + 1) / (2 : ℝ) ^ (E + S + N + 1 + 2 * h) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity)
                  (pow_le_pow_right₀ (by norm_num) ht_ge)
            _ = (1 : ℝ) / (2 : ℝ) ^ (2 * h) := by
                rw [pow_add (2 : ℝ) (E + S + N + 1) (2 * h)]; field_simp
        have hsum : (1 : ℝ) / (2 : ℝ) ^ (2 * h) + (1 : ℝ) / (2 : ℝ) ^ (2 * h) =
            (2 : ℝ) / (2 : ℝ) ^ (2 * h) := by ring
        exact hstep.trans (by rw [← hsum]; exact add_le_add le_rfl hterm2)
      have hn_le_2S : (n : ℝ) ≤ (2 : ℝ) ^ S := by
        exact_mod_cast (hnS.trans Nat.lt_two_pow_self.le)
      have hn1_le_2S : (n : ℝ) + 1 ≤ (2 : ℝ) ^ S := by
        have hnat : n + 1 ≤ 2 ^ S := by
          have : S + 1 ≤ 2 ^ S := by
            induction S with
            | zero => omega
            | succ m ih =>
              cases m with
              | zero => norm_num
              | succ m' =>
                have := ih
                rw [pow_succ]; omega
          omega
        exact_mod_cast hnat
      have hlmin_ge : (1 : ℝ) / (2 : ℝ) ^ (2 * N) ≤ R ^ 2 / (4 : ℝ) ^ k := by
        have hR1 : (1 : ℝ) ≤ R ^ 2 := by
          have hRge : (1 : ℝ) ≤ R := one_le_pow₀ (by norm_num)
          nlinarith only [hRge]
        have h4k : (4 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 * N) := by
          rw [show (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) by rw [pow_mul]; norm_num]
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        calc (1 : ℝ) / (2 : ℝ) ^ (2 * N) ≤ (1 : ℝ) / (4 : ℝ) ^ k :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) h4k
          _ ≤ R ^ 2 / (4 : ℝ) ^ k := div_le_div_of_nonneg_right hR1 (by positivity)
      have hη_ge : (1 : ℝ) / (2 : ℝ) ^ (2 * S + 3) ≤
          1 / (8 * (n : ℝ) * ((n : ℝ) + 1)) := by
        refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
        calc 8 * (n : ℝ) * ((n : ℝ) + 1) ≤ 8 * (2 : ℝ) ^ S * (2 : ℝ) ^ S := by gcongr
          _ = (2 : ℝ) ^ (2 * S + 3) := by
              rw [pow_add, show (2 : ℝ) ^ (2 * S) = (2 : ℝ) ^ S * (2 : ℝ) ^ S by
                rw [← pow_add, two_mul]]
              norm_num; ring
      have hM_tol : (Fintype.card (Fin n) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (2 * h)) ≤
          (1 / (8 * (Fintype.card (Fin n) : ℝ) * ((Fintype.card (Fin n) : ℝ) + 1))) *
            (R ^ 2 / (4 : ℝ) ^ k / 4) := by
        simp only [Fintype.card_fin]
        have hexp : 2 * N + 3 * S + 5 ≤ 2 * h := by unfold h expH; omega
        calc (n : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (2 * h))
            ≤ (2 : ℝ) ^ S / (2 : ℝ) ^ (2 * h) := by
              rw [mul_one_div]; exact div_le_div_of_nonneg_right hn_le_2S (by positivity)
          _ ≤ (2 : ℝ) ^ S / (2 : ℝ) ^ (2 * N + 3 * S + 5) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (pow_le_pow_right₀ (by norm_num) hexp)
          _ = (1 : ℝ) / (2 : ℝ) ^ (2 * S + 3) * ((1 : ℝ) / (2 : ℝ) ^ (2 * N) / 4) := by
              rw [show 2 * N + 3 * S + 5 = S + (2 * S + 3) + 2 * N + 2 by omega]
              simp only [pow_add]
              field_simp
              norm_num
          _ ≤ (1 / (8 * (n : ℝ) * ((n : ℝ) + 1))) * (R ^ 2 / (4 : ℝ) ^ k / 4) := by
              gcongr
      have hc_tol : 8 * (Fintype.card (Fin n) : ℝ) * ((2 : ℝ) / (2 : ℝ) ^ (2 * h)) ^ 2 ≤
          (1 / (8 * (Fintype.card (Fin n) : ℝ) * ((Fintype.card (Fin n) : ℝ) + 1))) ^ 2 *
            (R ^ 2 / (4 : ℝ) ^ k) := by
        simp only [Fintype.card_fin]
        have hexp : 2 * N + 5 * S + 11 ≤ 4 * h := by unfold h expH; omega
        calc 8 * (n : ℝ) * ((2 : ℝ) / (2 : ℝ) ^ (2 * h)) ^ 2
            ≤ 8 * (2 : ℝ) ^ S * ((2 : ℝ) / (2 : ℝ) ^ (2 * h)) ^ 2 := by gcongr
          _ = (2 : ℝ) ^ (S + 5) / (2 : ℝ) ^ (4 * h) := by
              rw [div_pow, ← pow_mul, show 2 * h * 2 = 4 * h by omega, pow_add]
              norm_num; ring
          _ ≤ (2 : ℝ) ^ (S + 5) / (2 : ℝ) ^ (2 * N + 5 * S + 11) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (pow_le_pow_right₀ (by norm_num) hexp)
          _ = ((1 : ℝ) / (2 : ℝ) ^ (2 * S + 3)) ^ 2 * ((1 : ℝ) / (2 : ℝ) ^ (2 * N)) := by
              rw [div_pow, one_pow, ← pow_mul,
                show 2 * N + 5 * S + 11 = (S + 5) + ((2 * S + 3) * 2 + 2 * N) by omega,
                pow_add (2 : ℝ) (S + 5), pow_add (2 : ℝ) ((2 * S + 3) * 2)]
              field_simp
          _ ≤ (1 / (8 * (n : ℝ) * ((n : ℝ) + 1))) ^ 2 * (R ^ 2 / (4 : ℝ) ^ k) := by
              gcongr
      obtain ⟨hpd', hlow', hupp', hsub', hvol', hcen'⟩ := rounded_step_spec
        hpd hnew_sym ha_ne hlmin_pos hlmax_pos (by positivity) (by positivity)
        hlow hupp hM_err hM_tol hc_err hc_tol
      have hnewCenter_len : newCenter.length = n := by
        dsimp only [newCenter]
        rw [List.length_map, List.length_range]
      refine ⟨hnewCenter_len, hnew_shape_wf, hnew_sym, hpd', ?_, ?_, ?_, ?_, Or.inr ⟨rfl, ?_⟩⟩
      · simpa only [pow_succ, div_div] using hlow'
      · have heq : 4 * (R ^ 2 * (4 : ℝ) ^ k) = R ^ 2 * (4 : ℝ) ^ (k + 1) := by
          rw [pow_succ]; ring
        rw [heq] at hupp'
        exact hupp'
      · intro j
        have h1 := hcen' j
        have h2 := hcbnd j
        have hsqrt_lmax : Real.sqrt (R ^ 2 * (4 : ℝ) ^ k) = R * (2 : ℝ) ^ k := by
          rw [show R ^ 2 * (4 : ℝ) ^ k = (R * (2 : ℝ) ^ k) ^ 2 by
            rw [mul_pow, show (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 k, pow_mul]]]
          exact Real.sqrt_sq (by positivity)
        have hδ1 : (2 : ℝ) / (2 : ℝ) ^ (2 * h) ≤ 1 := by
          rw [div_le_one h22h_pos]
          have : 1 ≤ 2 * h := by unfold h expH; omega
          exact le_self_pow₀ (by norm_num) (by omega)
        have hR1 : (1 : ℝ) ≤ R * (2 : ℝ) ^ k :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num))
        rw [hsqrt_lmax] at h1
        rw [pow_succ]
        linarith only [h1, h2, hδ1, hR1]
      · intro x hx
        exact hsub' ⟨hPsub hx, (hasep x hx).le⟩
      · refine hvol'.le.trans ?_
        have hmul := mul_le_mul_right hvol_k
          (ENNReal.ofReal (Real.exp (-1 / (4 * ((Fintype.card (Fin n) : ℝ) + 1)))))
        refine hmul.trans_eq ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        refine congrArg (fun x => ENNReal.ofReal (Real.exp x) * _) ?_
        simp only [Fintype.card_fin]
        push_cast
        ring

private lemma ellipsoidInv_run (C' : List LinearInequality)
    (hC'_nz : ∀ c ∈ C', isZeroRow c = false) (hn : 1 ≤ maxWidth C')
    (k : ℕ) (hk : k ≤ stepCountOf C') :
    EllipsoidInv C' k ((ellipsoidStep (makeParamOf C'))^[k] (initStateOf C')) := by
  induction k with
  | zero => exact ellipsoidInv_zero C' hn
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ellipsoidInv_step C' hC'_nz hn (by omega) (ih (by omega))

private lemma nonZeroRows_all_nz (C : List LinearInequality) :
    ∀ c ∈ nonZeroRows C, isZeroRow c = false := by
  intro c hc
  have h1 := (List.mem_filter.mp hc).2
  simpa using h1

/-! ### Public correctness and uniform integer state bounds -/

/-- Soundness and completeness of Khachiyan's finite-precision ellipsoid decider `lpFeasible`. -/
theorem lpFeasible_eq_true_iff (C : List LinearInequality) :
    C ∈ LPFeasibility ↔ lpFeasible C = true := by
  unfold lpFeasible
  by_cases hbad : hasBadZeroRow C = true
  · simp only [hbad, ↓reduceIte, Bool.false_eq_true, iff_false]
    exact not_mem_of_hasBadZeroRow hbad
  · have hbad_f : hasBadZeroRow C = false := Bool.eq_false_iff.mpr hbad
    simp only [hbad_f, Bool.false_eq_true, ↓reduceIte]
    by_cases h0 : maxWidth (nonZeroRows C) = 0
    · simp only [h0, decide_true, ↓reduceIte, iff_true]
      exact mem_of_maxWidth_nonZeroRows_eq_zero hbad_f h0
    · have hn : 1 ≤ maxWidth (nonZeroRows C) := Nat.pos_of_ne_zero h0
      simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      set C' := nonZeroRows C
      set n := maxWidth C'
      set S := sizeParam C'
      set E := expE S
      set q := expQ S
      set N := numSteps n S
      set h := expH n S
      set R : ℝ := (2 : ℝ) ^ expR S
      set r : ℝ := (1 : ℝ) / (2 : ℝ) ^ (q + 2 * S)
      have hS : 1 ≤ S := by unfold S sizeParam; omega
      have hmS : C'.length ≤ S := by unfold S sizeParam; omega
      have hnS : n ≤ S := by unfold n S sizeParam; omega
      have hbS : maxBits C' ≤ S := by unfold S sizeParam; omega
      have hA_bd := abs_matrix_le_maxBits C'
      have hrhs_bd := abs_rhs_le_maxBits C'
      have hmem_iff : C ∈ LPFeasibility ↔
          ∃ x : Fin n → ℚ, (LPFeasibility.matrix C' n).map (Int.cast : ℤ → ℚ) *ᵥ x ≤
            fun i => (LPFeasibility.rhs C' i : ℚ) := by
        rw [mem_iff_nonZeroRows hbad_f,
          LPFeasibility.mem_iff_exists_mulVec_le (fun c hc => coeffs_length_le_maxWidth hc)]
      have hrun_eq : runEllipsoid C = (ellipsoidStep (makeParamOf C'))^[N] (initStateOf C') := rfl
      have hinvN := ellipsoidInv_run C' (nonZeroRows_all_nz C) hn N le_rfl
      rw [← hrun_eq] at hinvN
      obtain ⟨_, _, _, _, _, _, _, hPsub, hdisj⟩ := hinvN
      rw [hmem_iff]
      constructor
      · intro hfeas
        by_contra hnf
        have hfound_f : (runEllipsoid C).found = false := Bool.eq_false_iff.mpr hnf
        have hvolN : volume (ellipsoid (toMat n h (runEllipsoid C).shape)
            (toVec n h (runEllipsoid C).center)) ≤
            ENNReal.ofReal (Real.exp (-(N : ℝ) / (4 * ((n : ℝ) + 1)))) *
              volume (ellipsoid ((R ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) 0) := by
          rcases hdisj with ⟨ht, _⟩ | ⟨_, hv⟩
          · rw [hfound_f] at ht; cases ht
          · exact hv
        obtain ⟨⟨z, hzP⟩, _⟩ :=
          perturbedPolytope_balls_of_feasible hmS hnS hbS hS hA_bd hrhs_bd hfeas
        have hzP' : {x | (x - z) ⬝ᵥ (x - z) ≤ r ^ 2} ⊆
            perturbedPolytope (LPFeasibility.matrix C' n) (LPFeasibility.rhs C') E q := hzP
        have hr_pos : (0 : ℝ) < r := by positivity
        have hR_pos : (0 : ℝ) < R := by positivity
        rw [← ellipsoid_sq_smul_one hr_pos.ne'] at hzP'
        have hvol_chain := ((measure_mono hzP').trans (measure_mono hPsub)).trans hvolN
        rw [volume_ellipsoid_sq_smul_one hr_pos, volume_ellipsoid_sq_smul_one hR_pos,
          ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le] at hvol_chain
        have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp <|
          (ENNReal.mul_le_mul_iff_left volume_ellipsoid_one_zero_pos.ne'
            volume_ellipsoid_one_zero_lt_top.ne).mp hvol_chain
        have hlog := Real.log_le_log (by positivity) hreal
        rw [Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp, Real.log_pow,
          Real.log_pow, Fintype.card_fin] at hlog
        have hRr : R / r = (2 : ℝ) ^ (2 * E + 4 * S + 3) := by
          simp only [R, r, expR, q, expQ, E, div_eq_mul_inv, one_mul, inv_inv, ← pow_add]
          congr 1; omega
        have hlog_Rr : Real.log R - Real.log r < (2 * E + 4 * S + 3 : ℕ) := by
          rw [← Real.log_div hR_pos.ne' hr_pos.ne', hRr, Real.log_pow]
          have hlog2 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
          have hpos : (0 : ℝ) < ((2 * E + 4 * S + 3 : ℕ) : ℝ) := by positivity
          nlinarith
        have hN_gt : 4 * (n : ℝ) * ((n : ℝ) + 1) * (Real.log R - Real.log r) < (N : ℝ) := by
          have h1 : 4 * (n : ℝ) * ((n : ℝ) + 1) * (Real.log R - Real.log r) <
              4 * (n : ℝ) * ((n : ℝ) + 1) * ((2 * E + 4 * S + 3 : ℕ) : ℝ) := by
            gcongr
          have h2 : 4 * (n : ℝ) * ((n : ℝ) + 1) * ((2 * E + 4 * S + 3 : ℕ) : ℝ) < (N : ℝ) := by
            simp only [N, numSteps, E]
            push_cast
            linarith
          exact h1.trans h2
        rw [neg_div, ← sub_eq_neg_add, le_sub_iff_add_le, ← le_sub_iff_add_le',
          div_le_iff₀ (by positivity)] at hlog
        nlinarith
      · intro hfound
        have hmem : toVec n h (runEllipsoid C).center ∈
            perturbedPolytope (LPFeasibility.matrix C' n) (LPFeasibility.rhs C') E q := by
          rcases hdisj with ⟨_, hm⟩ | ⟨hf, _⟩
          · exact hm
          · rw [hfound] at hf; cases hf
        by_contra hinfeas
        have hempty := perturbedPolytope_empty_of_infeasible hmS hnS hbS hA_bd hrhs_bd hinfeas
        have hempty' :
            perturbedPolytope (LPFeasibility.matrix C' n) (LPFeasibility.rhs C') E q = ∅ := hempty
        rw [hempty'] at hmem
        exact hmem

/-- Uniform bit-magnitude invariant on all intermediate centers and shape matrices for
`maxWidth (nonZeroRows C) ≥ 1`. -/
theorem run_iter_entry_bounds (C : List LinearInequality) (hn : 1 ≤ maxWidth (nonZeroRows C))
    (k : ℕ) (hk : k ≤ stepCountOf (nonZeroRows C)) :
    let C' := nonZeroRows C
    let n := maxWidth C'
    let S := sizeParam C'
    let B := 2 * expH n S + 2 * expR S + 2 * numSteps n S + 2
    let st := (ellipsoidStep (makeParamOf C'))^[k] (initStateOf C')
    st.center.length = n ∧
    IsTableShape n n st.shape ∧
    (∀ z ∈ st.center, |z| ≤ ((2 ^ B : ℕ) : ℤ)) ∧
    (∀ row ∈ st.shape, ∀ z ∈ row, |z| ≤ ((2 ^ B : ℕ) : ℤ)) := by
  intro C' n S B st
  set h := expH n S
  set R : ℝ := (2 : ℝ) ^ expR S
  have hinv := ellipsoidInv_run C' (nonZeroRows_all_nz C) hn k hk
  obtain ⟨hclen, hshape, _, hpd, _, hupp, hcbnd, _, _⟩ := hinv
  have hkN : k ≤ numSteps n S := hk
  have h22h_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * h) := by positivity
  refine ⟨hclen, hshape, ?_, ?_⟩
  · intro z hz
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    have hclen' : st.center.length = n := hclen
    have hj' : j < n := by omega
    have h1 := hcbnd ⟨j, hj'⟩
    have hvec : |toVec n h st.center ⟨j, hj'⟩| = |(st.center[j] : ℝ)| / (2 : ℝ) ^ (2 * h) := by
      simp only [toVec, List.getD_eq_getElem _ _ hj, abs_div, abs_of_pos h22h_pos]
    rw [hvec, div_le_iff₀ h22h_pos] at h1
    have hle : 2 * R * (2 : ℝ) ^ k * (2 : ℝ) ^ (2 * h) ≤ (2 : ℝ) ^ B := by
      have hEq : 2 * R * (2 : ℝ) ^ k * (2 : ℝ) ^ (2 * h) = (2 : ℝ) ^ (1 + expR S + k + 2 * h) := by
        simp only [R, pow_add, pow_one]
      rw [hEq]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact_mod_cast h1.trans hle
  · intro row hrow z hz
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrow
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hz
    have hsh1 : st.shape.length = n := hshape.1
    have hrow_len : st.shape[i].length = n := hshape.2 _ (List.getElem_mem hi)
    have hi' : i < n := by omega
    have hj' : j < n := by omega
    have h1 := abs_entry_le_of_shapeLe_smul_one hpd (by positivity) hupp ⟨i, hi'⟩ ⟨j, hj'⟩
    have hent : |toMat n h st.shape ⟨i, hi'⟩ ⟨j, hj'⟩| =
        |(st.shape[i][j] : ℝ)| / (2 : ℝ) ^ (2 * h) := by
      simp only [toMat, of_apply, rowEntry, List.getD_eq_getElem _ _ hi,
        List.getD_eq_getElem _ _ hj, abs_div, abs_of_pos h22h_pos]
    rw [hent, div_le_iff₀ h22h_pos] at h1
    have hle : R ^ 2 * (4 : ℝ) ^ k * (2 : ℝ) ^ (2 * h) ≤ (2 : ℝ) ^ B := by
      have hEq : R ^ 2 * (4 : ℝ) ^ k * (2 : ℝ) ^ (2 * h) =
          (2 : ℝ) ^ (2 * expR S + 2 * k + 2 * h) := by
        simp only [R, ← pow_mul, show (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) by rw [pow_mul]; norm_num,
          pow_add]
        rw [mul_comm (expR S) 2]
      rw [hEq]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact_mod_cast h1.trans hle

/-- Degenerate zero-width invariant: when `maxWidth (nonZeroRows C) = 0`, all iterates keep empty
center and empty shape matrix. -/
theorem run_iter_zero_width (C : List LinearInequality) (h0 : maxWidth (nonZeroRows C) = 0)
    (k : ℕ) :
    let C' := nonZeroRows C
    let st := (ellipsoidStep (makeParamOf C'))^[k] (initStateOf C')
    st.center = [] ∧ st.shape = [] := by
  intro C'
  induction k with
  | zero =>
    constructor
    · rw [Function.iterate_zero_apply, initStateOf_center, h0]; rfl
    · rw [Function.iterate_zero_apply, initStateOf_shape, h0]; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    set st := (ellipsoidStep (makeParamOf C'))^[k] (initStateOf C')
    obtain ⟨hc, hs⟩ := ih
    unfold ellipsoidStep
    have hparn : (makeParamOf C').n = 0 := by rw [makeParamOf_n, h0]
    rw [hparn]
    by_cases hfound : st.found = true
    · rw [ite_eq_left hfound]; exact ⟨hc, hs⟩
    · rw [ite_eq_right hfound]
      cases findSeparator (makeParamOf C') st.center with
      | none => exact ⟨hc, hs⟩
      | some a =>
        simp only [Option.elim_some]
        split_ifs <;> simp [hc, hs, tabulateTable]

end EllipsoidLP

end Papers.arxiv_2112_03605
