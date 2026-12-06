module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Hofman, Jakub Różycki, "Linear
   equations for unordered data vectors in $[D]^k\to{}Z^d$", arXiv:2109.03025,
   https://arxiv.org/abs/2109.03025, DOI: https://doi.org/10.46298/lmcs-18(4:11)2022. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03025.EllipsoidGeom
public import CslibFrontier.Computability.Complexity.Problems.LinearProgramming
public import CslibFrontier.Computability.PolyTime.Int.Table
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.BasicSolution
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite-Precision Dyadic Khachiyan Ellipsoid Method for Rational Linear Programming

We define the executable fixed-point dyadic central-cut ellipsoid decider `lpDecide` for
`Cslib.Complexity.LPFeasibility` and prove its complete soundness, completeness, and reachable
state entry bounds (used in `EllipsoidLPPoly.lean` to certify `LPFeasibility ∈ P`).

## Main Definitions

- `intDivPos`: integer division by a positive natural number truncated toward zero (`error ≤ 1`).
- `lpSeparate`: exact integer separation oracle for the perturbed bounded polytope `P_ε`.
- `lpEllipsoidStep`: one fixed-point dyadic central-cut ellipsoid iteration on `(found, M, z)`.
- `lpDecide`: complete decider for `Cslib.Complexity.LPFeasibility`.

## Main Results

- `lpEllipsoid_inv_fold`: inductive invariant tracking positive definiteness, condition-number
  bounds, entry bounds on `(M_k, z_k)`, polytope containment, and exponential volume shrinkage.
- `lpDecide_eq_true_iff`: `lpDecide C = true ↔ C ∈ Cslib.Complexity.LPFeasibility`.
-/

public section

namespace Papers.arxiv_2109_03025

open Matrix MeasureTheory Cslib.Complexity

/-! ### 1. Truncated integer division and LP size parameters -/

/-- Integer division by a natural number `d` truncated toward zero (returns `0` when `d = 0`). -/
@[expose] def intDivPos (a : ℤ) (d : ℕ) : ℤ :=
  if a < 0 then -((a.natAbs / d : ℕ) : ℤ) else ((a.natAbs / d : ℕ) : ℤ)

theorem intDivPos_eq (a : ℤ) (d : ℕ) :
    intDivPos a d = if a < 0 then -((a.natAbs / d : ℕ) : ℤ) else ((a.natAbs / d : ℕ) : ℤ) := rfl

theorem abs_intDivPos_sub_div_le_one (a : ℤ) {d : ℕ} (hd : 0 < d) :
    |(intDivPos a d : ℝ) - (a : ℝ) / (d : ℝ)| ≤ 1 := by
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hnat : ∀ n : ℕ, |((n / d : ℕ) : ℝ) - (n : ℝ) / (d : ℝ)| ≤ 1 := by
    intro n
    have hdiv := Nat.div_add_mod n d
    have hlt := Nat.mod_lt n hd
    have hR : (d : ℝ) * ((n / d : ℕ) : ℝ) + ((n % d : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hdiv
    have hltR : ((n % d : ℕ) : ℝ) < (d : ℝ) := by exact_mod_cast hlt
    have hnnR : (0 : ℝ) ≤ ((n % d : ℕ) : ℝ) := Nat.cast_nonneg _
    have hsub : ((n / d : ℕ) : ℝ) - (n : ℝ) / (d : ℝ) = -(((n % d : ℕ) : ℝ) / (d : ℝ)) := by
      field_simp [hdR.ne']; linarith
    rw [hsub, abs_neg, abs_of_nonneg (div_nonneg hnnR hdR.le), div_le_one hdR]
    exact hltR.le
  unfold intDivPos
  split_ifs with ha
  · have ha_eq : (a : ℝ) = -((a.natAbs : ℕ) : ℝ) := by
      have : a = -((a.natAbs : ℕ) : ℤ) := by omega
      exact_mod_cast this
    rw [Int.cast_neg, Int.cast_natCast, ha_eq, neg_div, sub_neg_eq_add]
    have h1 : -((a.natAbs / d : ℕ) : ℝ) + (a.natAbs : ℝ) / (d : ℝ) =
        -(((a.natAbs / d : ℕ) : ℝ) - (a.natAbs : ℝ) / (d : ℝ)) := by ring
    rw [h1, abs_neg]
    exact hnat a.natAbs
  · have ha_eq : (a : ℝ) = ((a.natAbs : ℕ) : ℝ) := by
      have h : a = ((a.natAbs : ℕ) : ℤ) := by omega
      conv_lhs => rw [h]
      rw [Int.cast_natCast]
    rw [Int.cast_natCast, ha_eq]
    exact hnat a.natAbs

/-- Maximum number of columns occurring in `C`. -/
@[expose] def lpMaxCols (C : List LinearInequality) : ℕ :=
  C.foldl (fun acc c => max acc c.coeffs.length) 0

/-- Maximum bit-size (`natAbs.size`) of any coefficient or RHS entry in `C`. -/
@[expose] def lpMaxBits (C : List LinearInequality) : ℕ :=
  C.foldl (fun acc c =>
    max acc (max c.bound.natAbs.size (c.coeffs.foldl (fun a z => max a z.natAbs.size) 0))) 0

/-- Unified unary size parameter `S = m + n + maxBits + 1`. -/
@[expose] def lpSizeParam (C : List LinearInequality) : ℕ :=
  C.length + lpMaxCols C + lpMaxBits C + 1

/-- Exponent `E = (3*S + 3) * (6*S)` bounding basic-solution and Farkas denominators/numerators. -/
@[expose] def lpExpE (S : ℕ) : ℕ := (3 * S + 3) * (6 * S)

/-- Basic-solution magnitude bound `M = 2 ^ E`. -/
@[expose] def lpBoundM (S : ℕ) : ℕ := 2 ^ lpExpE S

/-- Number of dyadic ellipsoid iterations `N = 20 * n * (n + 1) * (E + 3*S + 10)`. -/
@[expose] def lpNumSteps (n S : ℕ) : ℕ :=
  20 * n * (n + 1) * (lpExpE S + 3 * S + 10)

/-- Fixed-point dyadic precision `p = 6*N + 8*E + 20*S + 40`. -/
@[expose] def lpPrecP (n S : ℕ) : ℕ :=
  6 * lpNumSteps n S + 8 * lpExpE S + 20 * S + 40

/-- Fixed-point scale `Q = 2 ^ p`. -/
@[expose] def lpScaleQ (n S : ℕ) : ℕ := 2 ^ lpPrecP n S

/-- Perturbation denominator `Keps = 2 * (m + 1) * M` (`ε = 1 / Keps`). -/
@[expose] def lpKeps (m S : ℕ) : ℕ := 2 * (m + 1) * lpBoundM S

/-- Bounding box radius `R = (n + 1) * M`. -/
@[expose] def lpRadiusR (n S : ℕ) : ℕ := (n + 1) * lpBoundM S

theorem lpMaxCols_eq (C : List LinearInequality) :
    lpMaxCols C = C.foldl (fun acc c => max acc c.coeffs.length) 0 := rfl

theorem lpMaxBits_eq (C : List LinearInequality) :
    lpMaxBits C = C.foldl (fun acc c =>
      max acc (max c.bound.natAbs.size (c.coeffs.foldl (fun a z => max a z.natAbs.size) 0))) 0 :=
  rfl

theorem lpSizeParam_eq (C : List LinearInequality) :
    lpSizeParam C = C.length + lpMaxCols C + lpMaxBits C + 1 := rfl

theorem lpExpE_eq (S : ℕ) : lpExpE S = (3 * S + 3) * (6 * S) := rfl

theorem lpBoundM_eq (S : ℕ) : lpBoundM S = 2 ^ lpExpE S := rfl

theorem lpNumSteps_eq (n S : ℕ) :
    lpNumSteps n S = 20 * n * (n + 1) * (lpExpE S + 3 * S + 10) := rfl

theorem lpPrecP_eq (n S : ℕ) :
    lpPrecP n S = 6 * lpNumSteps n S + 8 * lpExpE S + 20 * S + 40 := rfl

theorem lpScaleQ_eq (n S : ℕ) : lpScaleQ n S = 2 ^ lpPrecP n S := rfl

theorem lpKeps_eq (m S : ℕ) : lpKeps m S = 2 * (m + 1) * lpBoundM S := rfl

theorem lpRadiusR_eq (n S : ℕ) : lpRadiusR n S = (n + 1) * lpBoundM S := rfl

theorem lpMaxCols_ge {C : List LinearInequality} {c : LinearInequality} (hc : c ∈ C) :
    c.coeffs.length ≤ lpMaxCols C := by
  have haux : ∀ (l : List LinearInequality) (acc : ℕ),
      acc ≤ l.foldl (fun a x => max a x.coeffs.length) acc ∧
      ∀ x ∈ l, x.coeffs.length ≤ l.foldl (fun a y => max a y.coeffs.length) acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (max acc x.coeffs.length)
      refine ⟨(le_max_left _ _).trans h1, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hxs
      · exact (le_max_right _ _).trans h1
      · exact h2 y hxs
  exact (haux C 0).2 c hc

theorem lpMaxBits_ge_bound {C : List LinearInequality} {c : LinearInequality} (hc : c ∈ C) :
    c.bound.natAbs.size ≤ lpMaxBits C := by
  let step : ℕ → LinearInequality → ℕ := fun a x =>
    max a (max x.bound.natAbs.size (x.coeffs.foldl (fun b z => max b z.natAbs.size) 0))
  have haux : ∀ (l : List LinearInequality) (acc : ℕ),
      acc ≤ l.foldl step acc ∧ ∀ x ∈ l, x.bound.natAbs.size ≤ l.foldl step acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (step acc x)
      refine ⟨(le_max_left _ _).trans h1, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hxs
      · exact ((le_max_left _ _).trans (le_max_right _ _)).trans h1
      · exact h2 y hxs
  exact (haux C 0).2 c hc

theorem lpMaxBits_ge_coeff {C : List LinearInequality} {c : LinearInequality} (hc : c ∈ C)
    {z : ℤ} (hz : z ∈ c.coeffs) :
    z.natAbs.size ≤ lpMaxBits C := by
  have hinner : ∀ (l : List ℤ) (acc : ℕ),
      acc ≤ l.foldl (fun b w => max b w.natAbs.size) acc ∧
      ∀ w ∈ l, w.natAbs.size ≤ l.foldl (fun b u => max b u.natAbs.size) acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons w ws ih =>
      intro acc
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (max acc w.natAbs.size)
      refine ⟨(le_max_left _ _).trans h1, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hws
      · exact (le_max_right _ _).trans h1
      · exact h2 u hws
  let step : ℕ → LinearInequality → ℕ := fun a x =>
    max a (max x.bound.natAbs.size (x.coeffs.foldl (fun b u => max b u.natAbs.size) 0))
  have houter : ∀ (l : List LinearInequality) (acc : ℕ),
      acc ≤ l.foldl step acc ∧
      ∀ x ∈ l, x.coeffs.foldl (fun b u => max b u.natAbs.size) 0 ≤ l.foldl step acc := by
    intro l
    induction l with
    | nil => intro acc; exact ⟨le_refl _, fun _ h => by cases h⟩
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons]
      obtain ⟨h1, h2⟩ := ih (step acc x)
      refine ⟨(le_max_left _ _).trans h1, fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hxs
      · exact ((le_max_right _ _).trans (le_max_right _ _)).trans h1
      · exact h2 y hxs
  exact ((hinner c.coeffs 0).2 z hz).trans ((houter C 0).2 c hc)

theorem abs_matrix_le_two_pow_S (C : List LinearInequality) (i : Fin C.length)
    (j : Fin (lpMaxCols C)) :
    |LPFeasibility.matrix C (lpMaxCols C) i j| ≤ ((2 ^ lpSizeParam C : ℕ) : ℤ) := by
  simp only [LPFeasibility.matrix, Matrix.of_apply]
  by_cases hj : j.val < C[i.val].coeffs.length
  · rw [List.getD_eq_getElem _ _ hj]
    have hsz := lpMaxBits_ge_coeff (List.getElem_mem i.isLt) (List.getElem_mem hj)
    have h1 : (C[i.val].coeffs[j.val]).natAbs < 2 ^ (C[i.val].coeffs[j.val]).natAbs.size :=
      Nat.lt_size_self _
    have h2 : 2 ^ (C[i.val].coeffs[j.val]).natAbs.size ≤ 2 ^ lpSizeParam C :=
      Nat.pow_le_pow_right (by norm_num) (by unfold lpSizeParam; omega)
    rw [Int.abs_eq_natAbs]
    exact_mod_cast (h1.trans_le h2).le
  · rw [List.getD_eq_default _ _ (not_lt.mp hj), abs_zero]; positivity

theorem abs_rhs_le_two_pow_S (C : List LinearInequality) (i : Fin C.length) :
    |LPFeasibility.rhs C i| ≤ ((2 ^ lpSizeParam C : ℕ) : ℤ) := by
  simp only [LPFeasibility.rhs]
  have hsz := lpMaxBits_ge_bound (List.getElem_mem i.isLt)
  have h1 : C[i.val].bound.natAbs < 2 ^ C[i.val].bound.natAbs.size := Nat.lt_size_self _
  have h2 : 2 ^ C[i.val].bound.natAbs.size ≤ 2 ^ lpSizeParam C :=
    Nat.pow_le_pow_right (by norm_num) (by unfold lpSizeParam; omega)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast (h1.trans_le h2).le

/-! ### 2. Base cases (`n = 0`, `n = 1`) and zero-row guard -/

/-- Guard verifying that every all-zero constraint row `0 ≤ b` has `0 ≤ b`. -/
@[expose] def lpZeroRowCheck (C : List LinearInequality) : Bool :=
  C.all fun c => !(c.coeffs.all fun a => decide (a = 0)) || decide (0 ≤ c.bound)

/-- Exact decider for 1-variable systems (`lpMaxCols C = 1`). -/
@[expose] def lpSolveDim1 (C : List LinearInequality) : Bool :=
  lpZeroRowCheck C &&
    C.all fun c₁ => C.all fun c₂ =>
      !(decide (c₁.coeffs.getD 0 0 < 0) && decide (0 < c₂.coeffs.getD 0 0)) ||
      decide (c₂.bound * c₁.coeffs.getD 0 0 ≤ c₁.bound * c₂.coeffs.getD 0 0)

theorem lpZeroRowCheck_eq (C : List LinearInequality) :
    lpZeroRowCheck C =
      C.all fun c => !(c.coeffs.all fun a => decide (a = 0)) || decide (0 ≤ c.bound) := rfl

theorem lpSolveDim1_eq (C : List LinearInequality) :
    lpSolveDim1 C =
      (lpZeroRowCheck C &&
        C.all fun c₁ => C.all fun c₂ =>
          !(decide (c₁.coeffs.getD 0 0 < 0) && decide (0 < c₂.coeffs.getD 0 0)) ||
          decide (c₂.bound * c₁.coeffs.getD 0 0 ≤ c₁.bound * c₂.coeffs.getD 0 0)) := rfl

theorem lpZeroRowCheck_of_mem {C : List LinearInequality} (hC : C ∈ LPFeasibility) :
    lpZeroRowCheck C = true := by
  rcases hC with ⟨x, hx⟩
  simp only [lpZeroRowCheck, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_false, decide_eq_true_eq]
  intro c hc
  by_cases hall : ∀ a ∈ c.coeffs, a = 0
  · right
    have h := hx c hc
    have hsum0 : ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * x j = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hjlt : j < c.coeffs.length := Finset.mem_range.mp hj
      rw [List.getD_eq_getElem _ _ hjlt, hall _ (List.getElem_mem hjlt), Int.cast_zero, zero_mul]
    rw [hsum0] at h
    exact_mod_cast h
  · left
    push Not at hall
    exact hall

theorem lpSolveDim1_eq_true_iff {C : List LinearInequality} (hn : lpMaxCols C ≤ 1) :
    lpSolveDim1 C = true ↔ C ∈ LPFeasibility := by
  have hlen : ∀ c ∈ C, c.coeffs.length ≤ 1 := fun c hc => (lpMaxCols_ge hc).trans hn
  constructor
  · intro h
    simp only [lpSolveDim1, Bool.and_eq_true, lpZeroRowCheck, List.all_eq_true, Bool.or_eq_true,
      Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_true_eq, decide_eq_false_iff_not] at h
    obtain ⟨hzero, hpair⟩ := h
    -- Collect lower bounds `b₁ / a₁` (for `a₁ < 0`) and upper bounds `b₂ / a₂` (for `a₂ > 0`)
    let negC := C.filter fun c => decide (c.coeffs.getD 0 0 < 0)
    let posC := C.filter fun c => decide (0 < c.coeffs.getD 0 0)
    have hlow_le_hi : ∀ c₁ ∈ negC, ∀ c₂ ∈ posC,
        (c₁.bound : ℚ) / (c₁.coeffs.getD 0 0 : ℚ) ≤ (c₂.bound : ℚ) / (c₂.coeffs.getD 0 0 : ℚ) := by
      intro c₁ hc₁ c₂ hc₂
      have hc₁' := List.mem_filter.mp hc₁
      have hc₂' := List.mem_filter.mp hc₂
      have ha₁ : c₁.coeffs.getD 0 0 < 0 := decide_eq_true_eq.mp hc₁'.2
      have ha₂ : 0 < c₂.coeffs.getD 0 0 := decide_eq_true_eq.mp hc₂'.2
      have hp := hpair c₁ hc₁'.1 c₂ hc₂'.1
      have hineq : c₂.bound * c₁.coeffs.getD 0 0 ≤ c₁.bound * c₂.coeffs.getD 0 0 := by
        rcases hp with (h1 | h2) | h3
        · exact absurd ha₁ h1
        · exact absurd ha₂ h2
        · exact h3
      have ha₁Q : (c₁.coeffs.getD 0 0 : ℚ) < 0 := by exact_mod_cast ha₁
      have ha₂Q : (0 : ℚ) < (c₂.coeffs.getD 0 0 : ℚ) := by exact_mod_cast ha₂
      have hineqQ : (c₂.bound : ℚ) * (c₁.coeffs.getD 0 0 : ℚ) ≤
          (c₁.bound : ℚ) * (c₂.coeffs.getD 0 0 : ℚ) := by exact_mod_cast hineq
      rw [le_div_iff₀ ha₂Q, div_mul_eq_mul_div, div_le_iff_of_neg ha₁Q]
      linarith
    -- Pick `x₀ : ℚ`: if `negC` is nonempty, take the max of `b₁ / a₁`; else if `posC` is nonempty,
    -- take the min of `b₂ / a₂`; else `0`.
    have hex_x₀ : ∃ x₀ : ℚ,
        (∀ c₁ ∈ negC, (c₁.bound : ℚ) / (c₁.coeffs.getD 0 0 : ℚ) ≤ x₀) ∧
        (∀ c₂ ∈ posC, x₀ ≤ (c₂.bound : ℚ) / (c₂.coeffs.getD 0 0 : ℚ)) := by
      classical
      by_cases hneg : negC.toFinset.Nonempty
      · obtain ⟨cmax, hcmax_mem, hcmax⟩ := Finset.exists_max_image negC.toFinset
          (fun c => (c.bound : ℚ) / (c.coeffs.getD 0 0 : ℚ)) hneg
        refine ⟨(cmax.bound : ℚ) / (cmax.coeffs.getD 0 0 : ℚ),
          fun c₁ hc₁ => hcmax c₁ (List.mem_toFinset.mpr hc₁),
          fun c₂ hc₂ => hlow_le_hi cmax (List.mem_toFinset.mp hcmax_mem) c₂ hc₂⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hneg
        have hneg_nil : ∀ c₁ ∈ negC, False := fun c₁ hc₁ => by
          have := List.mem_toFinset.mpr hc₁
          rw [hneg] at this
          exact Finset.notMem_empty _ this
        by_cases hpos : posC.toFinset.Nonempty
        · obtain ⟨cmin, _, hcmin⟩ := Finset.exists_min_image posC.toFinset
            (fun c => (c.bound : ℚ) / (c.coeffs.getD 0 0 : ℚ)) hpos
          refine ⟨(cmin.bound : ℚ) / (cmin.coeffs.getD 0 0 : ℚ),
            fun c₁ hc₁ => absurd hc₁ (hneg_nil c₁),
            fun c₂ hc₂ => hcmin c₂ (List.mem_toFinset.mpr hc₂)⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hpos
          refine ⟨0, fun c₁ hc₁ => absurd hc₁ (hneg_nil c₁), fun c₂ hc₂ => ?_⟩
          have := List.mem_toFinset.mpr hc₂
          rw [hpos] at this
          exact absurd this (Finset.notMem_empty _)
    obtain ⟨x₀, hx₀_lo, hx₀_hi⟩ := hex_x₀
    refine ⟨fun _ => x₀, fun c hc => ?_⟩
    have hc_len := hlen c hc
    have hsum : ∑ j ∈ Finset.range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * x₀ =
        (c.coeffs.getD 0 0 : ℚ) * x₀ := by
      cases hcl : c.coeffs.length with
      | zero =>
        have hnil : c.coeffs = [] := List.eq_nil_of_length_eq_zero hcl
        simp [hnil]
      | succ k =>
        have hk0 : k = 0 := by omega
        subst hk0; simp
    rw [hsum]
    rcases lt_trichotomy (c.coeffs.getD 0 0) 0 with ha_neg | ha_zero | ha_pos
    · have hmem : c ∈ negC := List.mem_filter.mpr ⟨hc, decide_eq_true_eq.mpr ha_neg⟩
      have hle := hx₀_lo c hmem
      have haQ : (c.coeffs.getD 0 0 : ℚ) < 0 := by exact_mod_cast ha_neg
      have hmul := mul_le_mul_of_nonpos_left hle haQ.le
      rwa [mul_div_cancel₀ _ haQ.ne] at hmul
    · rw [ha_zero, Int.cast_zero, zero_mul]
      have hz := hzero c hc
      rcases hz with hnotall | hb0
      · exfalso
        simp only [List.all_eq_false] at hnotall
        rcases hnotall with ⟨a, ha_mem, ha_ne⟩
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ha_mem
        have hidx0 : idx = 0 := by omega
        subst hidx0
        rw [List.getD_eq_getElem _ _ hidx] at ha_zero
        exact ha_ne (decide_eq_true ha_zero)
      · exact_mod_cast hb0
    · have hmem : c ∈ posC := List.mem_filter.mpr ⟨hc, decide_eq_true_eq.mpr ha_pos⟩
      have hle := hx₀_hi c hmem
      have haQ : (0 : ℚ) < (c.coeffs.getD 0 0 : ℚ) := by exact_mod_cast ha_pos
      have hmul := mul_le_mul_of_nonneg_left hle haQ.le
      rwa [mul_div_cancel₀ _ haQ.ne'] at hmul
  · intro hC
    simp only [lpSolveDim1, Bool.and_eq_true]
    refine ⟨lpZeroRowCheck_of_mem hC, ?_⟩
    rcases hC with ⟨x, hx⟩
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_true_eq, decide_eq_false_iff_not]
    intro c₁ hc₁ c₂ hc₂
    by_cases ha₁ : c₁.coeffs.getD 0 0 < 0
    · by_cases ha₂ : 0 < c₂.coeffs.getD 0 0
      · right
        have h1 := hx c₁ hc₁
        have h2 := hx c₂ hc₂
        have heq1 : ∑ j ∈ Finset.range c₁.coeffs.length, (c₁.coeffs.getD j 0 : ℚ) * x j =
            (c₁.coeffs.getD 0 0 : ℚ) * x 0 := by
          have hl := hlen c₁ hc₁
          cases hcl : c₁.coeffs.length with
          | zero =>
            have hnil : c₁.coeffs = [] := List.eq_nil_of_length_eq_zero hcl
            simp [hnil]
          | succ k =>
            have hk0 : k = 0 := by omega
            subst hk0; simp
        have heq2 : ∑ j ∈ Finset.range c₂.coeffs.length, (c₂.coeffs.getD j 0 : ℚ) * x j =
            (c₂.coeffs.getD 0 0 : ℚ) * x 0 := by
          have hl := hlen c₂ hc₂
          cases hcl : c₂.coeffs.length with
          | zero =>
            have hnil : c₂.coeffs = [] := List.eq_nil_of_length_eq_zero hcl
            simp [hnil]
          | succ k =>
            have hk0 : k = 0 := by omega
            subst hk0; simp
        rw [heq1] at h1; rw [heq2] at h2
        have ha₁Q : (c₁.coeffs.getD 0 0 : ℚ) < 0 := by exact_mod_cast ha₁
        have ha₂Q : (0 : ℚ) < (c₂.coeffs.getD 0 0 : ℚ) := by exact_mod_cast ha₂
        have hm1 : (c₁.coeffs.getD 0 0 : ℚ) * x 0 * (c₂.coeffs.getD 0 0 : ℚ) ≤
            (c₁.bound : ℚ) * (c₂.coeffs.getD 0 0 : ℚ) :=
          mul_le_mul_of_nonneg_right h1 ha₂Q.le
        have hm2 : (c₂.bound : ℚ) * (c₁.coeffs.getD 0 0 : ℚ) ≤
            (c₂.coeffs.getD 0 0 : ℚ) * x 0 * (c₁.coeffs.getD 0 0 : ℚ) :=
          mul_le_mul_of_nonpos_right h2 ha₁Q.le
        have hQ : (c₂.bound : ℚ) * (c₁.coeffs.getD 0 0 : ℚ) ≤
            (c₁.bound : ℚ) * (c₂.coeffs.getD 0 0 : ℚ) := by linarith
        exact_mod_cast hQ
      · exact Or.inl (Or.inr ha₂)
    · exact Or.inl (Or.inl ha₁)

/-! ### 3. Perturbed bounded polytope `P_ε` and ball sandwich (`n ≥ 2`) -/

/-- The perturbed bounded polytope `P_ε(C) ⊆ ℝ^n` with `ε = 1 / Keps` and box radius `R`. -/
@[expose] def lpPolytope (C : List LinearInequality) (n Keps R : ℕ) : Set (Fin n → ℝ) :=
  {x | (∀ i : Fin C.length,
          ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) i ≤
            (LPFeasibility.rhs C i : ℝ) + 1 / (Keps : ℝ)) ∧
       ∀ j : Fin n, |x j| ≤ (R : ℝ)}

private theorem factorial_mul_pow_le_lpBoundM {k l S B : ℕ} (hk : k ≤ 3 * S) (hl : l ≤ S + 1)
    (hB : B + 1 ≤ 2 ^ (S + 1)) :
    Nat.factorial k * (l * (B + 1) ^ 2 + 1) ^ k ≤ lpBoundM S := by
  set T := 2 ^ (3 * S + 3) with hT
  have hT1 : 1 ≤ T := Nat.one_le_two_pow
  have hkT : k ≤ T := (by omega : k ≤ 3 * S + 3).trans Nat.lt_two_pow_self.le
  have hbase : l * (B + 1) ^ 2 + 1 ≤ T := by
    have h1 : l * (B + 1) ^ 2 + 1 ≤ (l + 1) * (B + 1) ^ 2 := by
      have : 1 ≤ (B + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith
    have h2 : l + 1 ≤ 2 ^ (S + 1) := (by omega : l + 1 ≤ S + 2).trans Nat.lt_two_pow_self
    have h3 : (B + 1) ^ 2 ≤ 2 ^ (2 * S + 2) :=
      (Nat.pow_le_pow_left hB 2).trans_eq (by rw [← pow_mul]; ring_nf)
    calc l * (B + 1) ^ 2 + 1 ≤ (l + 1) * (B + 1) ^ 2 := h1
      _ ≤ 2 ^ (S + 1) * 2 ^ (2 * S + 2) := Nat.mul_le_mul h2 h3
      _ = T := by rw [hT, ← pow_add]; ring_nf
  calc Nat.factorial k * (l * (B + 1) ^ 2 + 1) ^ k ≤ T ^ k * T ^ k :=
        Nat.mul_le_mul ((Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left hkT k))
          (Nat.pow_le_pow_left hbase k)
    _ = T ^ (2 * k) := by rw [← pow_add]; ring_nf
    _ ≤ T ^ (6 * S) := Nat.pow_le_pow_right hT1 (by omega)
    _ = lpBoundM S := by rw [lpBoundM, lpExpE, hT, ← pow_mul]

/-- **Perturbation soundness**: if `lpPolytope C n Keps R` is nonempty, then `C ∈ LPFeasibility`. -/
theorem mem_lpFeasibility_of_lpPolytope_nonempty {C : List LinearInequality}
    {x : Fin (lpMaxCols C) → ℝ}
    (hx : x ∈ lpPolytope C (lpMaxCols C) (lpKeps C.length (lpSizeParam C))
      (lpRadiusR (lpMaxCols C) (lpSizeParam C))) :
    C ∈ LPFeasibility := by
  by_contra hnot
  let n := lpMaxCols C
  let S := lpSizeParam C
  let M := lpBoundM S
  have hnot_mat : ¬ ∃ q : Fin n → ℚ,
      (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℚ) *ᵥ q ≤
        fun i => (LPFeasibility.rhs C i : ℚ) := fun h =>
    hnot ((LPFeasibility.mem_iff_exists_mulVec_le (fun c hc => lpMaxCols_ge hc)).mpr h)
  obtain ⟨y, hy0, hyA, hyb, hy_bnd⟩ := Matrix.exists_int_farkas_certificate
    (K := ℚ) (abs_matrix_le_two_pow_S C) (abs_rhs_le_two_pow_S C) hnot_mat
  simp only [Fintype.card_fin] at hy_bnd
  have h2S : 1 ≤ 2 ^ S := Nat.one_le_two_pow
  have hM_ge : Nat.factorial C.length * ((n + 1) * (2 ^ S + 1) ^ 2 + 1) ^ C.length ≤ M :=
    factorial_mul_pow_le_lpBoundM (by unfold S lpSizeParam; omega) (by unfold S lpSizeParam; omega)
      (by rw [pow_succ]; omega)
  have hy_le_M : ∀ i : Fin C.length, (y i : ℝ) ≤ (M : ℝ) := fun i => by
    have h1 : y i ≤ (M : ℤ) := (hy_bnd i).trans (by exact_mod_cast hM_ge)
    exact_mod_cast h1
  have hy_nn : ∀ i : Fin C.length, (0 : ℝ) ≤ (y i : ℝ) := fun i => by exact_mod_cast hy0 i
  -- Sum `y i * ((A x)_i - b_i) ≤ y i * ε`
  have hsum_le : ∑ i : Fin C.length, (y i : ℝ) *
      (((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) i -
        (LPFeasibility.rhs C i : ℝ)) ≤
      (∑ i : Fin C.length, (y i : ℝ)) * (1 / (lpKeps C.length S : ℝ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi := hx.1 i
    exact mul_le_mul_of_nonneg_left (by linarith) (hy_nn i)
  have hsum_lhs : ∑ i : Fin C.length, (y i : ℝ) *
      (((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) i -
        (LPFeasibility.rhs C i : ℝ)) = -((y ⬝ᵥ LPFeasibility.rhs C : ℤ) : ℝ) := by
    have h1 : ∑ i : Fin C.length, (y i : ℝ) *
        ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) i = 0 := by
      have hvec : (fun i => (y i : ℝ)) ᵥ*
          (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) = 0 := by
        ext j
        have hj := congrFun hyA j
        simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.zero_apply] at hj ⊢
        exact_mod_cast hj
      calc ∑ i : Fin C.length, (y i : ℝ) *
            ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) i
          = (fun i => (y i : ℝ)) ⬝ᵥ
              ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) := rfl
        _ = ((fun i => (y i : ℝ)) ᵥ* (LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ)) ⬝ᵥ x :=
              Matrix.dotProduct_mulVec _ _ _
        _ = 0 := by rw [hvec, zero_dotProduct]
    have h2 : ∑ i : Fin C.length, (y i : ℝ) * (LPFeasibility.rhs C i : ℝ) =
        ((y ⬝ᵥ LPFeasibility.rhs C : ℤ) : ℝ) := by
      simp [dotProduct]
    calc ∑ i : Fin C.length, (y i : ℝ) *
          (((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) i -
            (LPFeasibility.rhs C i : ℝ))
        = (∑ i : Fin C.length, (y i : ℝ) *
            ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ x) i) -
          (∑ i : Fin C.length, (y i : ℝ) * (LPFeasibility.rhs C i : ℝ)) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => by ring
      _ = -((y ⬝ᵥ LPFeasibility.rhs C : ℤ) : ℝ) := by rw [h1, h2, zero_sub]
  have hy_sum_le : ∑ i : Fin C.length, (y i : ℝ) ≤ (C.length : ℝ) * (M : ℝ) := by
    calc ∑ i : Fin C.length, (y i : ℝ)
        ≤ ∑ _i : Fin C.length, (M : ℝ) := Finset.sum_le_sum fun i _ => hy_le_M i
      _ = (C.length : ℝ) * (M : ℝ) := by simp
  have hM_pos : (0 : ℝ) < (M : ℝ) := by unfold M lpBoundM; positivity
  have hKeps_pos : (0 : ℝ) < (lpKeps C.length S : ℝ) := by unfold lpKeps lpBoundM; positivity
  have hrhs_lt : (∑ i : Fin C.length, (y i : ℝ)) * (1 / (lpKeps C.length S : ℝ)) < 1 := by
    calc (∑ i : Fin C.length, (y i : ℝ)) * (1 / (lpKeps C.length S : ℝ))
        ≤ ((C.length : ℝ) * (M : ℝ)) * (1 / (lpKeps C.length S : ℝ)) :=
          mul_le_mul_of_nonneg_right hy_sum_le (by positivity)
      _ < 1 := by
          rw [mul_one_div, div_lt_one hKeps_pos]
          have : (lpKeps C.length S : ℝ) = 2 * ((C.length : ℝ) + 1) * (M : ℝ) := by
            unfold lpKeps; push_cast; rfl
          rw [this]; nlinarith
  have hlhs_ge : (1 : ℝ) ≤ -((y ⬝ᵥ LPFeasibility.rhs C : ℤ) : ℝ) := by
    have : (1 : ℤ) ≤ -(y ⬝ᵥ LPFeasibility.rhs C) := by omega
    exact_mod_cast this
  rw [hsum_lhs] at hsum_le
  linarith

/-- **Ball sandwich for feasible LPs**: if `C ∈ LPFeasibility`, then `lpPolytope C n Keps R`
contains a Euclidean ball of radius `r = 1 / (2 * (n + 1) * 2^S * Keps)` and is contained in the
Euclidean ball of radius `√n * R` around `0`. -/
theorem lpPolytope_ball_sandwich {C : List LinearInequality} (hC : C ∈ LPFeasibility) :
    let n := lpMaxCols C
    let S := lpSizeParam C
    let Keps := lpKeps C.length S
    let R := lpRadiusR n S
    let r : ℝ := 1 / (2 * ((n : ℝ) + 1) * (2 ^ S : ℝ) * (Keps : ℝ))
    0 < r ∧
    (∃ xstar : Fin n → ℝ,
      ellipsoid ((r ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) xstar ⊆ lpPolytope C n Keps R) ∧
    (lpPolytope C n Keps R ⊆
      ellipsoid (((n : ℝ) * (R : ℝ) ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)) 0) := by
  intro n S Keps R r
  have hM_pos : 0 < lpBoundM S := by unfold lpBoundM; positivity
  have hKeps_pos : 0 < Keps := by unfold Keps lpKeps; positivity
  have hr_pos : 0 < r := by unfold r; positivity
  refine ⟨hr_pos, ?_, ?_⟩
  · obtain ⟨xQ, hxQ⟩ :=
      (LPFeasibility.mem_iff_exists_mulVec_le (fun c hc => lpMaxCols_ge hc)).mp hC
    obtain ⟨d, p, hd, hAp, hdN, hpN⟩ := Matrix.exists_int_mulVec_le
      (abs_matrix_le_two_pow_S C) (abs_rhs_le_two_pow_S C) hxQ
    simp only [Fintype.card_fin] at hdN hpN
    have h2S : 1 ≤ 2 ^ S := Nat.one_le_two_pow
    have hM_ge : Nat.factorial (2 * n + C.length) *
        (C.length * (2 ^ S + 1) ^ 2 + 1) ^ (2 * n + C.length) ≤ lpBoundM S :=
      factorial_mul_pow_le_lpBoundM (by unfold S lpSizeParam; omega)
        (by unfold S lpSizeParam; omega) (by rw [pow_succ]; omega)
    let xstar : Fin n → ℝ := fun j => (p j : ℝ) / (d : ℝ)
    have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hxstar_le : ∀ j : Fin n, |xstar j| ≤ (lpBoundM S : ℝ) := fun j => by
      simp only [xstar, abs_div, abs_of_pos hdR]
      have hpM : |(p j : ℝ)| ≤ (lpBoundM S : ℝ) := by
        have h1 : |p j| ≤ (lpBoundM S : ℤ) := (hpN j).trans (by exact_mod_cast hM_ge)
        exact_mod_cast h1
      exact (div_le_self (abs_nonneg _) hd1).trans hpM
    have hxstar_feas : ∀ i : Fin C.length,
        ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ xstar) i ≤
          (LPFeasibility.rhs C i : ℝ) := by
      intro i
      have hi := hAp i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      have hkey : (∑ j : Fin n, (LPFeasibility.matrix C n i j : ℝ) * ((p j : ℝ) / (d : ℝ))) *
          (d : ℝ) = ((∑ j : Fin n, LPFeasibility.matrix C n i j * p j : ℤ) : ℝ) := by
        rw [Finset.sum_mul]; push_cast
        refine Finset.sum_congr rfl fun j _ => by rw [mul_assoc, div_mul_cancel₀ _ hdR.ne']
      have hhiR : ((∑ j : Fin n, LPFeasibility.matrix C n i j * p j : ℤ) : ℝ) ≤
          (LPFeasibility.rhs C i : ℝ) * (d : ℝ) := by
        have : (∑ j : Fin n, LPFeasibility.matrix C n i j * p j : ℤ) ≤
            LPFeasibility.rhs C i * d := by linarith
        exact_mod_cast this
      exact le_of_mul_le_mul_right (hkey ▸ hhiR) hdR
    refine ⟨xstar, fun x hx => ?_⟩
    rw [ellipsoid_sq_smul_one hr_pos.ne'] at hx
    have hcoord : ∀ j : Fin n, |x j - xstar j| ≤ r := fun j => by
      have hsq : (x j - xstar j) ^ 2 ≤ r ^ 2 := by
        calc (x j - xstar j) ^ 2
            = (x - xstar) j * (x - xstar) j := by simp [sq]
          _ ≤ ∑ k : Fin n, (x - xstar) k * (x - xstar) k :=
              Finset.single_le_sum (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
          _ ≤ r ^ 2 := hx
      have habs := sq_le_sq.mp hsq
      rwa [abs_of_pos hr_pos] at habs
    have hr_le_one : r ≤ 1 := by
      unfold r
      rw [div_le_one (by positivity)]
      have h1 : (1 : ℝ) ≤ (2 ^ S : ℝ) := by exact_mod_cast h2S
      have h2 : (1 : ℝ) ≤ (Keps : ℝ) := by exact_mod_cast hKeps_pos
      have h12 : (1 : ℝ) ≤ (2 ^ S : ℝ) * (Keps : ℝ) := one_le_mul_of_one_le_of_one_le h1 h2
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have hdiff : ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ) *ᵥ (x - xstar)) i ≤
          1 / (Keps : ℝ) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.sub_apply]
        calc ∑ j : Fin n, (LPFeasibility.matrix C n i j : ℝ) * (x j - xstar j)
            ≤ ∑ j : Fin n, |(LPFeasibility.matrix C n i j : ℝ) * (x j - xstar j)| :=
              Finset.sum_le_sum fun j _ => le_abs_self _
          _ ≤ ∑ _j : Fin n, (2 ^ S : ℝ) * r := by
              refine Finset.sum_le_sum fun j _ => ?_
              rw [abs_mul]
              have hA := abs_matrix_le_two_pow_S C i j
              have hAR : |(LPFeasibility.matrix C n i j : ℝ)| ≤ (2 ^ S : ℝ) := by
                exact_mod_cast hA
              exact mul_le_mul hAR (hcoord j) (abs_nonneg _) (by positivity)
          _ = (n : ℝ) * ((2 ^ S : ℝ) * r) := by simp
          _ ≤ 1 / (Keps : ℝ) := by
              unfold r
              have hden : (0 : ℝ) < 2 * ((n : ℝ) + 1) * (2 ^ S : ℝ) * (Keps : ℝ) := by positivity
              rw [mul_one_div, ← mul_div_assoc, div_le_div_iff₀ hden (by positivity)]
              have : (0 : ℝ) < (2 ^ S : ℝ) * (Keps : ℝ) := by positivity
              nlinarith
      have hadd := congrFun (Matrix.mulVec_sub ((LPFeasibility.matrix C n).map (Int.cast : ℤ → ℝ))
        x xstar) i
      simp only [Pi.sub_apply] at hadd
      linarith [hxstar_feas i]
    · have h1 := abs_sub_abs_le_abs_sub (x j) (xstar j)
      have h2 := hcoord j
      have h3 := hxstar_le j
      have hR_eq : (R : ℝ) = ((n : ℝ) + 1) * (lpBoundM S : ℝ) := by
        unfold R lpRadiusR; push_cast; rfl
      have hM1 : (1 : ℝ) ≤ (lpBoundM S : ℝ) := by exact_mod_cast hM_pos
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
        have : 1 ≤ n := Nat.pos_of_ne_zero fun h0 => Fin.elim0 (h0 ▸ j)
        exact_mod_cast this
      nlinarith
  · intro x hx
    by_cases hn0 : n = 0
    · rw [mem_ellipsoid]
      have hx0 : x - 0 = 0 := funext fun j => absurd j.isLt (by omega)
      rw [hx0]; simp
    · have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have hR_pos : (0 : ℝ) < (R : ℝ) := by unfold R lpRadiusR; positivity
      have hrad_pos : (0 : ℝ) < Real.sqrt (n : ℝ) * (R : ℝ) := by positivity
      have hsq : (Real.sqrt (n : ℝ) * (R : ℝ)) ^ 2 = (n : ℝ) * (R : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hn_pos.le]
      rw [← hsq, ellipsoid_sq_smul_one hrad_pos.ne']
      simp only [Set.mem_ofPred_eq, sub_zero, dotProduct]
      calc ∑ j : Fin n, x j * x j
          = ∑ j : Fin n, |x j| ^ 2 := Finset.sum_congr rfl fun j _ => by rw [sq_abs, sq]
        _ ≤ ∑ _j : Fin n, (R : ℝ) ^ 2 :=
            Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (abs_nonneg _) (hx.2 j) 2
        _ = (n : ℝ) * (R : ℝ) ^ 2 := by simp
        _ = (Real.sqrt (n : ℝ) * (R : ℝ)) ^ 2 := hsq.symm


end Papers.arxiv_2109_03025

end
