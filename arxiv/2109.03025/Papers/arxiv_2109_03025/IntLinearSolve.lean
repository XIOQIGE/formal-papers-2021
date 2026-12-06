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

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
public import Papers.arxiv_2109_03025.ModLatticePoly
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith

/-!
# Integer Linear System Feasibility in `P`

This module constructs a polynomial-time decision procedure `intLinearSolve` for the feasibility of
finite systems of integer linear equations `A *ᵥ x = b` over `ℤ`, and proves:

* `intLinearSolve_eq_true_iff`: exact soundness and completeness (`intLinearSolve sys = true ↔
  sys ∈ IntLinearSolvable`),
* `intLinearSolve_computableInPolyTime`: multi-tape polynomial-time computability,
* `intLinearSolvable_mem_P`: `IntLinearSolvable ∈ Cslib.Complexity.P IntLinearSystem.enc`.

## Algorithm

1. Check rational feasibility of `A *ᵥ x = b` via `ratSolve` (`CslibFrontier`). If infeasible over
   `ℚ`, return `false`.
2. Extract a maximal linearly independent subset of row indices `P` of `A` via `rationalElim`, with
   `r := P.length`. If `r = 0`, return `true` (every row of `A` is zero, and rational feasibility
   forces `b = 0`).
3. Form the `r × n` rational matrix `A_P` of rows indexed by `P`. Because its `r` rows are linearly
   independent over `ℚ`, `A_P` has a rational right inverse `X : ℚ^{n × r}` whose columns are found
   by `r` calls to `ratSolve` with right-hand sides `e_0, …, e_{r-1}`.
4. Let `D > 0` be the LCM of all denominators occurring in `X`. Then `B := D · X` is an integer
   `n × r` matrix with `A_P * B = D · I_r`, so `D · ℤ^r ⊆ A_P(ℤ^n)`.
5. Compute the closed lower-triangular generating basis `T₂` of `A_P(ℤ^n) + D · ℤ^r` modulo `D`
   using `ModLattice`, and test membership of `b_P` via `reduceVecMod`.
-/

public section

namespace Papers.arxiv_2109_03025

open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.LinearAlgebra
open scoped Matrix IntTable RatTable BareissState RationalElimResult LinearSystemInput
  LinearSolveResult

/-! ### 1. Problem definition and encoding -/

/-- Integer linear system feasibility instance: an integer matrix `A` and right-hand side `b`. -/
abbrev IntLinearSystem := IntTable × List ℤ

/-- Standard binary encoding of an integer linear system. -/
abbrev IntLinearSystem.enc : IntLinearSystem ↪ List Bool :=
  encPair IntTable.enc (encList encIntBin)

/-- The language of feasible integer linear systems `A *ᵥ x = b` over `ℤ`. -/
@[expose] def IntLinearSolvable : Set IntLinearSystem :=
  {sys | ∃ x : Fin sys.1.numCols → ℤ,
    sys.1.toMatrix *ᵥ x = fun i : Fin sys.1.numRows => sys.2.getD i.val 0}

theorem mem_intLinearSolvable_iff {sys : IntLinearSystem} :
    sys ∈ IntLinearSolvable ↔
      ∃ x : Fin sys.1.numCols → ℤ,
        sys.1.toMatrix *ᵥ x = fun i : Fin sys.1.numRows => sys.2.getD i.val 0 := Iff.rfl

/-! ### 2. Integer-to-rational conversion and right-inverse denominator -/

/-- Cast an `IntTable` entrywise into a `RatTable`. -/
@[expose] def intToRatTable (A : IntTable) : RatTable :=
  ⟨A.numRows, A.numCols, A.rows.map (fun row => row.map Int.cast)⟩

/-- Cast an `IntLinearSystem` into a rational `LinearSystemInput`. -/
@[expose] def intToRatSystem (sys : IntLinearSystem) : LinearSystemInput :=
  ⟨intToRatTable sys.1, sys.2.map Int.cast⟩

private theorem intToRatTable_toMatrix (A : IntTable) :
    (intToRatTable A).toMatrix = A.toMatrix.map (Int.cast : ℤ → ℚ) := by
  ext i j
  change (((A.rows.map (fun row => row.map (Int.cast : ℤ → ℚ))).getD i.val []).getD j.val 0) =
    (((A.rows.getD i.val []).getD j.val 0 : ℤ) : ℚ)
  by_cases hi : i.val < A.rows.length
  · rw [List.getD_eq_getElem (A.rows.map _) _ (by simpa only [List.length_map] using hi),
      List.getD_eq_getElem A.rows _ hi, List.getElem_map]
    by_cases hj : j.val < A.rows[i.val].length
    · rw [List.getD_eq_getElem (A.rows[i.val].map _) _ (by simpa only [List.length_map] using hj),
        List.getD_eq_getElem A.rows[i.val] _ hj, List.getElem_map]
    · rw [List.getD_eq_default (A.rows[i.val].map _) _
          (by simpa only [List.length_map] using not_lt.mp hj),
        List.getD_eq_default A.rows[i.val] _ (not_lt.mp hj), Int.cast_zero]
  · rw [List.getD_eq_default (A.rows.map _) _ (by simpa only [List.length_map] using not_lt.mp hi),
      List.getD_eq_default A.rows _ (not_lt.mp hi)]
    simp

private theorem intToRatSystem_rhs (sys : IntLinearSystem) (i : Fin sys.1.numRows) :
    (intToRatSystem sys).rhs.getD i.val 0 = (sys.2.getD i.val 0 : ℚ) := by
  change (sys.2.map (Int.cast : ℤ → ℚ)).getD i.val 0 = (sys.2.getD i.val 0 : ℚ)
  by_cases hi : i.val < sys.2.length
  · rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map] using hi),
      List.getD_eq_getElem _ _ hi, List.getElem_map]
  · rw [List.getD_eq_default _ _ (by simpa only [List.length_map] using not_lt.mp hi),
      List.getD_eq_default _ _ (not_lt.mp hi), Int.cast_zero]

/-- Extract the `P.length × A.numCols` rational submatrix consisting of the rows indexed by `P`. -/
@[expose] def extractPivotRowsRat (A : IntTable) (P : List ℕ) : RatTable :=
  ⟨P.length, A.numCols,
    (List.range P.length).map fun a =>
      (List.range A.numCols).map fun j => (A.entry (P.getD a 0) j : ℚ)⟩

/-- The `c`-th standard basis vector of length `r` over `ℚ`. -/
@[expose] def ratUnitVec (r c : ℕ) : List ℚ :=
  (List.range r).map fun i => if i = c then (1 : ℚ) else 0

/-- Denominators of the columns of a rational right inverse of the pivot-row submatrix `A_P`. -/
@[expose] def rightInvDenoms (A : IntTable) (P : List ℕ) : List ℕ :=
  ((List.range P.length).map fun c =>
    ((ratSolve ⟨extractPivotRowsRat A P, ratUnitVec P.length c⟩).solution.getD []).map Rat.den
  ).flatten

/-- Positive integer modulus `D` clearing all denominators of a rational right inverse of `A_P`. -/
@[expose] def rightInvDenom (A : IntTable) (P : List ℕ) : ℕ :=
  (rightInvDenoms A P).foldl natLcm 1

/-- Polynomial-time decision procedure for integer linear system feasibility `A *ᵥ x = b`. -/
@[expose] def intLinearSolve (sys : IntLinearSystem) : Bool :=
  if (ratSolve (intToRatSystem sys)).solution = none then false
  else
    let P := (rationalElim (intToRatTable sys.1)).pivotRows
    let r := P.length
    if r = 0 then true
    else
      let D := rightInvDenom sys.1 P
      let T0 := initDiagTable r D
      let T1 := (List.range sys.1.numCols).foldl (fun acc j =>
        let col := (List.range r).map fun a => sys.1.entry (P.getD a 0) j
        insertColMod r D acc col) T0
      let T2 := closeModTable r D T1
      let bP := (List.range r).map fun a => sys.2.getD (P.getD a 0) 0
      reduceVecMod r D T2 bP

/-! ### 3. Right-inverse modulus specification -/

private theorem rat_mul_den_eq_num_int {q : ℚ} {D : ℕ} (hdvd : q.den ∣ D) :
    (((D : ℚ) * q).num : ℚ) = (D : ℚ) * q := by
  obtain ⟨k, hk⟩ := hdvd
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
  have hval : (D : ℚ) * q = ((q.num * (k : ℤ) : ℤ) : ℚ) := by
    calc (D : ℚ) * q
        = (k : ℚ) * ((q.den : ℚ) * q) := by rw [hk]; push_cast; ring
      _ = (k : ℚ) * (q.num : ℚ) := by
          congr 1
          have hq := Rat.num_div_den q
          calc (q.den : ℚ) * q = (q.den : ℚ) * ((q.num : ℚ) / (q.den : ℚ)) := by rw [hq]
            _ = (q.num : ℚ) := mul_div_cancel₀ _ hden_ne
      _ = ((q.num * (k : ℤ) : ℤ) : ℚ) := by push_cast; ring
  rw [hval, Rat.num_intCast]

private theorem extractPivotRowsRat_toMatrix (A : IntTable) (P : List ℕ)
    (hP : ∀ i ∈ P, i < A.numRows) :
    (extractPivotRowsRat A P).toMatrix =
      (A.toMatrix.submatrix (fun a : Fin P.length =>
        (⟨P[a.val], hP _ (List.getElem_mem a.isLt)⟩ : Fin A.numRows)) id).map
        (Int.cast : ℤ → ℚ) := by
  ext a j
  change (((List.range P.length).map fun a' =>
      (List.range A.numCols).map fun j' => (A.entry (P.getD a' 0) j' : ℚ)).getD a.val []).getD
      j.val 0 = (A.entry P[a.val] j.val : ℚ)
  rw [List.getD_eq_getElem ((List.range P.length).map _) _
      (by rw [List.length_map, List.length_range]; exact a.isLt),
    List.getElem_map, List.getElem_range,
    List.getD_eq_getElem ((List.range A.numCols).map _) _
      (by rw [List.length_map, List.length_range]; exact j.isLt),
    List.getElem_map, List.getElem_range, List.getD_eq_getElem P _ a.isLt]
  rfl

private theorem foldl_natLcm_spec (l : List ℕ) (acc : ℕ) (hacc : 0 < acc)
    (hl : ∀ d ∈ l, 0 < d) :
    0 < l.foldl natLcm acc ∧ (acc ∣ l.foldl natLcm acc) ∧
      ∀ d ∈ l, d ∣ l.foldl natLcm acc := by
  induction l generalizing acc with
  | nil => exact ⟨hacc, dvd_refl _, fun _ h => nomatch h⟩
  | cons x xs ih =>
    have hx : 0 < x := hl x (List.mem_cons_self ..)
    have hacc' : 0 < natLcm acc x := by
      rw [natLcm_eq_lcm]; exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero hacc.ne' hx.ne')
    obtain ⟨hpos, hdvd_acc, hdvd_xs⟩ := ih (natLcm acc x) hacc'
      (fun d hd => hl d (List.mem_cons_of_mem _ hd))
    simp only [List.foldl_cons]
    refine ⟨hpos, ?_, fun d hd => ?_⟩
    · exact (by rw [natLcm_eq_lcm]; exact Nat.dvd_lcm_left acc x : acc ∣ natLcm acc x).trans
        hdvd_acc
    · rcases List.mem_cons.mp hd with rfl | hmem
      · exact (by rw [natLcm_eq_lcm]; exact Nat.dvd_lcm_right acc d : d ∣ natLcm acc d).trans
          hdvd_acc
      · exact hdvd_xs d hmem

private theorem rightInvDenom_spec (A : IntTable) :
    let P := (rationalElim (intToRatTable A)).pivotRows
    let r := P.length
    let hP : ∀ i ∈ P, i < A.numRows :=
      (bareissElim_inv (clearDenoms_wellFormed (intToRatTable A))).row_lt
    let S : Fin r → Fin A.numRows := fun a => ⟨P[a.val], hP _ (List.getElem_mem a.isLt)⟩
    let AP : Matrix (Fin r) (Fin A.numCols) ℤ := A.toMatrix.submatrix S id
    0 < rightInvDenom A P ∧
    ∃ B : Matrix (Fin A.numCols) (Fin r) ℤ, AP * B = (rightInvDenom A P : ℤ) • 1 := by
  intro P r hP S AP
  have helim := rationalElim_spec (intToRatTable A)
  dsimp only at helim
  have hli : LinearIndependent ℚ (fun a : Fin r => (intToRatTable A).toMatrix (S a)) :=
    helim.2.2.2.2.2.2.2.2.1
  let AP_Q : Matrix (Fin r) (Fin A.numCols) ℚ := AP.map (Int.cast : ℤ → ℚ)
  have hAP_rat : (extractPivotRowsRat A P).toMatrix = AP_Q :=
    extractPivotRowsRat_toMatrix A P hP
  -- `AP_Q` has `r` linearly independent rows, hence `AP_Q.mulVecLin` is surjective onto `Fin r → ℚ`
  have hli_AP : LinearIndependent ℚ AP_Q := by
    have hEq : AP_Q = fun a => (intToRatTable A).toMatrix (S a) := by
      ext a j
      simp only [AP_Q, AP, Matrix.map_apply, Matrix.submatrix_apply, id_eq,
        intToRatTable_toMatrix]
    rw [hEq]
    exact hli
  have hrank : AP_Q.rank = r := by
    rw [Matrix.rank_eq_finrank_span_row]
    change Module.finrank ℚ (Submodule.span ℚ (Set.range AP_Q)) = r
    rw [finrank_span_eq_card hli_AP, Fintype.card_fin]
  have hrange_top : LinearMap.range AP_Q.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change AP_Q.rank = Module.finrank ℚ (Fin r → ℚ)
    rw [hrank, Module.finrank_fin_fun]
  -- Every standard basis vector `e_c` has a rational preimage, so `ratSolve` returns `some col_c`
  have hcol_spec : ∀ c : Fin r,
      ∃ col : List ℚ,
        (ratSolve ⟨extractPivotRowsRat A P, ratUnitVec r c.val⟩).solution = some col ∧
        col.length = A.numCols ∧
        AP_Q *ᵥ (fun j : Fin A.numCols => col.getD j.val 0) = Pi.single c (1 : ℚ) := by
    intro c
    have hsp := ratSolve_spec ⟨extractPivotRowsRat A P, ratUnitVec r c.val⟩
    dsimp only at hsp
    have hrhs : (fun i : Fin r => (ratUnitVec r c.val).getD i.val 0) = Pi.single c (1 : ℚ) := by
      ext i
      rw [ratUnitVec, List.getD_eq_getElem _ _ (by simp [i.isLt]), List.getElem_map,
        List.getElem_range]
      by_cases hic : i = c
      · subst hic; simp
      · have hne : i.val ≠ c.val := fun h => hic (Fin.ext h)
        simp [hne, Pi.single_eq_of_ne hic]
    have hnot_none :
        (ratSolve ⟨extractPivotRowsRat A P, ratUnitVec r c.val⟩).solution ≠ none := by
      intro hnone
      rw [hsp.2] at hnone
      apply hnone
      have hmem : Pi.single c (1 : ℚ) ∈ LinearMap.range AP_Q.mulVecLin := by
        rw [hrange_top]; trivial
      rcases hmem with ⟨x, hx⟩
      refine ⟨x, ?_⟩
      change (extractPivotRowsRat A P).toMatrix *ᵥ x = fun i : Fin r =>
        (ratUnitVec r c.val).getD i.val 0
      rw [hAP_rat, hrhs]
      exact hx
    rcases Option.ne_none_iff_exists'.mp hnot_none with ⟨col, hcol⟩
    obtain ⟨hlen, hmul⟩ := hsp.1 col hcol
    refine ⟨col, hcol, hlen, ?_⟩
    rw [← hAP_rat, ← hrhs]
    exact hmul
  -- Positivity of all denominators in `rightInvDenoms A P`
  have hden_pos : ∀ d ∈ rightInvDenoms A P, 0 < d := by
    intro d hd
    rw [rightInvDenoms, List.mem_flatten] at hd
    rcases hd with ⟨l, hl, hdl⟩
    rw [List.mem_map] at hl
    rcases hl with ⟨c, _, rfl⟩
    rw [List.mem_map] at hdl
    rcases hdl with ⟨q, _, rfl⟩
    exact q.den_pos
  obtain ⟨hDpos, _, hDdvd⟩ := foldl_natLcm_spec (rightInvDenoms A P) 1 Nat.one_pos hden_pos
  refine ⟨hDpos, ?_⟩
  -- Assemble the integer right inverse `B` scaled by `D`
  choose colOf hcol_eq hcol_len hcol_mul using hcol_spec
  let D := rightInvDenom A P
  let B : Matrix (Fin A.numCols) (Fin r) ℤ :=
    Matrix.of fun j c => ((D : ℚ) * (colOf c).getD j.val 0).num
  refine ⟨B, ?_⟩
  have hB_cast : B.map (Int.cast : ℤ → ℚ) =
      Matrix.of fun j c => (D : ℚ) * (colOf c).getD j.val 0 := by
    ext j c
    simp only [Matrix.map_apply, B, Matrix.of_apply]
    apply rat_mul_den_eq_num_int
    apply hDdvd
    rw [rightInvDenoms, List.mem_flatten]
    refine ⟨((ratSolve ⟨extractPivotRowsRat A P, ratUnitVec r c.val⟩).solution.getD []).map
      Rat.den, ?_, ?_⟩
    · exact List.mem_map.mpr ⟨c.val, List.mem_range.mpr c.isLt, rfl⟩
    · rw [hcol_eq c, Option.getD_some]
      have hj : j.val < (colOf c).length := by rw [hcol_len c]; exact j.isLt
      rw [List.getD_eq_getElem _ _ hj]
      exact List.mem_map.mpr ⟨(colOf c)[j.val], List.getElem_mem hj, rfl⟩
  have hmulQ : (AP * B).map (Int.cast : ℤ → ℚ) = ((D : ℤ) • (1 : Matrix (Fin r) (Fin r) ℤ)).map
      (Int.cast : ℤ → ℚ) := by
    have h1 : (AP * B).map (Int.cast : ℤ → ℚ) = AP_Q * B.map (Int.cast : ℤ → ℚ) := by
      ext a c
      simp only [Matrix.map_apply, Matrix.mul_apply, AP_Q]
      push_cast; rfl
    rw [h1, hB_cast]
    ext a c
    have hcol_ac := congrFun (hcol_mul c) a
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply] at hcol_ac
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.map_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]
    have hsum : ∑ x : Fin A.numCols, AP_Q a x * ((D : ℚ) * (colOf c).getD x.val 0) =
        (D : ℚ) * ∑ x : Fin A.numCols, AP_Q a x * (colOf c).getD x.val 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => by ring
    rw [hsum, hcol_ac]
    split_ifs <;> simp
  ext a c
  have h := congrFun (congrFun hmulQ a) c
  simp only [Matrix.map_apply] at h
  exact_mod_cast h

/-! ### 4. Exact correctness of `intLinearSolve` -/

/-- `intLinearSolve` decides integer linear system feasibility `A *ᵥ x = b` over `ℤ`. -/
theorem intLinearSolve_eq_true_iff (sys : IntLinearSystem) :
    intLinearSolve sys = true ↔ sys ∈ IntLinearSolvable := by
  rcases sys with ⟨A, b⟩
  simp only [intLinearSolve, IntLinearSolvable, Set.mem_ofPred_eq]
  have hsol_spec := ratSolve_spec (intToRatSystem (A, b))
  dsimp only at hsol_spec
  cases hsol : (ratSolve (intToRatSystem (A, b))).solution with
  | none =>
    simp only [↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨x, hx⟩
    have hno := hsol_spec.2.mp hsol
    refine hno ⟨fun j => (x j : ℚ), ?_⟩
    ext i
    change ((intToRatTable A).toMatrix *ᵥ fun j => (x j : ℚ)) i =
      (intToRatSystem (A, b)).rhs.getD i.val 0
    rw [intToRatSystem_rhs (A, b) i, intToRatTable_toMatrix]
    have hi := congrFun hx i
    simp only [Matrix.mulVec, dotProduct] at hi ⊢
    change (∑ j : Fin A.numCols, (A.toMatrix.map (Int.cast : ℤ → ℚ)) i j * (x j : ℚ)) =
      (b.getD i.val 0 : ℚ)
    have hEq : (∑ j : Fin A.numCols, (A.toMatrix.map (Int.cast : ℤ → ℚ)) i j * (x j : ℚ)) =
        ((∑ j : Fin A.numCols, A.toMatrix i j * x j : ℤ) : ℚ) := by
      push_cast; rfl
    exact hEq.trans (congrArg (Int.cast : ℤ → ℚ) hi)
  | some xrat =>
    simp only [reduceCtorEq, ↓reduceIte]
    obtain ⟨_, hxrat_eq⟩ := hsol_spec.1 xrat hsol
    set P := (rationalElim (intToRatTable A)).pivotRows
    set r := P.length
    have helim := rationalElim_spec (intToRatTable A)
    dsimp only at helim
    have hP : ∀ i ∈ P, i < A.numRows :=
      (bareissElim_inv (clearDenoms_wellFormed (intToRatTable A))).row_lt
    let S : Fin r → Fin A.numRows := fun a => ⟨P[a.val], hP _ (List.getElem_mem a.isLt)⟩
    have hrow_span : ∀ i : Fin A.numRows,
        (intToRatTable A).toMatrix i ∈
          Submodule.span ℚ (Set.range fun a : Fin r => (intToRatTable A).toMatrix (S a)) := by
      intro i
      have hspan_eq : Submodule.span ℚ
            (Set.range fun a : Fin r => (intToRatTable A).toMatrix (S a)) =
          Submodule.span ℚ (Set.range (intToRatTable A).toMatrix) :=
        helim.2.2.2.2.2.2.2.2.2.1
      rw [hspan_eq]
      exact Submodule.subset_span ⟨i, rfl⟩
    by_cases hr0 : r = 0
    · simp only [hr0, ↓reduceIte, true_iff]
      refine ⟨0, ?_⟩
      ext i
      rw [Matrix.mulVec_zero, Pi.zero_apply]
      have hi_mem := hrow_span i
      have hemp : (Set.range fun a : Fin r => (intToRatTable A).toMatrix (S a)) = ∅ := by
        ext v; simp [hr0]
      rw [hemp, Submodule.span_empty, Submodule.mem_bot] at hi_mem
      have hbi := congrFun hxrat_eq i
      change ((intToRatTable A).toMatrix i) ⬝ᵥ (fun j => xrat.getD j.val 0) =
        (intToRatSystem (A, b)).rhs.getD i.val 0 at hbi
      rw [hi_mem, zero_dotProduct, intToRatSystem_rhs (A, b) i] at hbi
      exact_mod_cast hbi
    · simp only [hr0, ↓reduceIte]
      obtain ⟨hDpos, B, hAB⟩ := rightInvDenom_spec A
      set D := rightInvDenom A P
      set T0 := initDiagTable r D
      set T1 := (List.range A.numCols).foldl (fun acc j =>
        let col := (List.range r).map fun a => A.entry (P.getD a 0) j
        insertColMod r D acc col) T0
      set T2 := closeModTable r D T1
      set bP := (List.range r).map fun a => b.getD (P.getD a 0) 0
      let AP : Matrix (Fin r) (Fin A.numCols) ℤ := A.toMatrix.submatrix S id
      -- `T1` generates `{ AP *ᵥ x + D • u }`
      have hT1_spec : ∀ m ≤ A.numCols,
          let Tm := (List.range m).foldl (fun acc j =>
            let col := (List.range r).map fun a => A.entry (P.getD a 0) j
            insertColMod r D acc col) T0
          LowerTriMod D r Tm ∧
          ∀ y : Fin r → ℤ, y ∈ tableLatticeMod D r Tm ↔
            ∃ (x : Fin A.numCols → ℤ) (u : Fin r → ℤ),
              (∀ j : Fin A.numCols, m ≤ j.val → x j = 0) ∧ y = AP *ᵥ x + (D : ℤ) • u := by
        intro m
        induction m with
        | zero =>
          intro _
          refine ⟨lowerTriMod_initDiagTable hDpos r, fun y => ?_⟩
          simp only [List.range_zero, List.foldl_nil, T0, tableLatticeMod_initDiagTable D r,
            Set.mem_ofPred_eq]
          constructor
          · rintro ⟨u, rfl⟩
            exact ⟨0, u, fun _ _ => rfl, by simp⟩
          · rintro ⟨x, u, hx0, rfl⟩
            have hx : x = 0 := funext fun j => hx0 j (Nat.zero_le _)
            exact ⟨u, by simp [hx]⟩
        | succ m ih =>
          intro hm
          obtain ⟨hLTm, hlatm⟩ := ih (Nat.le_of_succ_le hm)
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          set colm := (List.range r).map fun a => A.entry (P.getD a 0) m
          have hsp := insertColMod_spec hDpos hLTm colm
          refine ⟨hsp.1, fun y => ?_⟩
          rw [hsp.2.1]
          have hcolm_vec : listToVec r colm = fun a : Fin r => AP a ⟨m, hm⟩ := by
            ext a
            simp only [listToVec_apply, colm, List.getD_eq_getElem, List.length_map,
              List.length_range, a.isLt, List.getElem_map, List.getElem_range, AP,
              Matrix.submatrix_apply, id_eq, Cslib.RowTable.toMatrix_apply, S]
            rw [List.getD_eq_getElem _ _ a.isLt]
          rw [hcolm_vec]
          constructor
          · rintro ⟨z, u, c, rfl⟩
            set Tm := (List.range m).foldl (fun acc j =>
              let col := (List.range r).map fun a => A.entry (P.getD a 0) j
              insertColMod r D acc col) T0
            have hz_mem : tableToMatrix r Tm *ᵥ z ∈ tableLatticeMod D r Tm := by
              simp only [mem_tableLatticeMod_iff]
              exact ⟨z, 0, by simp⟩
            obtain ⟨x, u', hx0, hzx⟩ := (hlatm _).mp hz_mem
            refine ⟨Function.update x ⟨m, hm⟩ c, u' + u, ?_, ?_⟩
            · intro j hj
              have hne : j ≠ ⟨m, hm⟩ := fun h => by
                have := congrArg Fin.val h; dsimp only at this; omega
              rw [Function.update_of_ne hne]
              exact hx0 j (by omega)
            · have hupd : Function.update x ⟨m, hm⟩ c = x + Pi.single ⟨m, hm⟩ c := by
                ext j
                by_cases hjm : j = ⟨m, hm⟩
                · subst hjm; simp [hx0 ⟨m, hm⟩ (le_refl m)]
                · simp [Function.update_of_ne hjm, Pi.single_eq_of_ne hjm]
              have hmv : AP *ᵥ Pi.single ⟨m, hm⟩ c = c • fun a : Fin r => AP a ⟨m, hm⟩ := by
                ext a
                simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
                  mul_comm, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              rw [hupd, Matrix.mulVec_add, hmv, smul_add, hzx]
              ext a; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
          · rintro ⟨x, u, hx0, rfl⟩
            let x' : Fin A.numCols → ℤ := Function.update x ⟨m, hm⟩ 0
            have hx'0 : ∀ j : Fin A.numCols, m ≤ j.val → x' j = 0 := by
              intro j hj
              by_cases hjm : j = ⟨m, hm⟩
              · subst hjm; simp [x']
              · have : m + 1 ≤ j.val := by
                  have hne : j.val ≠ m := fun h => hjm (Fin.ext h)
                  omega
                simp [x', Function.update_of_ne hjm, hx0 j this]
            have hmem : AP *ᵥ x' + (D : ℤ) • u ∈ tableLatticeMod D r _ :=
              (hlatm _).mpr ⟨x', u, hx'0, rfl⟩
            simp only [mem_tableLatticeMod_iff] at hmem
            rcases hmem with ⟨z, u', hzu⟩
            set xm := x ⟨m, hm⟩
            refine ⟨z, u', xm, ?_⟩
            have hx_eq : x = x' + Pi.single ⟨m, hm⟩ xm := by
              ext j
              by_cases hjm : j = ⟨m, hm⟩
              · subst hjm; simp [x', xm]
              · simp [x', Function.update_of_ne hjm, Pi.single_eq_of_ne hjm]
            have hmv : AP *ᵥ Pi.single ⟨m, hm⟩ xm = xm • fun a : Fin r => AP a ⟨m, hm⟩ := by
              ext a
              simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
                mul_comm, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
            rw [hx_eq, Matrix.mulVec_add, hmv]
            ext a
            have ha := congrFun hzu a
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha ⊢
            linarith
      obtain ⟨hLT1, hlat1⟩ := hT1_spec A.numCols (le_refl A.numCols)
      have hclose := closeModTable_spec hDpos hLT1
      dsimp only at hclose
      obtain ⟨hLT2, _, hDe2, hspan2⟩ := hclose
      rw [reduceVecMod_spec hDpos hLT2 hDe2 bP, hspan2, hlat1]
      have hbP_vec : listToVec r bP = fun a : Fin r => b.getD (S a).val 0 := by
        ext a
        simp only [listToVec_apply, bP, List.getD_eq_getElem, List.length_map, List.length_range,
          a.isLt, List.getElem_map, List.getElem_range, S]
        rw [List.getD_eq_getElem _ _ a.isLt]
      rw [hbP_vec]
      constructor
      · rintro ⟨x₀, u, _, hAP_eq⟩
        refine ⟨x₀ + B *ᵥ u, ?_⟩
        have hAP_full : AP *ᵥ (x₀ + B *ᵥ u) = fun a : Fin r => b.getD (S a).val 0 := by
          rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hAB, Matrix.smul_mulVec,
            Matrix.one_mulVec, ← hAP_eq]
        -- Extend from pivot rows `S` to all rows `i` via rational consistency `A *ᵥ xrat = b`
        ext i
        have hi_mem := hrow_span i
        rw [Finsupp.mem_span_range_iff_exists_finsupp] at hi_mem
        rcases hi_mem with ⟨coeff, hcoeff⟩
        have hrow_i : (intToRatTable A).toMatrix i =
            ∑ a : Fin r, coeff a • (intToRatTable A).toMatrix (S a) := by
          rw [← hcoeff]
          exact Finsupp.sum_fintype coeff _ (fun _ => zero_smul _ _)
        have hmul_xQ : ((A.toMatrix *ᵥ (x₀ + B *ᵥ u)) i : ℚ) =
            ∑ a : Fin r, coeff a * (((AP *ᵥ (x₀ + B *ᵥ u)) a : ℤ) : ℚ) := by
          have h1 : ((A.toMatrix *ᵥ (x₀ + B *ᵥ u)) i : ℚ) =
              ((intToRatTable A).toMatrix i) ⬝ᵥ (fun j => ((x₀ + B *ᵥ u) j : ℚ)) := by
            simp only [Matrix.mulVec, dotProduct, intToRatTable_toMatrix]
            push_cast; rfl
          rw [h1, hrow_i, sum_dotProduct]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [smul_dotProduct, smul_eq_mul]
          congr 1
          simp only [Matrix.mulVec, dotProduct, AP, Matrix.submatrix_apply, id_eq,
            intToRatTable_toMatrix]
          push_cast; rfl
        have hbi_Q : (b.getD i.val 0 : ℚ) =
            ∑ a : Fin r, coeff a * (b.getD (S a).val 0 : ℚ) := by
          have h1 := congrFun hxrat_eq i
          change ((intToRatTable A).toMatrix i) ⬝ᵥ (fun j => xrat.getD j.val 0) =
            (intToRatSystem (A, b)).rhs.getD i.val 0 at h1
          rw [intToRatSystem_rhs (A, b) i] at h1
          rw [← h1, hrow_i, sum_dotProduct]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [smul_dotProduct, smul_eq_mul]
          have ha := congrFun hxrat_eq (S a)
          change ((intToRatTable A).toMatrix (S a)) ⬝ᵥ (fun j => xrat.getD j.val 0) =
            (intToRatSystem (A, b)).rhs.getD (S a).val 0 at ha
          rw [intToRatSystem_rhs (A, b) (S a)] at ha
          rw [← ha]
        have hEqQ : ((A.toMatrix *ᵥ (x₀ + B *ᵥ u)) i : ℚ) = (b.getD i.val 0 : ℚ) := by
          rw [hmul_xQ, hbi_Q]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [congrFun hAP_full a]
        exact_mod_cast hEqQ
      · rintro ⟨x, hx⟩
        refine ⟨x, 0, fun j hj => absurd hj (not_le.mpr j.isLt), ?_⟩
        simp only [smul_zero, add_zero]
        ext a
        exact (congrFun hx (S a)).symm

/-! ### 5. Polynomial-time computability of `intLinearSolve` -/

private theorem size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le]
  calc a * b < 2 ^ a.size * 2 ^ b.size :=
        Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self a) (Nat.lt_size_self b)
    _ = 2 ^ (a.size + b.size) := (pow_add 2 a.size b.size).symm

private theorem size_foldl_natLcm_le (l : List ℕ) (acc : ℕ) :
    (l.foldl natLcm acc).size ≤ acc.size + (encList encNat l).length := by
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have hlcm_le : natLcm acc x ≤ acc * x := by
      rw [natLcm_eq_lcm]
      by_cases h : acc * x = 0
      · rcases Nat.mul_eq_zero.mp h with rfl | rfl <;> simp
      · exact Nat.le_of_dvd (Nat.pos_of_ne_zero h)
          (Nat.lcm_dvd (dvd_mul_right ..) (dvd_mul_left ..))
    have hsz1 : (natLcm acc x).size ≤ acc.size + x.size :=
      (Nat.size_le_size hlcm_le).trans (size_mul_le acc x)
    have hlen_cons : (encList encNat (x :: xs)).length =
        2 * (encNat x).length + 1 + (encList encNat xs).length := by
      rw [encList_cons, List.length_append, length_frame]
    have hxlen : x.size = (encNat x).length := by
      rw [encNat_apply, Nat.size_eq_bits_len]
    have h2 := ih (natLcm acc x)
    omega

private theorem take_range_eq' {i n : ℕ} (hi : i ≤ n) :
    (List.range n).take i = List.range i := by
  refine List.ext_getElem (by simp [hi]) fun k hk1 hk2 => ?_
  simp

private theorem length_encList_take_le {α : Type*} (enc : α ↪ List Bool) (l : List α) (i : ℕ) :
    (encList enc (l.take i)).length ≤ (encList enc l).length := by
  induction l generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp only [List.take_zero, encList_nil, List.length_nil, Nat.zero_le]
    | succ i =>
      simp only [List.take_succ_cons, encList_cons, List.length_append]
      have := ih i
      omega

attribute [local irreducible] encRat encIntBin encNat encUnary encBool encList encPair

@[local fun_prop]
private theorem intToRatTable_poly :
    ComputableInPolyTime intToRatTable IntTable.enc RatTable.enc := by
  unfold intToRatTable
  have hrows : ComputableInPolyTime
      (fun A : IntTable => A.rows.map (fun row => row.map (Int.cast : ℤ → ℚ)))
      IntTable.enc (encList (encList encRat)) :=
    (ComputableInPolyTime.map (ComputableInPolyTime.map rat_intCast)).comp (by fun_prop)
  fun_prop

@[local fun_prop]
private theorem intToRatSystem_poly :
    ComputableInPolyTime intToRatSystem IntLinearSystem.enc LinearSystemInput.enc := by
  unfold intToRatSystem
  have hmat : ComputableInPolyTime (fun sys : IntLinearSystem => intToRatTable sys.1)
      IntLinearSystem.enc RatTable.enc := intToRatTable_poly.comp (fst IntTable.enc _)
  have hrhs : ComputableInPolyTime
      (fun sys : IntLinearSystem => sys.2.map (Int.cast : ℤ → ℚ))
      IntLinearSystem.enc (encList encRat) :=
    (ComputableInPolyTime.map rat_intCast).comp (snd IntTable.enc _)
  fun_prop

@[local fun_prop]
private theorem extractPivotRowsRat_poly :
    ComputableInPolyTime (fun p : IntTable × List ℕ => extractPivotRowsRat p.1 p.2)
      (encPair IntTable.enc (encList encUnary)) RatTable.enc := by
  unfold extractPivotRowsRat
  let encP := encPair IntTable.enc (encList encUnary)
  have hrows : ComputableInPolyTime
      (fun p : IntTable × List ℕ =>
        (List.range p.2.length).map fun a =>
          (List.range p.1.numCols).map fun j => (p.1.entry (p.2.getD a 0) j : ℚ))
      encP (encList (encList encRat)) := by
    refine mapWithInput (unary_range' (by fun_prop)) ?_
    refine mapWithInput (unary_range' (by fun_prop)) ?_
    let encQ := encPair (encPair encP encUnary) encUnary
    have hA : ComputableInPolyTime (fun q : ((IntTable × List ℕ) × ℕ) × ℕ => q.1.1.1.rows)
        encQ Cslib.encIntTable := by fun_prop
    have hi : ComputableInPolyTime (fun q : ((IntTable × List ℕ) × ℕ) × ℕ => q.1.1.2.getD q.1.2 0)
        encQ encUnary :=
      (listGetD (encA := encUnary) 0).comp
        ((by fun_prop : ComputableInPolyTime _ encQ _).prod (by fun_prop))
    have hj : ComputableInPolyTime (fun q : ((IntTable × List ℕ) × ℕ) × ℕ => q.2)
        encQ encUnary := snd _ _
    exact rat_intCast.comp (Cslib.computableInPolyTime_rowEntry hA hi hj)
  fun_prop

@[local fun_prop]
private theorem ratUnitVec_poly :
    ComputableInPolyTime (fun p : ℕ × ℕ => ratUnitVec p.1 p.2)
      (encPair encUnary encUnary) (encList encRat) := by
  unfold ratUnitVec
  refine mapWithInput (unary_range' (fst encUnary encUnary)) ?_
  have hcond : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => decide (q.2 = q.1.2))
      (encPair (encPair encUnary encUnary) encUnary) encBool :=
    (snd (encPair encUnary encUnary) encUnary).decide_eq'
      ((snd encUnary encUnary).comp (fst _ _))
  exact hcond.ite_decide (const (1 : ℚ)) (const (0 : ℚ))

@[local fun_prop]
private theorem rightInvDenoms_poly :
    ComputableInPolyTime (fun p : IntTable × List ℕ => rightInvDenoms p.1 p.2)
      (encPair IntTable.enc (encList encUnary)) (encList encNat) := by
  unfold rightInvDenoms
  refine (ComputableInPolyTime.flatten encNat).comp ?_
  refine mapWithInput (unary_range' (by fun_prop)) ?_
  let encS := encPair (encPair IntTable.enc (encList encUnary)) encUnary
  have hsys : ComputableInPolyTime
      (fun q : (IntTable × List ℕ) × ℕ =>
        LinearSystemInput.mk (extractPivotRowsRat q.1.1 q.1.2) (ratUnitVec q.1.2.length q.2))
      encS LinearSystemInput.enc := by fun_prop
  have hsol : ComputableInPolyTime
      (fun q : (IntTable × List ℕ) × ℕ =>
        (ratSolve ⟨extractPivotRowsRat q.1.1 q.1.2, ratUnitVec q.1.2.length q.2⟩).solution.getD [])
      encS (encList encRat) :=
    (ComputableInPolyTime.optionGetD (encList encRat)).comp
      (((by fun_prop : ComputableInPolyTime LinearSolveResult.solution
          LinearSolveResult.enc (encOption (encList encRat))).comp
        (ratSolve_computableInPolyTime.comp hsys)).prod (const ([] : List ℚ)))
  exact (ComputableInPolyTime.map rat_den).comp hsol

attribute [local irreducible] insertColMod closeModTable reduceVecMod initDiagTable natLcm
  rightInvDenoms rationalElim ratSolve

private theorem rightInvDenom_sys_poly :
    ComputableInPolyTime
      (fun sys : IntLinearSystem =>
        rightInvDenom sys.1 (rationalElim (intToRatTable sys.1)).pivotRows)
      IntLinearSystem.enc encNat := by
  have hP : ComputableInPolyTime
      (fun sys : IntLinearSystem => (rationalElim (intToRatTable sys.1)).pivotRows)
      IntLinearSystem.enc (encList encUnary) := by fun_prop
  have hdenoms : ComputableInPolyTime
      (fun sys : IntLinearSystem =>
        rightInvDenoms sys.1 (rationalElim (intToRatTable sys.1)).pivotRows)
      IntLinearSystem.enc (encList encNat) :=
    rightInvDenoms_poly.comp ((fst IntTable.enc (encList encIntBin)).prod hP)
  obtain ⟨cD, dD, hdenoms_len⟩ := hdenoms.polyBounded_length.exists_le
  unfold rightInvDenom
  have hstepLcm : ComputableInPolyTime
      (fun q : (Bool × ℕ) × ℕ => natLcm q.1.2 q.2)
      (encPair (encPair encBool encNat) encNat) encNat :=
    computableInPolyTime_natLcm
      ((snd encBool encNat).comp (fst (encPair encBool encNat) encNat))
      (snd (encPair encBool encNat) encNat)
  refine ComputableInPolyTime.foldlWith (encIn := IntLinearSystem.enc) (encA := encNat)
    (encB := encNat) (encP := encBool)
    (par := fun _ => false)
    (list := fun sys => rightInvDenoms sys.1 (rationalElim (intToRatTable sys.1)).pivotRows)
    (init := fun _ => (1 : ℕ))
    (step := fun _ acc d => natLcm acc d)
    (const false) hdenoms (const (1 : ℕ)) hstepLcm
    (B := fun sys => 1 + cD * ((IntLinearSystem.enc sys).length + 1) ^ dD)
    ⟨fun n => 1 + cD * (n + 1) ^ dD, by fun_prop, fun _ => le_refl _⟩
    ?_
  intro sys i _
  rw [encNat_apply, Nat.size_eq_bits_len]
  calc (((rightInvDenoms sys.1 (rationalElim (intToRatTable sys.1)).pivotRows).take i).foldl
        natLcm 1).size
      ≤ (1 : ℕ).size + (encList encNat
        ((rightInvDenoms sys.1 (rationalElim (intToRatTable sys.1)).pivotRows).take i)).length :=
        size_foldl_natLcm_le _ 1
    _ ≤ 1 + (encList encNat
        (rightInvDenoms sys.1 (rationalElim (intToRatTable sys.1)).pivotRows)).length := by
        have h1 : (1 : ℕ).size = 1 := by decide
        have h2 := length_encList_take_le encNat
          (rightInvDenoms sys.1 (rationalElim (intToRatTable sys.1)).pivotRows) i
        omega
    _ ≤ 1 + cD * ((IntLinearSystem.enc sys).length + 1) ^ dD :=
        Nat.add_le_add_left (hdenoms_len sys) 1

attribute [local irreducible] rightInvDenom

private theorem length_encIntTable_of_lowerTriMod {D r : ℕ} {T : List (List ℤ)}
    (hLT : LowerTriMod D r T) :
    (Cslib.encIntTable T).length ≤ r * (2 * (r * (2 * (D.size + 1) + 1)) + 1) := by
  refine (length_encList_le (encList encIntBin) T
    (b := r * (2 * (D.size + 1) + 1)) ?_).trans ?_
  · intro row hrow
    have hrow_len : row.length = r := hLT.1.2 row hrow
    refine (length_encList_le encIntBin row (b := D.size + 1) fun z hz => ?_).trans ?_
    · obtain ⟨i, j, hi, hj, heq⟩ := Cslib.exists_rowEntry_eq_of_mem hrow hz
      rw [hLT.1.1] at hi
      rw [hrow_len] at hj
      rw [← heq]
      have hbd := hLT.2.2.2 i hi j hj
      have hna : (Cslib.rowEntry T i j).natAbs ≤ D := by omega
      rw [length_encIntBin]
      exact Nat.add_le_add_right (Nat.size_le_size hna) 1
    · rw [hrow_len]
  · rw [hLT.1.1]

private theorem buildModTable_sys_poly :
    ComputableInPolyTime
      (fun sys : IntLinearSystem =>
        (List.range sys.1.numCols).foldl (fun acc j =>
          insertColMod (rationalElim (intToRatTable sys.1)).pivotRows.length
            (rightInvDenom sys.1 (rationalElim (intToRatTable sys.1)).pivotRows) acc
            ((List.range (rationalElim (intToRatTable sys.1)).pivotRows.length).map fun a =>
              sys.1.entry ((rationalElim (intToRatTable sys.1)).pivotRows.getD a 0) j))
          (initDiagTable (rationalElim (intToRatTable sys.1)).pivotRows.length
            (rightInvDenom sys.1 (rationalElim (intToRatTable sys.1)).pivotRows)))
      IntLinearSystem.enc Cslib.encIntTable := by
  have hP : ComputableInPolyTime
      (fun sys : IntLinearSystem => (rationalElim (intToRatTable sys.1)).pivotRows)
      IntLinearSystem.enc (encList encUnary) := by fun_prop
  have hr : ComputableInPolyTime
      (fun sys : IntLinearSystem => (rationalElim (intToRatTable sys.1)).pivotRows.length)
      IntLinearSystem.enc encUnary := by fun_prop
  have hD := rightInvDenom_sys_poly
  obtain ⟨cD, dD, hD_poly⟩ := hD.polyBounded_length.exists_le
  obtain ⟨cP, dP, hr_poly⟩ := hr.polyBounded.exists_le
  let encPar := encPair (encPair IntTable.enc (encList encUnary)) (encPair encUnary encNat)
  have hpar : ComputableInPolyTime
      (fun sys : IntLinearSystem =>
        ((sys.1, (rationalElim (intToRatTable sys.1)).pivotRows),
          ((rationalElim (intToRatTable sys.1)).pivotRows.length,
            rightInvDenom sys.1 (rationalElim (intToRatTable sys.1)).pivotRows)))
      IntLinearSystem.enc encPar :=
    (((fst IntTable.enc (encList encIntBin)).prod hP).prod (hr.prod hD))
  have hstep : ComputableInPolyTime
      (fun q : (((IntTable × List ℕ) × (ℕ × ℕ)) × List (List ℤ)) × ℕ =>
        insertColMod q.1.1.2.1 q.1.1.2.2 q.1.2
          ((List.range q.1.1.2.1).map fun a => q.1.1.1.1.entry (q.1.1.1.2.getD a 0) q.2))
      (encPair (encPair encPar Cslib.encIntTable) encUnary) Cslib.encIntTable := by
    let encS := encPair (encPair encPar Cslib.encIntTable) encUnary
    have hcol : ComputableInPolyTime
        (fun q : (((IntTable × List ℕ) × (ℕ × ℕ)) × List (List ℤ)) × ℕ =>
          (List.range q.1.1.2.1).map fun a => q.1.1.1.1.entry (q.1.1.1.2.getD a 0) q.2)
        encS (encList encIntBin) := by
      refine mapWithInput (unary_range' (by fun_prop)) ?_
      let encI := encPair encS encUnary
      have hrows : ComputableInPolyTime
          (fun p : ((((IntTable × List ℕ) × (ℕ × ℕ)) × List (List ℤ)) × ℕ) × ℕ =>
            p.1.1.1.1.1.rows) encI Cslib.encIntTable := by fun_prop
      have hP' : ComputableInPolyTime
          (fun p : ((((IntTable × List ℕ) × (ℕ × ℕ)) × List (List ℤ)) × ℕ) × ℕ =>
            p.1.1.1.1.2) encI (encList encUnary) := by fun_prop
      have hi : ComputableInPolyTime
          (fun p : ((((IntTable × List ℕ) × (ℕ × ℕ)) × List (List ℤ)) × ℕ) × ℕ =>
            p.1.1.1.1.2.getD p.2 0) encI encUnary :=
        (listGetD (encA := encUnary) 0).comp (hP'.prod (snd encS encUnary))
      have hj : ComputableInPolyTime
          (fun p : ((((IntTable × List ℕ) × (ℕ × ℕ)) × List (List ℤ)) × ℕ) × ℕ => p.1.2)
          encI encUnary := by fun_prop
      exact Cslib.computableInPolyTime_rowEntry hrows hi hj
    have hparT : ComputableInPolyTime
        (fun q : (((IntTable × List ℕ) × (ℕ × ℕ)) × List (List ℤ)) × ℕ =>
          (q.1.1.2, q.1.2))
        encS (encPair (encPair encUnary encNat) Cslib.encIntTable) := by fun_prop
    exact insertColMod_poly.comp (hparT.prod hcol)
  have hT0 : ComputableInPolyTime
      (fun sys : IntLinearSystem =>
        initDiagTable (rationalElim (intToRatTable sys.1)).pivotRows.length
          (rightInvDenom sys.1 (rationalElim (intToRatTable sys.1)).pivotRows))
      IntLinearSystem.enc Cslib.encIntTable :=
    initDiagTable_poly.comp (hr.prod hD)
  refine ComputableInPolyTime.foldlWith (encIn := IntLinearSystem.enc) (encA := encUnary)
    (encB := Cslib.encIntTable) (encP := encPar)
    (par := fun sys =>
      ((sys.1, (rationalElim (intToRatTable sys.1)).pivotRows),
        ((rationalElim (intToRatTable sys.1)).pivotRows.length,
          rightInvDenom sys.1 (rationalElim (intToRatTable sys.1)).pivotRows)))
    (list := fun sys => List.range sys.1.numCols)
    (init := fun sys =>
      initDiagTable (rationalElim (intToRatTable sys.1)).pivotRows.length
        (rightInvDenom sys.1 (rationalElim (intToRatTable sys.1)).pivotRows))
    (step := fun par acc j =>
      insertColMod par.2.1 par.2.2 acc
        ((List.range par.2.1).map fun a => par.1.1.entry (par.1.2.getD a 0) j))
    hpar (unary_range' (by fun_prop)) hT0 hstep
    (B := fun sys =>
      let L := (IntLinearSystem.enc sys).length
      let R := cP * (L + 1) ^ dP
      let sD := cD * (L + 1) ^ dD
      R * (2 * (R * (2 * (sD + 1) + 1)) + 1))
    ⟨fun n =>
      (cP * (n + 1) ^ dP) *
        (2 * ((cP * (n + 1) ^ dP) * (2 * (cD * (n + 1) ^ dD + 1) + 1)) + 1),
      by fun_prop, fun _ => le_refl _⟩
    ?_
  intro sys i hi
  rw [List.length_range] at hi
  rw [take_range_eq' hi]
  set P := (rationalElim (intToRatTable sys.1)).pivotRows
  set r := P.length
  set D := rightInvDenom sys.1 P
  have hDpos : 0 < D := (rightInvDenom_spec sys.1).1
  have hLT_fold : ∀ m : ℕ,
      LowerTriMod D r ((List.range m).foldl (fun acc j =>
        insertColMod r D acc ((List.range r).map fun a => sys.1.entry (P.getD a 0) j))
        (initDiagTable r D)) := by
    intro m
    induction m with
    | zero => exact lowerTriMod_initDiagTable hDpos r
    | succ m ihm =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      exact (insertColMod_spec hDpos ihm _).1
  have hLT := hLT_fold i
  have hr_le : r ≤ cP * ((IntLinearSystem.enc sys).length + 1) ^ dP := hr_poly sys
  have hD_size : D.size ≤ cD * ((IntLinearSystem.enc sys).length + 1) ^ dD := by
    have h := hD_poly sys
    rw [encNat_apply, Nat.size_eq_bits_len] at h
    exact h
  have htab := length_encIntTable_of_lowerTriMod hLT
  dsimp only
  have hmono : r * (2 * (r * (2 * (D.size + 1) + 1)) + 1) ≤
      cP * ((IntLinearSystem.enc sys).length + 1) ^ dP *
        (2 * (cP * ((IntLinearSystem.enc sys).length + 1) ^ dP *
          (2 * (cD * ((IntLinearSystem.enc sys).length + 1) ^ dD + 1) + 1)) + 1) := by
    gcongr
  exact htab.trans hmono

/-- `intLinearSolve` is computable in polynomial time on a multi-tape Turing machine. -/
theorem intLinearSolve_computableInPolyTime :
    ComputableInPolyTime intLinearSolve IntLinearSystem.enc encBool := by
  have hisNone : ComputableInPolyTime
      (fun sys : IntLinearSystem => decide ((ratSolve (intToRatSystem sys)).solution = none))
      IntLinearSystem.enc encBool :=
    ((by fun_prop : ComputableInPolyTime LinearSolveResult.solution
        LinearSolveResult.enc (encOption (encList encRat))).comp
      (ratSolve_computableInPolyTime.comp intToRatSystem_poly)).decide_eq'
      (const (none : Option (List ℚ)))
  have hP : ComputableInPolyTime
      (fun sys : IntLinearSystem => (rationalElim (intToRatTable sys.1)).pivotRows)
      IntLinearSystem.enc (encList encUnary) := by fun_prop
  have hr : ComputableInPolyTime
      (fun sys : IntLinearSystem => (rationalElim (intToRatTable sys.1)).pivotRows.length)
      IntLinearSystem.enc encUnary := by fun_prop
  have hr0 : ComputableInPolyTime
      (fun sys : IntLinearSystem =>
        decide ((rationalElim (intToRatTable sys.1)).pivotRows.length = 0))
      IntLinearSystem.enc encBool :=
    hr.decide_eq' (const (0 : ℕ))
  have hD := rightInvDenom_sys_poly
  have hT1 := buildModTable_sys_poly
  have hT2 := closeModTable_poly.comp ((hr.prod hD).prod hT1)
  have hbP : ComputableInPolyTime
      (fun sys : IntLinearSystem =>
        (List.range (rationalElim (intToRatTable sys.1)).pivotRows.length).map fun a =>
          sys.2.getD ((rationalElim (intToRatTable sys.1)).pivotRows.getD a 0) 0)
      IntLinearSystem.enc (encList encIntBin) := by
    refine mapWithInput (unary_range' hr) ?_
    have hidx : ComputableInPolyTime
        (fun q : IntLinearSystem × ℕ =>
          (rationalElim (intToRatTable q.1.1)).pivotRows.getD q.2 0)
        (encPair IntLinearSystem.enc encUnary) encUnary :=
      (listGetD (encA := encUnary) 0).comp
        ((hP.comp (fst IntLinearSystem.enc encUnary)).prod (snd IntLinearSystem.enc encUnary))
    exact (listGetD (encA := encIntBin) 0).comp
      (((snd IntTable.enc (encList encIntBin)).comp (fst IntLinearSystem.enc encUnary)).prod hidx)
  have hred := reduceVecMod_poly.comp (((hr.prod hD).prod hT2).prod hbP)
  unfold intLinearSolve
  dsimp only
  exact hisNone.ite_decide (const false) (hr0.ite_decide (const true) hred)

/-- **Integer linear system feasibility is in `P`**. -/
theorem intLinearSolvable_mem_P :
    IntLinearSolvable ∈ Cslib.Complexity.P IntLinearSystem.enc :=
  ⟨intLinearSolve, intLinearSolve_computableInPolyTime,
    fun sys => (intLinearSolve_eq_true_iff sys).symm⟩

end Papers.arxiv_2109_03025

end
