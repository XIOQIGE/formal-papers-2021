module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami, and
   Sai Sandeep, "Conditional Dichotomy of Boolean Ordered Promise CSPs", lipics-icalp-2021-37,
   DOI: https://doi.org/10.4230/LIPIcs.ICALP.2021.37. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.P
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.PolyTime.LinearAlgebra.RationalElimination
public import Papers.lipics_icalp_2021_37.IntLinearHermite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Integer Linear System Feasibility (`A x = b` over `ℤ`)

This module proves that deciding integer linear system feasibility (`A x = b` with `x ∈ ℤ^n`) lies
in `P` (`IntLinearFeasibility_mem_P`), combining exact rational elimination (`Cslib.LinearAlgebra`)
with the modulo-`D` Hermite lattice solver (`IntLinearHermite`).

## Main definitions and results

* `IntLinearSystem`, `encIntLinearSystem`, `IntLinearFeasibility`: input representation, binary
  encoding, and feasibility language.
* `intLinearFeasible`: executable deterministic polynomial-time solver.
* `intLinearFeasible_iff`: exact soundness and completeness.
* `intLinearFeasible_computableInPolyTime`: `ComputableInPolyTime` certificate.
* `IntLinearFeasibility_mem_P`: `IntLinearFeasibility ∈ Cslib.Complexity.P encIntLinearSystem`.
-/

namespace Papers.lipics_icalp_2021_37

public section

open Cslib Cslib.LinearAlgebra Turing.MultiTapeTM ComputableInPolyTime Matrix BigOperators Finset
open scoped IntTable RatTable RationalElimResult LinearSystemInput LinearSolveResult

private lemma getD_map_range' {α : Type*} {n i : ℕ} (f : ℕ → α) (d : α) (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_map, List.getElem_range]

/-! ### Problem definition and structured binary encoding -/

/-- An integer linear system `A x = b` given by an `IntTable` and right-hand side `rhs : List ℤ`. -/
structure IntLinearSystem where
  /-- Coefficient matrix `A` stored as a row table with explicit dimensions. -/
  matrix : IntTable
  /-- Right-hand side vector `b` (missing entries default to `0`). -/
  rhs : List ℤ

/-- Structured multi-tape binary encoding of `IntLinearSystem`. -/
enc_structure encIntLinearSystem : IntLinearSystem where
  matrix : IntTable.enc,
  rhs : (encList encIntBin)

/-- The language of integer linear systems `A x = b` admitting an integer solution `x ∈ ℤ^n`. -/
@[expose] def IntLinearFeasibility : Set IntLinearSystem :=
  {sys | ∃ x : Fin sys.matrix.numCols → ℤ,
    sys.matrix.toMatrix *ᵥ x = fun i => sys.rhs.getD i.1 0}

/-! ### Executable integer linear feasibility algorithm -/

/-- Convert an `IntTable` into a `RatTable` by casting every integer entry to `ℚ`. -/
private abbrev intTableToRat (A : IntTable) : RatTable :=
  ⟨A.numRows, A.numCols, A.rows.map (List.map (Int.cast : ℤ → ℚ))⟩

/-- Extract the `r × r` rational pivot submatrix `A[S, C]`. -/
private abbrev pivotSubmatrixRat (A : IntTable) (r : ℕ) (S C : List ℕ) : RatTable :=
  ⟨r, r, (List.range r).map fun i =>
    (List.range r).map fun j => ((A.entry (S.getD i 0) (C.getD j 0) : ℤ) : ℚ)⟩

/-- Standard rational basis vector `e_j` of length `r`. -/
private def ratUnitVec (r j : ℕ) : List ℚ :=
  (List.range r).map fun i => if decide (i = j) then (1 : ℚ) else 0

/-- Construct the modular Hermite instance `(((r, D), cols), rhsS)` from `sys` and `elim`. -/
private def buildModHermiteInput (sys : IntLinearSystem) (elim : RationalElimResult) :
    ((ℕ × ℤ) × List (List ℤ)) × List ℤ :=
  let A := sys.matrix
  let r := elim.rank
  let S := elim.pivotRows
  let C := elim.pivotCols
  let B := pivotSubmatrixRat A r S C
  let invCols : List (List ℚ) := (List.range r).map fun j =>
    (ratSolve ⟨B, ratUnitVec r j⟩).solution.getD []
  let D : ℤ := (invCols.flatMap fun col => col.map fun q => (q.den : ℤ)).prod
  let cols : List (List ℤ) := (List.range A.numCols).map fun j =>
    (List.range r).map fun i => A.entry (S.getD i 0) j
  let rhsS : List ℤ := (List.range r).map fun i => sys.rhs.getD (S.getD i 0) 0
  (((r, D), cols), rhsS)

/-- Executable deterministic polynomial-time solver for integer linear systems `A x = b`. -/
def intLinearFeasible (sys : IntLinearSystem) : Bool :=
  let A_rat := intTableToRat sys.matrix
  let b_rat := sys.rhs.map (Int.cast : ℤ → ℚ)
  if !(ratSolve ⟨A_rat, b_rat⟩).solution.isSome then
    false
  else
    let elim := rationalElim A_rat
    if decide (elim.rank = 0) then
      true
    else
      let inp := buildModHermiteInput sys elim
      modHermiteSolve inp.1.1.1 inp.1.1.2 inp.1.2 inp.2

/-! ### Soundness and completeness of `intLinearFeasible` -/

private lemma intTableToRat_toMatrix (A : IntTable) :
    (intTableToRat A).toMatrix = A.toMatrix.map (Int.cast : ℤ → ℚ) := by
  ext i j
  rw [RowTable.toMatrix_apply, Matrix.map_apply, RowTable.toMatrix_apply,
    RowTable.entry, RowTable.entry]
  change ((A.rows.map (List.map (Int.cast : ℤ → ℚ))).getD i.1 []).getD j.1 0 =
    ((A.rows.getD i.1 []).getD j.1 0 : ℚ)
  by_cases hi : i.1 < A.rows.length
  · rw [List.getD_eq_getElem (A.rows.map _) [] (by simp [hi]),
      List.getD_eq_getElem A.rows [] hi, List.getElem_map]
    by_cases hj : j.1 < A.rows[i.1].length
    · rw [List.getD_eq_getElem (A.rows[i.1].map _) 0 (by simp [hj]),
        List.getD_eq_getElem A.rows[i.1] 0 hj, List.getElem_map]
    · rw [List.getD_eq_default (A.rows[i.1].map _) 0 (by simp; omega),
        List.getD_eq_default A.rows[i.1] 0 (by omega)]
      simp
  · rw [List.getD_eq_default (A.rows.map _) [] (by simp; omega),
      List.getD_eq_default A.rows [] (by omega)]
    simp

/-- `intLinearFeasible` decides `IntLinearFeasibility` exactly. -/
theorem intLinearFeasible_iff (sys : IntLinearSystem) :
    intLinearFeasible sys = true ↔ sys ∈ IntLinearFeasibility := by
  set A := sys.matrix
  let A_rat := intTableToRat A
  set b_rat := sys.rhs.map (Int.cast : ℤ → ℚ)
  have hA_mat : A_rat.toMatrix = A.toMatrix.map (Int.cast : ℤ → ℚ) := intTableToRat_toMatrix A
  have hb_getD : ∀ i : ℕ, b_rat.getD i 0 = ((sys.rhs.getD i 0 : ℤ) : ℚ) := fun i => by
    by_cases hi : i < sys.rhs.length
    · dsimp only [b_rat]
      rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getD_eq_getElem _ _ hi, List.getElem_map]
    · dsimp only [b_rat]
      rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]
      simp
  have hrat_spec := ratSolve_spec ⟨A_rat, b_rat⟩
  cases hsol : (ratSolve ⟨A_rat, b_rat⟩).solution with
  | none =>
    have hval : intLinearFeasible sys = false := by
      dsimp only [intLinearFeasible]
      rw [show intTableToRat sys.matrix = A_rat from rfl,
        show sys.rhs.map (Int.cast : ℤ → ℚ) = b_rat from rfl, hsol]
      rfl
    rw [hval]
    simp only [Bool.false_eq_true, false_iff]
    intro ⟨x, hx⟩
    have hno := hrat_spec.2.1 hsol
    refine hno ⟨fun j => (x j : ℚ), ?_⟩
    ext i
    have hi := congrFun hx i
    simp only [hA_mat, mulVec, dotProduct, Matrix.map_apply, hb_getD]
    exact_mod_cast hi
  | some xQ_list =>
    obtain ⟨_, hxQ_eq⟩ := hrat_spec.1 xQ_list hsol
    set xQ : Fin A.numCols → ℚ := fun j => xQ_list.getD j.1 0
    set elim := rationalElim A_rat
    have helim := rationalElim_spec A_rat
    have hinv := bareissElim_inv (clearDenoms_wellFormed A_rat)
    by_cases hr0 : elim.rank = 0
    · have hval : intLinearFeasible sys = true := by
        dsimp only [intLinearFeasible]
        rw [show intTableToRat sys.matrix = A_rat from rfl,
          show sys.rhs.map (Int.cast : ℤ → ℚ) = b_rat from rfl, hsol]
        simp only [Option.isSome_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [show rationalElim A_rat = elim from rfl, hr0]
        rfl
      simp only [hval, true_iff]
      have hA_zero : A_rat.toMatrix = 0 := by
        have hrow_empty : elim.pivotRows.length = 0 := by rw [helim.2.2.2.2.2.1, hr0]
        have hspan := helim.2.2.2.2.2.2.2.2.2.1
        have hbot : Submodule.span ℚ (Set.range A_rat.toMatrix) = ⊥ := by
          rw [← hspan]
          have hempty : Set.range (fun a : Fin elim.pivotRows.length =>
              A_rat.toMatrix ⟨elim.pivotRows[a.1], hinv.row_lt _ (List.getElem_mem _)⟩) = ∅ := by
            ext v; simp [hrow_empty]
          rw [hempty, Submodule.span_empty]
        ext i j
        have hi0 : A_rat.toMatrix i = 0 :=
          (Submodule.mem_bot ℚ).1 (hbot ▸ Submodule.subset_span ⟨i, rfl⟩)
        exact congrFun hi0 j
      refine ⟨0, ?_⟩
      ext i
      have hiQ := congrFun hxQ_eq i
      rw [hA_zero, zero_mulVec, Pi.zero_apply, hb_getD] at hiQ
      have hAi0 : (A.toMatrix *ᵥ (0 : Fin A.numCols → ℤ)) i = 0 := by simp
      have hbi0 : sys.rhs.getD i.1 0 = 0 := Int.cast_injective hiQ.symm
      rw [hAi0, hbi0]
    · have hval : intLinearFeasible sys =
          let inp := buildModHermiteInput sys elim
          modHermiteSolve inp.1.1.1 inp.1.1.2 inp.1.2 inp.2 := by
        dsimp only [intLinearFeasible]
        rw [show intTableToRat sys.matrix = A_rat from rfl,
          show sys.rhs.map (Int.cast : ℤ → ℚ) = b_rat from rfl, hsol]
        simp only [Option.isSome_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        rw [show rationalElim A_rat = elim from rfl]
        simp only [hr0, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [hval]
      set r := elim.rank
      set S := elim.pivotRows
      set C := elim.pivotCols
      have hS_len : S.length = r := helim.2.2.2.2.2.1
      have hC_len : C.length = r := helim.2.2.2.2.2.2.1
      let B_rat := pivotSubmatrixRat A r S C
      let S_fin : Fin r → Fin A.numRows :=
        fun a => ⟨S[a.1]'(hS_len.symm ▸ a.2), hinv.row_lt _ (List.getElem_mem _)⟩
      let C_fin : Fin r → Fin A.numCols :=
        fun a => ⟨C[a.1]'(hC_len.symm ▸ a.2), hinv.col_dim _ (List.getElem_mem _)⟩
      have hB_eq : B_rat.toMatrix = (A.toMatrix.submatrix S_fin C_fin).map (Int.cast : ℤ → ℚ) := by
        ext i j
        rw [RowTable.toMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply,
          RowTable.toMatrix_apply, RowTable.entry]
        dsimp only [B_rat, pivotSubmatrixRat]
        rw [getD_map_range' _ [] i.2, getD_map_range' _ 0 j.2,
          List.getD_eq_getElem S 0 (hS_len.symm ▸ i.2),
          List.getD_eq_getElem C 0 (hC_len.symm ▸ j.2)]
      have hB_surj : Function.Surjective B_rat.toMatrix.mulVecLin := by
        rw [← LinearMap.injective_iff_surjective, ← LinearMap.ker_eq_bot,
          Submodule.eq_bot_iff]
        intro v hv
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
        have hC_nodup : C.Nodup := hinv.col_strict.imp Nat.ne_of_lt
        have hC_inj : Function.Injective C_fin := fun a b hab =>
          Fin.ext (hC_nodup.getElem_inj_iff.1 (congrArg Fin.val hab))
        let w : Fin A.numCols → ℚ := fun c => ∑ j : Fin r, if C_fin j = c then v j else 0
        have hw_C : ∀ j : Fin r, w (C_fin j) = v j := fun j => by
          simp only [w, hC_inj.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hw_nonC : ∀ c : Fin A.numCols, c.1 ∉ C → w c = 0 := fun c hc => by
          refine Finset.sum_eq_zero fun j _ => ?_
          exact ite_eq_right_iff.2 fun hEq =>
            absurd (hEq ▸ List.getElem_mem (hC_len.symm ▸ j.2)) hc
        have hAw_S : ∀ i : Fin r, (A_rat.toMatrix *ᵥ w) (S_fin i) = 0 := fun i => by
          have hvi := congrFun hv i
          rw [hB_eq] at hvi
          calc (A_rat.toMatrix *ᵥ w) (S_fin i)
              = ∑ c : Fin A.numCols, A_rat.toMatrix (S_fin i) c *
                  ∑ j : Fin r, (if C_fin j = c then v j else 0) := rfl
            _ = ∑ j : Fin r, A_rat.toMatrix (S_fin i) (C_fin j) * v j := by
                simp only [Finset.mul_sum, mul_ite, mul_zero]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun j _ => ?_
                simp [Finset.sum_ite_eq, Finset.mem_univ]
            _ = (((A.toMatrix.submatrix S_fin C_fin).map (Int.cast : ℤ → ℚ)) *ᵥ v) i := by
                simp only [mulVec, dotProduct, Matrix.map_apply, Matrix.submatrix_apply]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [congrFun (congrFun hA_mat (S_fin i)) (C_fin j), Matrix.map_apply]
            _ = 0 := hvi
        have hw_ker : w ∈ LinearMap.ker A_rat.toMatrix.mulVecLin := by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
          ext row
          have hrow_mem : A_rat.toMatrix row ∈ Submodule.span ℚ
              (Set.range fun a : Fin r => A_rat.toMatrix (S_fin a)) := by
            have hsp := helim.2.2.2.2.2.2.2.2.2.1
            have hmem : A_rat.toMatrix row ∈ Submodule.span ℚ (Set.range A_rat.toMatrix) :=
              Submodule.subset_span ⟨row, rfl⟩
            rw [← hsp] at hmem
            have hrange_eq : Set.range (fun a : Fin elim.pivotRows.length =>
                A_rat.toMatrix ⟨elim.pivotRows[a.1], hinv.row_lt _ (List.getElem_mem _)⟩) =
                Set.range (fun a : Fin r => A_rat.toMatrix (S_fin a)) := by
              ext u; simp only [Set.mem_range]; constructor
              · rintro ⟨a, rfl⟩; exact ⟨⟨a.1, hS_len ▸ a.2⟩, rfl⟩
              · rintro ⟨a, rfl⟩; exact ⟨⟨a.1, hS_len.symm ▸ a.2⟩, rfl⟩
            rwa [← hrange_eq]
          rw [Finsupp.mem_span_range_iff_exists_finsupp] at hrow_mem
          obtain ⟨c, hc⟩ := hrow_mem
          have hrow_eq : A_rat.toMatrix row = ∑ a : Fin r, c a • A_rat.toMatrix (S_fin a) := by
            simpa [Finsupp.sum_fintype] using hc.symm
          calc (A_rat.toMatrix *ᵥ w) row = A_rat.toMatrix row ⬝ᵥ w := rfl
            _ = (∑ a : Fin r, c a • A_rat.toMatrix (S_fin a)) ⬝ᵥ w := by rw [hrow_eq]
            _ = ∑ a : Fin r, c a * (A_rat.toMatrix *ᵥ w) (S_fin a) := by
                simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
                  Finset.sum_mul, Finset.mul_sum, mulVec]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
            _ = 0 := Finset.sum_eq_zero fun a _ => by rw [hAw_S a, mul_zero]
        rw [← helim.2.2.2.2.2.2.2.2.2.2.2.2, Finsupp.mem_span_range_iff_exists_finsupp] at hw_ker
        obtain ⟨α, hα⟩ := hw_ker
        have hα_zero : ∀ idx : Fin elim.kernelBasis.length, α idx = 0 := by
          intro idx
          have hkb_len : elim.kernelBasis.length = elim.nonPivotCols.length := by
            dsimp only [elim, rationalElim]; simp
          have hidx_np : idx.1 < elim.nonPivotCols.length := hkb_len ▸ idx.2
          set c_val := elim.nonPivotCols[idx.1]'hidx_np
          have hc_mem : c_val ∈ elim.nonPivotCols := List.getElem_mem hidx_np
          have hc_props : c_val < A.numCols ∧ c_val ∉ C := by
            have hnp : elim.nonPivotCols = computeNonPivotCols A.numCols C := rfl
            rw [hnp, computeNonPivotCols, List.mem_filter] at hc_mem
            exact ⟨List.mem_range.1 hc_mem.1, by simpa [List.contains_iff_mem] using hc_mem.2⟩
          let c_fin : Fin A.numCols := ⟨c_val, hc_props.1⟩
          have hα_sum : w = ∑ idx' : Fin elim.kernelBasis.length,
              α idx' • fun j : Fin A.numCols => elim.kernelBasis[idx'.1].getD j.1 0 := by
            simpa [Finsupp.sum_fintype] using hα.symm
          have heval := congrFun hα_sum c_fin
          rw [hw_nonC c_fin hc_props.2] at heval
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at heval
          have hk_entry : ∀ idx' : Fin elim.kernelBasis.length,
              elim.kernelBasis[idx'.1].getD c_val 0 = if idx' = idx then 1 else 0 := by
            intro idx'
            have hidx'_np : idx'.1 < elim.nonPivotCols.length := hkb_len ▸ idx'.2
            have hkb_eq : elim.kernelBasis[idx'.1] =
                buildKernelVec (bareissElim (clearDenoms A_rat))
                  (elim.nonPivotCols[idx'.1]'hidx'_np) := by
              simp only [elim, rationalElim, List.getElem_map]
            rw [hkb_eq, buildKernelVec, getD_map_range' _ 0 (hinv.dims.2.symm ▸ hc_props.1)]
            have hfind : ((bareissElim (clearDenoms A_rat)).pivotRows.zip
                (bareissElim (clearDenoms A_rat)).pivotCols).find? (fun pc => pc.2 == c_val) =
                none := by
              rw [List.find?_eq_none]
              intro pc hpc
              have hpc2 : pc.2 ∈ C := (List.of_mem_zip hpc).2
              simp only [beq_iff_eq]
              intro hEq; exact hc_props.2 (hEq ▸ hpc2)
            rw [hfind]
            have hnp_nodup : elim.nonPivotCols.Nodup :=
              List.nodup_range.filter _
            have hiff : c_val = elim.nonPivotCols[idx'.1]'hidx'_np ↔ idx' = idx := by
              constructor
              · intro hEq
                exact Fin.ext (hnp_nodup.getElem_inj_iff.1 hEq.symm)
              · rintro rfl; rfl
            simp [hiff]
          simp only [c_fin, hk_entry, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte] at heval
          exact heval.symm
        have hw0 : w = 0 := by
          rw [← hα]; simp [Finsupp.sum_fintype, hα_zero]
        ext j
        rw [← hw_C j, hw0]; rfl
      set invCols : List (List ℚ) := (List.range r).map fun j =>
        (ratSolve ⟨B_rat, ratUnitVec r j⟩).solution.getD []
      have hinvCol_eq : ∀ j : Fin r,
          B_rat.toMatrix *ᵥ (fun i : Fin r => (invCols.getD j.1 []).getD i.1 0) =
            Pi.single j 1 := by
        intro j
        have hspec := ratSolve_spec ⟨B_rat, ratUnitVec r j.1⟩
        have hex : ∃ w : Fin r → ℚ, B_rat.toMatrix *ᵥ w = fun i => (ratUnitVec r j.1).getD i.1 0 :=
          hB_surj fun i => (ratUnitVec r j.1).getD i.1 0
        cases hres : (ratSolve ⟨B_rat, ratUnitVec r j.1⟩).solution with
        | none => exact absurd (hspec.2.1 hres) (not_not.2 hex)
        | some w =>
          obtain ⟨_, hw⟩ := hspec.1 w hres
          have hget : invCols.getD j.1 [] = w := by
            dsimp only [invCols]
            rw [getD_map_range' _ [] j.2, hres]
            rfl
          have hw' : B_rat.toMatrix *ᵥ (fun i : Fin r => w.getD i.1 0) =
              fun i : Fin r => (ratUnitVec r j.1).getD i.1 0 := hw
          rw [hget, hw']
          ext i
          dsimp only [ratUnitVec]
          rw [getD_map_range' _ 0 i.2]
          simp [Pi.single_apply, Fin.ext_iff, eq_comm]
      set allDens : List ℤ := invCols.flatMap fun col => col.map fun q => (q.den : ℤ)
      set D : ℤ := allDens.prod
      have hD_pos : 0 < D := by
        have hpos : ∀ z ∈ allDens, (0 : ℤ) < z := by
          intro z hz
          simp only [allDens, List.mem_flatMap, List.mem_map] at hz
          obtain ⟨_, _, q, _, rfl⟩ := hz
          exact Nat.cast_pos.2 q.pos
        exact List.prod_pos hpos
      have hden_dvd : ∀ (i j : Fin r), (((invCols.getD j.1 []).getD i.1 0).den : ℤ) ∣ D := by
        intro i j
        set col := invCols.getD j.1 []
        by_cases hi : i.1 < col.length
        · have hcol_mem : col ∈ invCols := by
            have hj : j.1 < invCols.length := by simp [invCols, j.2]
            rw [show col = invCols[j.1] from List.getD_eq_getElem _ _ hj]
            exact List.getElem_mem hj
          have hq_mem : col.getD i.1 0 ∈ col := by
            rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
          have hmem : ((col.getD i.1 0).den : ℤ) ∈ allDens :=
            List.mem_flatMap.2 ⟨col, hcol_mem, List.mem_map.2 ⟨col.getD i.1 0, hq_mem, rfl⟩⟩
          exact List.dvd_prod hmem
        · rw [List.getD_eq_default _ _ (not_lt.1 hi)]; simp
      let M_adj : Matrix (Fin r) (Fin r) ℤ := fun i j =>
        let q := (invCols.getD j.1 []).getD i.1 0
        (D / (q.den : ℤ)) * q.num
      have hBM_adj :
          (A.toMatrix.submatrix S_fin C_fin) * M_adj = D • (1 : Matrix (Fin r) (Fin r) ℤ) := by
        have hBM_Q : B_rat.toMatrix * (M_adj.map (Int.cast : ℤ → ℚ)) =
            (D : ℚ) • (1 : Matrix (Fin r) (Fin r) ℚ) := by
          ext i j
          have hMcol : ∀ k : Fin r, ((M_adj k j : ℤ) : ℚ) =
              (D : ℚ) * (invCols.getD j.1 []).getD k.1 0 := fun k => by
            set q := (invCols.getD j.1 []).getD k.1 0
            have hdiv : (D / (q.den : ℤ)) * (q.den : ℤ) = D :=
              Int.ediv_mul_cancel (hden_dvd k j)
            have hq_eq : (q.num : ℚ) = q * (q.den : ℚ) := (Rat.mul_den_eq_num q).symm
            have hcast : ((D / (q.den : ℤ) : ℤ) : ℚ) * (q.den : ℚ) = (D : ℚ) := by
              exact_mod_cast hdiv
            dsimp only [M_adj]
            rw [Int.cast_mul, show (invCols.getD j.1 []).getD k.1 0 = q from rfl, hq_eq]
            calc ((D / (q.den : ℤ) : ℤ) : ℚ) * (q * (q.den : ℚ))
                = (((D / (q.den : ℤ) : ℤ) : ℚ) * (q.den : ℚ)) * q := by ring
              _ = (D : ℚ) * q := by rw [hcast]
          have hcol := congrFun (hinvCol_eq j) i
          simp only [Matrix.mul_apply, Matrix.map_apply, hMcol, mulVec, dotProduct,
            Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Pi.single_apply] at hcol ⊢
          calc ∑ k : Fin r, B_rat.toMatrix i k * ((D : ℚ) * (invCols.getD j.1 []).getD k.1 0)
              = (D : ℚ) * ∑ k : Fin r,
                  B_rat.toMatrix i k * (invCols.getD j.1 []).getD k.1 0 := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
            _ = (D : ℚ) * (if i = j then 1 else 0) := by rw [hcol]
        ext i j
        have hij := congrFun (congrFun hBM_Q i) j
        simp only [hB_eq, Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul] at hij ⊢
        apply Int.cast_injective (α := ℚ)
        simpa [apply_ite] using hij
      set cols : List (List ℤ) := (List.range A.numCols).map fun j =>
        (List.range r).map fun i => A.entry (S.getD i 0) j
      set rhsS : List ℤ := (List.range r).map fun i => sys.rhs.getD (S.getD i 0) 0
      rw [show buildModHermiteInput sys elim = (((r, D), cols), rhsS) from rfl,
        modHermiteSolve_iff hD_pos cols rhsS]
      have hcol_vec : ∀ j : Fin A.numCols,
          zVec r (cols.getD j.1 []) = fun i : Fin r => A.toMatrix (S_fin i) j := by
        intro j; ext i
        rw [zVec_apply]
        dsimp only [cols]
        rw [getD_map_range' _ [] j.2, getD_map_range' _ 0 i.2,
          List.getD_eq_getElem _ _ (hS_len.symm ▸ i.2)]
        rfl
      have hspan_cols : ∀ v : Fin r → ℤ,
          v ∈ listSpan r cols ↔ ∃ y : Fin A.numCols → ℤ,
            (A.toMatrix.submatrix S_fin id) *ᵥ y = v := by
        intro v
        have hrange : zVec r '' {c | c ∈ cols} =
            Set.range (fun j : Fin A.numCols => fun i : Fin r => A.toMatrix (S_fin i) j) := by
          ext w
          simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
          constructor
          · rintro ⟨c, hc, rfl⟩
            simp only [cols, List.mem_map, List.mem_range] at hc
            obtain ⟨j, hj, rfl⟩ := hc
            refine ⟨⟨j, hj⟩, ?_⟩
            have hget : cols.getD j [] = (List.range r).map fun i => A.entry (S.getD i 0) j :=
              getD_map_range' _ [] hj
            rw [← hget]
            exact (hcol_vec ⟨j, hj⟩).symm
          · rintro ⟨j, rfl⟩
            refine ⟨cols.getD j.1 [], ?_, hcol_vec j⟩
            have hj : j.1 < cols.length := by simp [cols, j.2]
            rw [List.getD_eq_getElem _ _ hj]; exact List.getElem_mem hj
        rw [listSpan_eq_span, hrange, Finsupp.mem_span_range_iff_exists_finsupp]
        constructor
        · rintro ⟨c, rfl⟩
          refine ⟨fun j => c j, ?_⟩
          ext i; simp [mulVec, dotProduct, Finsupp.sum_fintype, mul_comm]
        · rintro ⟨y, rfl⟩
          refine ⟨Finsupp.equivFunOnFinite.symm y, ?_⟩
          ext i; simp [mulVec, dotProduct, Finsupp.sum_fintype, mul_comm]
      have hrhsS_eq : zVec r rhsS = fun i : Fin r => sys.rhs.getD (S_fin i).1 0 := by
        ext i
        rw [zVec_apply]
        dsimp only [rhsS]
        rw [getD_map_range' _ 0 i.2, List.getD_eq_getElem S 0 (hS_len.symm ▸ i.2)]
      have hrow_reduce : ∀ x : Fin A.numCols → ℤ,
          (A.toMatrix *ᵥ x = fun i => sys.rhs.getD i.1 0) ↔
            ((A.toMatrix.submatrix S_fin id) *ᵥ x =
              fun i : Fin r => sys.rhs.getD (S_fin i).1 0) := by
        intro x
        constructor
        · intro hx; ext i; exact congrFun hx (S_fin i)
        · intro hxS
          ext i
          have hrow_mem : A_rat.toMatrix i ∈ Submodule.span ℚ
              (Set.range fun a : Fin r => A_rat.toMatrix (S_fin a)) := by
            have hsp := helim.2.2.2.2.2.2.2.2.2.1
            have hmem : A_rat.toMatrix i ∈ Submodule.span ℚ (Set.range A_rat.toMatrix) :=
              Submodule.subset_span ⟨i, rfl⟩
            rw [← hsp] at hmem
            have hrange_eq : Set.range (fun a : Fin elim.pivotRows.length =>
                A_rat.toMatrix ⟨elim.pivotRows[a.1], hinv.row_lt _ (List.getElem_mem _)⟩) =
                Set.range (fun a : Fin r => A_rat.toMatrix (S_fin a)) := by
              ext v; simp only [Set.mem_range]; constructor
              · rintro ⟨a, rfl⟩; exact ⟨⟨a.1, hS_len ▸ a.2⟩, rfl⟩
              · rintro ⟨a, rfl⟩; exact ⟨⟨a.1, hS_len.symm ▸ a.2⟩, rfl⟩
            rwa [← hrange_eq]
          rw [Finsupp.mem_span_range_iff_exists_finsupp] at hrow_mem
          obtain ⟨c, hc⟩ := hrow_mem
          have hdot : ∀ u : Fin A.numCols → ℚ,
              (A_rat.toMatrix *ᵥ u) i = ∑ a : Fin r, c a * (A_rat.toMatrix *ᵥ u) (S_fin a) := by
            intro u
            have hrow_eq : A_rat.toMatrix i = ∑ a : Fin r, c a • A_rat.toMatrix (S_fin a) := by
              simpa [Finsupp.sum_fintype] using hc.symm
            calc (A_rat.toMatrix *ᵥ u) i = (A_rat.toMatrix i) ⬝ᵥ u := rfl
              _ = (∑ a : Fin r, c a • A_rat.toMatrix (S_fin a)) ⬝ᵥ u := by rw [hrow_eq]
              _ = ∑ a : Fin r, c a * (A_rat.toMatrix *ᵥ u) (S_fin a) := by
                simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
                  Finset.sum_mul, Finset.mul_sum, mulVec]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
          have hxQ_i : ((sys.rhs.getD i.1 0 : ℤ) : ℚ) =
              ∑ a : Fin r, c a * ((sys.rhs.getD (S_fin a).1 0 : ℤ) : ℚ) := by
            have h1 := congrFun hxQ_eq i
            rw [hb_getD] at h1
            rw [← h1, hdot xQ]
            refine Finset.sum_congr rfl fun a _ => ?_
            have ha := congrFun hxQ_eq (S_fin a)
            rw [hb_getD] at ha
            rw [ha]
          apply Int.cast_injective (α := ℚ)
          have hAx : (((A.toMatrix *ᵥ x) i : ℤ) : ℚ) =
              (A_rat.toMatrix *ᵥ fun j => (x j : ℚ)) i := by
            simp only [mulVec, dotProduct, Int.cast_sum, Int.cast_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [congrFun (congrFun hA_mat i) j, Matrix.map_apply]
          rw [hAx, hdot (fun j => (x j : ℚ)), hxQ_i]
          refine Finset.sum_congr rfl fun a _ => ?_
          have ha : (A_rat.toMatrix *ᵥ fun j => (x j : ℚ)) (S_fin a) =
              ((sys.rhs.getD (S_fin a).1 0 : ℤ) : ℚ) := by
            have hSa := congrFun hxS a
            simp only [hA_mat, mulVec, dotProduct, Matrix.map_apply]
            exact_mod_cast hSa
          rw [ha]
      constructor
      · intro hmem
        rw [Submodule.mem_sup] at hmem
        obtain ⟨v, hv, w, hw, hvw⟩ := hmem
        obtain ⟨y, hy⟩ := (hspan_cols v).1 hv
        choose z hz using hw.2
        let x : Fin A.numCols → ℤ := fun j =>
          y j + ∑ k : Fin r, if C_fin k = j then (M_adj *ᵥ z) k else 0
        refine ⟨x, (hrow_reduce x).2 ?_⟩
        ext i
        have hsum_add : ((A.toMatrix.submatrix S_fin id) *ᵥ x) i =
            ((A.toMatrix.submatrix S_fin id) *ᵥ y) i +
              (((A.toMatrix.submatrix S_fin C_fin) * M_adj) *ᵥ z) i := by
          rw [← Matrix.mulVec_mulVec]
          simp only [mulVec, dotProduct, Matrix.submatrix_apply, id_eq, x, mul_add,
            Finset.sum_add_distrib]
          congr 1
          simp only [Finset.mul_sum, mul_ite, mul_zero]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [Finset.sum_ite_eq, Finset.mem_univ]
        rw [hsum_add, hy, hBM_adj, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
          smul_eq_mul]
        have hi := congrFun hvw i
        rw [hrhsS_eq] at hi
        simp only [Pi.add_apply] at hi
        rw [← hi, hz i]
      · rintro ⟨x, hx⟩
        have hxS := (hrow_reduce x).1 hx
        have hmem_span : zVec r rhsS ∈ listSpan r cols :=
          (hspan_cols _).2 ⟨x, by rw [hrhsS_eq]; exact hxS⟩
        exact Submodule.mem_sup_left hmem_span

/-! ### Polynomial-time computability of `intLinearFeasible` -/

private lemma computableInPolyTime_boolNot' :
    ComputableInPolyTime (fun b : Bool => !b) encBool encBool :=
  ((id' (encIn := encBool)).ite' (const false) (const true)).of_enc_eq fun b => by cases b <;> rfl

private lemma computableInPolyTime_intTableEntry {γ : Type} {encIn : γ ↪ List Bool}
    {fA : γ → IntTable} {fi fj : γ → ℕ}
    (hA : ComputableInPolyTime fA encIn IntTable.enc)
    (hi : ComputableInPolyTime fi encIn encUnary)
    (hj : ComputableInPolyTime fj encIn encUnary) :
    ComputableInPolyTime (fun x => (fA x).entry (fi x) (fj x)) encIn encIntBin := by
  have hrows : ComputableInPolyTime (fun x => (fA x).rows) encIn (encList (encList encIntBin)) :=
    (by fun_prop : ComputableInPolyTime RowTable.rows IntTable.enc
      (encList (encList encIntBin))).comp hA
  have hrow := listGetDWithInput hrows hi ([] : List ℤ)
  exact listGetDWithInput hrow hj (0 : ℤ)

private lemma computableInPolyTime_intTableToRat :
    ComputableInPolyTime intTableToRat IntTable.enc RatTable.enc := by
  unfold intTableToRat
  have hrows : ComputableInPolyTime
      (fun A : IntTable => A.rows.map (List.map (Int.cast : ℤ → ℚ)))
      IntTable.enc (encList (encList encRat)) := by
    have hraw : ComputableInPolyTime (RowTable.rows : IntTable → List (List ℤ))
        IntTable.enc (encList (encList encIntBin)) := by fun_prop
    refine (map (encA := encList encIntBin) (encB := encList encRat) ?_).comp hraw
    exact map (encA := encIntBin) (encB := encRat) rat_intCast
  have hnr : ComputableInPolyTime (RowTable.numRows : IntTable → ℕ) IntTable.enc encUnary := by
    fun_prop
  have hnc : ComputableInPolyTime (RowTable.numCols : IntTable → ℕ) IntTable.enc encUnary := by
    fun_prop
  fun_prop

private lemma computableInPolyTime_ratUnitVec {γ : Type} {encIn : γ ↪ List Bool}
    {fr fj : γ → ℕ}
    (hr : ComputableInPolyTime fr encIn encUnary)
    (hj : ComputableInPolyTime fj encIn encUnary) :
    ComputableInPolyTime (fun x => ratUnitVec (fr x) (fj x)) encIn (encList encRat) := by
  unfold ratUnitVec
  refine mapWithInput (list := fun x => List.range (fr x)) (range.comp hr) ?_
  exact (unary_eq' (snd encIn encUnary) (hj.comp (fst encIn encUnary))).ite'
    (const (1 : ℚ)) (const (0 : ℚ))

private lemma computableInPolyTime_buildModHermiteInput :
    ComputableInPolyTime
      (fun p : IntLinearSystem × RationalElimResult => buildModHermiteInput p.1 p.2)
      (encPair encIntLinearSystem RationalElimResult.enc)
      (encPair (encPair (encPair encUnary encIntBin) (encList (encList encIntBin)))
        (encList encIntBin)) := by
  let E := encPair encIntLinearSystem RationalElimResult.enc
  have hsys : ComputableInPolyTime (fun p : IntLinearSystem × RationalElimResult => p.1)
      E encIntLinearSystem := fst _ _
  have helim : ComputableInPolyTime (fun p : IntLinearSystem × RationalElimResult => p.2)
      E RationalElimResult.enc := snd _ _
  have hA : ComputableInPolyTime (fun p : IntLinearSystem × RationalElimResult => p.1.matrix)
      E IntTable.enc :=
    (by fun_prop : ComputableInPolyTime IntLinearSystem.matrix encIntLinearSystem IntTable.enc).comp
      hsys
  have hrhs : ComputableInPolyTime (fun p : IntLinearSystem × RationalElimResult => p.1.rhs)
      E (encList encIntBin) :=
    (by fun_prop : ComputableInPolyTime IntLinearSystem.rhs encIntLinearSystem
      (encList encIntBin)).comp hsys
  have hr : ComputableInPolyTime (fun p : IntLinearSystem × RationalElimResult => p.2.rank)
      E encUnary :=
    (by fun_prop : ComputableInPolyTime RationalElimResult.rank RationalElimResult.enc
      encUnary).comp helim
  have hS : ComputableInPolyTime (fun p : IntLinearSystem × RationalElimResult => p.2.pivotRows)
      E (encList encUnary) :=
    (by fun_prop : ComputableInPolyTime RationalElimResult.pivotRows RationalElimResult.enc
      (encList encUnary)).comp helim
  have hC : ComputableInPolyTime (fun p : IntLinearSystem × RationalElimResult => p.2.pivotCols)
      E (encList encUnary) :=
    (by fun_prop : ComputableInPolyTime RationalElimResult.pivotCols RationalElimResult.enc
      (encList encUnary)).comp helim
  have hB : ComputableInPolyTime
      (fun p : IntLinearSystem × RationalElimResult =>
        pivotSubmatrixRat p.1.matrix p.2.rank p.2.pivotRows p.2.pivotCols)
      E RatTable.enc := by
    unfold pivotSubmatrixRat
    have hrows : ComputableInPolyTime
        (fun p : IntLinearSystem × RationalElimResult =>
          (List.range p.2.rank).map fun i =>
            (List.range p.2.rank).map fun j =>
              ((p.1.matrix.entry (p.2.pivotRows.getD i 0) (p.2.pivotCols.getD j 0) : ℤ) : ℚ))
        E (encList (encList encRat)) := by
      refine mapWithInput
        (list := fun p : IntLinearSystem × RationalElimResult => List.range p.2.rank)
        (range.comp hr) ?_
      let Ei := encPair E encUnary
      refine mapWithInput
        (list := fun q : (IntLinearSystem × RationalElimResult) × ℕ => List.range q.1.2.rank)
        (range.comp (hr.comp (fst E encUnary))) ?_
      have hq : ComputableInPolyTime
          (fun s : ((IntLinearSystem × RationalElimResult) × ℕ) × ℕ => s.1)
          (encPair Ei encUnary) Ei := fst Ei encUnary
      have hj : ComputableInPolyTime
          (fun s : ((IntLinearSystem × RationalElimResult) × ℕ) × ℕ => s.2)
          (encPair Ei encUnary) encUnary := snd Ei encUnary
      have hp := (fst E encUnary).comp hq
      have hi := (snd E encUnary).comp hq
      have hSi := listGetDWithInput (hS.comp hp) hi (0 : ℕ)
      have hCj := listGetDWithInput (hC.comp hp) hj (0 : ℕ)
      exact rat_intCast.comp (computableInPolyTime_intTableEntry (hA.comp hp) hSi hCj)
    fun_prop
  have hinvCols : ComputableInPolyTime
      (fun p : IntLinearSystem × RationalElimResult =>
        (List.range p.2.rank).map fun j =>
          (ratSolve ⟨pivotSubmatrixRat p.1.matrix p.2.rank p.2.pivotRows p.2.pivotCols,
            ratUnitVec p.2.rank j⟩).solution.getD [])
      E (encList (encList encRat)) := by
    refine mapWithInput
      (list := fun p : IntLinearSystem × RationalElimResult => List.range p.2.rank)
      (range.comp hr) ?_
    have hp := fst E encUnary
    have hj := snd E encUnary
    have hB' := hB.comp hp
    have hu' := computableInPolyTime_ratUnitVec (hr.comp hp) hj
    have hsysB : ComputableInPolyTime
        (fun q : (IntLinearSystem × RationalElimResult) × ℕ =>
          LinearSystemInput.mk
            (pivotSubmatrixRat q.1.1.matrix q.1.2.rank q.1.2.pivotRows q.1.2.pivotCols)
            (ratUnitVec q.1.2.rank q.2))
        (encPair E encUnary) LinearSystemInput.enc := by fun_prop
    have hsol := (by fun_prop : ComputableInPolyTime LinearSolveResult.solution
      LinearSolveResult.enc (encOption (encList encRat))).comp
      (ratSolve_computableInPolyTime.comp hsysB)
    exact optionGetDWithInput hsol (const ([] : List ℚ))
  have hallDens : ComputableInPolyTime
      (fun p : IntLinearSystem × RationalElimResult =>
        ((List.range p.2.rank).map fun j =>
          (ratSolve ⟨pivotSubmatrixRat p.1.matrix p.2.rank p.2.pivotRows p.2.pivotCols,
            ratUnitVec p.2.rank j⟩).solution.getD []).flatMap
          fun col => col.map fun q => (q.den : ℤ))
      E (encList encIntBin) := by
    refine flatMapWithInput
      (list := fun p : IntLinearSystem × RationalElimResult =>
        (List.range p.2.rank).map fun j =>
          (ratSolve ⟨pivotSubmatrixRat p.1.matrix p.2.rank p.2.pivotRows p.2.pivotCols,
            ratUnitVec p.2.rank j⟩).solution.getD [])
      hinvCols ?_
    exact (map (encA := encRat) (encB := encIntBin) (intBin_natCast.comp rat_den)).comp
      (snd E (encList encRat))
  have hD := intBin_prod.comp hallDens
  have hnc : ComputableInPolyTime
      (fun p : IntLinearSystem × RationalElimResult => p.1.matrix.numCols) E encUnary :=
    (by fun_prop : ComputableInPolyTime RowTable.numCols IntTable.enc encUnary).comp hA
  have hcols : ComputableInPolyTime
      (fun p : IntLinearSystem × RationalElimResult =>
        (List.range p.1.matrix.numCols).map fun j =>
          (List.range p.2.rank).map fun i => p.1.matrix.entry (p.2.pivotRows.getD i 0) j)
      E (encList (encList encIntBin)) := by
    refine mapWithInput
      (list := fun p : IntLinearSystem × RationalElimResult => List.range p.1.matrix.numCols)
      (range.comp hnc) ?_
    let Ej := encPair E encUnary
    refine mapWithInput
      (list := fun q : (IntLinearSystem × RationalElimResult) × ℕ => List.range q.1.2.rank)
      (range.comp (hr.comp (fst E encUnary))) ?_
    have hq := fst Ej encUnary
    have hi := snd Ej encUnary
    have hp := (fst E encUnary).comp hq
    have hj := (snd E encUnary).comp hq
    have hSi := listGetDWithInput (hS.comp hp) hi (0 : ℕ)
    exact computableInPolyTime_intTableEntry (hA.comp hp) hSi hj
  have hrhsS : ComputableInPolyTime
      (fun p : IntLinearSystem × RationalElimResult =>
        (List.range p.2.rank).map fun i => p.1.rhs.getD (p.2.pivotRows.getD i 0) 0)
      E (encList encIntBin) := by
    refine mapWithInput
      (list := fun p : IntLinearSystem × RationalElimResult => List.range p.2.rank)
      (range.comp hr) ?_
    have hp := fst E encUnary
    have hi := snd E encUnary
    have hSi := listGetDWithInput (hS.comp hp) hi (0 : ℕ)
    exact listGetDWithInput (hrhs.comp hp) hSi (0 : ℤ)
  unfold buildModHermiteInput
  exact ((hr.prod hD).prod hcols).prod hrhsS

/-- `intLinearFeasible` is computable in deterministic polynomial time. -/
theorem intLinearFeasible_computableInPolyTime :
    ComputableInPolyTime intLinearFeasible encIntLinearSystem encBool := by
  have hA : ComputableInPolyTime IntLinearSystem.matrix encIntLinearSystem IntTable.enc := by
    fun_prop
  have hrhs : ComputableInPolyTime IntLinearSystem.rhs encIntLinearSystem (encList encIntBin) := by
    fun_prop
  have hArat := computableInPolyTime_intTableToRat.comp hA
  have hbrat := (map (encA := encIntBin) (encB := encRat) rat_intCast).comp hrhs
  have hratSys : ComputableInPolyTime
      (fun sys : IntLinearSystem =>
        LinearSystemInput.mk (intTableToRat sys.matrix) (sys.rhs.map (Int.cast : ℤ → ℚ)))
      encIntLinearSystem LinearSystemInput.enc := by fun_prop
  have hratSol := (by fun_prop : ComputableInPolyTime LinearSolveResult.solution
    LinearSolveResult.enc (encOption (encList encRat))).comp
    (ratSolve_computableInPolyTime.comp hratSys)
  have helim := rationalElim_computableInPolyTime.comp hArat
  have hrank := (by fun_prop : ComputableInPolyTime RationalElimResult.rank
    RationalElimResult.enc encUnary).comp helim
  have hinp := computableInPolyTime_buildModHermiteInput.comp
    ((id' (encIn := encIntLinearSystem)).prod helim)
  have hmod := computableInPolyTime_modHermiteSolve.comp hinp
  unfold intLinearFeasible
  exact (computableInPolyTime_boolNot'.comp (optionIsSome hratSol)).ite' (const false)
    ((unary_eq' hrank (const 0)).ite' (const true) hmod)

/-- **Integer linear system feasibility (`A x = b` over `ℤ`) is in `P`.** -/
theorem IntLinearFeasibility_mem_P :
    IntLinearFeasibility ∈ Cslib.Complexity.P encIntLinearSystem :=
  ⟨intLinearFeasible, intLinearFeasible_computableInPolyTime,
    fun sys => (intLinearFeasible_iff sys).symm⟩

end

end Papers.lipics_icalp_2021_37
