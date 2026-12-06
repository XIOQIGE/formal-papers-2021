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
public import CslibFrontier.Computability.Complexity.Problems.LinearProgramming
public import CslibFrontier.Computability.PolyTime.Int.Table
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Sqrt
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.PolyTime.Int.DotProduct
import CslibFrontier.Computability.PolyTime.Int.ExactDiv
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.GetD
import Mathlib.Data.List.GetD
import Papers.lipics_icalp_2021_37.EllipsoidMath

/-!
# Polynomial-Time Linear Programming Feasibility via Finite-Precision Ellipsoid Method

Executable finite-precision Khachiyan ellipsoid algorithm (`lpFeasible`) deciding rational linear
programming feasibility (`Cslib.Complexity.LPFeasibility`), together with a complete proof that
`LPFeasibility ∈ Cslib.Complexity.P LPFeasibility.encSystem`.

The algorithm pads the variable dimension to `n = L + 2` (where `L` is the encoded bit-length of
the input system), eliminates tautological zero rows and detects contradictory zero rows directly,
and runs `N = O(L^4)` fixed-point integer ellipsoid updates with precision `p = 2 q = O(L^4)` bits
using exact integer matrix updates (zero square roots) and a single integer square root per step
for the center update.
-/

namespace Papers.lipics_icalp_2021_37

open Finset Matrix Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime
open Mathlib.Tactic.Matrix

public section

/-! ### Parameter schedule (all polynomial in encoded input length `L`) -/

/-- Padded ambient dimension `n = L + 2 ≥ 2`. -/
@[expose] def lpDim (L : ℕ) : ℕ := L + 2

/-- Exponent `E_M` so `2 ^ E_M` bounds both basic-solution and Farkas denominators. -/
@[expose] def lpExpM (L : ℕ) : ℕ := (3 * L + 6) * (6 * L + 8)

/-- Perturbation exponent `E_eps` (`ε = 2 ^ (-E_eps)`). -/
@[expose] def lpExpEps (L : ℕ) : ℕ := lpExpM L + L + 2

/-- Initial ball radius exponent `E_R` (`R = 2 ^ E_R`). -/
@[expose] def lpExpR (L : ℕ) : ℕ := lpExpM L + L + 2

/-- Inner ball radius exponent `E_r` (`r = 2 ^ (-E_r)`). -/
@[expose] def lpExpBall (L : ℕ) : ℕ := lpExpEps L + 2 * L + 2

/-- Number of ellipsoid iterations `N`. -/
@[expose] def lpIters (L : ℕ) : ℕ :=
  4 * lpDim L * (lpDim L + 1) * (lpExpR L + lpExpBall L) + 1

/-- Half bit-precision `q` (`p = 2 * q`). -/
@[expose] def lpHalfPrec (L : ℕ) : ℕ := lpIters L + 3 * lpDim L + 10

/-- Fixed-point bit-precision `p = 2 * q`. -/
@[expose] def lpPrec (L : ℕ) : ℕ := 2 * lpHalfPrec L

/-- Extra shift `K` for the integer square root in the center update. -/
@[expose] def lpSqrtShift (L : ℕ) : ℕ := lpPrec L + lpExpR L + 3 * lpIters L

/-! ### Executable ellipsoid state and transition -/

/-- Captured parameters for the ellipsoid loop:
`(rows, n, 2^p, 2^(p - E_eps), 2^(q + K), 2^(2 * K))`. -/
abbrev EllipsoidParam : Type :=
  List LinearInequality × ℕ × ℤ × ℤ × ℤ × ℕ

/-- Encoding of `EllipsoidParam`. -/
abbrev encEllipsoidParam : EllipsoidParam ↪ List Bool :=
  encPair LPFeasibility.encSystem
    (encPair encUnary (encPair encIntBin (encPair encIntBin (encPair encIntBin encNat))))

/-- State of the ellipsoid loop: `(found, ctr, mat)` where `ctr ∈ ℤ^n` and `mat ∈ ℤ^{n×n}`
represent `c = 2^(-p) ctr` and `A = 2^(-p) mat`. -/
abbrev EllipsoidState : Type :=
  Bool × List ℤ × List (List ℤ)

/-- Encoding of `EllipsoidState`. -/
abbrev encEllipsoidState : EllipsoidState ↪ List Bool :=
  encPair encBool (encPair (encList encIntBin) encIntTable)

/-- Test whether a row has all zero coefficients. -/
@[expose] def isZeroRow (c : LinearInequality) : Bool :=
  c.coeffs.all fun z => decide (z = 0)

/-- Test whether a system has an immediately contradictory zero row `0 ≤ b` with `b < 0`. -/
@[expose] def hasZeroContradiction (C : List LinearInequality) : Bool :=
  C.any fun c => isZeroRow c && decide (c.bound < 0)

/-- Filter out all zero rows from a linear inequality system. -/
@[expose] def nonzeroRows (C : List LinearInequality) : List LinearInequality :=
  C.filter fun c => !isZeroRow c

/-- Build the captured ellipsoid parameters from an input LP instance `C`. -/
@[expose] def ellipsoidParam (C : List LinearInequality) : EllipsoidParam :=
  let L := (LPFeasibility.encSystem C).length
  let n := lpDim L
  let q := lpHalfPrec L
  let p := lpPrec L
  let K := lpSqrtShift L
  (nonzeroRows C, n, (2 : ℤ) ^ p, (2 : ℤ) ^ (p - lpExpEps L), (2 : ℤ) ^ (q + K),
    ((2 : ℤ) ^ (2 * K)).toNat)

/-- Initial ellipsoid state: `found = false`, `c₀ = 0`, `A₀ = R² I_n` (`Q₀ = 2^(p + 2 E_R) I_n`). -/
@[expose] def ellipsoidInit (C : List LinearInequality) : EllipsoidState :=
  let L := (LPFeasibility.encSystem C).length
  let n := lpDim L
  let diag : ℤ := (2 : ℤ) ^ (lpPrec L + 2 * lpExpR L)
  (false, List.replicate n 0,
    tabulateTable n n fun i j => if decide (i = j) then diag else 0)

/-- One fixed-point integer ellipsoid step. -/
@[expose] def ellipsoidStep (par : EllipsoidParam) (st : EllipsoidState) : EllipsoidState :=
  let rows := par.1
  let n := par.2.1
  let twoP := par.2.2.1
  let twoPEps := par.2.2.2.1
  let twoQK := par.2.2.2.2.1
  let two2K := par.2.2.2.2.2
  let found := st.1
  let ctr := st.2.1
  let mat := st.2.2
  if found then st
  else
    let viol := rows.find? fun c =>
      decide (twoP * c.bound + twoPEps < ListMatrix.dotProduct n c.coeffs ctr)
    if !viol.isSome then (true, ctr, mat)
    else
      let c := viol.getD ⟨[], 0⟩
      let v : List ℤ := (List.range n).map fun i =>
        ListMatrix.dotProduct n (mat.getD i []) c.coeffs
      let s : ℤ := ListMatrix.dotProduct n c.coeffs v
      if !decide (0 < s) then st
      else
        let rSq : ℕ := Nat.sqrt (two2K * s.toNat)
        let nZ : ℤ := (n : ℤ)
        let denC : ℤ := (nZ + 1) * (rSq : ℤ)
        let ctr' : List ℤ := (List.range n).map fun i =>
          ctr.getD i 0 - (twoQK * v.getD i 0) / denC
        let denQ : ℤ := 16 * (nZ * nZ - 1) * (nZ + 1) * s
        let mat' : List (List ℤ) := tabulateTable n n fun i j =>
          ((16 * nZ * nZ + 1) *
            ((nZ + 1) * s * rowEntry mat i j - 2 * v.getD i 0 * v.getD j 0)) / denQ +
            if decide (i = j) then 2 * nZ else 0
        (false, ctr', mat')

/-- Executable polynomial-time LP feasibility decider via the finite-precision ellipsoid method. -/
@[expose] def lpFeasible (C : List LinearInequality) : Bool :=
  if hasZeroContradiction C then false
  else
    let L := (LPFeasibility.encSystem C).length
    ((ellipsoidStep (ellipsoidParam C))^[lpIters L] (ellipsoidInit C)).1

/-! ### Real interpretation and arithmetic helper lemmas -/

private noncomputable def vecOfList (n p : ℕ) (l : List ℤ) : Fin n → ℝ :=
  fun i => (l.getD i.1 0 : ℝ) / (2 : ℝ) ^ p

private noncomputable def matOfTable (n p : ℕ) (Q : List (List ℤ)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (rowEntry Q i.1 j.1 : ℝ) / (2 : ℝ) ^ p

private lemma dotProduct_list_eq_fin {n : ℕ} (a b : List ℤ) :
    ((ListMatrix.dotProduct n a b : ℤ) : ℝ) =
      ∑ j : Fin n, (a.getD j.1 0 : ℝ) * (b.getD j.1 0 : ℝ) := by
  rw [ListMatrix.dotProduct_eq_sum_map_range, List.sum_map_range_eq_sum_range,
    ← Fin.sum_univ_eq_sum_range]
  push_cast
  rfl

private lemma int_ediv_bounds (num den : ℤ) (hden : 0 < den) :
    (num : ℝ) / (den : ℝ) - 1 < ((num / den : ℤ) : ℝ) ∧
      ((num / den : ℤ) : ℝ) ≤ (num : ℝ) / (den : ℝ) := by
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have hrem0 : 0 ≤ num % den := Int.emod_nonneg num (by omega)
  have hrem1 : num % den < den := Int.emod_lt_of_pos num hden
  have hdecomp : den * (num / den) + num % den = num := by
    have := Int.emod_def num den
    change num % den = num - den * (num / den) at this
    omega
  have hdecompR : (den : ℝ) * ((num / den : ℤ) : ℝ) + ((num % den : ℤ) : ℝ) = (num : ℝ) := by
    exact_mod_cast hdecomp
  have hrem0R : (0 : ℝ) ≤ ((num % den : ℤ) : ℝ) := by exact_mod_cast hrem0
  have hrem1R : ((num % den : ℤ) : ℝ) < (den : ℝ) := by exact_mod_cast hrem1
  constructor
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hdenR]; nlinarith
  · rw [le_div_iff₀ hdenR]; nlinarith

private lemma abs_le_two_pow_enc {C : List LinearInequality} {c : LinearInequality} (hc : c ∈ C)
    {z : ℤ} (hz : z ∈ c.coeffs ∨ z = c.bound) :
    |z| ≤ ((2 ^ (LPFeasibility.encSystem C).length : ℕ) : ℤ) := by
  have hlen : (encIntBin z).length ≤ (LPFeasibility.encSystem C).length := by
    refine le_trans ?_ (length_le_encList_of_mem _ hc)
    rcases hz with hz | rfl
    · exact (length_le_encList_of_mem _ hz).trans (encLinearInequality_coeffs_length_le c)
    · exact encLinearInequality_bound_length_le c
  rw [length_encIntBin] at hlen
  rw [Int.abs_eq_natAbs]
  have h1 : z.natAbs < 2 ^ z.natAbs.size := Nat.lt_size_self _
  have h2 : 2 ^ z.natAbs.size ≤ 2 ^ (LPFeasibility.encSystem C).length :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  exact_mod_cast (h1.trans_le h2).le

private lemma length_coeffs_le_enc {C : List LinearInequality} {c : LinearInequality} (hc : c ∈ C) :
    c.coeffs.length ≤ (LPFeasibility.encSystem C).length :=
  (length_le_length_encList _ _).trans
    ((encLinearInequality_coeffs_length_le c).trans (length_le_encList_of_mem _ hc))

private lemma length_rows_le_enc (C : List LinearInequality) :
    C.length ≤ (LPFeasibility.encSystem C).length :=
  length_le_length_encList _ _

private lemma factorial_mul_pow_le_expM {k l L : ℕ} (hk : k ≤ 3 * L + 4) (hl : l ≤ L + 3) :
    Nat.factorial k * (l * (2 ^ L + 1) ^ 2 + 1) ^ k ≤ 2 ^ lpExpM L := by
  set T := 2 ^ (3 * L + 6) with hT
  have hT1 : 1 ≤ T := Nat.one_le_two_pow
  have hkT : k ≤ T := (by omega : k ≤ 3 * L + 6).trans Nat.lt_two_pow_self.le
  have hB : 2 ^ L + 1 ≤ 2 ^ (L + 1) := by
    rw [pow_succ, mul_two]; exact Nat.add_le_add_left Nat.one_le_two_pow _
  have hbase : l * (2 ^ L + 1) ^ 2 + 1 ≤ T := by
    have h1 : l * (2 ^ L + 1) ^ 2 + 1 ≤ (l + 1) * (2 ^ L + 1) ^ 2 := by
      have : 1 ≤ (2 ^ L + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      nlinarith
    have h2 : l + 1 ≤ 2 ^ (L + 4) := (by omega : l + 1 ≤ L + 4).trans Nat.lt_two_pow_self.le
    have h3 : (2 ^ L + 1) ^ 2 ≤ 2 ^ (2 * L + 2) :=
      (Nat.pow_le_pow_left hB 2).trans_eq (by rw [← pow_mul]; ring_nf)
    calc l * (2 ^ L + 1) ^ 2 + 1 ≤ (l + 1) * (2 ^ L + 1) ^ 2 := h1
      _ ≤ 2 ^ (L + 4) * 2 ^ (2 * L + 2) := Nat.mul_le_mul h2 h3
      _ = T := by rw [hT, ← pow_add]; ring_nf
  calc Nat.factorial k * (l * (2 ^ L + 1) ^ 2 + 1) ^ k
      ≤ T ^ k * T ^ k :=
        Nat.mul_le_mul ((Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left hkT k))
          (Nat.pow_le_pow_left hbase k)
    _ = T ^ (2 * k) := by rw [← pow_add]; ring_nf
    _ ≤ T ^ (6 * L + 8) := Nat.pow_le_pow_right hT1 (by omega)
    _ = 2 ^ lpExpM L := by rw [hT, ← pow_mul, lpExpM]

private lemma length_encIntBin_le_of_abs {z : ℤ} {E : ℕ} (hz : |z| ≤ ((2 ^ E : ℕ) : ℤ)) :
    (encIntBin z).length ≤ E + 2 := by
  rw [length_encIntBin]
  have h1 : z.natAbs ≤ 2 ^ E := Int.ofNat_le.1 (Int.abs_eq_natAbs z ▸ hz)
  have h2 : z.natAbs.size ≤ E + 1 :=
    Nat.size_le.2 (h1.trans_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  omega

private lemma mem_LPFeasibility_iff_nonzeroRows {C : List LinearInequality}
    (hno : hasZeroContradiction C = false) :
    C ∈ LPFeasibility ↔ nonzeroRows C ∈ LPFeasibility := by
  simp only [hasZeroContradiction, List.any_eq_false, Bool.and_eq_true, decide_eq_true_eq,
    not_and, not_lt] at hno
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, fun c hc => hx c (List.mem_of_mem_filter hc)⟩
  · rintro ⟨x, hx⟩
    refine ⟨x, fun c hc => ?_⟩
    by_cases hz : isZeroRow c = true
    · have hbd : 0 ≤ c.bound := hno c hc hz
      have hzero : ∀ j ∈ range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * x j = 0 :=
        fun j hj => by
          have hmem : j < c.coeffs.length := Finset.mem_range.1 hj
          have hall := List.all_eq_true.1 hz (c.coeffs.getD j 0) (List.getD_mem 0 hmem)
          simp only [decide_eq_true_eq] at hall
          rw [hall, Int.cast_zero, zero_mul]
      rw [Finset.sum_eq_zero hzero]
      exact_mod_cast hbd
    · exact hx c (List.mem_filter.2 ⟨hc, by simp [hz]⟩)

private lemma not_mem_LPFeasibility_of_zeroContradiction {C : List LinearInequality}
    (hyes : hasZeroContradiction C = true) : C ∉ LPFeasibility := by
  simp only [hasZeroContradiction, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hyes
  obtain ⟨c, hc, hzc, hneg⟩ := hyes
  rintro ⟨x, hx⟩
  have hcx := hx c hc
  have hzero : ∀ j ∈ range c.coeffs.length, (c.coeffs.getD j 0 : ℚ) * x j = 0 := fun j hj => by
    have hmem : j < c.coeffs.length := Finset.mem_range.1 hj
    have hall := List.all_eq_true.1 hzc (c.coeffs.getD j 0) (List.getD_mem 0 hmem)
    simp only [decide_eq_true_eq] at hall
    rw [hall, Int.cast_zero, zero_mul]
  rw [Finset.sum_eq_zero hzero] at hcx
  have hnegQ : (c.bound : ℚ) < 0 := by exact_mod_cast hneg
  linarith

/-! ### Extracted rounding lemmas for matrix and center updates -/

private lemma ellipsoid_matrix_round_err {n p : ℕ} (hn2 : 2 ≤ n)
    {Q : List (List ℤ)} {v : List ℤ} {s : ℤ} {a : Fin n → ℝ}
    (hA_sym : (matOfTable n p Q)ᵀ = matOfTable n p Q)
    (hA_pd : (matOfTable n p Q).PosDef) (ha_ne : a ≠ 0)
    (hv_getD : ∀ i : Fin n, (v.getD i.1 0 : ℝ) = (2 : ℝ) ^ p * (matOfTable n p Q *ᵥ a) i)
    (hs_eq : (s : ℝ) = (2 : ℝ) ^ p * (a ⬝ᵥ (matOfTable n p Q *ᵥ a))) (hs_pos : 0 < s) :
    let A := matOfTable n p Q
    let nZ : ℤ := (n : ℤ)
    let denQ : ℤ := 16 * (nZ * nZ - 1) * (nZ + 1) * s
    let mat' : List (List ℤ) := tabulateTable n n fun i j =>
      ((16 * nZ * nZ + 1) *
        ((nZ + 1) * s * rowEntry Q i j - 2 * v.getD i 0 * v.getD j 0)) / denQ +
        if decide (i = j) then 2 * nZ else 0
    let A' := matOfTable n p mat'
    let α : ℝ := 1 + 1 / (16 * (n : ℝ) ^ 2)
    let δ : ℝ := ((2 : ℝ) ^ p)⁻¹
    A'ᵀ = A' ∧
    (∀ i j : Fin n, i ≠ j → |A' i j - α * A.centralCutShape a i j| ≤ δ) ∧
    (∀ i : Fin n, (2 * (n : ℝ) - 1) * δ ≤ A' i i - α * A.centralCutShape a i i ∧
      A' i i - α * A.centralCutShape a i i ≤ 2 * (n : ℝ) * δ) := by
  intro A nZ denQ mat' A' α δ
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have haAa_pos : 0 < a ⬝ᵥ (A *ᵥ a) := by simpa using hA_pd.dotProduct_mulVec_pos ha_ne
  have hdenQ_pos : 0 < denQ := by
    dsimp only [denQ, nZ]
    have h1 : (0 : ℤ) < (n : ℤ) * (n : ℤ) - 1 := by nlinarith
    have h2 : (0 : ℤ) < (n : ℤ) + 1 := by omega
    positivity
  have hA'_sym : A'ᵀ = A' := by
    ext i j
    simp only [A', matOfTable, transpose_apply, of_apply, mat',
      rowEntry_tabulateTable_of_lt _ i.2 j.2, rowEntry_tabulateTable_of_lt _ j.2 i.2]
    have hQsym : rowEntry Q j.1 i.1 = rowEntry Q i.1 j.1 := by
      have h := congrFun (congrFun hA_sym i) j
      simp only [matOfTable, transpose_apply, of_apply] at h
      have h' : (rowEntry Q j.1 i.1 : ℝ) = (rowEntry Q i.1 j.1 : ℝ) :=
        (div_left_inj₀ h2p_pos.ne').1 h
      exact_mod_cast h'
    have heq_ij : decide (j.1 = i.1) = decide (i.1 = j.1) := by
      by_cases h : i.1 = j.1 <;> simp [h, eq_comm]
    rw [hQsym, heq_ij, mul_right_comm (2 : ℤ) (v.getD j.1 0) (v.getD i.1 0)]
  have hshape_entry : ∀ i j : Fin n,
      (2 : ℝ) ^ p * (α * A.centralCutShape a i j) =
        (((16 * nZ * nZ + 1) *
          ((nZ + 1) * s * rowEntry Q i.1 j.1 - 2 * v.getD i.1 0 * v.getD j.1 0) : ℤ) : ℝ) /
          (denQ : ℝ) := by
    intro i j
    rw [centralCutShape_of_two_le_card A a (by simpa using hn2)]
    simp only [Fintype.card_fin, Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
      centralCutDir, Pi.smul_apply, smul_eq_mul]
    have hAij : (rowEntry Q i.1 j.1 : ℝ) = (2 : ℝ) ^ p * A i j := by
      simp only [A, matOfTable, of_apply]; field_simp [h2p_pos.ne']
    have hsqrt_sq : (√(a ⬝ᵥ (A *ᵥ a)))⁻¹ * (√(a ⬝ᵥ (A *ᵥ a)))⁻¹ = (a ⬝ᵥ (A *ᵥ a))⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt haAa_pos.le]
    have hdir : ((√(a ⬝ᵥ (A *ᵥ a)))⁻¹ * (A *ᵥ a) i) *
        ((√(a ⬝ᵥ (A *ᵥ a)))⁻¹ * (A *ᵥ a) j) =
        ((A *ᵥ a) i * (A *ᵥ a) j) / (a ⬝ᵥ (A *ᵥ a)) := by
      rw [div_eq_mul_inv, ← hsqrt_sq]; ring
    rw [hdir]
    push_cast [nZ, denQ]
    have hv_getD' : ∀ k : Fin n, (v.getD k.1 0 : ℝ) = (2 : ℝ) ^ p * (A *ᵥ a) k := hv_getD
    have hs_eq' : (s : ℝ) = (2 : ℝ) ^ p * (a ⬝ᵥ (A *ᵥ a)) := hs_eq
    rw [hAij, hv_getD' i, hv_getD' j, hs_eq']
    have hn_ne : (n : ℝ) ≠ 0 := by linarith
    have hn1_ne : (n : ℝ) + 1 ≠ 0 := by linarith
    have hn2_ne : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    have hnn_ne : (n : ℝ) * (n : ℝ) - 1 ≠ 0 := by nlinarith
    dsimp only [α]
    field_simp [h2p_pos.ne', haAa_pos.ne', hn_ne, hn1_ne, hn2_ne, hnn_ne]
  refine ⟨hA'_sym, fun i j hij => ?_, fun i => ?_⟩
  · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    set numQ : ℤ := (16 * nZ * nZ + 1) *
      ((nZ + 1) * s * rowEntry Q i.1 j.1 - 2 * v.getD i.1 0 * v.getD j.1 0)
    have hbd := int_ediv_bounds numQ denQ hdenQ_pos
    have hA'ij : A' i j = ((numQ / denQ : ℤ) : ℝ) / (2 : ℝ) ^ p := by
      simp [A', matOfTable, mat', rowEntry_tabulateTable_of_lt _ i.2 j.2, hne, numQ]
    have hαij : α * A.centralCutShape a i j = ((numQ : ℝ) / (denQ : ℝ)) / (2 : ℝ) ^ p := by
      rw [← hshape_entry i j, mul_div_cancel_left₀ _ h2p_pos.ne']
    rw [hA'ij, hαij, ← sub_div, abs_div, abs_of_pos h2p_pos,
      show δ = 1 / (2 : ℝ) ^ p by simp [δ]]
    refine div_le_div_of_nonneg_right ?_ h2p_pos.le
    rw [abs_le]; constructor <;> linarith
  · set numQ : ℤ := (16 * nZ * nZ + 1) *
      ((nZ + 1) * s * rowEntry Q i.1 i.1 - 2 * v.getD i.1 0 * v.getD i.1 0)
    have hbd := int_ediv_bounds numQ denQ hdenQ_pos
    have hA'ii : A' i i = (((numQ / denQ : ℤ) : ℝ) + 2 * (n : ℝ)) / (2 : ℝ) ^ p := by
      simp [A', matOfTable, mat', rowEntry_tabulateTable_of_lt _ i.2 i.2, numQ, nZ]
    have hαii : α * A.centralCutShape a i i = ((numQ : ℝ) / (denQ : ℝ)) / (2 : ℝ) ^ p := by
      rw [← hshape_entry i i, mul_div_cancel_left₀ _ h2p_pos.ne']
    rw [hA'ii, hαii, ← sub_div]
    have hmul : ∀ t : ℝ, t * δ = t / (2 : ℝ) ^ p := fun t => by simp [δ, div_eq_mul_inv]
    rw [hmul, hmul]
    exact ⟨div_le_div_of_nonneg_right (by linarith) h2p_pos.le,
      div_le_div_of_nonneg_right (by linarith) h2p_pos.le⟩

private lemma ellipsoid_center_round_err {n q K M_exp : ℕ} (hn2 : 2 ≤ n)
    {ctr v : List ℤ} {s : ℤ} {A : Matrix (Fin n) (Fin n) ℝ} {a : Fin n → ℝ}
    (hK : K = 2 * q + M_exp) (hA_pd : A.PosDef) (ha_ne : a ≠ 0)
    (hv_getD : ∀ i : Fin n, (v.getD i.1 0 : ℝ) = (2 : ℝ) ^ (2 * q) * (A *ᵥ a) i)
    (hs_eq : (s : ℝ) = (2 : ℝ) ^ (2 * q) * (a ⬝ᵥ (A *ᵥ a))) (hs_pos : 0 < s)
    (hAa_cs : ∀ i : Fin n, |(A *ᵥ a) i| / √(a ⬝ᵥ (A *ᵥ a)) ≤ (2 : ℝ) ^ M_exp) :
    let p := 2 * q
    let rSq : ℕ := Nat.sqrt (((2 : ℤ) ^ (2 * K)).toNat * s.toNat)
    let denC : ℤ := ((n : ℤ) + 1) * (rSq : ℤ)
    let ctr' : List ℤ := (List.range n).map fun i =>
      ctr.getD i 0 - ((2 : ℤ) ^ (q + K) * v.getD i 0) / denC
    ∀ i : Fin n,
      |vecOfList n p ctr' i - A.centralCutCenter (vecOfList n p ctr) a i| ≤
        2 * ((2 : ℝ) ^ p)⁻¹ := by
  intro p rSq denC ctr' i
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have h2q_pos : (0 : ℝ) < (2 : ℝ) ^ q := by positivity
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
  have haAa_pos : 0 < a ⬝ᵥ (A *ᵥ a) := by simpa using hA_pd.dotProduct_mulVec_pos ha_ne
  have h2K_nat : ((2 : ℤ) ^ (2 * K)).toNat = 2 ^ (2 * K) := by
    have hpos : (0 : ℤ) ≤ (2 : ℤ) ^ (2 * K) := by positivity
    exact_mod_cast Int.toNat_of_nonneg hpos
  have hrSq_ge : (2 : ℝ) ^ K ≤ (rSq : ℝ) := by
    have hs1 : 1 ≤ s.toNat := by omega
    have hge : (2 ^ K) ^ 2 ≤ ((2 : ℤ) ^ (2 * K)).toNat * s.toNat := by
      rw [h2K_nat, ← pow_mul, mul_comm K 2]
      exact Nat.le_mul_of_pos_right _ hs1
    exact_mod_cast (Nat.le_sqrt.2 (by simpa [sq] using hge))
  have hrSq_pos : 0 < rSq := by
    have : (0 : ℝ) < (rSq : ℝ) := lt_of_lt_of_le h2K_pos hrSq_ge
    exact_mod_cast this
  have hdenC_pos : 0 < denC := by
    dsimp only [denC]
    have h1 : (0 : ℤ) < (n : ℤ) + 1 := by omega
    have h2 : (0 : ℤ) < (rSq : ℤ) := by exact_mod_cast hrSq_pos
    positivity
  have hi_lt : i.1 < ctr'.length := by simp [ctr', i.2]
  have hc'i : vecOfList n p ctr' i = vecOfList n p ctr i -
      (((((2 : ℤ) ^ (q + K) * v.getD i.1 0) / denC : ℤ) : ℝ) / (2 : ℝ) ^ p) := by
    simp only [vecOfList, List.getD_eq_getElem _ _ hi_lt, ctr', List.getElem_map,
      List.getElem_range, Int.cast_sub, sub_div]
  have hcexi : A.centralCutCenter (vecOfList n p ctr) a i =
      vecOfList n p ctr i - ((A *ᵥ a) i / (((n : ℝ) + 1) * √(a ⬝ᵥ (A *ᵥ a)))) := by
    simp only [centralCutCenter, centralCutDir, Fintype.card_fin, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    field_simp [(show (n : ℝ) + 1 ≠ 0 by linarith), (Real.sqrt_pos.2 haAa_pos).ne']
  rw [hc'i, hcexi]
  have hdiff_eq :
      (vecOfList n p ctr i -
        (((((2 : ℤ) ^ (q + K) * v.getD i.1 0) / denC : ℤ) : ℝ) / (2 : ℝ) ^ p)) -
      (vecOfList n p ctr i - (A *ᵥ a) i / (((n : ℝ) + 1) * √(a ⬝ᵥ (A *ᵥ a)))) =
      ((2 : ℝ) ^ p * ((A *ᵥ a) i / (((n : ℝ) + 1) * √(a ⬝ᵥ (A *ᵥ a)))) -
        ((((2 : ℤ) ^ (q + K) * v.getD i.1 0) / denC : ℤ) : ℝ)) / (2 : ℝ) ^ p := by
    field_simp [h2p_pos.ne']; ring
  rw [hdiff_eq, abs_div, abs_of_pos h2p_pos,
    show 2 * ((2 : ℝ) ^ p)⁻¹ = 2 / (2 : ℝ) ^ p by rw [div_eq_mul_inv]]
  refine div_le_div_of_nonneg_right ?_ h2p_pos.le
  set numC : ℤ := (2 : ℤ) ^ (q + K) * v.getD i.1 0
  set X : ℝ := (numC : ℝ) / (denC : ℝ)
  set Δ : ℝ := (2 : ℝ) ^ p * ((A *ᵥ a) i / (((n : ℝ) + 1) * √(a ⬝ᵥ (A *ᵥ a))))
  have hfloor := int_ediv_bounds numC denC hdenC_pos
  have h1 : |X - ((numC / denC : ℤ) : ℝ)| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith
  have hsqrt_s : √(s : ℝ) = (2 : ℝ) ^ q * √(a ⬝ᵥ (A *ᵥ a)) := by
    rw [hs_eq, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * q))]
    have hp2q : (2 : ℝ) ^ (2 * q) = ((2 : ℝ) ^ q) ^ 2 := by rw [← pow_mul, mul_comm q 2]
    rw [hp2q, Real.sqrt_sq h2q_pos.le]
  let y : ℝ := (2 : ℝ) ^ K * √(s : ℝ)
  have hy_pos : 0 < y := by positivity
  have hy2 : y ^ 2 = (2 : ℝ) ^ (2 * K) * (s : ℝ) := by
    dsimp only [y]
    rw [mul_pow, Real.sq_sqrt (by exact_mod_cast hs_pos.le), ← pow_mul, mul_comm K 2]
  have hst : ((s.toNat : ℕ) : ℝ) = (s : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hs_pos.le
  have hy_lo : (rSq : ℝ) ≤ y := by
    have hnat : rSq * rSq ≤ 2 ^ (2 * K) * s.toNat := by
      simpa [rSq, h2K_nat] using Nat.sqrt_le (((2 : ℤ) ^ (2 * K)).toNat * s.toNat)
    have hreal : (rSq : ℝ) * (rSq : ℝ) ≤ y ^ 2 := by rw [hy2, ← hst]; exact_mod_cast hnat
    nlinarith [sq_nonneg (y - (rSq : ℝ))]
  have hy_hi : y < (rSq : ℝ) + 1 := by
    by_contra hge
    push Not at hge
    have hsq : ((rSq + 1 : ℕ) : ℝ) ^ 2 ≤ y ^ 2 := by
      push_cast; exact pow_le_pow_left₀ (by positivity) hge 2
    rw [hy2, ← hst] at hsq
    have hnat : (rSq + 1) * (rSq + 1) ≤ 2 ^ (2 * K) * s.toNat := by
      rw [← sq]; exact_mod_cast hsq
    have hlt : 2 ^ (2 * K) * s.toNat < (rSq + 1) * (rSq + 1) := by
      have h := Nat.lt_succ_sqrt (((2 : ℤ) ^ (2 * K)).toNat * s.toNat)
      change _ < (rSq + 1) * (rSq + 1) at h
      rwa [h2K_nat] at h
    omega
  have hX_eq : X = Δ * (y / (rSq : ℝ)) := by
    dsimp only [X, numC, denC, Δ, y]
    push_cast
    rw [hv_getD i, hsqrt_s, pow_add]
    have hp2q : (2 : ℝ) ^ p = (2 : ℝ) ^ q * (2 : ℝ) ^ q := by
      dsimp only [p]; rw [two_mul, pow_add]
    rw [show (2 : ℝ) ^ (2 * q) = (2 : ℝ) ^ p from rfl, hp2q]
    field_simp [h2q_pos.ne', h2K_pos.ne', (show (n : ℝ) + 1 ≠ 0 by linarith),
      (show (rSq : ℝ) ≠ 0 by positivity), (Real.sqrt_pos.2 haAa_pos).ne']
  have hΔ_bd : |Δ| ≤ (2 : ℝ) ^ K := by
    have h1' : |Δ| ≤ (2 : ℝ) ^ p * (2 : ℝ) ^ M_exp := by
      dsimp only [Δ]
      rw [abs_mul, abs_of_pos h2p_pos, abs_div, abs_mul,
        abs_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by linarith),
        abs_of_pos (Real.sqrt_pos.2 haAa_pos)]
      have hdiv_le : |(A *ᵥ a) i| / (((n : ℝ) + 1) * √(a ⬝ᵥ (A *ᵥ a))) ≤
          |(A *ᵥ a) i| / √(a ⬝ᵥ (A *ᵥ a)) := by
        rw [mul_comm ((n : ℝ) + 1), div_mul_eq_div_div]
        exact div_le_self (by positivity) (by linarith)
      exact mul_le_mul_of_nonneg_left (hdiv_le.trans (hAa_cs i)) h2p_pos.le
    rw [hK, pow_add]; exact h1'
  have h2 : |Δ - X| ≤ 1 := by
    have hr_pos : (0 : ℝ) < (rSq : ℝ) := by positivity
    have hsub : Δ - X = -Δ * ((y - (rSq : ℝ)) / (rSq : ℝ)) := by
      rw [hX_eq]; field_simp [hr_pos.ne']; ring
    rw [hsub, abs_mul, abs_neg, abs_div, abs_of_pos hr_pos,
      abs_of_nonneg (show 0 ≤ y - (rSq : ℝ) by linarith)]
    have hfrac : (y - (rSq : ℝ)) / (rSq : ℝ) ≤ 1 / (2 : ℝ) ^ K := by
      calc (y - (rSq : ℝ)) / (rSq : ℝ) ≤ 1 / (rSq : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hr_pos.le
        _ ≤ 1 / (2 : ℝ) ^ K := one_div_le_one_div_of_le h2K_pos hrSq_ge
    calc |Δ| * ((y - (rSq : ℝ)) / (rSq : ℝ)) ≤ (2 : ℝ) ^ K * (1 / (2 : ℝ) ^ K) :=
          mul_le_mul hΔ_bd hfrac (by positivity) h2K_pos.le
      _ = 1 := mul_one_div_cancel h2K_pos.ne'
  calc |Δ - ((numC / denC : ℤ) : ℝ)|
      = |(Δ - X) + (X - ((numC / denC : ℤ) : ℝ))| := by ring_nf
    _ ≤ |Δ - X| + |X - ((numC / denC : ℤ) : ℝ)| := abs_add_le _ _
    _ ≤ 1 + 1 := add_le_add h2 h1
    _ = 2 := by norm_num

/-! ### Main loop invariant: correctness + polynomial state size -/

/-- The loop invariant maintained at step `k ≤ lpIters L` of `ellipsoidStep` on input `C`. -/
private def EllipsoidInv (C : List LinearInequality) (k : ℕ) (st : EllipsoidState) : Prop :=
  let L := (LPFeasibility.encSystem C).length
  let n := lpDim L
  let p := lpPrec L
  let E_R := lpExpR L
  let E_eps := lpExpEps L
  let N := lpIters L
  let R : ℝ := (2 : ℝ) ^ E_R
  let ε : ℝ := ((2 : ℝ) ^ E_eps)⁻¹
  let C' := nonzeroRows C
  let A_LP := (LPFeasibility.matrix C' n).map (Int.cast : ℤ → ℝ)
  let b_LP : Fin C'.length → ℝ := fun i => (LPFeasibility.rhs C' i : ℝ)
  let P : Set (Fin n → ℝ) :=
    {x | (∀ i : Fin C'.length, (A_LP *ᵥ x) i ≤ b_LP i + ε) ∧ x ⬝ᵥ x ≤ R ^ 2}
  let c := vecOfList n p st.2.1
  let A := matOfTable n p st.2.2
  st.2.1.length = n ∧ IsTableShape n n st.2.2 ∧
  (∀ i : Fin n, |c i| ≤ (k : ℝ) * (2 + (2 : ℝ) ^ (E_R + 3 * N))) ∧
  A.PosDef ∧ Aᵀ = A ∧
  (∀ v : Fin n → ℝ, (R ^ 2 / (4 : ℝ) ^ k) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)) ∧
  (∀ v : Fin n → ℝ, v ⬝ᵥ (A *ᵥ v) ≤ (R ^ 2 * (5 : ℝ) ^ k) * (v ⬝ᵥ v)) ∧
  (st.1 = true → ∀ i : Fin C'.length, (A_LP *ᵥ c) i ≤ b_LP i + ε) ∧
  (st.1 = false → P ⊆ ellipsoid A c ∧
    A.det ≤ Real.exp (-(k : ℝ) / (2 * ((n : ℝ) + 1))) * (R ^ 2) ^ n)

private lemma ellipsoidInv_base (C : List LinearInequality) :
    EllipsoidInv C 0 (ellipsoidInit C) := by
  dsimp only [EllipsoidInv, ellipsoidInit]
  let L := (LPFeasibility.encSystem C).length
  let n := lpDim L
  let p := lpPrec L
  let E_R := lpExpR L
  let R : ℝ := (2 : ℝ) ^ E_R
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have hAeq : matOfTable n p (tabulateTable n n fun i j =>
      if decide (i = j) then (2 : ℤ) ^ (p + 2 * E_R) else 0) =
      (R ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    simp only [matOfTable, of_apply, rowEntry_tabulateTable_of_lt _ i.2 j.2, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [decide_true, ↓reduceIte, mul_one]
      push_cast
      rw [pow_add, mul_div_cancel_left₀ _ h2p.ne']
      dsimp only [R]; rw [← pow_mul, mul_comm 2 E_R]
    · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
      simp [hij, hne]
  have hceq : vecOfList n p (List.replicate n 0) = 0 := by
    ext i
    simp [vecOfList]
  have hR2_pd : ((R ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨by simp [Matrix.IsHermitian], fun x hx => ?_⟩
    simp only [smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, star_trivial]
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
    have hx_pos : 0 < x ⬝ᵥ x :=
      Finset.sum_pos' (fun j _ => mul_self_nonneg (x j)) ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩
    exact mul_pos (by positivity) hx_pos
  refine ⟨by simp, isTableShape_tabulateTable _ _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [hceq]; simp
  · rw [hAeq]; exact hR2_pd
  · rw [hAeq]; simp [Matrix.transpose_smul]
  · intro v; rw [hAeq]; simp [smul_mulVec, dotProduct_smul, smul_eq_mul, R, E_R, L]
  · intro v; rw [hAeq]; simp [smul_mulVec, dotProduct_smul, smul_eq_mul, R, E_R, L]
  · intro h; simp at h
  · intro _
    constructor
    · intro x hx
      rw [hAeq, hceq, ellipsoid_sq_smul_one (by positivity : R ≠ 0), Set.mem_ofPred_eq, sub_zero]
      exact hx.2
    · rw [hAeq, det_smul, det_one, mul_one, Fintype.card_fin]
      simp [R, E_R, L]

private lemma ellipsoidInv_step (C : List LinearInequality) (k : ℕ) (st : EllipsoidState)
    (hk : k < lpIters (LPFeasibility.encSystem C).length)
    (hinv : EllipsoidInv C k st) :
    EllipsoidInv C (k + 1) (ellipsoidStep (ellipsoidParam C) st) := by
  let L := (LPFeasibility.encSystem C).length
  let n := lpDim L
  let q := lpHalfPrec L
  let p := lpPrec L
  let K := lpSqrtShift L
  let E_R := lpExpR L
  let E_eps := lpExpEps L
  let N := lpIters L
  let R : ℝ := (2 : ℝ) ^ E_R
  let ε : ℝ := ((2 : ℝ) ^ E_eps)⁻¹
  let C' := nonzeroRows C
  let A_LP := (LPFeasibility.matrix C' n).map (Int.cast : ℤ → ℝ)
  let b_LP : Fin C'.length → ℝ := fun i => (LPFeasibility.rhs C' i : ℝ)
  let P : Set (Fin n → ℝ) :=
    {x | (∀ i : Fin C'.length, (A_LP *ᵥ x) i ≤ b_LP i + ε) ∧ x ⬝ᵥ x ≤ R ^ 2}
  rcases hinv with
    ⟨hctr_len, hmat_shape, hctr_bd, hA_pd, hA_sym, hA_lo, hA_hi, hfound_ok, hcont_det⟩
  let c := vecOfList n p st.2.1
  let A := matOfTable n p st.2.2
  have hn2 : 2 ≤ n := by simp [n, lpDim]
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  by_cases hst1 : st.1 = true
  · have hstep_eq : ellipsoidStep (ellipsoidParam C) st = st := by
      simp [ellipsoidStep, hst1]
    rw [hstep_eq]
    refine ⟨hctr_len, hmat_shape, ?_, hA_pd, hA_sym, ?_, ?_, hfound_ok,
      fun hf => by simp [hst1] at hf⟩
    · intro i
      have hpos : (0 : ℝ) ≤ 2 + (2 : ℝ) ^ (E_R + 3 * N) := by positivity
      exact (hctr_bd i).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hpos)
    · intro v
      have hvv : 0 ≤ v ⬝ᵥ v := by
        simp only [dotProduct]; exact sum_nonneg fun _ _ => mul_self_nonneg _
      have hdec : R ^ 2 / (4 : ℝ) ^ (k + 1) ≤ R ^ 2 / (4 : ℝ) ^ k :=
        div_le_div_of_nonneg_left (sq_nonneg R) (by positivity)
          (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
      exact (mul_le_mul_of_nonneg_right hdec hvv).trans (hA_lo v)
    · intro v
      have hvv : 0 ≤ v ⬝ᵥ v := by
        simp only [dotProduct]; exact sum_nonneg fun _ _ => mul_self_nonneg _
      have hinc : R ^ 2 * (5 : ℝ) ^ k ≤ R ^ 2 * (5 : ℝ) ^ (k + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) (sq_nonneg R)
      exact (hA_hi v).trans (mul_le_mul_of_nonneg_right hinc hvv)
  have hst1_f : st.1 = false := Bool.eq_false_iff.2 hst1
  let viol := C'.find? fun row =>
    decide ((2 : ℤ) ^ p * row.bound + (2 : ℤ) ^ (p - E_eps) <
      ListMatrix.dotProduct n row.coeffs st.2.1)
  have hEeps_le_p : E_eps ≤ p := by
    have hmul : 1 ≤ 4 * lpDim L * (lpDim L + 1) := by dsimp only [lpDim]; nlinarith
    have h1 : E_eps ≤ lpIters L := by
      dsimp only [E_eps, lpIters, lpExpEps, lpExpR, lpExpBall]
      nlinarith
    dsimp only [p, lpPrec, lpHalfPrec]; omega
  cases hviol : viol with
  | none =>
    have hstep_eq : ellipsoidStep (ellipsoidParam C) st = (true, st.2.1, st.2.2) := by
      simp only [ellipsoidStep, ellipsoidParam, hst1_f, Bool.false_eq_true, ↓reduceIte]
      change (if !viol.isSome then (true, st.2.1, st.2.2) else _) = _
      rw [hviol]; rfl
    rw [hstep_eq]
    have hfeas_c : ∀ i : Fin C'.length, (A_LP *ᵥ c) i ≤ b_LP i + ε := by
      intro i
      have hnot := (List.find?_eq_none.1 hviol) C'[i.1] (List.getElem_mem i.2)
      simp only [decide_eq_true_eq, not_lt] at hnot
      have hnotR : ((ListMatrix.dotProduct n C'[i.1].coeffs st.2.1 : ℤ) : ℝ) ≤
          (2 : ℝ) ^ p * (C'[i.1].bound : ℝ) + (2 : ℝ) ^ (p - E_eps) := by exact_mod_cast hnot
      have hmul_eq : (A_LP *ᵥ c) i =
          ((ListMatrix.dotProduct n C'[i.1].coeffs st.2.1 : ℤ) : ℝ) / (2 : ℝ) ^ p := by
        rw [dotProduct_list_eq_fin, sum_div]
        simp only [A_LP, LPFeasibility.matrix, mulVec, dotProduct, map_apply, of_apply, c,
          vecOfList]
        exact sum_congr rfl fun j _ => by ring
      rw [hmul_eq, div_le_iff₀ h2p_pos]
      have hpow_eps : ε * (2 : ℝ) ^ p = (2 : ℝ) ^ (p - E_eps) := by
        dsimp only [ε]
        rw [inv_mul_eq_iff_eq_mul₀ (by positivity), ← pow_add, Nat.add_sub_cancel' hEeps_le_p]
      calc ((ListMatrix.dotProduct n C'[i.1].coeffs st.2.1 : ℤ) : ℝ)
          ≤ (2 : ℝ) ^ p * (C'[i.1].bound : ℝ) + (2 : ℝ) ^ (p - E_eps) := hnotR
        _ = (b_LP i + ε) * (2 : ℝ) ^ p := by
            simp only [b_LP, LPFeasibility.rhs]; rw [add_mul, hpow_eps]; ring
    refine ⟨hctr_len, hmat_shape, ?_, hA_pd, hA_sym, ?_, ?_, fun _ => hfeas_c,
      fun hf => by simp at hf⟩
    · intro i
      have hpos : (0 : ℝ) ≤ 2 + (2 : ℝ) ^ (E_R + 3 * N) := by positivity
      exact (hctr_bd i).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hpos)
    · intro v
      have hvv : 0 ≤ v ⬝ᵥ v := by
        simp only [dotProduct]; exact sum_nonneg fun _ _ => mul_self_nonneg _
      have hdec : R ^ 2 / (4 : ℝ) ^ (k + 1) ≤ R ^ 2 / (4 : ℝ) ^ k :=
        div_le_div_of_nonneg_left (sq_nonneg R) (by positivity)
          (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))
      exact (mul_le_mul_of_nonneg_right hdec hvv).trans (hA_lo v)
    · intro v
      have hvv : 0 ≤ v ⬝ᵥ v := by
        simp only [dotProduct]; exact sum_nonneg fun _ _ => mul_self_nonneg _
      have hinc : R ^ 2 * (5 : ℝ) ^ k ≤ R ^ 2 * (5 : ℝ) ^ (k + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)) (sq_nonneg R)
      exact (hA_hi v).trans (mul_le_mul_of_nonneg_right hinc hvv)
  | some row =>
    have hrow_mem : row ∈ C' := List.mem_of_find?_eq_some hviol
    have hrow_viol : (2 : ℤ) ^ p * row.bound + (2 : ℤ) ^ (p - E_eps) <
        ListMatrix.dotProduct n row.coeffs st.2.1 := by
      simpa only [decide_eq_true_eq] using List.find?_some hviol
    have hrow_in_C : row ∈ C := List.mem_of_mem_filter hrow_mem
    have hrow_nz : isZeroRow row = false := by
      simpa using (List.mem_filter.1 hrow_mem).2
    let a : Fin n → ℝ := fun j => (row.coeffs.getD j.1 0 : ℝ)
    have ha_ne : a ≠ 0 := by
      simp only [isZeroRow, List.all_eq_false, decide_eq_true_eq] at hrow_nz
      obtain ⟨z, hz_mem, hz_ne⟩ := hrow_nz
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hz_mem
      have hidx_lt : idx < n :=
        lt_of_lt_of_le hidx
          ((length_coeffs_le_enc hrow_in_C).trans (by dsimp only [n, L, lpDim]; omega))
      intro ha0
      have h0 := congrFun ha0 ⟨idx, hidx_lt⟩
      simp only [a, List.getD_eq_getElem _ _ hidx, Pi.zero_apply, Int.cast_eq_zero] at h0
      exact hz_ne h0
    let v : List ℤ := (List.range n).map fun i =>
      ListMatrix.dotProduct n (st.2.2.getD i []) row.coeffs
    let s : ℤ := ListMatrix.dotProduct n row.coeffs v
    have hv_len : v.length = n := by simp [v]
    have hv_getD : ∀ i : Fin n, (v.getD i.1 0 : ℝ) = (2 : ℝ) ^ p * (A *ᵥ a) i := fun i => by
      have hi : i.1 < v.length := by rw [hv_len]; exact i.2
      rw [List.getD_eq_getElem _ _ hi]
      simp only [v, List.getElem_map, List.getElem_range, dotProduct_list_eq_fin]
      simp only [A, matOfTable, mulVec, dotProduct, of_apply, a, rowEntry, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      field_simp [h2p_pos.ne']
    have hs_eq : (s : ℝ) = (2 : ℝ) ^ p * (a ⬝ᵥ (A *ᵥ a)) := by
      simp only [s, dotProduct_list_eq_fin, dotProduct, a, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [hv_getD i]; ring
    have haAa_pos : 0 < a ⬝ᵥ (A *ᵥ a) := by simpa using hA_pd.dotProduct_mulVec_pos ha_ne
    have hs_pos : (0 : ℤ) < s := by
      have hsR : (0 : ℝ) < (s : ℝ) := by rw [hs_eq]; exact mul_pos h2p_pos haAa_pos
      exact_mod_cast hsR
    let rSq : ℕ := Nat.sqrt (((2 : ℤ) ^ (2 * K)).toNat * s.toNat)
    let nZ : ℤ := (n : ℤ)
    let denC : ℤ := (nZ + 1) * (rSq : ℤ)
    let ctr' : List ℤ := (List.range n).map fun i =>
      st.2.1.getD i 0 - ((2 : ℤ) ^ (q + K) * v.getD i 0) / denC
    let denQ : ℤ := 16 * (nZ * nZ - 1) * (nZ + 1) * s
    let mat' : List (List ℤ) := tabulateTable n n fun i j =>
      ((16 * nZ * nZ + 1) *
        ((nZ + 1) * s * rowEntry st.2.2 i j - 2 * v.getD i 0 * v.getD j 0)) / denQ +
        if decide (i = j) then 2 * nZ else 0
    have hstep_eq : ellipsoidStep (ellipsoidParam C) st = (false, ctr', mat') := by
      unfold ellipsoidStep ellipsoidParam
      dsimp only
      rw [hst1_f]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hviol' : (nonzeroRows C).find? (fun c => decide ((2 : ℤ) ^ p * c.bound +
          (2 : ℤ) ^ (p - E_eps) < ListMatrix.dotProduct n c.coeffs st.2.1)) = some row := hviol
      rw [hviol']
      simp only [Option.isSome_some, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        Option.getD_some]
      have hs_pos' : decide (0 < s) = true := decide_eq_true hs_pos
      change (if !decide (0 < s) then st else (false, ctr', mat')) = (false, ctr', mat')
      rw [hs_pos']; rfl
    rw [hstep_eq]
    let c' := vecOfList n p ctr'
    let A' := matOfTable n p mat'
    let δ : ℝ := ((2 : ℝ) ^ p)⁻¹
    let lamLo : ℝ := R ^ 2 / (4 : ℝ) ^ k
    let lamHi : ℝ := R ^ 2 * (5 : ℝ) ^ k
    have hkN : k < N := hk
    have hδ_pos : 0 < δ := by positivity
    have hlamLo_pos : 0 < lamLo := by positivity
    have hlamLo_le : lamLo ≤ lamHi := by
      have hdiv : R ^ 2 / (4 : ℝ) ^ k ≤ R ^ 2 :=
        div_le_self (sq_nonneg R) (one_le_pow₀ (by norm_num))
      have hmul : R ^ 2 ≤ R ^ 2 * (5 : ℝ) ^ k :=
        le_mul_of_one_le_right (sq_nonneg R) (one_le_pow₀ (by norm_num))
      linarith
    have h5k_le : (5 : ℝ) ^ k ≤ (2 : ℝ) ^ (3 * N) := by
      calc (5 : ℝ) ^ k ≤ (8 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
        _ = (2 : ℝ) ^ (3 * k) := by
            rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]
        _ ≤ (2 : ℝ) ^ (3 * N) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hAa_cs : ∀ i : Fin n, |(A *ᵥ a) i| / √(a ⬝ᵥ (A *ᵥ a)) ≤ (2 : ℝ) ^ (E_R + 3 * N) := by
      intro i
      let ei : Fin n → ℝ := Pi.single i 1
      have hcs : star ei ⬝ᵥ (A *ᵥ a) * (star ei ⬝ᵥ (A *ᵥ a)) ≤
          star ei ⬝ᵥ (A *ᵥ ei) * (star a ⬝ᵥ (A *ᵥ a)) :=
        hA_pd.star_dotProduct_mulVec_mul_le ei a
      have hei_dot : ei ⬝ᵥ (A *ᵥ a) = (A *ᵥ a) i := by simp [ei, dotProduct, Pi.single_apply]
      have hei_norm : ei ⬝ᵥ ei = 1 := by simp [ei, dotProduct, Pi.single_apply]
      have hei_A : ei ⬝ᵥ (A *ᵥ ei) = A i i := by simp [ei, mulVec, dotProduct, Pi.single_apply]
      have hAii : A i i ≤ lamHi := by
        have hhi : ei ⬝ᵥ (A *ᵥ ei) ≤ lamHi * (ei ⬝ᵥ ei) := hA_hi ei
        rw [hei_norm, mul_one, hei_A] at hhi; exact hhi
      have hlam_le : lamHi ≤ ((2 : ℝ) ^ (E_R + 3 * N)) ^ 2 := by
        have h1 : (5 : ℝ) ^ k ≤ ((2 : ℝ) ^ (3 * N)) ^ 2 :=
          h5k_le.trans (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by norm_num))
        dsimp only [lamHi, R]; rw [pow_add, mul_pow]
        exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      have hsq_le : ((A *ᵥ a) i / √(a ⬝ᵥ (A *ᵥ a))) ^ 2 ≤ ((2 : ℝ) ^ (E_R + 3 * N)) ^ 2 := by
        rw [div_pow, Real.sq_sqrt haAa_pos.le, div_le_iff₀ haAa_pos]
        simp only [star_trivial, hei_dot, hei_A] at hcs
        have h1 : (A *ᵥ a) i ^ 2 ≤ A i i * (a ⬝ᵥ (A *ᵥ a)) := by rw [sq]; exact hcs
        exact h1.trans (mul_le_mul_of_nonneg_right (hAii.trans hlam_le) haAa_pos.le)
      have := abs_le_of_sq_le_sq hsq_le (by positivity)
      rwa [abs_div, abs_of_pos (Real.sqrt_pos.2 haAa_pos)] at this
    obtain ⟨hA'_sym, hA'_off, hA'_diag⟩ :=
      ellipsoid_matrix_round_err hn2 hA_sym hA_pd ha_ne hv_getD hs_eq hs_pos
    have hc'_err : ∀ i : Fin n, |c' i - A.centralCutCenter c a i| ≤ 2 * δ :=
      ellipsoid_center_round_err hn2
        (show K = 2 * q + (E_R + 3 * N) by dsimp only [K, q, E_R, N, lpSqrtShift, lpPrec]; omega)
        hA_pd ha_ne hv_getD hs_eq hs_pos hAa_cs
    have hlamLo_ge : ((2 : ℝ) ^ (2 * N))⁻¹ ≤ lamLo := by
      dsimp only [lamLo, R]
      have hR1 : (1 : ℝ) ≤ ((2 : ℝ) ^ E_R) ^ 2 := one_le_pow₀ (one_le_pow₀ (by norm_num))
      have h4k : (4 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 * N) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      calc ((2 : ℝ) ^ (2 * N))⁻¹ = 1 / (2 : ℝ) ^ (2 * N) := (one_div _).symm
        _ ≤ 1 / (4 : ℝ) ^ k := one_div_le_one_div_of_le (by positivity) h4k
        _ ≤ ((2 : ℝ) ^ E_R) ^ 2 / (4 : ℝ) ^ k := div_le_div_of_nonneg_right hR1 (by positivity)
    have hpow_prec : (2 : ℝ) ^ (6 * n + 20) * δ ≤ lamLo := by
      have hp_eq : p = 2 * N + (6 * n + 20) := by
        dsimp only [p, N, n, lpPrec, lpHalfPrec]; omega
      have hδ_le : (2 : ℝ) ^ (6 * n + 20) * δ = ((2 : ℝ) ^ (2 * N))⁻¹ := by
        dsimp only [δ]
        rw [hp_eq, pow_add (2 : ℝ) (2 * N) (6 * n + 20), mul_inv, mul_comm ((2 : ℝ) ^ (2 * N))⁻¹,
          ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
      linarith
    have hn_pow : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
    have hn5 : (n : ℝ) ^ 5 ≤ (2 : ℝ) ^ (5 * n) := by
      calc (n : ℝ) ^ 5 ≤ ((2 : ℝ) ^ n) ^ 5 := pow_le_pow_left₀ (by positivity) hn_pow 5
        _ = (2 : ℝ) ^ (5 * n) := by rw [← pow_mul, mul_comm]
    have hprec_mat : 3 * (n : ℝ) * δ ≤ lamLo / (64 * (n : ℝ) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : 3 * (n : ℝ) * (64 * (n : ℝ) ^ 2) ≤ (2 : ℝ) ^ (6 * n + 20) := by
        have h3 : (n : ℝ) ^ 3 ≤ (n : ℝ) ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
        have h2p : (2 : ℝ) ^ (5 * n) * (2 : ℝ) ^ 20 ≤ (2 : ℝ) ^ (6 * n + 20) := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        have h20 : (192 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
        nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2) (5 * n)]
      have h2 : 3 * (n : ℝ) * δ * (64 * (n : ℝ) ^ 2) =
          (3 * (n : ℝ) * (64 * (n : ℝ) ^ 2)) * δ := by ring
      rw [h2]; exact (mul_le_mul_of_nonneg_right h1 hδ_pos.le).trans hpow_prec
    have hprec_ctr :
        4 * (n : ℝ) * δ ^ 2 ≤ lamLo / (256 * (n : ℝ) ^ 2 * (1 + 32 * (n : ℝ) ^ 2)) := by
      rw [le_div_iff₀ (by positivity)]
      have hδ_le1 : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      have hδ2 : δ ^ 2 ≤ δ := by nlinarith
      have h1 : 4 * (n : ℝ) * (256 * (n : ℝ) ^ 2 * (1 + 32 * (n : ℝ) ^ 2)) ≤
          (2 : ℝ) ^ (6 * n + 20) := by
        have hquad : 1 + 32 * (n : ℝ) ^ 2 ≤ 33 * (n : ℝ) ^ 2 := by nlinarith
        have h2p : (2 : ℝ) ^ (5 * n) * (2 : ℝ) ^ 20 ≤ (2 : ℝ) ^ (6 * n + 20) := by
          rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        have h20 : (4 * 256 * 33 : ℝ) ≤ (2 : ℝ) ^ 20 := by norm_num
        have hmul : 4 * (n : ℝ) * (256 * (n : ℝ) ^ 2 * (1 + 32 * (n : ℝ) ^ 2)) ≤
            (4 * 256 * 33) * (n : ℝ) ^ 5 := by
          calc 4 * (n : ℝ) * (256 * (n : ℝ) ^ 2 * (1 + 32 * (n : ℝ) ^ 2))
              ≤ 4 * (n : ℝ) * (256 * (n : ℝ) ^ 2 * (33 * (n : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hquad (by positivity)) (by positivity)
            _ = (4 * 256 * 33) * (n : ℝ) ^ 5 := by ring
        nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 2) (5 * n)]
      have h2 : 4 * (n : ℝ) * δ ^ 2 * (256 * (n : ℝ) ^ 2 * (1 + 32 * (n : ℝ) ^ 2)) =
          (4 * (n : ℝ) * (256 * (n : ℝ) ^ 2 * (1 + 32 * (n : ℝ) ^ 2))) * δ ^ 2 := by ring
      rw [h2]; exact (mul_le_mul h1 hδ2 (sq_nonneg δ) (by positivity)).trans hpow_prec
    obtain ⟨hA'_pd, hA'_lo, hA'_hi, hcontain, hdet_shrink⟩ :=
      roundedCut_step_invariants hn2 hA_pd ha_ne hA'_sym hlamLo_pos hlamLo_le hδ_pos.le
        hA_lo hA_hi hA'_off hA'_diag hc'_err hprec_mat hprec_ctr
    have hc'_bd : ∀ i : Fin n, |c' i| ≤ ((k + 1 : ℕ) : ℝ) * (2 + (2 : ℝ) ^ (E_R + 3 * N)) := by
      intro i
      have hstep_c : |c' i - c i| ≤ 2 + (2 : ℝ) ^ (E_R + 3 * N) := by
        have h1 := hc'_err i
        have h2 : |A.centralCutCenter c a i - c i| ≤ (2 : ℝ) ^ (E_R + 3 * N) := by
          have hsub : A.centralCutCenter c a i - c i =
              -((A *ᵥ a) i / (((n : ℝ) + 1) * √(a ⬝ᵥ (A *ᵥ a)))) := by
            simp only [centralCutCenter, centralCutDir, Fintype.card_fin, Pi.sub_apply,
              Pi.smul_apply, smul_eq_mul]
            field_simp [(show (n : ℝ) + 1 ≠ 0 by linarith), (Real.sqrt_pos.2 haAa_pos).ne']
            ring
          rw [hsub, abs_neg, abs_div, abs_mul,
            abs_of_pos (show (0 : ℝ) < (n : ℝ) + 1 by linarith),
            abs_of_pos (Real.sqrt_pos.2 haAa_pos), mul_comm ((n : ℝ) + 1), div_mul_eq_div_div]
          exact (div_le_self (by positivity) (by linarith)).trans (hAa_cs i)
        have hδ_le1 : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
        calc |c' i - c i|
            = |(c' i - A.centralCutCenter c a i) + (A.centralCutCenter c a i - c i)| := by ring_nf
          _ ≤ |c' i - A.centralCutCenter c a i| + |A.centralCutCenter c a i - c i| := abs_add_le _ _
          _ ≤ 2 * δ + (2 : ℝ) ^ (E_R + 3 * N) := add_le_add h1 h2
          _ ≤ 2 + (2 : ℝ) ^ (E_R + 3 * N) := by linarith
      have hci := hctr_bd i
      have htri : |c' i| ≤ |c i| + |c' i - c i| := by
        simpa [add_sub_cancel] using abs_add_le (c i) (c' i - c i)
      push_cast; linarith
    obtain ⟨hP_sub, hdet_k⟩ := hcont_det hst1_f
    have hP_half : P ⊆ ellipsoid A c ∩ {x : Fin n → ℝ | a ⬝ᵥ x ≤ a ⬝ᵥ c} := by
      intro x hx
      refine ⟨hP_sub hx, ?_⟩
      change a ⬝ᵥ x ≤ a ⬝ᵥ c
      obtain ⟨idx, hidx, hrow_eq⟩ := List.getElem_of_mem hrow_mem
      have hxi := hx.1 ⟨idx, hidx⟩
      have hax : a ⬝ᵥ x = (A_LP *ᵥ x) ⟨idx, hidx⟩ := by
        simp only [A_LP, LPFeasibility.matrix, mulVec, dotProduct, map_apply, of_apply, a, hrow_eq]
      have hac : (row.bound : ℝ) + ε < a ⬝ᵥ c := by
        have hviolR : (2 : ℝ) ^ p * (row.bound : ℝ) + (2 : ℝ) ^ (p - E_eps) <
            ((ListMatrix.dotProduct n row.coeffs st.2.1 : ℤ) : ℝ) := by exact_mod_cast hrow_viol
        have hac_eq : a ⬝ᵥ c =
            ((ListMatrix.dotProduct n row.coeffs st.2.1 : ℤ) : ℝ) / (2 : ℝ) ^ p := by
          rw [dotProduct_list_eq_fin, sum_div]
          simp only [dotProduct, a, c, vecOfList]
          exact sum_congr rfl fun j _ => by ring
        rw [hac_eq, lt_div_iff₀ h2p_pos]
        have hpow_eps : ε * (2 : ℝ) ^ p = (2 : ℝ) ^ (p - E_eps) := by
          dsimp only [ε]
          rw [inv_mul_eq_iff_eq_mul₀ (by positivity), ← pow_add, Nat.add_sub_cancel' hEeps_le_p]
        rw [add_mul, hpow_eps]; linarith
      have hb_eq : b_LP ⟨idx, hidx⟩ = (row.bound : ℝ) := by
        simp [b_LP, LPFeasibility.rhs, hrow_eq]
      rw [hax]; linarith
    have hdet_next :
        A'.det ≤ Real.exp (-((k + 1 : ℕ) : ℝ) / (2 * ((n : ℝ) + 1))) * (R ^ 2) ^ n := by
      calc A'.det ≤ Real.exp (-(1 : ℝ) / (2 * ((n : ℝ) + 1))) * A.det := hdet_shrink
        _ ≤ Real.exp (-(1 : ℝ) / (2 * ((n : ℝ) + 1))) *
            (Real.exp (-(k : ℝ) / (2 * ((n : ℝ) + 1))) * (R ^ 2) ^ n) :=
            mul_le_mul_of_nonneg_left hdet_k (Real.exp_pos _).le
        _ = (Real.exp (-(1 : ℝ) / (2 * ((n : ℝ) + 1))) *
            Real.exp (-(k : ℝ) / (2 * ((n : ℝ) + 1)))) * (R ^ 2) ^ n := by ring
        _ = Real.exp (-((k + 1 : ℕ) : ℝ) / (2 * ((n : ℝ) + 1))) * (R ^ 2) ^ n := by
            rw [← Real.exp_add]; congr 2; push_cast; ring
    have hlo_eq : ∀ v : Fin n → ℝ, (R ^ 2 / (4 : ℝ) ^ (k + 1)) * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A' *ᵥ v) := by
      intro v
      have h1 : R ^ 2 / (4 : ℝ) ^ (k + 1) = lamLo / 4 := by
        dsimp only [lamLo]; rw [pow_succ (4 : ℝ) k, div_mul_eq_div_div]
      rw [h1]; exact hA'_lo v
    have hhi_eq : ∀ v : Fin n → ℝ, v ⬝ᵥ (A' *ᵥ v) ≤ (R ^ 2 * (5 : ℝ) ^ (k + 1)) * (v ⬝ᵥ v) := by
      intro v
      have h1 : R ^ 2 * (5 : ℝ) ^ (k + 1) = 5 * lamHi := by
        dsimp only [lamHi]; rw [pow_succ (5 : ℝ) k]; ring
      rw [h1]; exact hA'_hi v
    refine ⟨by simp [ctr', n, L], isTableShape_tabulateTable _ _ _, hc'_bd, hA'_pd, hA'_sym,
      hlo_eq, hhi_eq, fun h => by simp at h, fun _ => ⟨hP_half.trans hcontain, hdet_next⟩⟩

/-! ### Correctness of `lpFeasible` -/

/-- The finite-precision ellipsoid algorithm `lpFeasible` decides `LPFeasibility` exactly. -/
theorem lpFeasible_iff (C : List LinearInequality) :
    lpFeasible C = true ↔ C ∈ LPFeasibility := by
  by_cases hzero : hasZeroContradiction C = true
  · simp only [lpFeasible, hzero, ↓reduceIte, Bool.false_eq_true, false_iff]
    exact not_mem_LPFeasibility_of_zeroContradiction hzero
  · have hzero_f : hasZeroContradiction C = false := Bool.eq_false_iff.2 hzero
    simp only [lpFeasible, hzero_f, Bool.false_eq_true, ↓reduceIte]
    rw [mem_LPFeasibility_iff_nonzeroRows hzero_f]
    let L := (LPFeasibility.encSystem C).length
    let n := lpDim L
    let p := lpPrec L
    let E_M := lpExpM L
    let E_eps := lpExpEps L
    let E_R := lpExpR L
    let E_r := lpExpBall L
    let N := lpIters L
    let C' := nonzeroRows C
    have hnC' : ∀ c ∈ C', c.coeffs.length ≤ n := fun c hc =>
      (length_coeffs_le_enc (List.mem_of_mem_filter hc)).trans
        (by dsimp only [n, L, lpDim]; omega)
    rw [LPFeasibility.mem_iff_exists_mulVec_le hnC']
    have htrace :
        ∀ k ≤ N, EllipsoidInv C k ((ellipsoidStep (ellipsoidParam C))^[k] (ellipsoidInit C)) := by
      intro k
      induction k with
      | zero => intro _; exact ellipsoidInv_base C
      | succ k ih =>
        intro hk
        rw [Function.iterate_succ_apply']
        exact ellipsoidInv_step C k _ (Nat.lt_of_succ_le hk) (ih (Nat.le_of_succ_le hk))
    have hfinal := htrace N le_rfl
    let stF := (ellipsoidStep (ellipsoidParam C))^[N] (ellipsoidInit C)
    rcases hfinal with ⟨-, -, -, hA_pd, -, -, -, hfound_ok, hcont_det⟩
    have hA_bd : ∀ (i : Fin C'.length) (j : Fin n),
        |LPFeasibility.matrix C' n i j| ≤ ((2 ^ L : ℕ) : ℤ) := fun i j => by
      simp only [LPFeasibility.matrix, of_apply]
      by_cases hj : j.1 < C'[i.1].coeffs.length
      · exact abs_le_two_pow_enc (List.mem_of_mem_filter (List.getElem_mem i.2))
          (Or.inl (List.getD_mem 0 hj))
      · rw [List.getD_eq_default _ _ (not_lt.1 hj), abs_zero]; positivity
    have hb_bd : ∀ i : Fin C'.length, |LPFeasibility.rhs C' i| ≤ ((2 ^ L : ℕ) : ℤ) := fun i =>
      abs_le_two_pow_enc (List.mem_of_mem_filter (List.getElem_mem i.2)) (Or.inr rfl)
    have hm_le : C'.length ≤ L :=
      (List.length_filter_le _ _).trans (length_rows_le_enc C)
    constructor
    · intro htrue
      have hx := hfound_ok htrue
      have hM_farkas : Nat.factorial C'.length * ((n + 1) * (2 ^ L + 1) ^ 2 + 1) ^ C'.length ≤
          2 ^ E_M :=
        factorial_mul_pow_le_expM (by omega) (by dsimp only [n, lpDim]; omega)
      have hεM : ((2 : ℝ) ^ E_eps)⁻¹ * (C'.length : ℝ) * ((2 ^ E_M : ℕ) : ℝ) < 1 := by
        rw [inv_mul_eq_div, div_mul_eq_mul_div, div_lt_one (by positivity)]
        push_cast
        have hm1 : (C'.length : ℝ) < (2 : ℝ) ^ (L + 2) := by
          have : C'.length < 2 ^ (L + 2) :=
            lt_of_le_of_lt (by omega : C'.length ≤ L + 2) Nat.lt_two_pow_self
          exact_mod_cast this
        have hmul : (C'.length : ℝ) * (2 : ℝ) ^ E_M < (2 : ℝ) ^ (L + 2) * (2 : ℝ) ^ E_M :=
          mul_lt_mul_of_pos_right hm1 (by positivity)
        have hpow : (2 : ℝ) ^ (L + 2) * (2 : ℝ) ^ E_M = (2 : ℝ) ^ E_eps := by
          rw [← pow_add]; congr 1; dsimp only [E_eps, lpExpEps]; omega
        linarith
      exact exists_rat_mulVec_le_of_perturbed hA_bd hb_bd hM_farkas (by positivity) hεM hx
    · intro hfeas
      by_contra hnot
      have hfalse : stF.1 = false := Bool.eq_false_iff.2 hnot
      obtain ⟨hP_sub, hdet_N⟩ := hcont_det hfalse
      have hM_basic :
          Nat.factorial (2 * n + C'.length) *
            (C'.length * (2 ^ L + 1) ^ 2 + 1) ^ (2 * n + C'.length) ≤ 2 ^ E_M :=
        factorial_mul_pow_le_expM (by dsimp only [n, lpDim]; omega) (by omega)
      have hrε : (n : ℝ) * ((2 ^ L : ℕ) : ℝ) * ((2 : ℝ) ^ E_r)⁻¹ ≤ ((2 : ℝ) ^ E_eps)⁻¹ := by
        have h1 : (n : ℝ) * (2 : ℝ) ^ L ≤ (2 : ℝ) ^ (2 * L + 2) := by
          have hnL : (n : ℝ) ≤ (2 : ℝ) ^ (L + 2) := by
            exact_mod_cast
              (show n ≤ 2 ^ (L + 2) by dsimp only [n, lpDim]; exact Nat.lt_two_pow_self.le)
          calc (n : ℝ) * (2 : ℝ) ^ L ≤ (2 : ℝ) ^ (L + 2) * (2 : ℝ) ^ L :=
                mul_le_mul_of_nonneg_right hnL (by positivity)
            _ = (2 : ℝ) ^ (2 * L + 2) := by rw [← pow_add]; congr 1; omega
        have h2 : (2 : ℝ) ^ E_eps * ((n : ℝ) * (2 : ℝ) ^ L) ≤ (2 : ℝ) ^ E_r := by
          calc (2 : ℝ) ^ E_eps * ((n : ℝ) * (2 : ℝ) ^ L)
              ≤ (2 : ℝ) ^ E_eps * (2 : ℝ) ^ (2 * L + 2) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = (2 : ℝ) ^ E_r := by rw [← pow_add]; rfl
        push_cast
        rw [mul_inv_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀' (by positivity)]
        exact h2
      have hMR : (n : ℝ) * ((2 ^ E_M : ℕ) : ℝ) + ((2 : ℝ) ^ E_r)⁻¹ ≤ (2 : ℝ) ^ E_R := by
        push_cast
        have hr1 : ((2 : ℝ) ^ E_r)⁻¹ ≤ (2 : ℝ) ^ E_M :=
          (inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))).trans (one_le_pow₀ (by norm_num))
        have hn1 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (L + 2) := by
          have : n + 1 ≤ 2 ^ (L + 2) := by
            dsimp only [n, lpDim]
            have hlt : L + 2 < 2 ^ (L + 2) := Nat.lt_two_pow_self
            omega
          exact_mod_cast this
        calc (n : ℝ) * (2 : ℝ) ^ E_M + ((2 : ℝ) ^ E_r)⁻¹
            ≤ ((n : ℝ) + 1) * (2 : ℝ) ^ E_M := by linarith
          _ ≤ (2 : ℝ) ^ (L + 2) * (2 : ℝ) ^ E_M :=
              mul_le_mul_of_nonneg_right hn1 (by positivity)
          _ = (2 : ℝ) ^ E_R := by rw [← pow_add]; congr 1; dsimp only [E_R, lpExpR]; omega
      obtain ⟨z, hz_ball⟩ :=
        exists_ball_subset_perturbed hA_bd hb_bd hM_basic (by positivity) hrε hMR hfeas
      have hdet_lt : (matOfTable n p stF.2.2).det < (((2 : ℝ) ^ E_r)⁻¹) ^ (2 * n) := by
        have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
          have := Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)
          linarith
        let E_tot : ℕ := 2 * n * (E_R + E_r)
        have hEtot_pos : 0 < E_tot := by
          dsimp only [E_tot, n, E_R, E_r, lpDim, lpExpR, lpExpBall, lpExpEps, lpExpM]; positivity
        have hpow_lt : (2 : ℝ) ^ E_tot < Real.exp (E_tot : ℝ) := by
          calc (2 : ℝ) ^ E_tot < (Real.exp 1) ^ E_tot :=
                pow_lt_pow_left₀ h2_lt_e (by norm_num) hEtot_pos.ne'
            _ = Real.exp ((E_tot : ℝ) * 1) := (Real.exp_nat_mul 1 E_tot).symm
            _ = Real.exp (E_tot : ℝ) := by rw [mul_one]
        have hN_gt : (E_tot : ℝ) < (N : ℝ) / (2 * ((n : ℝ) + 1)) := by
          rw [lt_div_iff₀ (by positivity)]
          have hNat : E_tot * (2 * (n + 1)) < N := by
            have hEq : E_tot * (2 * (n + 1)) = 4 * n * (n + 1) * (E_R + E_r) := by
              dsimp only [E_tot]; ring
            rw [hEq]; exact Nat.lt_succ_self _
          exact_mod_cast hNat
        have hexp_lt : (2 : ℝ) ^ E_tot < Real.exp ((N : ℝ) / (2 * ((n : ℝ) + 1))) :=
          hpow_lt.trans (Real.exp_lt_exp.2 hN_gt)
        have hpos_rhs : (0 : ℝ) < ((2 : ℝ) ^ E_r) ^ (2 * n) := by positivity
        have hcomb : (((2 : ℝ) ^ E_R) ^ 2) ^ n * ((2 : ℝ) ^ E_r) ^ (2 * n) = (2 : ℝ) ^ E_tot := by
          rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
          congr 1; dsimp only [E_tot]; ring
        have hneg : Real.exp (-(N : ℝ) / (2 * ((n : ℝ) + 1))) =
            (Real.exp ((N : ℝ) / (2 * ((n : ℝ) + 1))))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
        have hlt1 : Real.exp (-(N : ℝ) / (2 * ((n : ℝ) + 1))) * (2 : ℝ) ^ E_tot < 1 := by
          rw [hneg, inv_mul_lt_iff₀ (Real.exp_pos _), mul_one]; exact hexp_lt
        have hmul_lt : Real.exp (-(N : ℝ) / (2 * ((n : ℝ) + 1))) * (((2 : ℝ) ^ E_R) ^ 2) ^ n <
            (((2 : ℝ) ^ E_r)⁻¹) ^ (2 * n) := by
          rw [inv_pow]
          calc Real.exp (-(N : ℝ) / (2 * ((n : ℝ) + 1))) * (((2 : ℝ) ^ E_R) ^ 2) ^ n
              = (Real.exp (-(N : ℝ) / (2 * ((n : ℝ) + 1))) * (2 : ℝ) ^ E_tot) /
                  ((2 : ℝ) ^ E_r) ^ (2 * n) := by
                rw [← hcomb, ← mul_assoc, mul_div_cancel_right₀ _ hpos_rhs.ne']
            _ < 1 / ((2 : ℝ) ^ E_r) ^ (2 * n) := div_lt_div_of_pos_right hlt1 hpos_rhs
            _ = (((2 : ℝ) ^ E_r) ^ (2 * n))⁻¹ := one_div _
        exact hdet_N.trans_lt hmul_lt
      exact ellipsoid_volume_contradiction hA_pd (by positivity) (hz_ball.trans hP_sub) hdet_lt

/-! ### Polynomial-time complexity proof (`ComputableInPolyTime`) -/

private lemma computableInPolyTime_boolNot :
    ComputableInPolyTime (fun b : Bool => !b) encBool encBool :=
  (id'.ite' (const false) (const true)).of_enc_eq fun b => by cases b <;> rfl

private lemma computableInPolyTime_boolAnd {α : Type} {encIn : α ↪ List Bool}
    {f g : α → Bool} (hf : ComputableInPolyTime f encIn encBool)
    (hg : ComputableInPolyTime g encIn encBool) :
    ComputableInPolyTime (fun x => f x && g x) encIn encBool :=
  (hf.ite' hg (const false)).of_enc_eq fun x => by cases f x <;> rfl

private lemma computableInPolyTime_isZeroRow :
    ComputableInPolyTime isZeroRow encLinearInequality encBool := by
  unfold isZeroRow
  exact allWith (par := fun _ => ()) (list := LinearInequality.coeffs)
    (intBin_isZero.comp (snd encUnit encIntBin)) (const ()) (by fun_prop)

private lemma computableInPolyTime_hasZeroContradiction :
    ComputableInPolyTime hasZeroContradiction LPFeasibility.encSystem encBool := by
  unfold hasZeroContradiction
  refine anyWithInput (list := id) id' ?_
  have h1 : ComputableInPolyTime (fun p : List LinearInequality × LinearInequality => isZeroRow p.2)
      (encPair LPFeasibility.encSystem encLinearInequality) encBool :=
    computableInPolyTime_isZeroRow.comp (snd _ _)
  have h2 : ComputableInPolyTime
      (fun p : List LinearInequality × LinearInequality => decide (p.2.bound < 0))
      (encPair LPFeasibility.encSystem encLinearInequality) encBool :=
    intBin_lt' (by fun_prop) (const 0)
  exact computableInPolyTime_boolAnd h1 h2

private lemma computableInPolyTime_nonzeroRows :
    ComputableInPolyTime nonzeroRows LPFeasibility.encSystem LPFeasibility.encSystem := by
  unfold nonzeroRows
  exact filterWithInput (list := id) id'
    (computableInPolyTime_boolNot.comp (computableInPolyTime_isZeroRow.comp (snd _ _)))

private lemma computableInPolyTime_lpDim : ComputableInPolyTime lpDim encUnary encUnary := by
  unfold lpDim; fun_prop

private lemma computableInPolyTime_lpExpM : ComputableInPolyTime lpExpM encUnary encUnary := by
  unfold lpExpM; fun_prop

private lemma computableInPolyTime_lpExpEps : ComputableInPolyTime lpExpEps encUnary encUnary := by
  unfold lpExpEps; have := computableInPolyTime_lpExpM; fun_prop

private lemma computableInPolyTime_lpExpR : ComputableInPolyTime lpExpR encUnary encUnary := by
  unfold lpExpR; have := computableInPolyTime_lpExpM; fun_prop

private lemma computableInPolyTime_lpExpBall :
    ComputableInPolyTime lpExpBall encUnary encUnary := by
  unfold lpExpBall; have := computableInPolyTime_lpExpEps; fun_prop

private lemma computableInPolyTime_lpIters : ComputableInPolyTime lpIters encUnary encUnary := by
  unfold lpIters
  have := computableInPolyTime_lpDim
  have := computableInPolyTime_lpExpR
  have := computableInPolyTime_lpExpBall
  fun_prop

private lemma computableInPolyTime_lpHalfPrec :
    ComputableInPolyTime lpHalfPrec encUnary encUnary := by
  unfold lpHalfPrec; have := computableInPolyTime_lpIters; have := computableInPolyTime_lpDim
  fun_prop

private lemma computableInPolyTime_lpPrec : ComputableInPolyTime lpPrec encUnary encUnary := by
  unfold lpPrec; have := computableInPolyTime_lpHalfPrec; fun_prop

private lemma computableInPolyTime_lpSqrtShift :
    ComputableInPolyTime lpSqrtShift encUnary encUnary := by
  unfold lpSqrtShift
  have := computableInPolyTime_lpPrec
  have := computableInPolyTime_lpExpR
  have := computableInPolyTime_lpIters
  fun_prop

private lemma computableInPolyTime_ellipsoidParam :
    ComputableInPolyTime ellipsoidParam LPFeasibility.encSystem encEllipsoidParam := by
  have hL : ComputableInPolyTime (fun C => (LPFeasibility.encSystem C).length)
      LPFeasibility.encSystem encUnary := encoding_length LPFeasibility.encSystem
  have hn := computableInPolyTime_lpDim.comp hL
  have hq := computableInPolyTime_lpHalfPrec.comp hL
  have hp := computableInPolyTime_lpPrec.comp hL
  have hK := computableInPolyTime_lpSqrtShift.comp hL
  have hEeps := computableInPolyTime_lpExpEps.comp hL
  have hrows := computableInPolyTime_nonzeroRows
  have htwoP := intBin_pow' (const (2 : ℤ)) hp
  have htwoPEps := intBin_pow' (const (2 : ℤ)) (unary_sub' hp hEeps)
  have htwoQK := intBin_pow' (const (2 : ℤ)) (unary_add' hq hK)
  have htwo2K := intBin_toNat.comp (intBin_pow' (const (2 : ℤ)) (unary_mul' (const 2) hK))
  exact hrows.prod (hn.prod (htwoP.prod (htwoPEps.prod (htwoQK.prod htwo2K))))

private lemma computableInPolyTime_ellipsoidInit :
    ComputableInPolyTime ellipsoidInit LPFeasibility.encSystem encEllipsoidState := by
  have hL : ComputableInPolyTime (fun C => (LPFeasibility.encSystem C).length)
      LPFeasibility.encSystem encUnary := encoding_length LPFeasibility.encSystem
  have hn := computableInPolyTime_lpDim.comp hL
  have hp := computableInPolyTime_lpPrec.comp hL
  have hER := computableInPolyTime_lpExpR.comp hL
  have hdiag := intBin_pow' (const (2 : ℤ)) (unary_add' hp (unary_mul' (const 2) hER))
  have hctr := ComputableInPolyTime.replicate (encA := encIntBin) hn
    (const (encOut := encIntBin) (0 : ℤ))
  have hmat : ComputableInPolyTime
      (fun C => tabulateTable (lpDim (LPFeasibility.encSystem C).length)
        (lpDim (LPFeasibility.encSystem C).length)
        fun i j => if decide (i = j) then
          (2 : ℤ) ^ (lpPrec (LPFeasibility.encSystem C).length +
            2 * lpExpR (LPFeasibility.encSystem C).length)
        else 0)
      LPFeasibility.encSystem encIntTable := by
    refine computableInPolyTime_tabulateTable hn hn ?_
    have heq := unary_eq'
      ((snd LPFeasibility.encSystem encUnary).comp
        (fst (encPair LPFeasibility.encSystem encUnary) encUnary))
      (snd (encPair LPFeasibility.encSystem encUnary) encUnary)
    have hdiag' := hdiag.comp
      ((fst LPFeasibility.encSystem encUnary).comp
        (fst (encPair LPFeasibility.encSystem encUnary) encUnary))
    exact heq.ite' hdiag' (const (0 : ℤ))
  exact (const false).prod (hctr.prod hmat)

private lemma computableInPolyTime_ellipsoidStep :
    ComputableInPolyTime (fun p : EllipsoidParam × EllipsoidState => ellipsoidStep p.1 p.2)
      (encPair encEllipsoidParam encEllipsoidState) encEllipsoidState := by
  let E := encPair encEllipsoidParam encEllipsoidState
  have hpar : ComputableInPolyTime (fun x : EllipsoidParam × EllipsoidState => x.1)
      E encEllipsoidParam := fst _ _
  have hst : ComputableInPolyTime (fun x : EllipsoidParam × EllipsoidState => x.2)
      E encEllipsoidState := snd _ _
  have hrows : ComputableInPolyTime (fun x : EllipsoidParam × EllipsoidState => x.1.1)
      E LPFeasibility.encSystem := (fst _ _).comp hpar
  have hn : ComputableInPolyTime (fun x : EllipsoidParam × EllipsoidState => x.1.2.1)
      E encUnary := (fst _ _).comp ((snd _ _).comp hpar)
  have htwoP : ComputableInPolyTime (fun x : EllipsoidParam × EllipsoidState => x.1.2.2.1)
      E encIntBin := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp hpar))
  have htwoPEps : ComputableInPolyTime (fun x : EllipsoidParam × EllipsoidState => x.1.2.2.2.1)
      E encIntBin := (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp hpar)))
  have htwoQK : ComputableInPolyTime (fun x : EllipsoidParam × EllipsoidState => x.1.2.2.2.2.1)
      E encIntBin :=
    (fst _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp hpar))))
  have htwo2K : ComputableInPolyTime (fun x : EllipsoidParam × EllipsoidState => x.1.2.2.2.2.2)
      E encNat :=
    (snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp ((snd _ _).comp hpar))))
  have hfound : ComputableInPolyTime (fun x : EllipsoidParam × EllipsoidState => x.2.1)
      E encBool := (fst _ _).comp hst
  have hst2 : ComputableInPolyTime (fun x : EllipsoidParam × EllipsoidState => x.2.2)
      E (encPair (encList encIntBin) encIntTable) := (snd _ _).comp hst
  have hctr : ComputableInPolyTime (fun x : EllipsoidParam × EllipsoidState => x.2.2.1)
      E (encList encIntBin) := (fst _ _).comp hst2
  have hmat : ComputableInPolyTime (fun x : EllipsoidParam × EllipsoidState => x.2.2.2)
      E encIntTable := (snd _ _).comp hst2
  have hviol : ComputableInPolyTime (fun x : EllipsoidParam × EllipsoidState =>
      x.1.1.find? fun c => decide (x.1.2.2.1 * c.bound + x.1.2.2.2.1 <
        ListMatrix.dotProduct x.1.2.1 c.coeffs x.2.2.1))
      E (encOption encLinearInequality) := by
    refine findWithInput (list := fun x : EllipsoidParam × EllipsoidState => x.1.1) hrows ?_
    have hdot : ComputableInPolyTime
        (fun p : (EllipsoidParam × EllipsoidState) × LinearInequality =>
          ListMatrix.dotProduct p.1.1.2.1 p.2.coeffs p.1.2.2.1)
        (encPair E encLinearInequality) encIntBin :=
      listDotProduct.comp ((hn.comp (fst _ _)).prod
        (((by fun_prop : ComputableInPolyTime LinearInequality.coeffs
            encLinearInequality (encList encIntBin)).comp (snd _ _)).prod (hctr.comp (fst _ _))))
    have hbd : ComputableInPolyTime
        (fun p : (EllipsoidParam × EllipsoidState) × LinearInequality => p.2.bound)
        (encPair E encLinearInequality) encIntBin :=
      (by fun_prop : ComputableInPolyTime LinearInequality.bound
        encLinearInequality encIntBin).comp (snd _ _)
    exact intBin_lt' (intBin_add' (intBin_mul' (htwoP.comp (fst _ _)) hbd)
      (htwoPEps.comp (fst _ _))) hdot
  have hc_row := optionGetDWithInput hviol (const (⟨[], 0⟩ : LinearInequality))
  have hcoeffs :=
    (by fun_prop : ComputableInPolyTime LinearInequality.coeffs
      encLinearInequality (encList encIntBin)).comp hc_row
  have hv : ComputableInPolyTime (fun x : EllipsoidParam × EllipsoidState =>
      (List.range x.1.2.1).map fun i =>
        ListMatrix.dotProduct x.1.2.1 (x.2.2.2.getD i [])
          (((x.1.1.find? fun c => decide (x.1.2.2.1 * c.bound + x.1.2.2.2.1 <
            ListMatrix.dotProduct x.1.2.1 c.coeffs x.2.2.1)).getD ⟨[], 0⟩).coeffs))
      E (encList encIntBin) := by
    refine mapWithInput (list := fun x : EllipsoidParam × EllipsoidState => List.range x.1.2.1)
      (range.comp hn) ?_
    have hrowi : ComputableInPolyTime
        (fun p : (EllipsoidParam × EllipsoidState) × ℕ => p.1.2.2.2.getD p.2 [])
        (encPair E encUnary) (encList encIntBin) :=
      (listGetD (encA := encList encIntBin) []).comp ((hmat.comp (fst _ _)).prod (snd _ _))
    exact listDotProduct.comp ((hn.comp (fst _ _)).prod (hrowi.prod (hcoeffs.comp (fst _ _))))
  have hs := listDotProduct.comp (hn.prod (hcoeffs.prod hv))
  have hrSq := binary_sqrt' (binary_mul' htwo2K (intBin_toNat.comp hs))
  have hnZ := intBin_natCast_unary.comp hn
  have hdenC := intBin_mul' (intBin_add' hnZ (const (1 : ℤ))) (intBin_natCast.comp hrSq)
  have hctr' : ComputableInPolyTime (fun x : EllipsoidParam × EllipsoidState =>
      let c := (x.1.1.find? fun c => decide (x.1.2.2.1 * c.bound + x.1.2.2.2.1 <
        ListMatrix.dotProduct x.1.2.1 c.coeffs x.2.2.1)).getD ⟨[], 0⟩
      let v := (List.range x.1.2.1).map fun i =>
        ListMatrix.dotProduct x.1.2.1 (x.2.2.2.getD i []) c.coeffs
      let s := ListMatrix.dotProduct x.1.2.1 c.coeffs v
      let rSq := Nat.sqrt (x.1.2.2.2.2.2 * s.toNat)
      let denC := ((x.1.2.1 : ℤ) + 1) * (rSq : ℤ)
      (List.range x.1.2.1).map fun i => x.2.2.1.getD i 0 - (x.1.2.2.2.2.1 * v.getD i 0) / denC)
      E (encList encIntBin) := by
    refine mapWithInput (list := fun x : EllipsoidParam × EllipsoidState => List.range x.1.2.1)
      (range.comp hn) ?_
    have hci := (listGetD (encA := encIntBin) 0).comp ((hctr.comp (fst _ _)).prod (snd _ _))
    have hvi := (listGetD (encA := encIntBin) 0).comp ((hv.comp (fst _ _)).prod (snd _ _))
    exact intBin_sub' hci
      (intBin_div' (intBin_mul' (htwoQK.comp (fst _ _)) hvi) (hdenC.comp (fst _ _)))
  have hdenQ :=
    intBin_mul'
      (intBin_mul' (intBin_mul' (const (16 : ℤ)) (intBin_sub' (intBin_mul' hnZ hnZ) (const 1)))
        (intBin_add' hnZ (const 1)))
      hs
  have hmat' : ComputableInPolyTime (fun x : EllipsoidParam × EllipsoidState =>
      let c := (x.1.1.find? fun c => decide (x.1.2.2.1 * c.bound + x.1.2.2.2.1 <
        ListMatrix.dotProduct x.1.2.1 c.coeffs x.2.2.1)).getD ⟨[], 0⟩
      let v := (List.range x.1.2.1).map fun i =>
        ListMatrix.dotProduct x.1.2.1 (x.2.2.2.getD i []) c.coeffs
      let s := ListMatrix.dotProduct x.1.2.1 c.coeffs v
      let nZ := (x.1.2.1 : ℤ)
      let denQ := 16 * (nZ * nZ - 1) * (nZ + 1) * s
      tabulateTable x.1.2.1 x.1.2.1 fun i j =>
        ((16 * nZ * nZ + 1) *
          ((nZ + 1) * s * rowEntry x.2.2.2 i j - 2 * v.getD i 0 * v.getD j 0)) / denQ +
          if decide (i = j) then 2 * nZ else 0)
      E encIntTable := by
    refine computableInPolyTime_tabulateTable hn hn ?_
    have hctx : ComputableInPolyTime
        (fun p : TableIndex (EllipsoidParam × EllipsoidState) => p.ctx)
        (encPair (encPair E encUnary) encUnary) E := (fst _ _).comp (fst _ _)
    have hrowIdx : ComputableInPolyTime
        (fun p : TableIndex (EllipsoidParam × EllipsoidState) => p.row)
        (encPair (encPair E encUnary) encUnary) encUnary := (snd _ _).comp (fst _ _)
    have hcolIdx : ComputableInPolyTime
        (fun p : TableIndex (EllipsoidParam × EllipsoidState) => p.col)
        (encPair (encPair E encUnary) encUnary) encUnary := snd _ _
    have hnZ' := hnZ.comp hctx
    have hs' := hs.comp hctx
    have hdenQ' := hdenQ.comp hctx
    have hQij := computableInPolyTime_rowEntry (hmat.comp hctx) hrowIdx hcolIdx
    have hvi := (listGetD (encA := encIntBin) 0).comp ((hv.comp hctx).prod hrowIdx)
    have hvj := (listGetD (encA := encIntBin) 0).comp ((hv.comp hctx).prod hcolIdx)
    have hc1 := intBin_add' (intBin_mul' (intBin_mul' (const (16 : ℤ)) hnZ') hnZ') (const 1)
    have ht1 := intBin_mul' (intBin_mul' (intBin_add' hnZ' (const 1)) hs') hQij
    have ht2 := intBin_mul' (intBin_mul' (const (2 : ℤ)) hvi) hvj
    have hquot := intBin_div' (intBin_mul' hc1 (intBin_sub' ht1 ht2)) hdenQ'
    have hdiag := (unary_eq' hrowIdx hcolIdx).ite' (intBin_mul' (const (2 : ℤ)) hnZ') (const 0)
    exact intBin_add' hquot hdiag
  have hinner := (computableInPolyTime_boolNot.comp (intBin_lt' (const (0 : ℤ)) hs)).ite' hst
    ((const false).prod (hctr'.prod hmat'))
  have hmid := (computableInPolyTime_boolNot.comp (optionIsSome hviol)).ite'
    ((const true).prod (hctr.prod hmat)) hinner
  exact hfound.ite' hst hmid

private lemma abs_int_le_two_pow_of_real {z : ℤ} {E : ℕ}
    (h : |(z : ℝ)| ≤ (2 : ℝ) ^ E) : |z| ≤ ((2 ^ E : ℕ) : ℤ) := by
  have h' : ((|z| : ℤ) : ℝ) ≤ (((2 ^ E : ℕ) : ℤ) : ℝ) := by
    simpa [Int.cast_abs, Nat.cast_pow] using h
  exact Int.cast_le.1 h'

private lemma length_encEllipsoidState_bound_aux (n p E_R N k : ℕ) (st : EllipsoidState)
    (hk : k ≤ N) (hctr_len : st.2.1.length = n) (hmat_shape : IsTableShape n n st.2.2)
    (hctr_bd : ∀ i : Fin n, |vecOfList n p st.2.1 i| ≤ (k : ℝ) * (2 + (2 : ℝ) ^ (E_R + 3 * N)))
    (hA_pd : (matOfTable n p st.2.2).PosDef)
    (hA_hi : ∀ v : Fin n → ℝ,
      v ⬝ᵥ (matOfTable n p st.2.2 *ᵥ v) ≤ (((2 : ℝ) ^ E_R) ^ 2 * (5 : ℝ) ^ k) * (v ⬝ᵥ v)) :
    let B_bits := p + 2 * E_R + 4 * N + 6
    (encEllipsoidState st).length ≤
      3 + (2 * (n * (2 * B_bits + 1)) + 1) + n * (2 * (n * (2 * B_bits + 1)) + 1) := by
  intro B_bits
  have h2p_pos : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have hctr_elem : ∀ z ∈ st.2.1, (encIntBin z).length ≤ B_bits := by
    intro z hz
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hz
    have hidx_n : idx < n := by rw [← hctr_len]; exact hidx
    have hz_eq : (st.2.1[idx] : ℝ) = (2 : ℝ) ^ p * vecOfList n p st.2.1 ⟨idx, hidx_n⟩ := by
      simp only [vecOfList, List.getD_eq_getElem _ _ hidx]; field_simp [h2p_pos.ne']
    have hE_le : (p + E_R + 4 * N + 2) + 2 ≤ B_bits := by dsimp only [B_bits]; omega
    have habsR : |(st.2.1[idx] : ℝ)| ≤ (2 : ℝ) ^ (p + E_R + 4 * N + 2) := by
      rw [hz_eq, abs_mul, abs_of_pos h2p_pos]
      have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast hk.trans Nat.lt_two_pow_self.le
      have hterm : 2 + (2 : ℝ) ^ (E_R + 3 * N) ≤ (2 : ℝ) ^ (E_R + 3 * N + 2) := by
        have h1 : (2 : ℝ) ≤ (2 : ℝ) ^ (E_R + 3 * N + 1) :=
          (pow_one (2 : ℝ)).symm.le.trans (pow_le_pow_right₀ (by norm_num) (by omega))
        have h2 : (2 : ℝ) ^ (E_R + 3 * N) ≤ (2 : ℝ) ^ (E_R + 3 * N + 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        rw [pow_succ (2 : ℝ), mul_two]; linarith
      calc (2 : ℝ) ^ p * |vecOfList n p st.2.1 ⟨idx, hidx_n⟩|
          ≤ (2 : ℝ) ^ p * ((k : ℝ) * (2 + (2 : ℝ) ^ (E_R + 3 * N))) :=
            mul_le_mul_of_nonneg_left (hctr_bd ⟨idx, hidx_n⟩) h2p_pos.le
        _ ≤ (2 : ℝ) ^ p * ((2 : ℝ) ^ N * (2 : ℝ) ^ (E_R + 3 * N + 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hk_le hterm (by positivity) (by positivity))
              h2p_pos.le
        _ = (2 : ℝ) ^ (p + E_R + 4 * N + 2) := by rw [← pow_add, ← pow_add]; congr 1; omega
    exact (length_encIntBin_le_of_abs (abs_int_le_two_pow_of_real habsR)).trans hE_le
  have hmat_elem : ∀ row ∈ st.2.2, ∀ z ∈ row, (encIntBin z).length ≤ B_bits := by
    intro row hrow z hz
    obtain ⟨i, j, hi, hj, hget⟩ := exists_rowEntry_eq_of_mem hrow hz
    have hi_n : i < n := by rw [← hmat_shape.1]; exact hi
    have hj_n : j < n := by rw [← hmat_shape.2 row hrow]; exact hj
    have hent := abs_entry_le_of_quadForm_le hA_pd (by positivity) hA_hi ⟨i, hi_n⟩ ⟨j, hj_n⟩
    have hz_eq : (z : ℝ) = (2 : ℝ) ^ p * matOfTable n p st.2.2 ⟨i, hi_n⟩ ⟨j, hj_n⟩ := by
      rw [← hget]; simp only [matOfTable, of_apply]; field_simp [h2p_pos.ne']
    have hE_le : (p + 2 * E_R + 3 * N) + 2 ≤ B_bits := by dsimp only [B_bits]; omega
    have habsR : |(z : ℝ)| ≤ (2 : ℝ) ^ (p + 2 * E_R + 3 * N) := by
      rw [hz_eq, abs_mul, abs_of_pos h2p_pos]
      have h5k : (5 : ℝ) ^ k ≤ (2 : ℝ) ^ (3 * N) := by
        calc (5 : ℝ) ^ k ≤ (8 : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
          _ = (2 : ℝ) ^ (3 * k) := by rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]
          _ ≤ (2 : ℝ) ^ (3 * N) := pow_le_pow_right₀ (by norm_num) (by omega)
      calc (2 : ℝ) ^ p * |matOfTable n p st.2.2 ⟨i, hi_n⟩ ⟨j, hj_n⟩|
          ≤ (2 : ℝ) ^ p * (((2 : ℝ) ^ E_R) ^ 2 * (5 : ℝ) ^ k) :=
            mul_le_mul_of_nonneg_left hent h2p_pos.le
        _ ≤ (2 : ℝ) ^ p * ((2 : ℝ) ^ (2 * E_R) * (2 : ℝ) ^ (3 * N)) := by
            rw [← pow_mul, mul_comm E_R 2]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h5k (by positivity))
              h2p_pos.le
        _ = (2 : ℝ) ^ (p + 2 * E_R + 3 * N) := by rw [← pow_add, ← pow_add]; congr 1; omega
    exact (length_encIntBin_le_of_abs (abs_int_le_two_pow_of_real habsR)).trans hE_le
  have hlen_ctr : (encList encIntBin st.2.1).length ≤ n * (2 * B_bits + 1) := by
    rw [← hctr_len]; exact length_encList_le encIntBin st.2.1 hctr_elem
  have hlen_mat : (encIntTable st.2.2).length ≤ n * (2 * (n * (2 * B_bits + 1)) + 1) := by
    have hrow_le : ∀ row ∈ st.2.2, (encList encIntBin row).length ≤ n * (2 * B_bits + 1) := by
      intro row hrow
      rw [← hmat_shape.2 row hrow]
      exact length_encList_le encIntBin row (hmat_elem row hrow)
    calc (encIntTable st.2.2).length
        ≤ st.2.2.length * (2 * (n * (2 * B_bits + 1)) + 1) :=
          length_encList_le (encList encIntBin) st.2.2 hrow_le
      _ = n * (2 * (n * (2 * B_bits + 1)) + 1) := by rw [hmat_shape.1]
  simp only [encEllipsoidState, encPair_apply, List.length_append, length_frame, encBool_apply,
    List.length_singleton]
  omega

private lemma length_encEllipsoidState_bound (C : List LinearInequality) (k : ℕ)
    (st : EllipsoidState) (hk : k ≤ lpIters (LPFeasibility.encSystem C).length)
    (hinv : EllipsoidInv C k st) :
    let L := (LPFeasibility.encSystem C).length
    let n := lpDim L
    let B_bits := lpPrec L + 2 * lpExpR L + 4 * lpIters L + 6
    (encEllipsoidState st).length ≤
      3 + (2 * (n * (2 * B_bits + 1)) + 1) +
        n * (2 * (n * (2 * B_bits + 1)) + 1) := by
  rcases hinv with ⟨hctr_len, hmat_shape, hctr_bd, hA_pd, -, -, hA_hi, -, -⟩
  exact length_encEllipsoidState_bound_aux _ _ _ _ k st hk hctr_len hmat_shape hctr_bd hA_pd hA_hi

/-- `lpFeasible` is computable in deterministic polynomial time on a multi-tape Turing machine. -/
theorem lpFeasible_computableInPolyTime :
    ComputableInPolyTime lpFeasible LPFeasibility.encSystem encBool := by
  have hL : ComputableInPolyTime (fun C => (LPFeasibility.encSystem C).length)
      LPFeasibility.encSystem encUnary := encoding_length LPFeasibility.encSystem
  have hcount : ComputableInPolyTime (fun C => lpIters (LPFeasibility.encSystem C).length)
      LPFeasibility.encSystem encUnary := computableInPolyTime_lpIters.comp hL
  let size : List LinearInequality → ℕ := fun C =>
    let L := (LPFeasibility.encSystem C).length
    let n := lpDim L
    let B_bits := lpPrec L + 2 * lpExpR L + 4 * lpIters L + 6
    3 + (2 * (n * (2 * B_bits + 1)) + 1) + n * (2 * (n * (2 * B_bits + 1)) + 1)
  have hsize : PolyBounded (fun C => (LPFeasibility.encSystem C).length) size := by
    dsimp only [size, lpDim, lpPrec, lpHalfPrec, lpIters, lpExpR, lpExpBall, lpExpEps, lpExpM]
    growth_poly
  have hloop : ComputableInPolyTime
      (fun C => (ellipsoidStep (ellipsoidParam C))^[lpIters (LPFeasibility.encSystem C).length]
        (ellipsoidInit C))
      LPFeasibility.encSystem encEllipsoidState :=
    (iterateWith_spec computableInPolyTime_ellipsoidParam hcount computableInPolyTime_ellipsoidInit
      computableInPolyTime_ellipsoidStep EllipsoidInv ellipsoidInv_base ellipsoidInv_step
      hsize length_encEllipsoidState_bound).1
  unfold lpFeasible
  exact computableInPolyTime_hasZeroContradiction.ite' (const false)
    ((fst _ _).comp hloop)

/-- **Rational linear programming feasibility is in `P`** (Khachiyan's ellipsoid theorem). -/
theorem LPFeasibility_mem_P :
    LPFeasibility ∈ Cslib.Complexity.P LPFeasibility.encSystem :=
  ⟨lpFeasible, lpFeasible_computableInPolyTime, fun C => (lpFeasible_iff C).symm⟩

end

end Papers.lipics_icalp_2021_37
