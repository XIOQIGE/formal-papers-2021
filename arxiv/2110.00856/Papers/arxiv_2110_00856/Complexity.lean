module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Wodraszka, Tucker Carrington Jr.,
   "Efficiently transforming from values of a function on a sparse grid to basis coefficients",
   arXiv:2110.00856v1, https://arxiv.org/abs/2110.00856v1. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_2110_00856.SequentialTransform

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Operation Counts, Separate-Grids Cost Comparison, and Intended-Domain Witness

This module formalizes Section 3.1 (Eq. (10)), Section 3.2 (Eqs. (24)–(25)),
and Section 3.3 (Eqs. (27)–(28)) of Wodraszka and Carrington Jr.
(`arXiv:2110.00856v1`, `sga.tex`), together with an end-to-end
2-dimensional concrete witness on `ℚ`:

- Exact cardinality `card_sparseGridSet : (sparseGridSet D b).card = Nat.choose (D + b) D`
  (`N_sparse`, Eq. (10)).
- Exact per-stage and total scalar multiplication count of `zapplSeqTransform` via nested
  simplicial sums (Eqs. (24)–(25)):
  `totalZAPPLMultCount D b = D * Nat.choose (D + b + 1) (D + 1)` and
  `(totalZAPPLMultCount D b : ℚ) = (D : ℚ) * ((b : ℚ) / (D + 1) + 1) * (sparseGridCard D b : ℚ)`.
- Separate-grids operation counts `sepGridMultCount`, `sepGridCostOrth`, and
  `sepGridCostNonOrth` (Eqs. (27)–(28)), exact closed forms at `n = 0, 1`
  and `b = 0, 1`, and benchmark comparisons for `b = 4`.
- End-to-end 2-D quadratic interpolation witness (`D = 2, b = 2`) constructing a ZAPPL basis from
  monomials `{1, x, x^2}` at nodes `{0, 1, 2}` and verifying `zapplSeqTransform` and operation
  counts.

## Main declarations

- `sparseGridCard`, `card_sparseGridSet`.
- `stageMultCount`, `totalZAPPLMultCount`, `nestedSumMultCount`,
  `nestedSumMultCount_eq_choose`, `stageMultCount_eq_choose`,
  `stageMultCount_eq_nestedSum`, `totalZAPPLMultCount_eq_choose`,
  `totalZAPPLMultCount_mul_succ_eq`, `totalZAPPLMultCount_rat_eq`.
- `sepGridMultCount`, `sepGridCostOrth`, `sepGridCostNonOrth`,
  `sepGridMultCount_zero`, `sepGridMultCount_one`, `sepGridMultCount_b_zero`,
  `sepGridMultCount_b_one`, `benchmark_b_four_dim_two`, `benchmark_b_four_dim_three`.
- `witnessMonoBasis`, `witnessNodes`, `witnessZAPPLBasis`,
  `witnessZAPPLBasis_isZAPPL`, `witness_zapplSeqTransform_interp`.

## Source correspondence

- `sga.tex`, Section 3.1 (Eq. (10)), Section 3.2 (Eqs. (24)–(25)), and Section 3.3
  (Eqs. (27)–(28), Figs. 1–3).
-/

@[expose] public section

namespace Papers.arxiv_2110_00856

open scoped BigOperators

/-! ### 1. Cardinality of the Simplicial Sparse Grid -/

/-- The sparse-grid cardinality `N_sparse = (D + b).choose D` (Eq. (10)). -/
def sparseGridCard (D b : ℕ) : ℕ :=
  Nat.choose (D + b) D

private theorem sum_range_choose_add (D b : ℕ) :
    ∑ m ∈ Finset.range (b + 1), Nat.choose (D + m) D = Nat.choose (D + b + 1) (D + 1) := by
  induction b with
  | zero => simp
  | succ b ih =>
    have hidx : D + (b + 1) + 1 = (D + b + 1) + 1 := by omega
    rw [Finset.sum_range_succ, ih, hidx, add_comm]
    symm
    exact Nat.choose_succ_succ (D + b + 1) D

private theorem sum_range_linear_choose_add (D b : ℕ) :
    ∑ m ∈ Finset.range (b + 1), (b - m + 1) * Nat.choose (D + m) D =
      Nat.choose (D + b + 2) (D + 2) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ m ∈ Finset.range (b + 1), (b + 1 - m + 1) * Nat.choose (D + m) D =
        (∑ m ∈ Finset.range (b + 1), (b - m + 1) * Nat.choose (D + m) D) +
          ∑ m ∈ Finset.range (b + 1), Nat.choose (D + m) D := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmb : m ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hsub : b + 1 - m + 1 = (b - m + 1) + 1 := by omega
      rw [hsub]
      ring
    rw [hsplit, ih, sum_range_choose_add]
    have hlast : (b + 1 - (b + 1) + 1) * Nat.choose (D + (b + 1)) D =
        Nat.choose (D + (b + 1)) D := by simp
    rw [hlast, add_assoc]
    have hsum1 : (D + b + 1).choose (D + 1) + (D + (b + 1)).choose D =
        (D + b + 2).choose (D + 1) := by
      have hidx : D + (b + 1) = D + b + 1 := by omega
      rw [hidx, add_comm]
      exact (Nat.choose_succ_succ (D + b + 1) D).symm
    rw [hsum1]
    have h2 : D + (b + 1) + 2 = (D + b + 2) + 1 := by omega
    rw [h2, add_comm]
    symm
    exact Nat.choose_succ_succ (D + b + 2) (D + 1)

private def headFiberEquiv (D b m : ℕ) (hm : m ≤ b) :
    {idx : Fin (D + 1) → Fin (b + 1) // idx ∈ sparseGridSet (D + 1) b ∧ (idx 0 : ℕ) = m} ≃
      sparseGridSet D (b - m) where
  toFun idx :=
    ⟨fun k : Fin D ↦ ⟨(idx.1 k.succ : ℕ), by
        have hsum := (mem_sparseGridSet_iff idx.1).mp idx.2.1
        rw [Fin.sum_univ_succ, idx.2.2] at hsum
        have hk : (idx.1 k.succ : ℕ) ≤ ∑ j : Fin D, (idx.1 j.succ : ℕ) :=
          Finset.single_le_sum (f := fun j : Fin D ↦ (idx.1 j.succ : ℕ))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
        omega⟩,
      by
        rw [mem_sparseGridSet_iff]
        have hsum := (mem_sparseGridSet_iff idx.1).mp idx.2.1
        rw [Fin.sum_univ_succ, idx.2.2] at hsum
        have hval : (∑ k : Fin D, (⟨(idx.1 k.succ : ℕ), by
            have hk : (idx.1 k.succ : ℕ) ≤ ∑ j : Fin D, (idx.1 j.succ : ℕ) :=
              Finset.single_le_sum (f := fun j : Fin D ↦ (idx.1 j.succ : ℕ))
                (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
            omega⟩ : Fin (b - m + 1)).val) = ∑ k : Fin D, (idx.1 k.succ : ℕ) := rfl
        rw [hval]
        omega⟩
  invFun tail :=
    ⟨Fin.cons ⟨m, Nat.lt_succ_of_le hm⟩ fun k : Fin D ↦
        ⟨(tail.1 k : ℕ), by
          have hk := (tail.1 k).2
          omega⟩,
      ⟨by
        rw [mem_sparseGridSet_iff, Fin.sum_univ_succ]
        have hsum := (mem_sparseGridSet_iff tail.1).mp tail.2
        simp only [Fin.cons_zero, Fin.cons_succ]
        omega,
       by simp⟩⟩
  left_inv idx := by
    ext k
    refine Fin.cases ?_ ?_ k
    · simp only [Fin.cons_zero]
      exact idx.2.2.symm
    · intro k'
      rfl
  right_inv tail := by
    ext k
    rfl

private theorem sum_sparseGridSet_fiber {D b : ℕ} (f : (Fin (D + 1) → Fin (b + 1)) → ℕ) :
    ∑ idx ∈ sparseGridSet (D + 1) b, f idx =
      ∑ m ∈ (Finset.range (b + 1)).attach,
        ∑ tail : sparseGridSet D (b - m.1),
          f (Fin.cons ⟨m.1, Nat.lt_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp m.2))⟩
            fun k : Fin D ↦ ⟨(tail.1 k : ℕ), by have hk := (tail.1 k).2; omega⟩) := by
  have hpart :
      ∑ idx ∈ sparseGridSet (D + 1) b, f idx =
        ∑ m ∈ Finset.range (b + 1),
          ∑ idx ∈ (sparseGridSet (D + 1) b).filter (fun i ↦ (i 0 : ℕ) = m), f idx :=
    (Finset.sum_fiberwise_of_maps_to
      (g := fun idx : Fin (D + 1) → Fin (b + 1) ↦ (idx 0 : ℕ))
      (t := Finset.range (b + 1))
      (fun idx _ ↦ Finset.mem_range.mpr (idx 0).2) f).symm
  rw [hpart, ← Finset.sum_attach (Finset.range (b + 1))]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hmb : m.1 ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp m.2)
  rw [← Finset.sum_coe_sort ((sparseGridSet (D + 1) b).filter (fun i ↦ (i 0 : ℕ) = m.1))]
  let e : {idx : Fin (D + 1) → Fin (b + 1) //
      idx ∈ (sparseGridSet (D + 1) b).filter (fun i ↦ (i 0 : ℕ) = m.1)} ≃
      sparseGridSet D (b - m.1) :=
    (Equiv.subtypeEquivRight fun idx ↦ Finset.mem_filter).trans (headFiberEquiv D b m.1 hmb)
  rw [← Equiv.sum_comp e.symm (fun i ↦ f i.1)]
  refine Finset.sum_congr rfl fun tail _ ↦ ?_
  congr 1

/-- **Sparse-grid cardinality formula (Eq. (10))**: the number of points (and basis functions) in
`sparseGridSet D b` is `N_sparse = (D + b).choose D`. -/
theorem card_sparseGridSet (D b : ℕ) :
    (sparseGridSet D b).card = Nat.choose (D + b) D := by
  induction D generalizing b with
  | zero =>
    have huniv : sparseGridSet 0 b = Finset.univ := by
      ext idx
      simp only [mem_sparseGridSet_iff, Finset.mem_univ, iff_true]
      simp
    rw [huniv, Finset.card_univ, Fintype.card_unique]
    simp
  | succ D ih =>
    have hsum := sum_sparseGridSet_fiber (D := D) (b := b) (fun _ ↦ 1)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_one,
      ih] at hsum
    rw [hsum, Finset.sum_attach (Finset.range (b + 1)) (fun m ↦ Nat.choose (D + (b - m)) D)]
    have href : ∑ m ∈ Finset.range (b + 1), Nat.choose (D + (b - m)) D =
        ∑ m ∈ Finset.range (b + 1), Nat.choose (D + m) D := by
      rw [← Finset.sum_range_reflect (fun m ↦ Nat.choose (D + m) D) (b + 1)]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmb : m ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      congr 1
    rw [href, sum_range_choose_add]
    congr 1
    omega

/-! ### 2. Exact Operation Count of the ZAPPL Sequential Transform -/

/-- Exact scalar multiplication count in stage `k : Fin D` of `zapplSeqTransform`, summing
`a_k^{(max)} + 1 = idx_k + 1` over all `idx ∈ sparseGridSet D b` (Eq. (24)). -/
def stageMultCount (D b : ℕ) (k : Fin D) : ℕ :=
  ∑ idx ∈ sparseGridSet D b, ((idx k : ℕ) + 1)

/-- Total scalar multiplication count `N_mult` across all `D` stages of `zapplSeqTransform`
(Eq. (25)). -/
def totalZAPPLMultCount (D b : ℕ) : ℕ :=
  ∑ k : Fin D, stageMultCount D b k

/-- The nested simplicial sum from Eq. (24) for dimension `D ≥ 1`:
`nestedSumMultCount (d + 1) b` evaluates the `(d + 1)`-fold nested sum
`∑_{a_{d+1}=0}^b ... ∑_{i_1=0}^{a_2} (i_1 + 1)`. -/
def nestedSumMultCount : ℕ → ℕ → ℕ
  | 0, _ => 1
  | 1, b => ∑ i ∈ Finset.range (b + 1), (i + 1)
  | d + 2, b => ∑ a ∈ Finset.range (b + 1), nestedSumMultCount (d + 1) a

/-- Evaluation of the nested simplicial sum (Eq. (24)):
`nestedSumMultCount (d + 1) b = (d + 1 + b + 1).choose (d + 2)`. -/
theorem nestedSumMultCount_eq_choose (d b : ℕ) :
    nestedSumMultCount (d + 1) b = Nat.choose (d + 1 + b + 1) (d + 2) := by
  induction d generalizing b with
  | zero =>
    have h1 : nestedSumMultCount 1 b =
        ∑ m ∈ Finset.range (b + 1), (b - m + 1) * Nat.choose (0 + m) 0 := by
      rw [nestedSumMultCount, ← Finset.sum_range_reflect (fun i ↦ i + 1) (b + 1)]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmb : m ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      simp only [Nat.zero_add, Nat.choose_zero_right, mul_one]
      omega
    rw [h1, sum_range_linear_choose_add]
    congr 1
    omega
  | succ d ih =>
    rw [nestedSumMultCount]
    simp only [ih]
    have h1 : ∑ a ∈ Finset.range (b + 1), Nat.choose (d + 1 + a + 1) (d + 2) =
        ∑ a ∈ Finset.range (b + 1), Nat.choose ((d + 2) + a) (d + 2) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      congr 1
      omega
    rw [h1, sum_range_choose_add]

/-- Every stage `k : Fin D` of `zapplSeqTransform` requires `(D + b + 1).choose (D + 1)`
scalar multiplications. -/
theorem stageMultCount_eq_choose (D b : ℕ) (k : Fin D) :
    stageMultCount D b k = Nat.choose (D + b + 1) (D + 1) := by
  induction D generalizing b with
  | zero => exact Fin.elim0 k
  | succ D ih =>
    refine Fin.cases ?_ ?_ k
    · rw [stageMultCount, sum_sparseGridSet_fiber]
      simp only [Fin.cons_zero, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
        card_sparseGridSet, smul_eq_mul]
      rw [Finset.sum_attach (Finset.range (b + 1)) (fun m ↦ Nat.choose (D + (b - m)) D * (m + 1))]
      have href : ∑ m ∈ Finset.range (b + 1), Nat.choose (D + (b - m)) D * (m + 1) =
          ∑ m ∈ Finset.range (b + 1), (b - m + 1) * Nat.choose (D + m) D := by
        rw [← Finset.sum_range_reflect (fun m ↦ (b - m + 1) * Nat.choose (D + m) D) (b + 1)]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmb : m ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hsub : b + 1 - 1 - m = b - m := by omega
        have hsub2 : b - (b - m) = m := by omega
        rw [hsub, hsub2, mul_comm]
      rw [href, sum_range_linear_choose_add]
      congr 1
      omega
    · intro k'
      rw [stageMultCount, sum_sparseGridSet_fiber]
      have hinner : ∀ m ∈ (Finset.range (b + 1)).attach,
          (∑ tail : sparseGridSet D (b - m.1), ((tail.1 k' : ℕ) + 1)) =
            Nat.choose (D + (b - m.1) + 1) (D + 1) := by
        intro m _
        have hcoe : (∑ tail : sparseGridSet D (b - m.1), ((tail.1 k' : ℕ) + 1)) =
            stageMultCount D (b - m.1) k' := by
          rw [stageMultCount, ← Finset.sum_coe_sort (sparseGridSet D (b - m.1))]
        rw [hcoe, ih (b - m.1) k']
      have hsum_eq :
          (∑ m ∈ (Finset.range (b + 1)).attach,
            ∑ tail : sparseGridSet D (b - m.1), ((tail.1 k' : ℕ) + 1)) =
          ∑ m ∈ Finset.range (b + 1), Nat.choose (D + (b - m) + 1) (D + 1) := by
        rw [Finset.sum_congr rfl hinner,
          Finset.sum_attach (Finset.range (b + 1)) (fun m ↦ Nat.choose (D + (b - m) + 1) (D + 1))]
      simp only [Fin.cons_succ]
      rw [hsum_eq]
      have href : ∑ m ∈ Finset.range (b + 1), Nat.choose (D + (b - m) + 1) (D + 1) =
          ∑ m ∈ Finset.range (b + 1), Nat.choose ((D + 1) + m) (D + 1) := by
        rw [← Finset.sum_range_reflect (fun m ↦ Nat.choose ((D + 1) + m) (D + 1)) (b + 1)]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmb : m ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        congr 1
        omega
      rw [href, sum_range_choose_add]

/-- Equivalence of per-stage multiplication count with the nested sum `nestedSumMultCount D b`
(Eq. (24)). -/
theorem stageMultCount_eq_nestedSum (D b : ℕ) (k : Fin D) :
    stageMultCount D b k = nestedSumMultCount D b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos k).ne'
  rw [stageMultCount_eq_choose, nestedSumMultCount_eq_choose]

/-- **Total ZAPPL sequential multiplication count (Eq. (25))**:
`N_mult = D * (D + b + 1).choose (D + 1)`. -/
theorem totalZAPPLMultCount_eq_choose (D b : ℕ) :
    totalZAPPLMultCount D b = D * Nat.choose (D + b + 1) (D + 1) := by
  simp [totalZAPPLMultCount, stageMultCount_eq_choose]

/-- Exact natural-number relation between `N_mult` and `N_sparse`:
`N_mult * (D + 1) = D * (b + D + 1) * sparseGridCard D b` (Eq. (25)). -/
theorem totalZAPPLMultCount_mul_succ_eq (D b : ℕ) :
    totalZAPPLMultCount D b * (D + 1) = D * (b + D + 1) * sparseGridCard D b := by
  rw [totalZAPPLMultCount_eq_choose, sparseGridCard]
  have habs := Nat.add_one_mul_choose_eq (D + b) D
  calc
    D * Nat.choose (D + b + 1) (D + 1) * (D + 1)
        = D * (Nat.choose (D + b + 1) (D + 1) * (D + 1)) := by ring
    _ = D * ((D + b + 1) * Nat.choose (D + b) D) := by rw [← habs]
    _ = D * (b + D + 1) * Nat.choose (D + b) D := by ring

/-- **Exact rational cost scaling (Eq. (25))**:
`N_mult = D * (b / (D + 1) + 1) * N_sparse`. -/
theorem totalZAPPLMultCount_rat_eq (D b : ℕ) :
    (totalZAPPLMultCount D b : ℚ) =
      (D : ℚ) * ((b : ℚ) / ((D : ℚ) + 1) + 1) * (sparseGridCard D b : ℚ) := by
  have hnat : ((totalZAPPLMultCount D b * (D + 1) : ℕ) : ℚ) =
      ((D * (b + D + 1) * sparseGridCard D b : ℕ) : ℚ) :=
    congrArg Nat.cast (totalZAPPLMultCount_mul_succ_eq D b)
  push_cast at hnat
  have hne : ((D : ℚ) + 1) ≠ 0 := by positivity
  field_simp [hne]
  linarith

/-! ### 3. Separate-Grids Method Operation Count and Benchmark Comparison -/

/-- Separate-grids power sum `N_{mult, n}^{(sep)} = ∑_{‖ℓ - 1‖₁ ≤ b} ∏_{k=0}^{D-1} ℓ_k^n`
(Eq. (28)). -/
def sepGridMultCount (D b n : ℕ) : ℕ :=
  ∑ i ∈ sparseGridSet D b, ∏ k : Fin D, ((i k : ℕ) + 1) ^ n

/-- Total scalar multiplications for the separate-grids method with orthogonal 1-D bases
(Eq. (27)). -/
def sepGridCostOrth (D b : ℕ) : ℕ :=
  sepGridMultCount D b 2

/-- Total scalar multiplications for the separate-grids method with non-orthogonal 1-D bases
(Eq. (27)). -/
def sepGridCostNonOrth (D b : ℕ) : ℕ :=
  sepGridMultCount D b 2 + sepGridMultCount D b 3

/-- At `n = 0`, `sepGridMultCount D b 0` equals `N_sparse = (D + b).choose D`. -/
theorem sepGridMultCount_zero (D b : ℕ) :
    sepGridMultCount D b 0 = sparseGridCard D b := by
  simp [sepGridMultCount, sparseGridCard, card_sparseGridSet]

/-- At `n = 1`, `sepGridMultCount D b 1 = (2 * D + b).choose (2 * D)`. -/
theorem sepGridMultCount_one (D b : ℕ) :
    sepGridMultCount D b 1 = Nat.choose (2 * D + b) (2 * D) := by
  induction D generalizing b with
  | zero =>
    simp [sepGridMultCount, card_sparseGridSet]
  | succ D ih =>
    rw [sepGridMultCount, sum_sparseGridSet_fiber]
    have hinner : ∀ m ∈ (Finset.range (b + 1)).attach,
        (∑ tail : sparseGridSet D (b - m.1),
          ∏ k : Fin (D + 1),
            (((Fin.cons (⟨m.1, Nat.lt_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp m.2))⟩ :
                Fin (b + 1))
              (fun j : Fin D ↦ (⟨(tail.1 j : ℕ), by have := (tail.1 j).2; omega⟩ : Fin (b + 1))) :
                Fin (D + 1) → Fin (b + 1)) k : ℕ) + 1) ^ 1) =
        (m.1 + 1) * Nat.choose (2 * D + (b - m.1)) (2 * D) := by
      intro m _
      simp only [pow_one, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [← Finset.mul_sum]
      congr 1
      have hcoe : (∑ tail : sparseGridSet D (b - m.1), ∏ j : Fin D, ((tail.1 j : ℕ) + 1)) =
          sepGridMultCount D (b - m.1) 1 := by
        simp [sepGridMultCount, ← Finset.sum_coe_sort (sparseGridSet D (b - m.1))]
      rw [hcoe, ih (b - m.1)]
    rw [Finset.sum_congr rfl hinner,
      Finset.sum_attach (Finset.range (b + 1))
        (fun m ↦ (m + 1) * Nat.choose (2 * D + (b - m)) (2 * D))]
    have href : ∑ m ∈ Finset.range (b + 1), (m + 1) * Nat.choose (2 * D + (b - m)) (2 * D) =
        ∑ m ∈ Finset.range (b + 1), (b - m + 1) * Nat.choose (2 * D + m) (2 * D) := by
      rw [← Finset.sum_range_reflect
        (fun m ↦ (b - m + 1) * Nat.choose (2 * D + m) (2 * D)) (b + 1)]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmb : m ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hsub : b + 1 - 1 - m = b - m := by omega
      have hsub2 : b - (b - m) = m := by omega
      rw [hsub, hsub2]
    rw [href, sum_range_linear_choose_add]
    congr 1; omega

/-- At `b = 0`, `sepGridMultCount D 0 n = 1`. -/
theorem sepGridMultCount_b_zero (D n : ℕ) :
    sepGridMultCount D 0 n = 1 := by
  have huniv : sparseGridSet D 0 = {fun _ : Fin D ↦ (0 : Fin 1)} := by
    ext idx
    simp only [mem_sparseGridSet_iff, Finset.mem_singleton]
    refine ⟨fun _ ↦ ?_, fun _ ↦ by simp⟩
    ext k
    match idx k with
    | ⟨0, _⟩ => rfl
  simp [sepGridMultCount, huniv]

/-- At `b = 1`, `sepGridMultCount D 1 n = 1 + D * 2 ^ n`. -/
theorem sepGridMultCount_b_one (D n : ℕ) :
    sepGridMultCount D 1 n = 1 + D * 2 ^ n := by
  induction D with
  | zero => simp [sepGridMultCount, card_sparseGridSet]
  | succ D ih =>
    rw [sepGridMultCount, sum_sparseGridSet_fiber]
    have hsplit2 :
        (∑ m ∈ (Finset.range (1 + 1)).attach,
          ∑ tail : sparseGridSet D (1 - m.1),
            ∏ k : Fin (D + 1),
              (((Fin.cons (⟨m.1, Nat.lt_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp m.2))⟩ :
                  Fin 2)
                (fun j : Fin D ↦ (⟨(tail.1 j : ℕ), by have := (tail.1 j).2; omega⟩ : Fin 2)) :
                  Fin (D + 1) → Fin 2) k : ℕ) + 1) ^ n) =
        ∑ m ∈ Finset.range (1 + 1),
          if hm : m < 2 then
            ∑ tail : sparseGridSet D (1 - m),
              ∏ k : Fin (D + 1),
                (((Fin.cons (⟨m, hm⟩ : Fin 2)
                  (fun j : Fin D ↦ (⟨(tail.1 j : ℕ), by have := (tail.1 j).2; omega⟩ : Fin 2)) :
                    Fin (D + 1) → Fin 2) k : ℕ) + 1) ^ n
          else 0 := by
      symm
      rw [← Finset.sum_attach]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      simp [Finset.mem_range.mp m.2]
    rw [hsplit2, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.lt_add_one, ↓reduceDIte, Nat.sub_zero,
      Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hm0 :
        (∑ tail : sparseGridSet D 1,
          (0 + 1) ^ n * ∏ j : Fin D, ((tail.1 j : ℕ) + 1) ^ n) =
        sepGridMultCount D 1 n := by
      simp [sepGridMultCount, ← Finset.sum_coe_sort (sparseGridSet D 1)]
    have hm1 :
        (∑ tail : sparseGridSet D 0,
          (1 + 1) ^ n * ∏ j : Fin D, ((tail.1 j : ℕ) + 1) ^ n) =
        2 ^ n * sepGridMultCount D 0 n := by
      rw [← Finset.mul_sum]
      simp [sepGridMultCount, ← Finset.sum_coe_sort (sparseGridSet D 0)]
    rw [hm0, hm1, ih, sepGridMultCount_b_zero]
    simp; ring

/-- Benchmark witness at `b = 4, D = 2` (Fig. 1): `N_mult = 70 < N_{mult,2}^{(sep)} = 406 <
N_{mult,2}^{(sep)} + N_{mult,3}^{(sep)} = 3104`. -/
theorem benchmark_b_four_dim_two :
    totalZAPPLMultCount 2 4 = 70 ∧
      sepGridCostOrth 2 4 = 406 ∧
      sepGridCostNonOrth 2 4 = 3104 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [totalZAPPLMultCount_eq_choose]
    decide
  · decide
  · decide

/-- Benchmark witness at `b = 4, D = 3` (Fig. 1): `N_mult = 210 < N_{mult,2}^{(sep)} = 1550 <
N_{mult,2}^{(sep)} + N_{mult,3}^{(sep)} = 14666`. -/
theorem benchmark_b_four_dim_three :
    totalZAPPLMultCount 3 4 = 210 ∧
      sepGridCostOrth 3 4 = 1550 ∧
      sepGridCostNonOrth 3 4 = 14666 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [totalZAPPLMultCount_eq_choose]
    decide
  · decide
  · decide

/-! ### 4. Concrete End-to-End 2-D Intended-Domain Witness on `ℚ` -/

/-- Univariate monomial basis `{1, x, x^2}` on `ℚ`. -/
def witnessMonoBasis : Fin 3 → ℚ → ℚ
  | 0, _ => 1
  | 1, x => x
  | 2, x => x ^ 2

/-- Univariate nested interpolation nodes `{0, 1, 2}` on `ℚ`. -/
def witnessNodes : Fin 3 → ℚ
  | 0 => 0
  | 1 => 1
  | 2 => 2

/-- Invertibility of all three leading principal submatrices of `evalMatrix1D witnessMonoBasis
witnessNodes`. -/
@[instance_reducible]
noncomputable def witnessLeadInvertible :
    ∀ i : Fin 3,
      Invertible ((evalMatrix1D witnessMonoBasis witnessNodes).submatrix
        (Fin.castLE (Nat.le_of_lt i.2)) (Fin.castLE (Nat.le_of_lt i.2)))
  | 0 =>
    { invOf := 0
      invOf_mul_self := by ext a b; exact Fin.elim0 a
      mul_invOf_self := by ext a b; exact Fin.elim0 a }
  | 1 =>
    { invOf := 1
      invOf_mul_self := by
        ext a b
        fin_cases a; fin_cases b
        simp [evalMatrix1D, witnessMonoBasis, witnessNodes]
      mul_invOf_self := by
        ext a b
        fin_cases a; fin_cases b
        simp [evalMatrix1D, witnessMonoBasis, witnessNodes] }
  | 2 =>
    { invOf := Matrix.of fun a b : Fin 2 ↦
        match a, b with
        | 0, 0 => 1
        | 0, 1 => 0
        | 1, 0 => -1
        | 1, 1 => 1
      invOf_mul_self := by
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [Matrix.mul_apply, evalMatrix1D, witnessMonoBasis, witnessNodes]
      mul_invOf_self := by
        ext a b
        fin_cases a <;> fin_cases b <;>
          simp [Matrix.mul_apply, evalMatrix1D, witnessMonoBasis, witnessNodes] }

/-- Explicit 1-D ZAPPL basis constructed from `witnessMonoBasis` and `witnessNodes` via
`zapplBasis`, producing `{1, x, x(x - 1)}`. -/
noncomputable def witnessZAPPLBasis : Fin 3 → ℚ → ℚ :=
  zapplBasis witnessMonoBasis witnessNodes witnessLeadInvertible

/-- `witnessZAPPLBasis` satisfies `IsZAPPL` with respect to `witnessNodes`. -/
theorem witnessZAPPLBasis_isZAPPL : IsZAPPL witnessZAPPLBasis witnessNodes :=
  zapplBasis_isZAPPL witnessMonoBasis witnessNodes witnessLeadInvertible

private theorem witnessZAPPLBasis_formulas :
    witnessZAPPLBasis 0 = (fun _ ↦ (1 : ℚ)) ∧
      witnessZAPPLBasis 1 = (fun x ↦ x) ∧
      witnessZAPPLBasis 2 = (fun x ↦ x ^ 2 - x) := by
  refine ⟨?_, ?_, ?_⟩
  · ext x
    rw [witnessZAPPLBasis, zapplBasis_apply, Fin.sum_univ_three, zapplCoeffMatrix_self,
      zapplCoeffMatrix_eq_zero_of_lt _ _ _ (by decide : (0 : Fin 3) < 1),
      zapplCoeffMatrix_eq_zero_of_lt _ _ _ (by decide : (0 : Fin 3) < 2)]
    simp [witnessMonoBasis]
  · ext x
    rw [witnessZAPPLBasis, zapplBasis_apply, Fin.sum_univ_three,
      zapplCoeffMatrix_apply_of_lt _ _ _ (by decide : (0 : Fin 3).1 < (1 : Fin 3).1),
      zapplCoeffMatrix_self,
      zapplCoeffMatrix_eq_zero_of_lt _ _ _ (by decide : (1 : Fin 3) < 2)]
    have hinv1 := @Matrix.invOf_eq_nonsing_inv _ _ _ _ _ _ (witnessLeadInvertible 1)
    rw [← hinv1]
    simp [Invertible.invOf, witnessMonoBasis, witnessNodes]
  · ext x
    rw [witnessZAPPLBasis, zapplBasis_apply, Fin.sum_univ_three,
      zapplCoeffMatrix_apply_of_lt _ _ _ (by decide : (0 : Fin 3).1 < (2 : Fin 3).1),
      zapplCoeffMatrix_apply_of_lt _ _ _ (by decide : (1 : Fin 3).1 < (2 : Fin 3).1),
      zapplCoeffMatrix_self]
    have hinv2 := @Matrix.invOf_eq_nonsing_inv _ _ _ _ _ _ (witnessLeadInvertible 2)
    rw [← hinv2]
    simp [Fin.sum_univ_two, Invertible.invOf, witnessMonoBasis, witnessNodes]
    ring

/-- Invertibility of the `3 × 3` lower-triangular ZAPPL evaluation matrix
`evalMatrix1D witnessZAPPLBasis witnessNodes`. -/
@[instance_reducible]
noncomputable def witnessZAPPLEvalInvertible :
    Invertible (evalMatrix1D witnessZAPPLBasis witnessNodes) where
  invOf := Matrix.of fun a b : Fin 3 ↦
    match a, b with
    | 0, 0 => 1
    | 1, 0 => -1
    | 1, 1 => 1
    | 2, 0 => (1 : ℚ) / 2
    | 2, 1 => -1
    | 2, 2 => (1 : ℚ) / 2
    | _, _ => 0
  invOf_mul_self := by
    ext a b
    obtain ⟨h0, h1, h2⟩ := witnessZAPPLBasis_formulas
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, h0, h1, h2, witnessNodes] <;> norm_num
  mul_invOf_self := by
    ext a b
    obtain ⟨h0, h1, h2⟩ := witnessZAPPLBasis_formulas
    fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, h0, h1, h2, witnessNodes] <;> norm_num

/-- **End-to-end 2-D intended-domain witness (`D = 2, b = 2`)**: for the non-separable bivariate
quadratic `f(x_0, x_1) = 1 + 2 x_0 + 3 x_1 + 4 x_0 x_1 + 5 x_0^2 + 6 x_1^2`, applying
`zapplSeqTransform` to the `N_sparse = 6` sparse-grid function values produces ZAPPL basis
coefficients whose interpolant reproduces `f` at every sparse grid point, with total
multiplication count `N_mult(2, 2) = 20` (vs `N_mult^{(full)}(2, 2) = 54` and
`N_{mult,2}^{(sep)}(2, 2) = 43`). -/
theorem witness_zapplSeqTransform_interp :
    let φ : ∀ _ : Fin 2, Fin 3 → ℚ → ℚ := fun _ ↦ witnessZAPPLBasis
    let r : ∀ _ : Fin 2, Fin 3 → ℚ := fun _ ↦ witnessNodes
    let f : (Fin 2 → ℚ) → ℚ := fun x ↦
      1 + 2 * x 0 + 3 * x 1 + 4 * x 0 * x 1 + 5 * (x 0) ^ 2 + 6 * (x 1) ^ 2
    (∀ a ∈ sparseGridSet 2 2,
      tensorInterp φ (sparseGridSet 2 2)
        (fun i ↦ if hi : i ∈ sparseGridSet 2 2 then
          zapplSeqTransform (fun k ↦ (evalMatrix1D (φ k) (r k))⁻¹)
            (fun c : sparseGridSet 2 2 ↦ f (fun k ↦ r k (c.1 k))) ⟨i, hi⟩ else 0)
        (fun k ↦ r k (a k)) = f (fun k ↦ r k (a k))) ∧
      sparseGridCard 2 2 = 6 ∧
      totalZAPPLMultCount 2 2 = 20 ∧
      fullSeqMultCount 2 2 = 54 ∧
      sepGridCostOrth 2 2 = 43 := by
  intro φ r f
  let instEval : ∀ k : Fin 2, Invertible (evalMatrix1D (φ k) (r k)) :=
    fun _ ↦ witnessZAPPLEvalInvertible
  let instColloc : Invertible (sparseCollocMatrix φ r) :=
    @invertibleSparseCollocMatrix_of_isZAPPL 2 _ ℚ _ 2 φ r
      (fun _ ↦ witnessZAPPLBasis_isZAPPL) instEval
  refine ⟨fun a ha ↦ @tensorInterp_zapplSeqTransform_eval_node 2 2 ℚ _ _ φ r
      (fun _ ↦ witnessZAPPLBasis_isZAPPL) instEval instColloc f a ha, ?_, ?_, ?_, ?_⟩
  · decide
  · rw [totalZAPPLMultCount_eq_choose]
    decide
  · decide
  · decide

end Papers.arxiv_2110_00856
