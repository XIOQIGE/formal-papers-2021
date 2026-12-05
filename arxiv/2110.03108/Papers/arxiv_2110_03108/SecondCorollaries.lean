module

public import Papers.arxiv_2110_03108.SecondPrePieri
import Papers.arxiv_2110_03108.BlockTriangular
import Mathlib.Tactic.FinCases

/-!
# Corollaries of the Second Pre-Pieri Rule

This module formalizes Section 4.3 of Darij Grinberg, *The pre-Pieri rules* (`arXiv:2110.03108v2`),
deriving block-factored and Schur-type corollaries of the second pre-Pieri rule
`Papers.arxiv_2110_03108.second_pre_pieri_rule` over an arbitrary associative ring `R` (without
assuming commutativity), together with their commutative specializations, a sharpness check for the
tail-vanishing hypothesis of Corollary 4.12, and a noncommutative non-vacuity witness.

## Main declarations

* `Papers.arxiv_2110_03108.second_pre_pieri_vanish_tail`: block-factored specialization of the
  second pre-Pieri rule over `[Ring R]` when `h k i = 0` for `k < 0` and `n - p ≤ i`, and
  `α i < -(n - p)` for `n - p ≤ i`.
* `Papers.arxiv_2110_03108.elemDet`, `Papers.arxiv_2110_03108.elemDet_def`,
  `Papers.arxiv_2110_03108.elemDet_eq_det`: noncommutative Jacobi–Trudi-type elementary
  determinant `e_{p, q}` over `[Ring R]` and its commutative determinant identity.
* `Papers.arxiv_2110_03108.second_pre_pieri_schur`: Schur-type second pre-Pieri rule (Corollary
  4.12) over `[Ring R]`, factoring `∑ β ∈ zeroOneTupleSum n p, schurDet le_rfl h (μ + β)` as
  `schurDet (Nat.sub_le n p) h μ̄ * elemDet hp h` under `h k i = 0` for all `k < 0` and
  `n - p ≤ i`.
* `Papers.arxiv_2110_03108.second_pre_pieri_vanish_tail_comm`,
  `Papers.arxiv_2110_03108.second_pre_pieri_schur_comm`: commutative specializations over
  `[CommRing R]` expressed with `Matrix.det`.
* `Papers.arxiv_2110_03108.second_pieri_jacobiTrudi`: row-independent commutative specialization
  over `[CommRing R]` for a sequence `h : ℤ → R` with `h 0 = 1` and `h k = 0` for `k < 0`.
* `Papers.arxiv_2110_03108.cor_pre_pieri2_4_counterexample`: sharpness check over `ℤ`
  (`n = 3`, `p = 2`, `q = 1`, `μ = 0`) showing that assuming `h k i = 0` for `k < 0` only at the
  last index `i = n - 1` is insufficient for `Papers.arxiv_2110_03108.second_pre_pieri_schur`.
* `Papers.arxiv_2110_03108.second_pre_pieri_schur_noncomm_witness`: explicit witness over
  `Matrix (Fin 2) (Fin 2) ℤ` (`n = 3`, `p = 2`) where
  `Papers.arxiv_2110_03108.second_pre_pieri_schur` holds with nonzero, order-sensitive product
  `schurDet * elemDet ≠ elemDet * schurDet`.

## Source correspondence

Corresponds to `prepieri.tex` (`arXiv:2110.03108v2`), Section 4.3:
* Corollary 4.9: `Papers.arxiv_2110_03108.second_pre_pieri_vanish_tail`.
* Corollary 4.12 (statement, elementary determinant `e_{p, q}`, and sharpness check):
  `Papers.arxiv_2110_03108.elemDet`, `Papers.arxiv_2110_03108.elemDet_def`,
  `Papers.arxiv_2110_03108.elemDet_eq_det`, `Papers.arxiv_2110_03108.second_pre_pieri_schur`,
  `Papers.arxiv_2110_03108.cor_pre_pieri2_4_counterexample`,
  `Papers.arxiv_2110_03108.second_pre_pieri_schur_noncomm_witness`.
* Commutative counterparts noted after Corollary 4.12 (analogous to Corollary 3.4 and Corollary
  3.6):
  `Papers.arxiv_2110_03108.second_pre_pieri_vanish_tail_comm`,
  `Papers.arxiv_2110_03108.second_pre_pieri_schur_comm`.
* Particular case Intro Eq. (6) noted at the end of Section 4.3:
  `Papers.arxiv_2110_03108.second_pieri_jacobiTrudi`.
-/

@[expose] public section

namespace Papers.arxiv_2110_03108

section NoncommCorollaries

private lemma ncDet_cast_eq {R : Type*} [Ring R] {m k : ℕ} (h : m = k)
    (M : Matrix (Fin m) (Fin m) R) (N : Matrix (Fin k) (Fin k) R)
    (hMN : ∀ i j : Fin k, M (Fin.cast h.symm i) (Fin.cast h.symm j) = N i j) :
    M.ncDet = N.ncDet := by
  subst h
  congr 1
  ext i j
  exact hMN i j

/-- Tail-vanishing block factorization of the second pre-Pieri rule over an arbitrary associative
ring `R`: if `p ≤ n`, `h k i = 0` for all `k < 0` and `n - p ≤ i`, and `α i < -(n - p)` for all
`n - p ≤ i`, then `∑ β ∈ zeroOneTupleSum n p, prePieriT h (α + β)` factors as the product of the
leading `(n - p) × (n - p)` and trailing `p × p` row-ordered noncommutative determinants. -/
theorem second_pre_pieri_vanish_tail {R : Type*} [Ring R] {n p : ℕ} (hp : p ≤ n)
    (h : ℤ → Fin n → R)
    (h0 : ∀ k : ℤ, k < 0 → ∀ i : Fin n, n - p ≤ (i : ℕ) → h k i = 0)
    (α : Fin n → ℤ)
    (hα : ∀ i : Fin n, n - p ≤ (i : ℕ) → α i < -((n - p : ℕ) : ℤ)) :
    ∑ β ∈ zeroOneTupleSum n p, prePieriT h (α + β) =
      (Matrix.of fun i j : Fin (n - p) ↦
        h (α (Fin.castLE (Nat.sub_le n p) i) + ((j : ℕ) : ℤ) + 1)
          (Fin.castLE (Nat.sub_le n p) i)).ncDet *
      (Matrix.of fun i j : Fin p ↦
        h (α ⟨n - p + (i : ℕ), by omega⟩ + ((n - p : ℕ) : ℤ) + ((j : ℕ) : ℤ) + 2)
          ⟨n - p + (i : ℕ), by omega⟩).ncDet := by
  rw [second_pre_pieri_rule hp h α]
  have hlower : ∀ i j : Fin n, n - p ≤ (i : ℕ) → (j : ℕ) < n - p →
      prePieriMatrix h α (secondShiftTuple n p) i j = 0 := by
    intro i j hi hj
    rw [prePieriMatrix_apply, secondShiftTuple_of_lt hj]
    have hαi := hα i hi
    exact h0 _ (by omega) i hi
  rw [ncDet_block_upperTriangular (Nat.sub_le n p) _ hlower]
  congr 1
  · congr 1
    ext i j
    have hj : ((Fin.castLE (Nat.sub_le n p) j : Fin n) : ℕ) < n - p := by
      simp
    rw [Matrix.of_apply, Matrix.of_apply, prePieriMatrix_apply, secondShiftTuple_of_lt hj,
      Fin.val_castLE, add_assoc]
  · refine ncDet_cast_eq (Nat.sub_sub_self hp) _ _ fun i j ↦ ?_
    have hj : n - p ≤ ((⟨n - p + (j : ℕ), by omega⟩ : Fin n) : ℕ) := by
      simp
    simp only [Matrix.of_apply, prePieriMatrix_apply, Fin.val_cast]
    rw [secondShiftTuple_of_ge hj]
    congr 1
    push_cast
    ring

/-- Noncommutative Jacobi–Trudi-type elementary determinant
`e_{p, q} = ncDet ((h (1 + j - i) (q + i))_{i, j : Fin p})` for `p ≤ n` and `q = n - p` over an
arbitrary associative ring `R`. -/
def elemDet {R : Type*} [Ring R] {n p : ℕ} (hp : p ≤ n) (h : ℤ → Fin n → R) : R :=
  (Matrix.of fun i j : Fin p ↦
    h (1 + ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)) ⟨n - p + (i : ℕ), by omega⟩).ncDet

/-- Definitional expansion of `elemDet`. -/
theorem elemDet_def {R : Type*} [Ring R] {n p : ℕ} (hp : p ≤ n) (h : ℤ → Fin n → R) :
    elemDet hp h =
      (Matrix.of fun i j : Fin p ↦
        h (1 + ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)) ⟨n - p + (i : ℕ), by omega⟩).ncDet :=
  rfl

/-- Over a commutative ring `R`, `elemDet` coincides with the classical determinant
`Matrix.det`. -/
theorem elemDet_eq_det {R : Type*} [CommRing R] {n p : ℕ} (hp : p ≤ n) (h : ℤ → Fin n → R) :
    elemDet hp h =
      (Matrix.of fun i j : Fin p ↦
        h (1 + ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)) ⟨n - p + (i : ℕ), by omega⟩).det := by
  rw [elemDet_def, Matrix.ncDet_eq_det]

/-- Schur-type second pre-Pieri rule over an arbitrary associative ring `R`: if `p ≤ n`,
`h k i = 0` for all `k < 0` and `n - p ≤ i`, and `μ i = 0` for all `n - p ≤ i`, then the product
`schurDet (Nat.sub_le n p) h μ̄ * elemDet hp h` equals
`∑ β ∈ zeroOneTupleSum n p, schurDet le_rfl h (μ + β)`. -/
theorem second_pre_pieri_schur {R : Type*} [Ring R] {n p : ℕ} (hp : p ≤ n)
    (h : ℤ → Fin n → R)
    (h0 : ∀ k : ℤ, k < 0 → ∀ i : Fin n, n - p ≤ (i : ℕ) → h k i = 0)
    (μ : Fin n → ℤ)
    (hμ : ∀ i : Fin n, n - p ≤ (i : ℕ) → μ i = 0) :
    schurDet (Nat.sub_le n p) h (fun i : Fin (n - p) ↦ μ (Fin.castLE (Nat.sub_le n p) i)) *
      elemDet hp h =
      ∑ β ∈ zeroOneTupleSum n p, schurDet le_rfl h (μ + β) := by
  let α : Fin n → ℤ := fun i ↦ μ i - ((i : ℕ) : ℤ) - 1
  have hα : ∀ i : Fin n, n - p ≤ (i : ℕ) → α i < -((n - p : ℕ) : ℤ) := by
    intro i hi
    have hμi := hμ i hi
    simp only [α, hμi]
    omega
  have hmain := (second_pre_pieri_vanish_tail hp h h0 α hα).symm
  have hfirst :
      (Matrix.of fun i j : Fin (n - p) ↦
          h (α (Fin.castLE (Nat.sub_le n p) i) + ((j : ℕ) : ℤ) + 1)
            (Fin.castLE (Nat.sub_le n p) i)).ncDet =
        schurDet (Nat.sub_le n p) h (fun i : Fin (n - p) ↦ μ (Fin.castLE (Nat.sub_le n p) i)) := by
    rw [schurDet_def]
    congr 1
    ext i j
    simp only [Matrix.of_apply, α, Fin.val_castLE]
    congr 1
    ring
  have hsecond :
      (Matrix.of fun i j : Fin p ↦
          h (α ⟨n - p + (i : ℕ), by omega⟩ + ((n - p : ℕ) : ℤ) + ((j : ℕ) : ℤ) + 2)
            ⟨n - p + (i : ℕ), by omega⟩).ncDet =
        elemDet hp h := by
    rw [elemDet_def]
    congr 1
    ext i j
    have hμi : μ ⟨n - p + (i : ℕ), by omega⟩ = 0 := hμ ⟨n - p + (i : ℕ), by omega⟩ (by simp)
    simp only [Matrix.of_apply, α, hμi]
    congr 1
    push_cast
    ring
  have hsum :
      ∑ β ∈ zeroOneTupleSum n p, prePieriT h (α + β) =
        ∑ β ∈ zeroOneTupleSum n p, schurDet le_rfl h (μ + β) := by
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hαβ : α + β = fun i ↦ (μ + β) i - ((i : ℕ) : ℤ) - 1 := by
      ext i
      simp only [Pi.add_apply, α]
      ring
    rw [hαβ, prePieriT_sub_succ_eq_schurDet]
  rw [hfirst, hsecond, hsum] at hmain
  exact hmain

end NoncommCorollaries

section CommCorollaries

/-- Commutative specialization of `second_pre_pieri_vanish_tail` over a commutative ring `R`,
expressed in terms of the classical determinant `Matrix.det`. -/
theorem second_pre_pieri_vanish_tail_comm {R : Type*} [CommRing R] {n p : ℕ} (hp : p ≤ n)
    (h : ℤ → Fin n → R)
    (h0 : ∀ k : ℤ, k < 0 → ∀ i : Fin n, n - p ≤ (i : ℕ) → h k i = 0)
    (α : Fin n → ℤ)
    (hα : ∀ i : Fin n, n - p ≤ (i : ℕ) → α i < -((n - p : ℕ) : ℤ)) :
    ∑ β ∈ zeroOneTupleSum n p,
        (prePieriMatrix h (α + β) (fun j ↦ ((j : ℕ) : ℤ) + 1)).det =
      (Matrix.of fun i j : Fin (n - p) ↦
        h (α (Fin.castLE (Nat.sub_le n p) i) + ((j : ℕ) : ℤ) + 1)
          (Fin.castLE (Nat.sub_le n p) i)).det *
      (Matrix.of fun i j : Fin p ↦
        h (α ⟨n - p + (i : ℕ), by omega⟩ + ((n - p : ℕ) : ℤ) + ((j : ℕ) : ℤ) + 2)
          ⟨n - p + (i : ℕ), by omega⟩).det := by
  have hmain := second_pre_pieri_vanish_tail hp h h0 α hα
  simpa only [prePieriT_eq_det, Matrix.ncDet_eq_det] using hmain

/-- Commutative specialization of `second_pre_pieri_schur` over a commutative ring `R`,
expressed in terms of the classical determinant `Matrix.det`. -/
theorem second_pre_pieri_schur_comm {R : Type*} [CommRing R] {n p : ℕ} (hp : p ≤ n)
    (h : ℤ → Fin n → R)
    (h0 : ∀ k : ℤ, k < 0 → ∀ i : Fin n, n - p ≤ (i : ℕ) → h k i = 0)
    (μ : Fin n → ℤ)
    (hμ : ∀ i : Fin n, n - p ≤ (i : ℕ) → μ i = 0) :
    (Matrix.of fun i j : Fin (n - p) ↦
        h (μ (Fin.castLE (Nat.sub_le n p) i) + ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ))
          (Fin.castLE (Nat.sub_le n p) i)).det *
      (Matrix.of fun i j : Fin p ↦
        h (1 + ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)) ⟨n - p + (i : ℕ), by omega⟩).det =
      ∑ β ∈ zeroOneTupleSum n p,
        (Matrix.of fun i j : Fin n ↦
          h ((μ + β) i + ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)) i).det := by
  have hmain := second_pre_pieri_schur hp h h0 μ hμ
  rw [schurDet_eq_det, elemDet_eq_det] at hmain
  refine hmain.trans (Finset.sum_congr rfl fun β _ ↦ ?_)
  rw [schurDet_eq_det]
  congr 1

/-- Row-independent commutative Jacobi–Trudi second Pieri rule over a commutative ring `R`: for a
sequence `h : ℤ → R` with `h 0 = 1` and `h k = 0` for all `k < 0`, and any `n`-tuple `μ : Fin n → ℤ`
whose last `p` entries vanish (`μ i = 0` for `n - p ≤ i`), multiplying the `n × n` Jacobi–Trudi
determinant of `μ` by the `p × p` elementary Jacobi–Trudi determinant expands as the sum over all
`{0, 1}`-valued weight-`p` shifts `β`. -/
theorem second_pieri_jacobiTrudi {R : Type*} [CommRing R] {n p : ℕ} (hp : p ≤ n)
    (h : ℤ → R) (h0 : h 0 = 1) (hneg : ∀ k : ℤ, k < 0 → h k = 0)
    (μ : Fin n → ℤ) (hμ : ∀ i : Fin n, n - p ≤ (i : ℕ) → μ i = 0) :
    (Matrix.of fun i j : Fin n ↦ h (μ i + ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ))).det *
      (Matrix.of fun i j : Fin p ↦ h (1 + ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ))).det =
      ∑ β ∈ zeroOneTupleSum n p,
        (Matrix.of fun i j : Fin n ↦
          h ((μ + β) i + ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ))).det := by
  let M : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i j : Fin n ↦ h (μ i + ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ))
  have hlower : ∀ i j : Fin n, n - p ≤ (i : ℕ) → (j : ℕ) < n - p → M i j = 0 := by
    intro i j hi hj
    simp only [M, Matrix.of_apply, hμ i hi]
    exact hneg _ (by omega)
  have hM_det :
      M.det =
        (Matrix.of fun i j : Fin (n - p) ↦
          h (μ (Fin.castLE (Nat.sub_le n p) i) + ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ))).det := by
    rw [← Matrix.ncDet_eq_det M, ncDet_block_upperTriangular (Nat.sub_le n p) M hlower]
    have hbr :
        (Matrix.of fun i j : Fin (n - (n - p)) ↦
          M ⟨n - p + (i : ℕ), by omega⟩ ⟨n - p + (j : ℕ), by omega⟩).ncDet = 1 := by
      rw [Matrix.ncDet_of_upperTriangular]
      · have hones :
            (fun i : Fin (n - (n - p)) ↦
              (Matrix.of fun r c : Fin (n - (n - p)) ↦
                M ⟨n - p + (r : ℕ), by omega⟩ ⟨n - p + (c : ℕ), by omega⟩) i i) =
              fun _ ↦ (1 : R) := by
          funext i
          have hμi : μ ⟨n - p + (i : ℕ), by omega⟩ = 0 :=
            hμ ⟨n - p + (i : ℕ), by omega⟩ (by simp)
          simp only [Matrix.of_apply, M, hμi, zero_add, sub_self, h0]
        rw [hones]
        simp
      · intro i j hij
        have hμi : μ ⟨n - p + (i : ℕ), by omega⟩ = 0 :=
          hμ ⟨n - p + (i : ℕ), by omega⟩ (by simp)
        simp only [Matrix.of_apply, M, hμi]
        have hlt : (j : ℕ) < (i : ℕ) := hij
        exact hneg _ (by omega)
    rw [hbr, mul_one, Matrix.ncDet_eq_det]
    congr 1
  rw [hM_det]
  exact second_pre_pieri_schur_comm hp (fun k _ ↦ h k) (fun k hk _ _ ↦ hneg k hk) μ hμ

end CommCorollaries

section CounterexampleAndWitness

private lemma zeroOneTupleSum_three_two :
    zeroOneTupleSum 3 2 =
      {fun i : Fin 3 ↦ if i = 2 then (0 : ℤ) else 1,
       fun i : Fin 3 ↦ if i = 1 then (0 : ℤ) else 1,
       fun i : Fin 3 ↦ if i = 0 then (0 : ℤ) else 1} := by
  let β₁ : Fin 3 → ℤ := fun i ↦ if i = 2 then 0 else 1
  let β₂ : Fin 3 → ℤ := fun i ↦ if i = 1 then 0 else 1
  let β₃ : Fin 3 → ℤ := fun i ↦ if i = 0 then 0 else 1
  ext β
  rw [mem_zeroOneTupleSum_iff]
  constructor
  · rintro ⟨h01, hsum⟩
    rw [tupleSum_def, Fin.sum_univ_three] at hsum
    rcases h01 0 with h0 | h0 <;> rcases h01 1 with h1 | h1 <;>
      rcases h01 2 with h2 | h2 <;> try omega
    · have hβ : β = β₃ := by
        ext i
        fin_cases i <;> simp [β₃, h0, h1, h2]
      simp [hβ, β₃]
    · have hβ : β = β₂ := by
        ext i
        fin_cases i <;> simp [β₂, h0, h1, h2]
      simp [hβ, β₂]
    · have hβ : β = β₁ := by
        ext i
        fin_cases i <;> simp [β₁, h0, h1, h2]
      simp [hβ, β₁]
  · intro hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl
    · refine ⟨fun i ↦ by fin_cases i <;> simp, ?_⟩
      rw [tupleSum_def, Fin.sum_univ_three]
      simp
    · refine ⟨fun i ↦ by fin_cases i <;> simp, ?_⟩
      rw [tupleSum_def, Fin.sum_univ_three]
      simp
    · refine ⟨fun i ↦ by fin_cases i <;> simp, ?_⟩
      rw [tupleSum_def, Fin.sum_univ_three]
      simp

/-- Sharpness check showing that assuming `h k i = 0` for `k < 0` only at the last index `i = 2`
(rather than all `i ≥ n - p`) is insufficient for `second_pre_pieri_schur` when `n = 3`,
`p = 2`: over `ℤ` with `μ = 0`, the left-hand side equals `0` while the right-hand side equals
`-1`. -/
theorem cor_pre_pieri2_4_counterexample :
    ∃ (h : ℤ → Fin 3 → ℤ) (μ : Fin 3 → ℤ),
      (∀ k : ℤ, k < 0 → h k ⟨2, by decide⟩ = 0) ∧
      (∀ i : Fin 3, 3 - 2 ≤ (i : ℕ) → μ i = 0) ∧
      schurDet (Nat.sub_le 3 2) h (fun i : Fin (3 - 2) ↦ μ (Fin.castLE (Nat.sub_le 3 2) i)) *
        elemDet (n := 3) (p := 2) (by decide) h ≠
        ∑ β ∈ zeroOneTupleSum 3 2, schurDet le_rfl h (μ + β) := by
  let h : ℤ → Fin 3 → ℤ := fun k i ↦
    if (k = 2 ∧ i = 0) ∨ (k = -1 ∧ i = 1) ∨ (k = 1 ∧ i = 2) then 1 else 0
  let μ : Fin 3 → ℤ := 0
  have hh : ∀ k : ℤ, k < 0 → h k ⟨2, by decide⟩ = 0 := by
    intro k hk
    have hk1 : k ≠ 1 := by omega
    simp [h, hk1]
  have hμ : ∀ i : Fin 3, 3 - 2 ≤ (i : ℕ) → μ i = 0 := fun _ _ ↦ rfl
  have hlhs :
      schurDet (Nat.sub_le 3 2) h (fun i : Fin (3 - 2) ↦ μ (Fin.castLE (Nat.sub_le 3 2) i)) *
        elemDet (n := 3) (p := 2) (by decide) h = 0 := by
    have hschur :
        schurDet (Nat.sub_le 3 2) h
          (fun i : Fin (3 - 2) ↦ μ (Fin.castLE (Nat.sub_le 3 2) i)) = 0 := by
      rw [schurDet_def, Matrix.ncDet_fin_one]
      simp [h, μ]
    rw [hschur, zero_mul]
  let β₁ : Fin 3 → ℤ := fun i ↦ if i = 2 then 0 else 1
  let β₂ : Fin 3 → ℤ := fun i ↦ if i = 1 then 0 else 1
  let β₃ : Fin 3 → ℤ := fun i ↦ if i = 0 then 0 else 1
  have hne12 : β₁ ≠ β₂ := fun heq ↦ by
    have hval := congrFun heq 1
    simp [β₁, β₂] at hval
  have hne13 : β₁ ≠ β₃ := fun heq ↦ by
    have hval := congrFun heq 0
    simp [β₁, β₃] at hval
  have hne23 : β₂ ≠ β₃ := fun heq ↦ by
    have hval := congrFun heq 0
    simp [β₂, β₃] at hval
  have h1 : β₁ ∉ ({β₂, β₃} : Finset (Fin 3 → ℤ)) := by simp [hne12, hne13]
  have h2 : β₂ ∉ ({β₃} : Finset (Fin 3 → ℤ)) := by simp [hne23]
  have hs1 : schurDet le_rfl h (μ + β₁) = 0 := by
    rw [schurDet_def]
    refine Matrix.ncDet_eq_zero_of_row_zero _ 1 fun j ↦ ?_
    fin_cases j <;> simp [h, μ, β₁]
  have hs2 : schurDet le_rfl h (μ + β₂) = -1 := by
    rw [schurDet_def, Matrix.ncDet_succ_row_zero, Fin.sum_univ_three]
    simp only [Matrix.ncDet_fin_two, Matrix.submatrix_apply, Matrix.of_apply,
      Fin.castLE_rfl, id_eq, Pi.add_apply, μ, Pi.zero_apply, zero_add]
    norm_num [h, β₂, Fin.succAbove]
  have hs3 : schurDet le_rfl h (μ + β₃) = 0 := by
    rw [schurDet_def]
    refine Matrix.ncDet_eq_zero_of_row_zero _ 1 fun j ↦ ?_
    fin_cases j <;> simp [h, μ, β₃]
  have hrhs : ∑ β ∈ zeroOneTupleSum 3 2, schurDet le_rfl h (μ + β) = -1 := by
    rw [zeroOneTupleSum_three_two, Finset.sum_insert h1, Finset.sum_insert h2,
      Finset.sum_singleton, hs1, hs2, hs3]
    omega
  refine ⟨h, μ, hh, hμ, ?_⟩
  rw [hlhs, hrhs]
  omega

/-- Non-vacuity and noncommutativity witness for `second_pre_pieri_schur` over the
noncommutative ring `Matrix (Fin 2) (Fin 2) ℤ` with `n = 3` and `p = 2`: the hypotheses are jointly
satisfied by a nonzero tuple `μ`, the identity holds with nonzero value, and reversing the factor
order on the left-hand side changes the product. -/
theorem second_pre_pieri_schur_noncomm_witness :
    ∃ (h : ℤ → Fin 3 → Matrix (Fin 2) (Fin 2) ℤ) (μ : Fin 3 → ℤ),
      (∀ k : ℤ, k < 0 → ∀ i : Fin 3, 3 - 2 ≤ (i : ℕ) → h k i = 0) ∧
      (∀ i : Fin 3, 3 - 2 ≤ (i : ℕ) → μ i = 0) ∧
      schurDet (Nat.sub_le 3 2) h
          (fun i : Fin (3 - 2) ↦ μ (Fin.castLE (Nat.sub_le 3 2) i)) *
        elemDet (n := 3) (p := 2) (by decide) h =
        ∑ β ∈ zeroOneTupleSum 3 2, schurDet le_rfl h (μ + β) ∧
      schurDet (Nat.sub_le 3 2) h
          (fun i : Fin (3 - 2) ↦ μ (Fin.castLE (Nat.sub_le 3 2) i)) *
        elemDet (n := 3) (p := 2) (by decide) h ≠ 0 ∧
      schurDet (Nat.sub_le 3 2) h
          (fun i : Fin (3 - 2) ↦ μ (Fin.castLE (Nat.sub_le 3 2) i)) *
        elemDet (n := 3) (p := 2) (by decide) h ≠
        elemDet (n := 3) (p := 2) (by decide) h *
          schurDet (Nat.sub_le 3 2) h
            (fun i : Fin (3 - 2) ↦ μ (Fin.castLE (Nat.sub_le 3 2) i)) := by
  let e00 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun a b ↦ if a = 0 ∧ b = 0 then 1 else 0
  let e01 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun a b ↦ if a = 0 ∧ b = 1 then 1 else 0
  let e10 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun a b ↦ if a = 1 ∧ b = 0 then 1 else 0
  let e11 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun a b ↦ if a = 1 ∧ b = 1 then 1 else 0
  let h : ℤ → Fin 3 → Matrix (Fin 2) (Fin 2) ℤ := fun k i ↦
    if k = 1 ∧ i = 0 then e00
    else if k = 1 ∧ i = 1 then e01
    else if k = 2 ∧ i = 1 then e10
    else if k = 0 ∧ i = 2 then e01
    else if k = 1 ∧ i = 2 then e11
    else 0
  let μ : Fin 3 → ℤ := fun i ↦ if i = 0 then 1 else 0
  have hh0 : ∀ k : ℤ, k < 0 → ∀ i : Fin 3, 3 - 2 ≤ (i : ℕ) → h k i = 0 := by
    intro k hk i _
    have hk0 : k ≠ 0 := by omega
    have hk1 : k ≠ 1 := by omega
    have hk2 : k ≠ 2 := by omega
    simp [h, hk0, hk1, hk2]
  have hμ : ∀ i : Fin 3, 3 - 2 ≤ (i : ℕ) → μ i = 0 := by
    intro i hi
    have hne : i ≠ 0 := by
      intro h0
      subst h0
      simp at hi
    simp [μ, hne]
  have heq := second_pre_pieri_schur (n := 3) (p := 2) (by decide) h hh0 μ hμ
  have hschur :
      schurDet (Nat.sub_le 3 2) h
        (fun i : Fin (3 - 2) ↦ μ (Fin.castLE (Nat.sub_le 3 2) i)) = e00 := by
    rw [schurDet_def, Matrix.ncDet_fin_one]
    simp [h, μ]
  have helem : elemDet (n := 3) (p := 2) (by decide) h = e01 * e11 - e10 * e01 := by
    rw [elemDet_def, Matrix.ncDet_fin_two]
    have h20 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    simp [h, h20]
  have hne_zero :
      schurDet (Nat.sub_le 3 2) h
          (fun i : Fin (3 - 2) ↦ μ (Fin.castLE (Nat.sub_le 3 2) i)) *
        elemDet (n := 3) (p := 2) (by decide) h ≠ 0 := by
    rw [hschur, helem]
    intro hz
    have h01 := congrFun (congrFun hz 0) 1
    simp [e00, e01, e10, e11, Matrix.mul_apply] at h01
  have hne_comm :
      schurDet (Nat.sub_le 3 2) h
          (fun i : Fin (3 - 2) ↦ μ (Fin.castLE (Nat.sub_le 3 2) i)) *
        elemDet (n := 3) (p := 2) (by decide) h ≠
        elemDet (n := 3) (p := 2) (by decide) h *
          schurDet (Nat.sub_le 3 2) h
            (fun i : Fin (3 - 2) ↦ μ (Fin.castLE (Nat.sub_le 3 2) i)) := by
    rw [hschur, helem]
    intro hcomm
    have h01 := congrFun (congrFun hcomm 0) 1
    simp [e00, e01, e10, e11, Matrix.mul_apply] at h01
  exact ⟨h, μ, hh0, hμ, heq, hne_zero, hne_comm⟩

end CounterexampleAndWitness

end Papers.arxiv_2110_03108
