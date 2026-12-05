module

public import Papers.arxiv_2110_03108.FirstPrePieri
public import PaperLib.Combinatorics.NoncommSymmetricFunction.Immaculate
import Papers.arxiv_2110_03108.BlockTriangular
import Mathlib.Tactic.FinCases

/-!
# Corollaries of the First Pre-Pieri Rule

This module formalizes Section 3 of Darij Grinberg, *The pre-Pieri rules* (`arXiv:2110.03108v2`),
deriving five applications of the first pre-Pieri rule from
`Papers.arxiv_2110_03108.FirstPrePieri` and the bottom-row determinantal collapse lemma from
`Papers.arxiv_2110_03108.BlockTriangular`:

1. **Last-row vanishing corollaries**: over any associative ring `R`, when `h k (n - 1) = 0` for all
   `k < 0` and `α (n - 1) ≤ -n`, the sum of `prePieriT h (α + β)` over nonnegative `n`-tuples `β`
   of weight `p : ℤ` factors as the leading `(n - 1) × (n - 1)` row-ordered determinant multiplied
   on the right by `h (α (n - 1) + n + p) (n - 1)`
   (`Papers.arxiv_2110_03108.first_pre_pieri_vanish_last`), with its commutative specialization
   (`Papers.arxiv_2110_03108.first_pre_pieri_vanish_last_comm`).
2. **Schur-like reindexing**: shifting `α i = μ i - i - 1` yields the noncommutative Jacobi–Trudi
   right-multiplication identity `schurDet _ h μ̄ * h p (n - 1) = ∑ β, schurDet _ h (μ + β)` over
   any associative ring `R` (`Papers.arxiv_2110_03108.first_pre_pieri_schur`), its commutative
   specialization (`Papers.arxiv_2110_03108.first_pre_pieri_schur_comm`), and the row-independent
   classical Jacobi–Trudi identity (`Papers.arxiv_2110_03108.first_pieri_jacobiTrudi`).
3. **Fun's Pieri-like rule for Macdonald's 9th-variation Schur determinants**:
   `Papers.arxiv_2110_03108.funSchurDet` and `Papers.arxiv_2110_03108.fun_pieri_rule` over
   any commutative ring `R`.
4. **Immaculate right-Pieri rule in `NSym k`**: connecting `NSym.immaculate` to the explicit
   permutation sum over `NSym.HSeq` (`Papers.arxiv_2110_03108.immaculate_eq_sum_perm_HSeq`)
   and to `Papers.arxiv_2110_03108.schurDet`
   (`Papers.arxiv_2110_03108.immaculate_eq_schurDet`), then deducing the right-Pieri rule for
   multiplying an immaculate function by `NSym.HGen s`
   (`Papers.arxiv_2110_03108.immaculate_right_pieri_rule`), together with concrete non-vacuity
   and noncommutativity witnesses on `NSym`.

## Main declarations

* `Papers.arxiv_2110_03108.first_pre_pieri_vanish_last`: noncommutative last-row vanishing
  corollary over `[Ring R]`.
* `Papers.arxiv_2110_03108.first_pre_pieri_vanish_last_comm`: commutative determinant
  specialization over `[CommRing R]`.
* `Papers.arxiv_2110_03108.first_pre_pieri_schur`: noncommutative Schur-like reindexing identity
  over `[Ring R]`.
* `Papers.arxiv_2110_03108.first_pre_pieri_schur_comm`: commutative Schur-like reindexing
  identity over `[CommRing R]`.
* `Papers.arxiv_2110_03108.first_pieri_jacobiTrudi`: row-independent commutative specialization
  over `[CommRing R]` for a sequence `h : ℤ → R` with `h 0 = 1` and `h k = 0` for `k < 0`.
* `Papers.arxiv_2110_03108.funSchurDet`, `Papers.arxiv_2110_03108.funSchurDet_def`,
  `Papers.arxiv_2110_03108.fun_pieri_rule`: Macdonald's 9th-variation Schur determinant and Fun's
  Pieri-like rule over `[CommRing R]`.
* `Papers.arxiv_2110_03108.immaculatePieriSet`,
  `Papers.arxiv_2110_03108.immaculatePieriSet_def`,
  `Papers.arxiv_2110_03108.mem_immaculatePieriSet_iff`: summation domain for the immaculate
  right-Pieri rule.
* `Papers.arxiv_2110_03108.immaculate_eq_sum_perm_HSeq`,
  `Papers.arxiv_2110_03108.immaculate_eq_schurDet`: equivalence between `NSym.immaculate`, the
  signed permutation sum over `NSym.HSeq`, and `Papers.arxiv_2110_03108.schurDet`.
* `Papers.arxiv_2110_03108.immaculate_right_pieri_rule`: right-Pieri rule for immaculate
  functions in `NSym k`.
* `Papers.arxiv_2110_03108.immaculate_right_pieri_two_one_one`,
  `Papers.arxiv_2110_03108.immaculate_right_pieri_two_one_one_noncomm`: concrete expansion and
  noncommutativity witness for multiplying `NSym.immaculate ![2, 1]` by `NSym.HGen 1`.

## Source correspondence

Corresponds to `prepieri.tex` (`arXiv:2110.03108v2`), Section 3:
* Corollary 3.1: `Papers.arxiv_2110_03108.first_pre_pieri_vanish_last`.
* Corollary 3.4: `Papers.arxiv_2110_03108.first_pre_pieri_vanish_last_comm`.
* Corollary 3.5: `Papers.arxiv_2110_03108.first_pre_pieri_schur`.
* Corollary 3.6: `Papers.arxiv_2110_03108.first_pre_pieri_schur_comm`.
* Intro Eq. (5): `Papers.arxiv_2110_03108.first_pieri_jacobiTrudi`.
* Proposition 3.7: `Papers.arxiv_2110_03108.funSchurDet`,
  `Papers.arxiv_2110_03108.funSchurDet_def`, `Papers.arxiv_2110_03108.fun_pieri_rule`.
* Proposition 3.8: `Papers.arxiv_2110_03108.immaculatePieriSet`,
  `Papers.arxiv_2110_03108.immaculatePieriSet_def`,
  `Papers.arxiv_2110_03108.mem_immaculatePieriSet_iff`,
  `Papers.arxiv_2110_03108.immaculate_eq_sum_perm_HSeq`,
  `Papers.arxiv_2110_03108.immaculate_eq_schurDet`,
  `Papers.arxiv_2110_03108.immaculate_right_pieri_rule`.

(Lemma 3.2 and Example 3.3 from Section 3.1 are formalized in
`Papers.arxiv_2110_03108.BlockTriangular`.)
-/

@[expose] public section

namespace Papers.arxiv_2110_03108

section VanishLast

/-- Last-row vanishing corollary of the first pre-Pieri rule over an arbitrary associative ring `R`:
for `0 < n`, `p : ℤ`, a family `h : ℤ → Fin n → R` vanishing on the last row for negative indices,
and `α : Fin n → ℤ` with last entry `≤ -n`, the sum of `prePieriT h (α + β)` over nonnegative
`n`-tuples `β` of weight `p` factors as the leading `(n - 1) × (n - 1)` row-ordered noncommutative
determinant multiplied on the right by `h (α (n - 1) + n + p) (n - 1)`. -/
theorem first_pre_pieri_vanish_last {R : Type*} [Ring R] {n : ℕ} (hn : 0 < n) (p : ℤ)
    (h : ℤ → Fin n → R)
    (h0 : ∀ k : ℤ, k < 0 → h k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0)
    (α : Fin n → ℤ) (hα : α ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ -(n : ℤ)) :
    ∑ β ∈ intTupleNatSum n p, prePieriT h (α + β) =
      (Matrix.of fun i j : Fin (n - 1) ↦
        h (α (Fin.castLE (Nat.sub_le n 1) i) + ((j : ℕ) : ℤ) + 1)
          (Fin.castLE (Nat.sub_le n 1) i)).ncDet *
        h (α ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ + (n : ℤ) + p)
          ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  by_cases hp : p < 0
  · rw [intTupleNatSum_of_neg hp, Finset.sum_empty, h0 _ (by omega), mul_zero]
  · have hp0 : 0 ≤ p := not_lt.mp hp
    have hq : (p.toNat : ℤ) = p := Int.toNat_of_nonneg hp0
    rw [← hq, first_pre_pieri_rule hn p.toNat h α]
    have hlast_zero :
        ∀ j : Fin n, (j : ℕ) + 1 < n →
          prePieriMatrix h α (firstShiftTuple n p.toNat)
            ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ j = 0 := by
      intro j hj
      rw [prePieriMatrix_apply, firstShiftTuple_of_lt hj]
      exact h0 _ (by omega)
    rw [ncDet_eq_mul_last_of_last_row_zero hn _ hlast_zero]
    congr 1
    · congr 1
      ext i j
      have hj_lt : ((Fin.castLE (Nat.sub_le n 1) j : Fin n) : ℕ) + 1 < n := by
        simp only [Fin.val_castLE]
        omega
      rw [Matrix.of_apply, Matrix.of_apply, prePieriMatrix_apply, firstShiftTuple_of_lt hj_lt]
      simp only [Fin.val_castLE]
      congr 1
      ring
    · rw [prePieriMatrix_apply, firstShiftTuple_def]
      dsimp only
      have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
      rw [ite_eq_left hsub]
      congr 1
      omega

/-- Commutative specialization of `first_pre_pieri_vanish_last`: over a commutative ring
`R`, the noncommutative row-ordered determinants reduce to classical determinants `Matrix.det`. -/
theorem first_pre_pieri_vanish_last_comm {R : Type*} [CommRing R] {n : ℕ} (hn : 0 < n) (p : ℤ)
    (h : ℤ → Fin n → R)
    (h0 : ∀ k : ℤ, k < 0 → h k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0)
    (α : Fin n → ℤ) (hα : α ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ≤ -(n : ℤ)) :
    ∑ β ∈ intTupleNatSum n p,
      (prePieriMatrix h (α + β) (fun j ↦ ((j : ℕ) : ℤ) + 1)).det =
      (Matrix.of fun i j : Fin (n - 1) ↦
        h (α (Fin.castLE (Nat.sub_le n 1) i) + ((j : ℕ) : ℤ) + 1)
          (Fin.castLE (Nat.sub_le n 1) i)).det *
        h (α ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ + (n : ℤ) + p)
          ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
  simpa only [prePieriT_eq_det, Matrix.ncDet_eq_det] using
    first_pre_pieri_vanish_last hn p h h0 α hα

end VanishLast

section SchurReindexing

/-- Schur-like reindexing of the first pre-Pieri rule over an arbitrary associative ring `R`:
for `0 < n`, `p : ℤ`, a family `h : ℤ → Fin n → R` vanishing on the last row for negative indices,
and `μ : Fin n → ℤ` with `μ (n - 1) = 0`, multiplying the leading `(n - 1) × (n - 1)`
noncommutative Schur determinant on the right by `h p (n - 1)` expands as the sum of
`schurDet le_rfl h (μ + β)` over all nonnegative `n`-tuples `β` of weight `p`. -/
theorem first_pre_pieri_schur {R : Type*} [Ring R] {n : ℕ} (hn : 0 < n) (p : ℤ)
    (h : ℤ → Fin n → R)
    (h0 : ∀ k : ℤ, k < 0 → h k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0)
    (μ : Fin n → ℤ) (hμ : μ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0) :
    schurDet (Nat.sub_le n 1) h (fun i : Fin (n - 1) ↦ μ (Fin.castLE (Nat.sub_le n 1) i)) *
      h p ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ =
      ∑ β ∈ intTupleNatSum n p, schurDet le_rfl h (μ + β) := by
  let α : Fin n → ℤ := fun i ↦ μ i - ((i : ℕ) : ℤ) - 1
  have hα_eq : α ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = -(n : ℤ) := by
    dsimp only [α]
    rw [hμ]
    omega
  have hmain := (first_pre_pieri_vanish_last hn p h h0 α hα_eq.le).symm
  have hmat :
      (Matrix.of fun i j : Fin (n - 1) ↦
        h (α (Fin.castLE (Nat.sub_le n 1) i) + ((j : ℕ) : ℤ) + 1)
          (Fin.castLE (Nat.sub_le n 1) i)).ncDet =
        schurDet (Nat.sub_le n 1) h
          (fun i : Fin (n - 1) ↦ μ (Fin.castLE (Nat.sub_le n 1) i)) := by
    rw [schurDet_def]
    congr 1
    ext i j
    simp only [Matrix.of_apply, α, Fin.val_castLE]
    congr 1
    ring
  have hidx : α ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ + (n : ℤ) + p = p := by
    rw [hα_eq]
    ring
  rw [hmat, hidx] at hmain
  refine hmain.trans (Finset.sum_congr rfl fun β _ ↦ ?_)
  have hshift : α + β = fun i : Fin n ↦ (μ + β) i - ((i : ℕ) : ℤ) - 1 := by
    ext i
    simp only [Pi.add_apply, α]
    ring
  rw [hshift, prePieriT_sub_succ_eq_schurDet]

/-- Commutative specialization of `first_pre_pieri_schur`: over a commutative ring `R`,
multiplying the leading `(n - 1) × (n - 1)` Schur determinant by `h p (n - 1)` expands as the sum
of the `n × n` Schur determinants indexed by `μ + β` over nonnegative `n`-tuples `β` of weight
`p`. -/
theorem first_pre_pieri_schur_comm {R : Type*} [CommRing R] {n : ℕ} (hn : 0 < n) (p : ℤ)
    (h : ℤ → Fin n → R)
    (h0 : ∀ k : ℤ, k < 0 → h k ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0)
    (μ : Fin n → ℤ) (hμ : μ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0) :
    h p ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ *
      (Matrix.of fun i j : Fin (n - 1) ↦
        h (μ (Fin.castLE (Nat.sub_le n 1) i) + ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ))
          (Fin.castLE (Nat.sub_le n 1) i)).det =
      ∑ β ∈ intTupleNatSum n p,
        (Matrix.of fun i j : Fin n ↦
          h ((μ + β) i + ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ)) i).det := by
  have hmain := first_pre_pieri_schur hn p h h0 μ hμ
  rw [mul_comm] at hmain
  simpa only [schurDet_eq_det, Fin.castLE_rfl, id_eq] using hmain

/-- Row-independent commutative Jacobi–Trudi first Pieri rule over a commutative ring `R`: for a
sequence `h : ℤ → R` with `h 0 = 1` and `h k = 0` for all `k < 0`, and any `n`-tuple `μ : Fin n → ℤ`
whose last entry vanishes (`μ (n - 1) = 0`), multiplying the `n × n` Jacobi–Trudi determinant of
`μ` by `h p` expands as the sum over all nonnegative `n`-tuples `β` of weight `p`. -/
theorem first_pieri_jacobiTrudi {R : Type*} [CommRing R] {n : ℕ} (hn : 0 < n) (p : ℤ)
    (h : ℤ → R) (h0 : h 0 = 1) (hneg : ∀ k : ℤ, k < 0 → h k = 0)
    (μ : Fin n → ℤ) (hμ : μ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 0) :
    (Matrix.of fun i j : Fin n ↦ h (μ i + ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ))).det * h p =
      ∑ β ∈ intTupleNatSum n p,
        (Matrix.of fun i j : Fin n ↦ h ((μ + β) i + ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ))).det := by
  let M : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i j : Fin n ↦ h (μ i + ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ))
  have hlast :
      ∀ j : Fin n, (j : ℕ) + 1 < n → M ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ j = 0 := by
    intro j hj
    simp only [M, Matrix.of_apply, hμ]
    exact hneg _ (by omega)
  have hdiag : M ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ = 1 := by
    simp only [M, Matrix.of_apply, hμ, zero_add, sub_self, h0]
  have hM_det :
      M.det =
        (Matrix.of fun i j : Fin (n - 1) ↦
          h (μ (Fin.castLE (Nat.sub_le n 1) i) + ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ))).det := by
    rw [← Matrix.ncDet_eq_det M, ncDet_eq_mul_last_of_last_row_zero hn M hlast, hdiag, mul_one,
      Matrix.ncDet_eq_det]
    congr 1
  rw [hM_det, mul_comm]
  exact first_pre_pieri_schur_comm hn p (fun k _ ↦ h k) (fun k hk ↦ hneg k hk) μ hμ

end SchurReindexing

section FunRule

/-- Macdonald's 9th-variation Schur determinant `s_{μ, β}` for a doubly indexed family
`g : ℤ → ℤ → R` over a commutative ring `R`. -/
def funSchurDet {R : Type*} [CommRing R] {m : ℕ} (g : ℤ → ℤ → R)
    (μ β : Fin m → ℤ) : R :=
  (Matrix.of fun i j : Fin m ↦
    g (μ i + ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ))
      (β i + ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ))).det

/-- Definitional expansion of `funSchurDet`. -/
theorem funSchurDet_def {R : Type*} [CommRing R] {m : ℕ} (g : ℤ → ℤ → R)
    (μ β : Fin m → ℤ) :
    funSchurDet g μ β =
      (Matrix.of fun i j : Fin m ↦
        g (μ i + ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ))
          (β i + ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ))).det :=
  rfl

/-- Fun's Pieri-like rule for Macdonald's 9th-variation Schur determinants over a commutative ring
`R`: when `g k j = 0` for all `k < 0` and `μ (Fin.last ℓ) = 0`, multiplying `funSchurDet g μ̄ β`
by `g p q` expands as the sum of `funSchurDet g (μ + δ) (Fin.snoc β (q - p) + δ)` over all
nonnegative `(ℓ + 1)`-tuples `δ` of weight `p`. -/
theorem fun_pieri_rule {R : Type*} [CommRing R] (ℓ : ℕ) (p q : ℤ)
    (g : ℤ → ℤ → R) (hg : ∀ k : ℤ, k < 0 → ∀ j : ℤ, g k j = 0)
    (μ : Fin (ℓ + 1) → ℤ) (hμ : μ (Fin.last ℓ) = 0) (β : Fin ℓ → ℤ) :
    g p q * funSchurDet g (fun i : Fin ℓ ↦ μ i.castSucc) β =
      ∑ δ ∈ intTupleNatSum (ℓ + 1) p,
        funSchurDet g (μ + δ) (Fin.snoc β (q - p) + δ) := by
  let β' : Fin (ℓ + 1) → ℤ := Fin.snoc β (q - p)
  let h : ℤ → Fin (ℓ + 1) → R := fun k i ↦ g k (β' i - μ i + k)
  have h0 : ∀ k : ℤ, k < 0 →
      h k ⟨(ℓ + 1) - 1, Nat.sub_lt (Nat.succ_pos ℓ) Nat.one_pos⟩ = 0 :=
    fun k hk ↦ hg k hk _
  have hmain := first_pre_pieri_schur_comm (Nat.succ_pos ℓ) p h h0 μ hμ
  have hpq : h p ⟨(ℓ + 1) - 1, Nat.sub_lt (Nat.succ_pos ℓ) Nat.one_pos⟩ = g p q := by
    have hlast : β' (Fin.last ℓ) = q - p := Fin.snoc_last (α := fun _ ↦ ℤ) (q - p) β
    change g p (β' (Fin.last ℓ) - μ (Fin.last ℓ) + p) = g p q
    rw [hlast, hμ]
    congr 1
    ring
  have hlhs :
      (Matrix.of fun i j : Fin ((ℓ + 1) - 1) ↦
        h (μ (Fin.castLE (Nat.sub_le (ℓ + 1) 1) i) + ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ))
          (Fin.castLE (Nat.sub_le (ℓ + 1) 1) i)).det =
        funSchurDet g (fun i : Fin ℓ ↦ μ i.castSucc) β := by
    rw [funSchurDet_def]
    congr 1
    ext i j
    have hcast : β' i.castSucc = β i := Fin.snoc_castSucc (α := fun _ ↦ ℤ) (q - p) β i
    change g (μ i.castSucc + ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ))
        (β' i.castSucc - μ i.castSucc +
          (μ i.castSucc + ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ))) =
      g (μ i.castSucc + ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ))
        (β i + ((j : ℕ) : ℤ) - ((i : ℕ) : ℤ))
    rw [hcast]
    congr 1
    ring
  rw [hpq, hlhs] at hmain
  refine hmain.trans (Finset.sum_congr rfl fun δ _ ↦ ?_)
  rw [funSchurDet_def]
  congr 1
  ext i j
  simp only [Matrix.of_apply, h, Pi.add_apply]
  congr 1
  ring

end FunRule

section ImmaculatePieri

/-- The finite set of integer `(n + 1)`-tuples `β` satisfying `|β| = |α| + s`,
`α i ≤ β i` for `i : Fin n`, and `0 ≤ β (Fin.last n)`. -/
def immaculatePieriSet {n : ℕ} (α : Fin n → ℤ) (s : ℤ) : Finset (Fin (n + 1) → ℤ) :=
  (intTupleNatSum (n + 1) s).image (fun γ ↦ Fin.snoc α 0 + γ)

/-- Definitional expansion of `immaculatePieriSet`. -/
theorem immaculatePieriSet_def {n : ℕ} (α : Fin n → ℤ) (s : ℤ) :
    immaculatePieriSet α s =
      (intTupleNatSum (n + 1) s).image (fun γ ↦ Fin.snoc α 0 + γ) :=
  rfl

private lemma tupleSum_snoc_zero {n : ℕ} (α : Fin n → ℤ) :
    tupleSum (Fin.snoc α (0 : ℤ)) = tupleSum α := by
  rw [tupleSum_def, tupleSum_def, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last, add_zero]

/-- Membership characterization of `immaculatePieriSet`: an integer `(n + 1)`-tuple `β`
belongs to `immaculatePieriSet α s` if and only if `tupleSum β = tupleSum α + s`,
`α i ≤ β i.castSucc` for all `i : Fin n`, and `0 ≤ β (Fin.last n)`. -/
@[simp]
theorem mem_immaculatePieriSet_iff {n : ℕ} {α : Fin n → ℤ} {s : ℤ}
    {β : Fin (n + 1) → ℤ} :
    β ∈ immaculatePieriSet α s ↔
      tupleSum β = tupleSum α + s ∧
        (∀ i : Fin n, α i ≤ β i.castSucc) ∧ 0 ≤ β (Fin.last n) := by
  rw [immaculatePieriSet_def, Finset.mem_image]
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    rw [mem_intTupleNatSum_iff] at hγ
    refine ⟨?_, fun i ↦ ?_, ?_⟩
    · rw [tupleSum_add, tupleSum_snoc_zero, hγ.2]
    · simp only [Pi.add_apply, Fin.snoc_castSucc]
      linarith [hγ.1 i.castSucc]
    · simp only [Pi.add_apply, Fin.snoc_last, zero_add]
      exact hγ.1 (Fin.last n)
  · rintro ⟨hsum, hle, hlast⟩
    refine ⟨β - Fin.snoc α 0, ?_, add_sub_cancel _ _⟩
    rw [mem_intTupleNatSum_iff]
    refine ⟨fun j ↦ ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simp only [Pi.sub_apply, Fin.snoc_last, sub_zero]
        exact hlast
      · simp only [Pi.sub_apply, Fin.snoc_castSucc, sub_nonneg]
        exact hle i
    · rw [tupleSum_sub, tupleSum_snoc_zero, hsum, add_sub_cancel_left]

/-- Explicit permutation-sum expansion of the immaculate noncommutative symmetric function
`NSym.immaculate α` in terms of `NSym.HSeq`. -/
theorem immaculate_eq_sum_perm_HSeq {k : Type*} [CommRing k] {m : ℕ} (α : Fin m → ℤ) :
    (NSym.immaculate α : NSym k) =
      ∑ σ : Equiv.Perm (Fin m), Equiv.Perm.sign σ •
        NSym.HSeq (fun i : Fin m ↦ α i + ((σ i : ℕ) : ℤ) - ((i : ℕ) : ℤ)) := by
  rw [NSym.immaculate_eq_ncDet_immaculateMatrix, Matrix.ncDet_def]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1
  rw [NSym.HSeq_def, NSym.HList_def, List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i : Fin m ↦ ?_))
  rw [NSym.immaculateMatrix_apply]
  dsimp only [Function.comp_def]
  congr 1
  ring

/-- Equivalence between `NSym.immaculate α` and the noncommutative Schur determinant `schurDet`
evaluated at the row-independent family `(r, _) ↦ NSym.HGen r`. -/
theorem immaculate_eq_schurDet {k : Type*} [CommRing k] {n m : ℕ} (hm : m ≤ n)
    (α : Fin m → ℤ) :
    (NSym.immaculate α : NSym k) = schurDet hm (fun r (_ : Fin n) ↦ NSym.HGen r) α := by
  rw [NSym.immaculate_eq_ncDet_immaculateMatrix, schurDet_def]
  congr 1
  apply Matrix.ext
  intro i j
  rw [NSym.immaculateMatrix_apply, Matrix.of_apply]
  exact congrArg (NSym.HGen (R := k)) (by ring)

/-- **Immaculate right-Pieri rule** in `NSym k`: for any commutative ring `k`, `n : ℕ`,
`α : Fin n → ℤ`, and `s : ℤ`, right multiplication of `NSym.immaculate α` by `NSym.HGen s`
expands as the sum of `NSym.immaculate β` over `β ∈ immaculatePieriSet α s`. -/
theorem immaculate_right_pieri_rule {k : Type*} [CommRing k] {n : ℕ}
    (α : Fin n → ℤ) (s : ℤ) :
    (NSym.immaculate α : NSym k) * NSym.HGen s =
      ∑ β ∈ immaculatePieriSet α s, NSym.immaculate β := by
  let h : ℤ → Fin (n + 1) → NSym k := fun r _ ↦ NSym.HGen r
  let μ : Fin (n + 1) → ℤ := Fin.snoc α 0
  have h0 : ∀ r : ℤ, r < 0 →
      h r ⟨(n + 1) - 1, Nat.sub_lt (Nat.succ_pos n) Nat.one_pos⟩ = 0 :=
    fun r hr ↦ NSym.HGen_of_neg hr
  have hμ : μ ⟨(n + 1) - 1, Nat.sub_lt (Nat.succ_pos n) Nat.one_pos⟩ = 0 :=
    Fin.snoc_last (α := fun _ ↦ ℤ) 0 α
  have hmain := first_pre_pieri_schur (R := NSym k) (Nat.succ_pos n) s h h0 μ hμ
  have hμ_init : (fun i : Fin ((n + 1) - 1) ↦ μ (Fin.castLE (Nat.sub_le (n + 1) 1) i)) = α := by
    ext i
    exact Fin.snoc_castSucc (α := fun _ ↦ ℤ) 0 α i
  rw [hμ_init, ← immaculate_eq_schurDet (Nat.sub_le (n + 1) 1) α] at hmain
  have hsum :
      ∑ β ∈ immaculatePieriSet α s, (NSym.immaculate β : NSym k) =
        ∑ γ ∈ intTupleNatSum (n + 1) s, (NSym.immaculate (μ + γ) : NSym k) := by
    rw [immaculatePieriSet_def, Finset.sum_image]
    intro γ₁ _ γ₂ _ heq
    exact add_left_cancel heq
  rw [hsum]
  refine hmain.trans (Finset.sum_congr rfl fun γ _ ↦ ?_)
  exact (immaculate_eq_schurDet le_rfl (μ + γ)).symm

private lemma immaculatePieriSet_two_one_one :
    immaculatePieriSet (![2, 1] : Fin 2 → ℤ) 1 = {![3, 1, 0], ![2, 2, 0], ![2, 1, 1]} := by
  ext β
  have hsum3 : tupleSum β = β 0 + β 1 + β 2 := by
    rw [tupleSum_def, Fin.sum_univ_three]
  have hsum2 : tupleSum (![2, 1] : Fin 2 → ℤ) = 3 := by
    rw [tupleSum_def, Fin.sum_univ_two]
    rfl
  have hlast : (Fin.last 2 : Fin 3) = 2 := rfl
  rw [mem_immaculatePieriSet_iff, hsum3, hsum2, hlast]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.forall_fin_two,
    Fin.castSucc_zero, Fin.castSucc_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor
  · rintro ⟨hsum, ⟨h0, h1⟩, h2⟩
    have hcases :
        (β 0 = 3 ∧ β 1 = 1 ∧ β 2 = 0) ∨
        (β 0 = 2 ∧ β 1 = 2 ∧ β 2 = 0) ∨
        (β 0 = 2 ∧ β 1 = 1 ∧ β 2 = 1) := by
      omega
    rcases hcases with ⟨r0, r1, r2⟩ | ⟨r0, r1, r2⟩ | ⟨r0, r1, r2⟩
    · left; ext i; fin_cases i <;> simp [r0, r1, r2]
    · right; left; ext i; fin_cases i <;> simp [r0, r1, r2]
    · right; right; ext i; fin_cases i <;> simp [r0, r1, r2]
  · rintro (rfl | rfl | rfl) <;> refine ⟨rfl, ⟨by decide, by decide⟩, by decide⟩

/-- Concrete expansion of the immaculate right-Pieri rule for `α = ![2, 1]` and `s = 1` in
`NSym k`: `S_(2,1) * H_1 = S_(3,1,0) + S_(2,2,0) + S_(2,1,1)`. -/
theorem immaculate_right_pieri_two_one_one {k : Type*} [CommRing k] :
    (NSym.immaculate (![2, 1] : Fin 2 → ℤ) : NSym k) * NSym.HGen 1 =
      NSym.immaculate (![3, 1, 0] : Fin 3 → ℤ) +
        NSym.immaculate (![2, 2, 0] : Fin 3 → ℤ) +
        NSym.immaculate (![2, 1, 1] : Fin 3 → ℤ) := by
  rw [immaculate_right_pieri_rule, immaculatePieriSet_two_one_one]
  have h12 : (![3, 1, 0] : Fin 3 → ℤ) ≠ ![2, 2, 0] := by
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  have h13 : (![3, 1, 0] : Fin 3 → ℤ) ≠ ![2, 1, 1] := by
    intro h
    have h0 := congrFun h 0
    norm_num at h0
  have h23 : (![2, 2, 0] : Fin 3 → ℤ) ≠ ![2, 1, 1] := by
    intro h
    have h1 := congrFun h 1
    norm_num at h1
  rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton, add_assoc]

/-- Non-vacuity and noncommutativity witness for the immaculate right-Pieri rule over any nontrivial
commutative ring `k` (in particular `NSym ℤ`): `NSym.immaculate ![2, 1] * NSym.HGen 1` is nonzero
and distinct from `NSym.HGen 1 * NSym.immaculate ![2, 1]`. -/
theorem immaculate_right_pieri_two_one_one_noncomm {k : Type*} [CommRing k] [Nontrivial k] :
    (NSym.immaculate (![2, 1] : Fin 2 → ℤ) : NSym k) * NSym.HGen 1 ≠ 0 ∧
      (NSym.immaculate (![2, 1] : Fin 2 → ℤ) : NSym k) * NSym.HGen 1 ≠
        NSym.HGen 1 * NSym.immaculate (![2, 1] : Fin 2 → ℤ) := by
  have h21 :
      (NSym.immaculate (![2, 1] : Fin 2 → ℤ) : NSym k) =
        NSym.HBasis [(2 : ℕ+), 1] - NSym.HBasis [(3 : ℕ+)] := by
    rw [NSym.immaculate_eq_ncDet_immaculateMatrix, Matrix.ncDet_fin_two]
    simp only [NSym.immaculateMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.val_zero, Fin.val_one]
    rw [show (2 : ℤ) - (0 : ℕ) + (0 : ℕ) = ((2 : ℕ+) : ℤ) from rfl,
      show (1 : ℤ) - (1 : ℕ) + (1 : ℕ) = ((1 : ℕ+) : ℤ) from rfl,
      show (2 : ℤ) - (0 : ℕ) + (1 : ℕ) = ((3 : ℕ+) : ℤ) from rfl,
      show (1 : ℤ) - (1 : ℕ) + (0 : ℕ) = 0 from rfl,
      NSym.HGen_pnat, NSym.HGen_pnat, NSym.HGen_pnat, NSym.HGen_zero, mul_one, NSym.HBasis_mul]
    rfl
  have h1 : (NSym.HGen 1 : NSym k) = NSym.HBasis [(1 : ℕ+)] := NSym.HGen_pnat 1
  have hright :
      (NSym.immaculate (![2, 1] : Fin 2 → ℤ) : NSym k) * NSym.HGen 1 =
        NSym.HBasis [(2 : ℕ+), 1, 1] - NSym.HBasis [(3 : ℕ+), 1] := by
    rw [h21, h1, sub_mul, NSym.HBasis_mul, NSym.HBasis_mul]
    rfl
  have hleft :
      (NSym.HGen 1 : NSym k) * NSym.immaculate (![2, 1] : Fin 2 → ℤ) =
        NSym.HBasis [(1 : ℕ+), 2, 1] - NSym.HBasis [(1 : ℕ+), 3] := by
    rw [h21, h1, mul_sub, NSym.HBasis_mul, NSym.HBasis_mul]
    rfl
  have hne31 : ([(3 : ℕ+), 1] : List ℕ+) ≠ [(2 : ℕ+), 1, 1] := by decide
  have hne121 : ([(1 : ℕ+), 2, 1] : List ℕ+) ≠ [(2 : ℕ+), 1, 1] := by decide
  have hne13 : ([(1 : ℕ+), 3] : List ℕ+) ≠ [(2 : ℕ+), 1, 1] := by decide
  have hcoeffR :
      NSym.coeffH [(2 : ℕ+), 1, 1]
        ((NSym.immaculate (![2, 1] : Fin 2 → ℤ) : NSym k) * NSym.HGen 1) = 1 := by
    rw [hright, map_sub, NSym.coeffH_HBasis, NSym.coeffH_HBasis]
    simp [hne31]
  have hcoeffL :
      NSym.coeffH [(2 : ℕ+), 1, 1]
        ((NSym.HGen 1 : NSym k) * NSym.immaculate (![2, 1] : Fin 2 → ℤ)) = 0 := by
    rw [hleft, map_sub, NSym.coeffH_HBasis, NSym.coeffH_HBasis]
    simp [hne121, hne13]
  refine ⟨fun hzero ↦ ?_, fun heq ↦ ?_⟩
  · have h := congrArg (NSym.coeffH [(2 : ℕ+), 1, 1]) hzero
    rw [hcoeffR, map_zero] at h
    exact one_ne_zero h
  · have h := congrArg (NSym.coeffH [(2 : ℕ+), 1, 1]) heq
    rw [hcoeffR, hcoeffL] at h
    exact one_ne_zero h

end ImmaculatePieri

end Papers.arxiv_2110_03108
