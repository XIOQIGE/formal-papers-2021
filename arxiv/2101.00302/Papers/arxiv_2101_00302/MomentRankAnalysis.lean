module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Cooper, Grant Fickes, "Recurrence
   Ranks and Moment Sequences", arXiv:2101.00302, https://arxiv.org/abs/2101.00302. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MvPolynomial.WaringRank.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2101_00302.HankelDefs
public import Papers.arxiv_2101_00302.MeasureSeriesDefs
public import Papers.arxiv_2101_00302.RecurrenceDefs
import PaperLib.LinearAlgebra.Matrix.SylvesterRank
import Papers.arxiv_2101_00302.Preliminaries
import TauCeti.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Binary Waring Decompositions, Infinite Hankel Rank, and Atomic Complex Measures

This module proves the binary Waring-form, infinite Hankel rank / Vandermonde decomposition, and
nonzero $r$-atomic Borel complex measure characterizations of finite moment rank from Section 3 of
Joshua Cooper and Grant Fickes, *Recurrence Ranks and Moment Sequences* (`arXiv:2101.00302v1`),
isolated inside `Papers.arxiv_2101_00302` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2101_00302.HasWaringBinaryDecomp`,
  `Papers.arxiv_2101_00302.HasMinimalWaringBinaryDecomp`: minimal binary Waring linear-form
  power decompositions for `hankelBinaryForm`.
* `Papers.arxiv_2101_00302.hankelBinaryForm_eq_waringBinaryForm_iff`,
  `Papers.arxiv_2101_00302.hasWaringRankAtMost_hankelBinaryForm`,
  `Papers.arxiv_2101_00302.waringRank_hankelBinaryForm_le`,
  `Papers.arxiv_2101_00302.waringRank_hankelBinaryForm_eq_of_hasMomentRank`,
  `Papers.arxiv_2101_00302.hasMomentRank_iff_hasWaringBinaryDecomp`,
  `Papers.arxiv_2101_00302.hasMomentRank_iff_hasMinimalWaringBinaryDecomp`: equivalence between
  moment rank and (minimal) binary Waring decompositions, together with exact computation of
  `MvPolynomial.waringRank (2 * r) (hankelBinaryForm c r t) = r` for every shift `t`.
* `Papers.arxiv_2101_00302.infHankelMatrix_eRank_eq_of_isMomentRepresentation`,
  `Papers.arxiv_2101_00302.hasMomentRank_iff_eRank_and_vandermonde`: infinite Hankel rank
  `(infHankelMatrix c).eRank = r` and non-degenerate Vandermonde decomposition characterization of
  moment rank.
* `Papers.arxiv_2101_00302.hasMomentRank_iff_exists_nonzeroAtomicComplexMeasure`:
  characterization of moment rank via nonzero $r$-atomic Borel complex measures
  `MeasureTheory.ComplexMeasure ℂ`.

## Source correspondence

* `arXiv:2101.00302v1`, Section 3 ( parts (4), (6), and (8), together with
  the Waring-rank discussion following ).

## Formalization Notes

* In  part (8), representing `(c_n)_{n \ge 0}` as the full moment sequence
  `c_n = \int x^n \, \mathrm{d}\mu(x)` of an `r`-atomic complex measure matching the `n + 1`
  indexing `c_n = \sum_{i=1}^r \alpha_i \beta_i^{n+1}` requires all atoms of `\mu` to be nonzero
  (`IsNonzeroAtomicComplexMeasure`), as a nonzero atom at `0` alters `c_0` without affecting `c_n`
  for `n \ge 1`.
-/

public section

namespace Papers.arxiv_2101_00302

open MeasureTheory Polynomial
open scoped Matrix

/-! ### 1. Binary Waring decompositions and Waring rank of Hankel forms -/

section WaringDecomp

/-- A sequence `c : ℕ → ℂ` admits an `r`-term binary Waring decomposition if there exist nonzero
`α β lam : Fin r → ℂ` with `i ↦ α i / β i` injective such that `hankelBinaryForm c r t` equals
`waringBinaryForm α β lam t` for every shift `t : ℕ`. -/
def HasWaringBinaryDecomp (c : ℕ → ℂ) (r : ℕ) : Prop :=
  ∃ α β lam : Fin r → ℂ,
    (∀ i, α i ≠ 0) ∧ (∀ i, β i ≠ 0) ∧ (∀ i, lam i ≠ 0) ∧
      Function.Injective (fun i ↦ α i / β i) ∧
        ∀ t : ℕ, hankelBinaryForm c r t = waringBinaryForm α β lam t

/-- Unfolding characterization for `HasWaringBinaryDecomp c r`. -/
@[grind =]
theorem hasWaringBinaryDecomp_iff {c : ℕ → ℂ} {r : ℕ} :
    HasWaringBinaryDecomp c r ↔
      ∃ α β lam : Fin r → ℂ,
        (∀ i, α i ≠ 0) ∧ (∀ i, β i ≠ 0) ∧ (∀ i, lam i ≠ 0) ∧
          Function.Injective (fun i ↦ α i / β i) ∧
            ∀ t : ℕ, hankelBinaryForm c r t = waringBinaryForm α β lam t :=
  Iff.rfl

/-- A sequence `c : ℕ → ℂ` has a minimal `r`-term binary Waring decomposition if `0 < r`,
`HasWaringBinaryDecomp c r`, and no smaller positive `r' < r` admits one. -/
def HasMinimalWaringBinaryDecomp (c : ℕ → ℂ) (r : ℕ) : Prop :=
  0 < r ∧ HasWaringBinaryDecomp c r ∧
    ∀ r' : ℕ, 0 < r' → r' < r → ¬ HasWaringBinaryDecomp c r'

/-- Unfolding characterization for `HasMinimalWaringBinaryDecomp c r`. -/
@[grind =]
theorem hasMinimalWaringBinaryDecomp_iff {c : ℕ → ℂ} {r : ℕ} :
    HasMinimalWaringBinaryDecomp c r ↔
      0 < r ∧ HasWaringBinaryDecomp c r ∧
        ∀ r' : ℕ, 0 < r' → r' < r → ¬ HasWaringBinaryDecomp c r' :=
  Iff.rfl

private lemma sum_linear_pow_eq_sum_range {s : ℕ} (d : ℕ) (u p q : Fin s → ℂ) :
    (∑ i : Fin s, MvPolynomial.C (u i) *
      (MvPolynomial.C (p i) * MvPolynomial.X (0 : Fin 2) +
        MvPolynomial.C (q i) * MvPolynomial.X 1) ^ d) =
      ∑ j ∈ Finset.range (d + 1),
        MvPolynomial.C ((d.choose j : ℂ) * ∑ i : Fin s, u i * p i ^ (d - j) * q i ^ j) *
          MvPolynomial.X (0 : Fin 2) ^ (d - j) * MvPolynomial.X 1 ^ j := by
  have hexp (i : Fin s) :
      MvPolynomial.C (u i) *
        (MvPolynomial.C (p i) * MvPolynomial.X (0 : Fin 2) +
          MvPolynomial.C (q i) * MvPolynomial.X 1) ^ d =
        ∑ j ∈ Finset.range (d + 1),
          MvPolynomial.C ((d.choose j : ℂ) * (u i * p i ^ (d - j) * q i ^ j)) *
            MvPolynomial.X (0 : Fin 2) ^ (d - j) * MvPolynomial.X 1 ^ j := by
    rw [add_comm (MvPolynomial.C (p i) * MvPolynomial.X (0 : Fin 2)), add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [mul_pow, map_mul, map_pow, map_natCast]
    ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]

private lemma eq_of_sum_range_binaryForm_eq (d : ℕ) (a b : ℕ → ℂ)
    (h : (∑ j ∈ Finset.range (d + 1),
        MvPolynomial.C ((d.choose j : ℂ) * a j) *
          MvPolynomial.X (0 : Fin 2) ^ (d - j) * MvPolynomial.X 1 ^ j) =
      (∑ j ∈ Finset.range (d + 1),
        MvPolynomial.C ((d.choose j : ℂ) * b j) *
          MvPolynomial.X (0 : Fin 2) ^ (d - j) * MvPolynomial.X 1 ^ j)) :
    ∀ j ≤ d, a j = b j := by
  let v : Fin 2 → ℂ[X] := ![1, Polynomial.X]
  have hv0 : v 0 = 1 := rfl
  have hv1 : v 1 = Polynomial.X := rfl
  have heval (f : ℕ → ℂ) :
      MvPolynomial.aeval v
        (∑ j ∈ Finset.range (d + 1),
          MvPolynomial.C ((d.choose j : ℂ) * f j) *
            MvPolynomial.X (0 : Fin 2) ^ (d - j) * MvPolynomial.X 1 ^ j) =
        ∑ j ∈ Finset.range (d + 1),
          Polynomial.C ((d.choose j : ℂ) * f j) * Polynomial.X ^ j := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [map_mul, map_pow, MvPolynomial.aeval_C, Polynomial.algebraMap_eq,
      MvPolynomial.aeval_X, hv0, hv1, one_pow, mul_one]
  have hpoly := congrArg (MvPolynomial.aeval (R := ℂ) v) h
  rw [heval a, heval b] at hpoly
  intro j hj
  have hcoeff := congrArg (fun p : ℂ[X] ↦ p.coeff j) hpoly
  simp only [finsetSum_coeff, coeff_C_mul_X_pow] at hcoeff
  have hsingle (f : ℕ → ℂ) :
      (∑ x ∈ Finset.range (d + 1), if j = x then (d.choose x : ℂ) * f x else 0) =
        (d.choose j : ℂ) * f j := by
    rw [Finset.sum_eq_single j (fun m _ hm ↦ ite_eq_right_iff.mpr fun hjm ↦ absurd hjm hm.symm)
      (fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) hnot)]
    simp only [↓reduceIte]
  rw [hsingle a, hsingle b] at hcoeff
  have hpos : (d.choose j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hj).ne'
  exact mul_left_cancel₀ hpos hcoeff

/-- Coefficientwise characterization of the binary Hankel/Waring polynomial identity
`hankelBinaryForm c r t = waringBinaryForm α β lam t`. -/
theorem hankelBinaryForm_eq_waringBinaryForm_iff {c : ℕ → ℂ} {r t : ℕ}
    {α β lam : Fin r → ℂ} :
    hankelBinaryForm c r t = waringBinaryForm α β lam t ↔
      ∀ j ≤ 2 * r,
        c (j + t) = ∑ i : Fin r, lam i * (β i / α i) ^ t * α i ^ (2 * r - j) * β i ^ j := by
  rw [hankelBinaryForm_def, waringBinaryForm_def,
    sum_linear_pow_eq_sum_range (2 * r) (fun i ↦ lam i * (β i / α i) ^ t) α β]
  constructor
  · intro h j hj
    exact eq_of_sum_range_binaryForm_eq (2 * r) (fun k ↦ c (k + t))
      (fun k ↦ ∑ i : Fin r, lam i * (β i / α i) ^ t * α i ^ (2 * r - k) * β i ^ k) h j hj
  · intro h
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]

/-- An `r`-term binary Waring decomposition witnesses `HasWaringRankAtMost (2 * r) r` for
`hankelBinaryForm c r t` at every shift `t : ℕ`. -/
theorem hasWaringRankAtMost_hankelBinaryForm {c : ℕ → ℂ} {r : ℕ}
    (h : HasWaringBinaryDecomp c r) (t : ℕ) :
    PaperLib.MvPolynomial.HasWaringRankAtMost (2 * r) r (hankelBinaryForm c r t) := by
  rw [hasWaringBinaryDecomp_iff] at h
  rcases h with ⟨α, β, lam, _, _, _, _, heq⟩
  rw [PaperLib.MvPolynomial.hasWaringRankAtMost_iff]
  refine ⟨fun i ↦ lam i * (β i / α i) ^ t,
    fun i ↦ MvPolynomial.C (α i) * MvPolynomial.X 0 + MvPolynomial.C (β i) * MvPolynomial.X 1,
    fun i ↦ (MvPolynomial.isHomogeneous_C_mul_X (α i) 0).add
      (MvPolynomial.isHomogeneous_C_mul_X (β i) 1), ?_⟩
  rw [← waringBinaryForm_def, heq t]

/-- An `r`-term binary Waring decomposition bounds `MvPolynomial.waringRank (2 * r)` of
`hankelBinaryForm c r t` above by `r` for every shift `t : ℕ`. -/
theorem waringRank_hankelBinaryForm_le {c : ℕ → ℂ} {r : ℕ}
    (h : HasWaringBinaryDecomp c r) (t : ℕ) :
    PaperLib.MvPolynomial.waringRank (2 * r) (hankelBinaryForm c r t) ≤ r :=
  PaperLib.MvPolynomial.waringRank_le_of_hasWaringRankAtMost
    (hasWaringRankAtMost_hankelBinaryForm h t)

private lemma hasWaringBinaryDecomp_of_isMomentRepresentation {c : ℕ → ℂ} {r : ℕ}
    {γ δ : Fin r → ℂ} (h : IsMomentRepresentation c r γ δ) : HasWaringBinaryDecomp c r := by
  rw [isMomentRepresentation_iff] at h
  rcases h with ⟨hγ0, hδ0, hδinj, hc⟩
  rw [hasWaringBinaryDecomp_iff]
  refine ⟨fun _ ↦ 1, δ, fun i ↦ γ i * δ i, fun _ ↦ one_ne_zero, hδ0,
    fun i ↦ mul_ne_zero (hγ0 i) (hδ0 i), ?_, fun t ↦ ?_⟩
  · intro i j hij
    exact hδinj (inv_injective (by simpa using hij))
  · rw [hankelBinaryForm_eq_waringBinaryForm_iff]
    intro j _
    rw [hc (j + t)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [div_one, one_pow, mul_one]
    rw [show j + t + 1 = 1 + t + j by omega, pow_add, pow_add, pow_one]
    ring

private lemma isMomentRepresentation_of_hasWaringBinaryDecomp {c : ℕ → ℂ} {r : ℕ}
    (h : HasWaringBinaryDecomp c r) : ∃ γ δ : Fin r → ℂ, IsMomentRepresentation c r γ δ := by
  rw [hasWaringBinaryDecomp_iff] at h
  rcases h with ⟨α, β, lam, hα0, hβ0, hlam0, hinj, heq⟩
  refine ⟨fun i ↦ lam i * α i ^ (2 * r) / (β i / α i), fun i ↦ β i / α i, ?_⟩
  rw [isMomentRepresentation_iff]
  have hdiv0 (i : Fin r) : β i / α i ≠ 0 := div_ne_zero (hβ0 i) (hα0 i)
  refine ⟨fun i ↦ div_ne_zero (mul_ne_zero (hlam0 i) (pow_ne_zero _ (hα0 i))) (hdiv0 i),
    hdiv0, fun i j hij ↦ hinj (inv_injective (by simpa [inv_div] using hij)), fun n ↦ ?_⟩
  have hn := (hankelBinaryForm_eq_waringBinaryForm_iff.mp (heq n)) 0 (Nat.zero_le _)
  rw [zero_add] at hn
  rw [hn]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Nat.sub_zero, pow_zero, mul_one, pow_succ', ← mul_assoc, div_mul_cancel₀ _ (hdiv0 i)]
  ring

private lemma det_hankelMatrix_pred_ne_zero {c : ℕ → ℂ} {m : ℕ} {α β : Fin (m + 1) → ℂ}
    (h : IsMomentRepresentation c (m + 1) α β) (t : ℕ) :
    (hankelMatrix c m t).det ≠ 0 := by
  rw [isMomentRepresentation_iff] at h
  rcases h with ⟨hα0, hβ0, hβinj, hc⟩
  let b : Fin (m + 1) → ℂ := fun i ↦ α i * β i ^ (t + 1)
  have hmat : hankelMatrix c m t =
      (Matrix.vandermonde β)ᵀ * Matrix.diagonal b * Matrix.vandermonde β := by
    rw [← finVandermonde_self_eq_vandermonde,
      finVandermonde_transpose_mul_diagonal_mul_finVandermonde_eq_hankelMatrix]
    ext i j
    simp only [hankelMatrix_apply]
    rw [hc (t + (i : ℕ) + (j : ℕ))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show t + (i : ℕ) + (j : ℕ) + 1 = (t + 1) + ((i : ℕ) + (j : ℕ)) by omega, pow_add]
    dsimp only [b]
    ring
  rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  have hV : (Matrix.vandermonde β).det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hβinj
  have hb : (∏ i : Fin (m + 1), b i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ mul_ne_zero (hα0 i) (pow_ne_zero _ (hβ0 i))
  exact mul_ne_zero (mul_ne_zero hV hb) hV

private lemma rank_hankelMatrix_ge_of_isMomentRepresentation {c : ℕ → ℂ} {r : ℕ} (hr : 0 < r)
    {α β : Fin r → ℂ} (h : IsMomentRepresentation c r α β) (t : ℕ) :
    r ≤ (hankelMatrix c r t).rank := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  dsimp only [Nat.succ_eq_add_one]
  have hsub : (hankelMatrix c (m + 1) t).submatrix Fin.castSucc Fin.castSucc =
      hankelMatrix c m t := by
    ext i j; simp
  have hdet : (hankelMatrix c m t).det ≠ 0 := det_hankelMatrix_pred_ne_zero h t
  have hm_rank : (hankelMatrix c m t).rank = m + 1 := by
    simpa using Matrix.rank_of_det_ne_zero hdet
  simpa [hsub, hm_rank] using
    Matrix.rank_submatrix_le (hankelMatrix c (m + 1) t) Fin.castSucc Fin.castSucc

private lemma rank_finset_sum_le {ι m n K : Type*} [Field K] [Fintype n]
    (s : Finset ι) (M : ι → Matrix m n K) :
    (∑ i ∈ s, M i).rank ≤ ∑ i ∈ s, (M i).rank := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Matrix.rank_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- When `c` has finite moment rank `r`, the binary catalecticant form `hankelBinaryForm c r t`
has exact degree-`2r` Waring rank equal to `r` for every shift `t : ℕ`. -/
theorem waringRank_hankelBinaryForm_eq_of_hasMomentRank {c : ℕ → ℂ} {r : ℕ}
    (h : HasMomentRank c r) (t : ℕ) :
    PaperLib.MvPolynomial.waringRank (2 * r) (hankelBinaryForm c r t) = r := by
  rw [hasMomentRank_iff] at h
  rcases h with ⟨hr, ⟨α, β, hmrep⟩, _⟩
  have hdecomp : HasWaringBinaryDecomp c r :=
    hasWaringBinaryDecomp_of_isMomentRepresentation hmrep
  have hle : PaperLib.MvPolynomial.waringRank (2 * r) (hankelBinaryForm c r t) ≤ r :=
    waringRank_hankelBinaryForm_le hdecomp t
  set s : ℕ := PaperLib.MvPolynomial.waringRank (2 * r) (hankelBinaryForm c r t)
  have hs : PaperLib.MvPolynomial.HasWaringRankAtMost (2 * r) s (hankelBinaryForm c r t) :=
    PaperLib.MvPolynomial.hasWaringRankAtMost_waringRank_of_exists
      ⟨r, hasWaringRankAtMost_hankelBinaryForm hdecomp t⟩
  rw [PaperLib.MvPolynomial.hasWaringRankAtMost_iff] at hs
  rcases hs with ⟨u, l, hl, hsum⟩
  let p : Fin s → ℂ := fun k ↦ (l k).coeff (Finsupp.single 0 1)
  let q : Fin s → ℂ := fun k ↦ (l k).coeff (Finsupp.single 1 1)
  have hl_eq (k : Fin s) :
      l k =
        MvPolynomial.C (p k) * MvPolynomial.X 0 + MvPolynomial.C (q k) * MvPolynomial.X 1 := by
    have hcomp := MvPolynomial.homogeneousComponent_one_eq_sum (l k)
    rw [MvPolynomial.homogeneousComponent_eq_self (hl k), Fin.sum_univ_two] at hcomp
    simpa only [p, q, MvPolynomial.smul_eq_C_mul] using hcomp
  have hform :
      (∑ k : Fin s, MvPolynomial.C (u k) *
        (MvPolynomial.C (p k) * MvPolynomial.X 0 + MvPolynomial.C (q k) * MvPolynomial.X 1) ^
          (2 * r)) =
        hankelBinaryForm c r t := by
    simpa only [← hl_eq] using hsum
  rw [sum_linear_pow_eq_sum_range (2 * r) u p q, hankelBinaryForm_def] at hform
  have hcoeff : ∀ j ≤ 2 * r,
      c (j + t) = ∑ k : Fin s, u k * p k ^ (2 * r - j) * q k ^ j := fun j hj ↦
    (eq_of_sum_range_binaryForm_eq (2 * r)
      (fun m ↦ ∑ k : Fin s, u k * p k ^ (2 * r - m) * q k ^ m)
      (fun m ↦ c (m + t)) hform j hj).symm
  let w (k : Fin s) : Fin (r + 1) → ℂ := fun i ↦ u k * p k ^ (r - (i : ℕ)) * q k ^ (i : ℕ)
  let v (k : Fin s) : Fin (r + 1) → ℂ := fun j ↦ p k ^ (r - (j : ℕ)) * q k ^ (j : ℕ)
  have hH_sum : hankelMatrix c r t = ∑ k : Fin s, Matrix.vecMulVec (w k) (v k) := by
    ext i j
    have hi : (i : ℕ) ≤ r := Nat.le_of_lt_succ i.isLt
    have hj : (j : ℕ) ≤ r := Nat.le_of_lt_succ j.isLt
    have hij : (i : ℕ) + (j : ℕ) ≤ 2 * r := by omega
    rw [hankelMatrix_apply, Matrix.sum_apply, show t + (i : ℕ) + (j : ℕ) =
      ((i : ℕ) + (j : ℕ)) + t by omega, hcoeff _ hij]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.vecMulVec_apply]
    dsimp only [w, v]
    rw [show 2 * r - ((i : ℕ) + (j : ℕ)) = (r - (i : ℕ)) + (r - (j : ℕ)) by omega,
      pow_add, pow_add]
    ring
  have hrank_le : (hankelMatrix c r t).rank ≤ s := by
    rw [hH_sum]
    refine (rank_finset_sum_le Finset.univ fun k ↦ Matrix.vecMulVec (w k) (v k)).trans ?_
    calc ∑ k : Fin s, (Matrix.vecMulVec (w k) (v k)).rank
        ≤ ∑ _k : Fin s, 1 := Finset.sum_le_sum fun k _ ↦ Matrix.rank_vecMulVec_le (w k) (v k)
      _ = s := by simp
  have hge : r ≤ s := (rank_hankelMatrix_ge_of_isMomentRepresentation hr hmrep t).trans hrank_le
  exact le_antisymm hle hge

/-- For `0 < r`, moment rank `r` is equivalent to existence of an `r`-term binary Waring
decomposition `HasWaringBinaryDecomp c r` (minimality holds automatically). -/
theorem hasMomentRank_iff_hasWaringBinaryDecomp {c : ℕ → ℂ} {r : ℕ} (hr : 0 < r) :
    HasMomentRank c r ↔ HasWaringBinaryDecomp c r := by
  refine ⟨fun hm ↦ ?_, fun hw ↦ ?_⟩
  · rcases (hasMomentRank_iff.mp hm).2.1 with ⟨α, β, hrep⟩
    exact hasWaringBinaryDecomp_of_isMomentRepresentation hrep
  · obtain ⟨γ, δ, hrep⟩ := isMomentRepresentation_of_hasWaringBinaryDecomp hw
    exact hasMomentRank_of_isMomentRepresentation hr hrep

/-- Equivalence between moment rank `r` and existence of a minimal `r`-term binary Waring
decomposition (`(1) ↔ (4)`). -/
theorem hasMomentRank_iff_hasMinimalWaringBinaryDecomp {c : ℕ → ℂ} {r : ℕ} :
    HasMomentRank c r ↔ HasMinimalWaringBinaryDecomp c r := by
  have hiff (r' : ℕ) :
      (∃ α β : Fin r' → ℂ, IsMomentRepresentation c r' α β) ↔ HasWaringBinaryDecomp c r' :=
    ⟨fun ⟨α, β, h⟩ ↦ hasWaringBinaryDecomp_of_isMomentRepresentation h,
      isMomentRepresentation_of_hasWaringBinaryDecomp⟩
  rw [hasMomentRank_iff, hasMinimalWaringBinaryDecomp_iff]
  simp_rw [hiff]

end WaringDecomp

/-! ### 2. Infinite Hankel `eRank` and non-degenerate Vandermonde decompositions -/

section InfiniteHankelRank

/-- Every sequence admitting an `r`-term moment representation has infinite Hankel matrix of rank
`(infHankelMatrix c).eRank = r`. -/
theorem infHankelMatrix_eRank_eq_of_isMomentRepresentation {c : ℕ → ℂ} {r : ℕ}
    {α β : Fin r → ℂ} (h : IsMomentRepresentation c r α β) :
    (infHankelMatrix c).eRank = (r : ℕ∞) := by
  rw [isMomentRepresentation_iff] at h
  rcases h with ⟨hα0, hβ0, hβinj, hc⟩
  let H := infHankelMatrix c
  let v : Fin r → (ℕ → ℂ) := fun i k ↦ β i ^ k
  have hcol_mem (j : ℕ) : H.col j ∈ Submodule.span ℂ (Set.range v) := by
    have hcol : H.col j = ∑ i : Fin r, (α i * β i ^ (j + 1)) • v i := by
      ext k
      simp only [H, Matrix.col_apply, infHankelMatrix_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, v]
      rw [hc (k + j)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [show k + j + 1 = (j + 1) + k by omega, pow_add]
      ring
    rw [hcol]
    exact Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hle_cRank : H.cRank ≤ (r : Cardinal) := by
    rw [Matrix.cRank]
    have hsub : Submodule.span ℂ (Set.range H.col) ≤ Submodule.span ℂ (Set.range v) :=
      Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact hcol_mem j)
    refine (Submodule.rank_mono hsub).trans ((rank_span_le _).trans ?_)
    exact Cardinal.mk_range_le.trans_eq (Cardinal.mk_fin r)
  have hle : H.eRank ≤ (r : ℕ∞) := by
    rw [Matrix.eRank, Cardinal.toENat_le_natCast]
    exact hle_cRank
  let Hsub : Matrix (Fin r) (Fin r) ℂ := H.submatrix (Fin.val : Fin r → ℕ) (Fin.val : Fin r → ℕ)
  let V : Matrix (Fin r) (Fin r) ℂ := Matrix.vandermonde β
  let D : Matrix (Fin r) (Fin r) ℂ := Matrix.diagonal fun i ↦ α i * β i
  have hHsub : Hsub = Vᵀ * D * V := by
    dsimp only [V, D]
    rw [← finVandermonde_self_eq_vandermonde,
      finVandermonde_transpose_mul_diagonal_mul_finVandermonde_eq_algHankel]
    ext j k
    simp only [Hsub, H, Matrix.submatrix_apply, infHankelMatrix_apply, algHankel_apply]
    rw [hc ((j : ℕ) + (k : ℕ))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ']
    ring
  have hV_det : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr hβinj
  have hVt_det : Vᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hD_det : D.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ mul_ne_zero (hα0 i) (hβ0 i)
  have hD_rank : D.rank = r := by simpa using Matrix.rank_of_det_ne_zero hD_det
  have hVtD_rank : (Vᵀ * D).rank = r := by
    rw [Matrix.rank_mul_eq_right_of_det_ne_zero Vᵀ D hVt_det, hD_rank]
  have hDV_rank : (D * V).rank = r := by
    rw [Matrix.rank_mul_eq_left_of_det_ne_zero V D hV_det, hD_rank]
  have hfrob := Matrix.rank_mul_add_rank_mul_le_of_isDomain Vᵀ D V
  rw [hVtD_rank, hDV_rank, hD_rank, ← hHsub] at hfrob
  have hr_le : r ≤ Hsub.rank := by omega
  have hHsub_lt : Hsub.eRank < ⊤ :=
    (Matrix.eRank_le_card_width Hsub).trans_lt (by simp)
  have hge : (r : ℕ∞) ≤ H.eRank := by
    calc (r : ℕ∞) ≤ (Hsub.rank : ℕ∞) := Nat.cast_le.mpr hr_le
      _ = (Hsub.eRank.toNat : ℕ∞) := by rw [Matrix.eRank_toNat_eq_rank]
      _ = Hsub.eRank := ENat.natCast_toNat hHsub_lt.ne
      _ ≤ H.eRank := Matrix.eRank_submatrix_le H Fin.val Fin.val
  exact le_antisymm hle hge

private lemma exists_isMomentRepresentation_of_hasNondegenerateVandermondeDecomp
    {c : ℕ → ℂ} (h : HasNondegenerateVandermondeDecomp (infHankelMatrix c)) :
    ∃ (k : ℕ) (α β : Fin k → ℂ), IsMomentRepresentation c k α β := by
  classical
  rw [hasNondegenerateVandermondeDecomp_iff] at h
  rcases h with ⟨m, a, b, ha_ne, heq⟩
  have ha0 : ∀ i, a i ≠ 0 := forall_infVandermonde_ne_zero_iff.mp ha_ne
  have hc_eq (n : ℕ) : c n = ∑ i : Fin m, b i * a i ^ n := by
    have hent := congrArg (fun M : Matrix ℕ ℕ ℂ ↦ M n 0) heq
    rw [infHankelMatrix_apply, add_zero,
      infVandermonde_transpose_mul_diagonal_mul_infVandermonde_apply, add_zero] at hent
    exact hent
  let S₀ : Finset ℂ := Finset.univ.image a
  let W : ℂ → ℂ := fun z ↦ ∑ i : Fin m, if a i = z then b i else 0
  let S : Finset ℂ := S₀.filter fun z ↦ W z ≠ 0
  let e : Fin S.card ≃ S := S.equivFin.symm
  let β : Fin S.card → ℂ := fun p ↦ (e p : ℂ)
  have hβ0 : ∀ p, β p ≠ 0 := fun p ↦ by
    have hmem : β p ∈ S₀ := (Finset.mem_filter.mp (e p).2).1
    rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
    exact hi ▸ ha0 i
  let α : Fin S.card → ℂ := fun p ↦ W (β p) / β p
  refine ⟨S.card, α, β, ?_⟩
  rw [isMomentRepresentation_iff]
  refine ⟨fun p ↦ div_ne_zero (Finset.mem_filter.mp (e p).2).2 (hβ0 p), hβ0,
    Subtype.coe_injective.comp e.injective, fun n ↦ ?_⟩
  calc c n = ∑ i : Fin m, b i * a i ^ n := hc_eq n
    _ = ∑ i : Fin m, ∑ z ∈ S₀, (if a i = z then b i * z ^ n else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have him : a i ∈ S₀ := Finset.mem_image_of_mem _ (Finset.mem_univ i)
        rw [Finset.sum_ite_eq S₀ (a i) (fun z ↦ b i * z ^ n),
          ite_eq_left_iff.mpr fun hnot ↦ absurd him hnot]
    _ = ∑ z ∈ S₀, W z * z ^ n := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        simp only [W, Finset.sum_mul, ite_mul, zero_mul]
    _ = ∑ z ∈ S, W z * z ^ n := by
        refine (Finset.sum_subset (Finset.filter_subset _ S₀) fun z hz hnot ↦ ?_).symm
        have hW0 : W z = 0 := by
          by_contra hne
          exact hnot (Finset.mem_filter.mpr ⟨hz, hne⟩)
        rw [hW0, zero_mul]
    _ = ∑ p : Fin S.card, W (β p) * β p ^ n := by
        rw [← S.sum_coe_sort fun z ↦ W z * z ^ n,
          ← Equiv.sum_comp e fun z : S ↦ W (z : ℂ) * (z : ℂ) ^ n]
    _ = ∑ p : Fin S.card, α p * β p ^ (n + 1) := by
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        dsimp only [α]
        rw [pow_succ', ← mul_assoc, div_mul_cancel₀ _ (hβ0 p)]

/-- For `0 < r`, a sequence `c : ℕ → ℂ` has moment rank `r` if and only if
`(infHankelMatrix c).eRank = r` and `infHankelMatrix c` admits a non-degenerate Vandermonde
decomposition (`(1) ↔ (6)`). -/
theorem hasMomentRank_iff_eRank_and_vandermonde {c : ℕ → ℂ} {r : ℕ} (hr : 0 < r) :
    HasMomentRank c r ↔
      (infHankelMatrix c).eRank = (r : ℕ∞) ∧
        HasNondegenerateVandermondeDecomp (infHankelMatrix c) := by
  constructor
  · intro hm
    rw [hasMomentRank_iff] at hm
    rcases hm with ⟨_, ⟨α, β, hrep⟩, _⟩
    refine ⟨infHankelMatrix_eRank_eq_of_isMomentRepresentation hrep, ?_⟩
    rw [isMomentRepresentation_iff] at hrep
    rcases hrep with ⟨_, hβ0, _, hc⟩
    rw [hasNondegenerateVandermondeDecomp_iff]
    refine ⟨r, β, fun i ↦ α i * β i, forall_infVandermonde_ne_zero_iff.mpr hβ0, ?_⟩
    rw [infVandermonde_transpose_mul_diagonal_mul_infVandermonde]
    ext j k
    simp only [infHankelMatrix_apply]
    rw [hc (j + k)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [pow_succ']
    ring
  · rintro ⟨heRank, hvand⟩
    obtain ⟨k, α, β, hrep⟩ :=
      exists_isMomentRepresentation_of_hasNondegenerateVandermondeDecomp hvand
    have hk : k = r := ENat.natCast_inj.mp
      ((infHankelMatrix_eRank_eq_of_isMomentRepresentation hrep).symm.trans heRank)
    subst hk
    exact hasMomentRank_of_isMomentRepresentation hr hrep

end InfiniteHankelRank

/-! ### 3. Nonzero $r$-atomic Borel complex measure characterization -/

section ComplexMeasureCharacterization

private lemma finsetSum_vectorMeasure_apply {ι : Type*} (s : Finset ι)
    (ν : ι → ComplexMeasure ℂ) (B : Set ℂ) : (∑ i ∈ s, ν i) B = ∑ i ∈ s, ν i B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- For `0 < r`, a sequence `c : ℕ → ℂ` has moment rank `r` if and only if `c` is the complex
moment sequence of a nonzero `r`-atomic Borel complex measure on `ℂ` (`(1) ↔ (8')`). -/
theorem hasMomentRank_iff_exists_nonzeroAtomicComplexMeasure {c : ℕ → ℂ} {r : ℕ} (hr : 0 < r) :
    HasMomentRank c r ↔
      ∃ μ : ComplexMeasure ℂ, IsNonzeroAtomicComplexMeasure μ r ∧ IsComplexMomentSeq μ c := by
  classical
  constructor
  · intro hm
    rw [hasMomentRank_iff] at hm
    rcases hm with ⟨_, ⟨α, β, hrep⟩, _⟩
    rw [isMomentRepresentation_iff] at hrep
    rcases hrep with ⟨hα0, hβ0, hβinj, hc⟩
    let μ : ComplexMeasure ℂ := ∑ i : Fin r, VectorMeasure.dirac (β i) (α i * β i)
    let A : Finset ℂ := Finset.univ.image β
    have hμ_sing (i : Fin r) : μ {β i} = α i * β i := by
      dsimp only [μ]
      rw [finsetSum_vectorMeasure_apply, Finset.sum_eq_single i]
      · exact VectorMeasure.dirac_apply_of_mem (measurableSet_singleton _) (Set.mem_singleton _)
      · intro j _ hj
        exact VectorMeasure.dirac_apply_of_notMem fun hmem ↦
          hj (hβinj (Set.mem_singleton_iff.mp hmem))
      · exact fun hnot ↦ absurd (Finset.mem_univ i) hnot
    have hμ_atomic : IsNonzeroAtomicComplexMeasure μ r := by
      rw [isNonzeroAtomicComplexMeasure_iff_exists_finset_sum_dirac]
      refine ⟨A, by simp [A, Finset.card_image_of_injective Finset.univ hβinj], ?_, ?_⟩
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
        exact ⟨hβ0 i, by rw [hμ_sing i]; exact mul_ne_zero (hα0 i) (hβ0 i)⟩
      · dsimp only [A]
        rw [Finset.sum_image fun i _ j _ hij ↦ hβinj hij]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hμ_sing i]
    have hμ_seq : IsComplexMomentSeq μ c := by
      rw [isComplexMomentSeq_iff]
      intro t
      dsimp only [μ]
      rw [complexMoment_sum_dirac, hc t]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ']
      ring
    exact ⟨μ, hμ_atomic, hμ_seq⟩
  · rintro ⟨μ, hμ, hseq⟩
    rw [isNonzeroAtomicComplexMeasure_iff_exists_finset_sum_dirac] at hμ
    rw [isComplexMomentSeq_iff] at hseq
    rcases hμ with ⟨A, hcard, hA, hμ_eq⟩
    let e : Fin r ≃ A := (A.equivFin.trans (finCongr hcard)).symm
    let β : Fin r → ℂ := fun i ↦ (e i : ℂ)
    have hβ0 : ∀ i, β i ≠ 0 := fun i ↦ (hA (β i) (e i).2).1
    let α : Fin r → ℂ := fun i ↦ μ {β i} / β i
    have hrep : IsMomentRepresentation c r α β := by
      rw [isMomentRepresentation_iff]
      refine ⟨fun i ↦ div_ne_zero (hA (β i) (e i).2).2 (hβ0 i), hβ0,
        Subtype.coe_injective.comp e.injective, fun n ↦ ?_⟩
      rw [hseq n, hμ_eq, complexMoment_sum_dirac, ← A.sum_coe_sort fun x ↦ μ {x} * x ^ n,
        ← Equiv.sum_comp e fun x : A ↦ μ {(x : ℂ)} * (x : ℂ) ^ n]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [α, β]
      rw [pow_succ', ← mul_assoc, div_mul_cancel₀ _ (hβ0 i)]
    exact hasMomentRank_of_isMomentRepresentation hr hrep

end ComplexMeasureCharacterization

end Papers.arxiv_2101_00302
