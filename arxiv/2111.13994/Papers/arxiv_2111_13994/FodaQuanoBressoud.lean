module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Berkovich, "Bressoud's identities
   for even moduli. New companions and related positivity results", arXiv:2111.13994,
   https://arxiv.org/abs/2111.13994, DOI: https://doi.org/10.1016/j.disc.2022.113104. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.QSeries.BressoudLimits
public import PaperLib.RingTheory.HabiroRing.QChuVandermonde
public import Papers.arxiv_2111_13994.Defs
public import Papers.arxiv_2111_13994.Transformations

/-!
# Foda–Quano Polynomial Refinements and Bressoud Positivity

This module formalizes the Foda–Quano polynomial refinement `\eqref{1.2}` and its positivity and
admissibility consequences (`\eqref{1.2star}` and `Conjecture 1.1`, `lines 127–179`) of Alexander
Berkovich, *Bressoud's identities for even moduli. New companions and related positivity results*,
`arXiv:2111.13994` (`main.tex`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2111_13994.fodaQuano_identity`: Foda–Quano polynomial refinement `\eqref{1.2}`
  for $v \ge 2$ and $1 \le i \le v$ over any commutative ring `A`, proved via a doubly-bounded
  bilateral Burge induction and $M \to \infty$ polynomial lifting.
- `Papers.arxiv_2111_13994.polyBressoudG_one_one_one_one_one_eq`,
  `Papers.arxiv_2111_13994.not_hasNonnegCoeffs_fodaQuano_v_eq_one`,
  `Papers.arxiv_2111_13994.bressoudG_fodaQuano_eq_finsum`,
  `Papers.arxiv_2111_13994.hasNonnegCoeffs_fodaQuano_bressoudG`,
  `Papers.arxiv_2111_13994.isBressoudAdmissible_fodaQuano`: boundary counterexample at $v = 1$
  for `line 150`, repaired positivity `\eqref{1.2star}` for $v \ge 2$, and admissibility under
  Bressoud's `Conjecture 1.1`.

## Source correspondence

Coverage of `main.tex` (`arXiv:2111.13994`):
- `\eqref{1.2}` (`lines 128–136`): `Papers.arxiv_2111_13994.fodaQuano_identity`.
- `\eqref{1.2star}` and `Conjecture 1.1` (`lines 150–176`):
  `Papers.arxiv_2111_13994.polyBressoudG_one_one_one_one_one_eq`,
  `Papers.arxiv_2111_13994.not_hasNonnegCoeffs_fodaQuano_v_eq_one`,
  `Papers.arxiv_2111_13994.bressoudG_fodaQuano_eq_finsum`,
  `Papers.arxiv_2111_13994.hasNonnegCoeffs_fodaQuano_bressoudG`,
  `Papers.arxiv_2111_13994.isBressoudAdmissible_fodaQuano`.

## Formalization Notes

- On `line 150`, `\eqref{1.2star}` quantifies over $v \ge 1$ and $i = 1, \dots, v$, whereas
  `\eqref{1.1}` and `\eqref{1.2}` require $v \ge 2$: at $(v, i, L) = (1, 1, 1)$,
  $G(1, 1, 1, 1, 1, X) = 1 - X$ has a negative $X$-coefficient (`-1`).
  `Papers.arxiv_2111_13994.not_hasNonnegCoeffs_fodaQuano_v_eq_one` proves the failure at $v = 1$,
  and `Papers.arxiv_2111_13994.hasNonnegCoeffs_fodaQuano_bressoudG` establishes `\eqref{1.2star}`
  for all $v \ge 2$ and $1 \le i \le v$.
-/

public section

namespace Papers.arxiv_2111_13994

open QAnalogue QSeries
open scoped Polynomial

/-! ### Part 1: Doubly-bounded Foda–Quano induction and polynomial identity `\eqref{1.2}` -/

section FodaQuanoIdentity

private lemma quad_lin_nonneg {v Δ : ℕ} (hΔ : Δ < v) (j : ℤ) :
    0 ≤ (v : ℤ) * j * j + (Δ : ℤ) * j := by
  rcases le_or_gt 0 j with hj | hj
  · exact add_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg v) hj) hj)
      (mul_nonneg (Nat.cast_nonneg Δ) hj)
  · have h1 : (1 : ℤ) ≤ -j := by omega
    have h2 : (Δ : ℤ) + 1 ≤ (v : ℤ) * (-j) := by
      have hv1 : (Δ : ℤ) + 1 ≤ (v : ℤ) := by omega
      nlinarith
    nlinarith

private lemma quad_same_nonneg (v : ℕ) (j : ℤ) :
    0 ≤ (v : ℤ) * j * j + (v : ℤ) * j := by
  have hj : 0 ≤ j * (j + 1) := by
    rcases le_or_gt 0 j with h | h
    · exact mul_nonneg h (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have hmul : 0 ≤ (v : ℤ) * (j * (j + 1)) := mul_nonneg (Nat.cast_nonneg v) hj
  linarith

private noncomputable def dbFodaQuanoRhs {A : Type*} [CommRing A] (q : A) (v Δ : ℕ)
    (L M : ℤ) : A :=
  ∑ᶠ j : ℤ,
    (-1 : A) ^ j.natAbs * q ^ ((v : ℤ) * j * j + (Δ : ℤ) * j).natAbs *
      qBinomZ q (L + M - ((v : ℤ) - 1) * j) (L - (v : ℤ) * j) *
      qBinomZ q (L + (Δ : ℤ) + M + ((v : ℤ) - 1) * j) (L + (Δ : ℤ) + (v : ℤ) * j)

private lemma dbFodaQuanoRhs_eq_zero_of_neg {A : Type*} [CommRing A] (q : A) {v Δ : ℕ}
    (hΔ : Δ < v) {L : ℤ} (hL : L < 0) (M : ℤ) :
    dbFodaQuanoRhs q v Δ L M = 0 := by
  unfold dbFodaQuanoRhs
  refine finsum_eq_zero_of_forall_eq_zero fun j ↦ ?_
  rcases le_or_gt 0 j with hj | hj
  · have hneg : L - (v : ℤ) * j < 0 := by nlinarith [show (0 : ℤ) ≤ (v : ℤ) by positivity]
    rw [qBinomZ_of_neg_right q _ hneg, mul_zero, zero_mul]
  · have hneg : L + (Δ : ℤ) + (v : ℤ) * j < 0 := by
      have hvΔ : (Δ : ℤ) + 1 ≤ (v : ℤ) := by omega
      nlinarith
    rw [qBinomZ_of_neg_right q _ hneg, mul_zero]

private lemma dbFodaQuanoRhs_eq_sum_Icc {A : Type*} [CommRing A] (q : A) {v Δ : ℕ}
    (hΔ : Δ < v) (L : ℕ) (M : ℤ) {B : ℕ} (hB : L + Δ ≤ B) :
    dbFodaQuanoRhs q v Δ (L : ℤ) M =
      ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
        (-1 : A) ^ j.natAbs * q ^ ((v : ℤ) * j * j + (Δ : ℤ) * j).natAbs *
          qBinomZ q ((L : ℤ) + M - ((v : ℤ) - 1) * j) ((L : ℤ) - (v : ℤ) * j) *
          qBinomZ q ((L : ℤ) + (Δ : ℤ) + M + ((v : ℤ) - 1) * j)
            ((L : ℤ) + (Δ : ℤ) + (v : ℤ) * j) := by
  unfold dbFodaQuanoRhs
  refine finsum_eq_sum_of_support_subset _ fun j hj ↦ ?_
  rw [Function.mem_support] at hj
  by_contra hnot
  simp only [Finset.mem_coe, Finset.mem_Icc] at hnot
  have hv1 : (1 : ℤ) ≤ (v : ℤ) := by omega
  rcases lt_or_ge j (-(B : ℤ)) with hjl | hjr
  · have hneg : (L : ℤ) + (Δ : ℤ) + (v : ℤ) * j < 0 := by nlinarith
    exact hj (by rw [qBinomZ_of_neg_right q _ hneg, mul_zero])
  · have hjg : (B : ℤ) < j := by omega
    have hneg : (L : ℤ) - (v : ℤ) * j < 0 := by nlinarith
    exact hj (by rw [qBinomZ_of_neg_right q _ hneg, mul_zero, zero_mul])

private lemma dbFodaQuanoRhs_eq_sum_Icc_int {A : Type*} [CommRing A] (q : A) {v Δ : ℕ}
    (hΔ : Δ < v) (L M : ℤ) {B : ℕ} (hB : L.natAbs + Δ ≤ B) :
    dbFodaQuanoRhs q v Δ L M =
      ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
        (-1 : A) ^ j.natAbs * q ^ ((v : ℤ) * j * j + (Δ : ℤ) * j).natAbs *
          qBinomZ q (L + M - ((v : ℤ) - 1) * j) (L - (v : ℤ) * j) *
          qBinomZ q (L + (Δ : ℤ) + M + ((v : ℤ) - 1) * j)
            (L + (Δ : ℤ) + (v : ℤ) * j) := by
  rcases lt_or_ge L 0 with hL | hL
  · rw [dbFodaQuanoRhs_eq_zero_of_neg q hΔ hL]
    refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
    rcases le_or_gt 0 j with hj | hj
    · rw [qBinomZ_of_neg_right q _ (by nlinarith [show (0 : ℤ) ≤ (v : ℤ) by positivity] :
        L - (v : ℤ) * j < 0), mul_zero, zero_mul]
    · have hvΔ : (Δ : ℤ) + 1 ≤ (v : ℤ) := by omega
      rw [qBinomZ_of_neg_right q _ (by nlinarith : L + (Δ : ℤ) + (v : ℤ) * j < 0), mul_zero]
  · obtain ⟨L₀, rfl⟩ := Int.eq_ofNat_of_zero_le hL
    exact dbFodaQuanoRhs_eq_sum_Icc q hΔ L₀ M (by simpa using hB)

private lemma dbFodaQuanoRhs_one {A : Type*} [CommRing A] (q : A) (L : ℤ) (k : ℕ) :
    dbFodaQuanoRhs q 1 0 (L - (k : ℤ)) (k : ℤ) = qBinomZ (q ^ 2) L (k : ℤ) := by
  rcases lt_or_ge L (k : ℤ) with hlt | hge
  · rw [dbFodaQuanoRhs_eq_zero_of_neg q (by omega : 0 < 1) (by omega : L - (k : ℤ) < 0),
      qBinomZ_of_lt (q ^ 2) hlt]
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ L - (k : ℤ))
    have hL : L = ((m + k : ℕ) : ℤ) := by omega
    rw [hm, hL, qBinomZ_natCast, ← qBinom_sub_self (q ^ 2) (by omega : k ≤ m + k),
      show m + k - k = m by omega,
      dbFodaQuanoRhs_eq_sum_Icc q (by omega : 0 < 1) m (k : ℤ) (B := m + k) (by omega)]
    simpa [sub_self, zero_mul, sub_zero, add_zero, one_mul] using
      sum_neg_one_pow_mul_qBinomZ_sq_eq_qBinomZ_sq q m k (m + k) (by omega) (by omega)

private lemma neg_one_pow_neg_sub_one_natAbs {A : Type*} [Ring A] (j : ℤ) :
    (-1 : A) ^ (-j - 1).natAbs = -((-1 : A) ^ j.natAbs) := by
  rcases le_or_gt 0 j with hj | hj
  · have h : (-j - 1).natAbs = j.natAbs + 1 := by omega
    rw [h, pow_succ, mul_neg_one]
  · have h : j.natAbs = (-j - 1).natAbs + 1 := by omega
    rw [h, pow_succ, mul_neg_one, neg_neg]

private lemma dbFodaQuanoRhs_shift_top {A : Type*} [CommRing A] (q : A) {v : ℕ} (hv : 1 ≤ v)
    (L : ℤ) (M : ℕ) {B : ℕ} (hB : L.natAbs + v ≤ B) :
    (∑ j ∈ Finset.Icc (-(B : ℤ) - 1) (B : ℤ),
      (-1 : A) ^ j.natAbs * q ^ ((v : ℤ) * j * j + ((v - 1 : ℕ) : ℤ) * j).natAbs *
        qBinomZ q (L + (M : ℤ) + 1 - ((v : ℤ) - 1) * j) (L - (v : ℤ) * j) *
        qBinomZ q (L + ((v - 1 : ℕ) : ℤ) + (M : ℤ) + ((v : ℤ) - 1) * j)
          (L + ((v - 1 : ℕ) : ℤ) + (v : ℤ) * j)) =
      dbFodaQuanoRhs q v (v - 1) L (M : ℤ) := by
  have hv1 : ((v - 1 : ℕ) : ℤ) = (v : ℤ) - 1 := by omega
  have hv_ge : (1 : ℤ) ≤ (v : ℤ) := by omega
  rcases lt_or_ge L 0 with hL | hL
  · rw [dbFodaQuanoRhs_eq_zero_of_neg q (by omega) hL]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rcases le_or_gt 0 j with hj | hj
    · rw [qBinomZ_of_neg_right q _ (by nlinarith : L - (v : ℤ) * j < 0), mul_zero, zero_mul]
    · rw [qBinomZ_of_neg_right q _ (by nlinarith : L + ((v - 1 : ℕ) : ℤ) + (v : ℤ) * j < 0),
        mul_zero]
  · obtain ⟨L₀, rfl⟩ := Int.eq_ofNat_of_zero_le hL
    have hLBZ : (L₀ : ℤ) + (v : ℤ) ≤ (B : ℤ) := by exact_mod_cast (by simpa using hB : L₀ + v ≤ B)
    have hrhs : dbFodaQuanoRhs q v (v - 1) (L₀ : ℤ) (M : ℤ) =
        ∑ j ∈ Finset.Icc (-(B : ℤ) - 1) (B : ℤ),
          (-1 : A) ^ j.natAbs * q ^ ((v : ℤ) * j * j + ((v - 1 : ℕ) : ℤ) * j).natAbs *
            qBinomZ q ((L₀ : ℤ) + (M : ℤ) - ((v : ℤ) - 1) * j) ((L₀ : ℤ) - (v : ℤ) * j) *
            qBinomZ q ((L₀ : ℤ) + ((v - 1 : ℕ) : ℤ) + (M : ℤ) + ((v : ℤ) - 1) * j)
              ((L₀ : ℤ) + ((v - 1 : ℕ) : ℤ) + (v : ℤ) * j) := by
      rw [dbFodaQuanoRhs_eq_sum_Icc q (by omega) L₀ (M : ℤ) (B := B) (by omega)]
      refine Finset.sum_subset (Finset.Icc_subset_Icc (by omega) le_rfl) fun j hj hnot ↦ ?_
      rw [Finset.mem_Icc] at hj hnot
      have hj_eq : j = -(B : ℤ) - 1 := by omega
      subst hj_eq
      rw [qBinomZ_of_neg_right q _
        (by nlinarith : (L₀ : ℤ) + ((v - 1 : ℕ) : ℤ) + (v : ℤ) * (-(B : ℤ) - 1) < 0), mul_zero]
    rw [hrhs]
    let dTerm : ℤ → A := fun j ↦
      (-1 : A) ^ j.natAbs * q ^ ((v : ℤ) * j * j + (v : ℤ) * j).natAbs *
        qBinomZ q ((L₀ : ℤ) + (M : ℤ) - ((v : ℤ) - 1) * j) ((L₀ : ℤ) - (v : ℤ) * j - 1) *
        qBinomZ q ((L₀ : ℤ) + ((v - 1 : ℕ) : ℤ) + (M : ℤ) + ((v : ℤ) - 1) * j)
          ((L₀ : ℤ) + ((v - 1 : ℕ) : ℤ) + (v : ℤ) * j)
    have hsplit : ∀ j ∈ Finset.Icc (-(B : ℤ) - 1) (B : ℤ),
        (-1 : A) ^ j.natAbs * q ^ ((v : ℤ) * j * j + ((v - 1 : ℕ) : ℤ) * j).natAbs *
          qBinomZ q ((L₀ : ℤ) + (M : ℤ) + 1 - ((v : ℤ) - 1) * j) ((L₀ : ℤ) - (v : ℤ) * j) *
          qBinomZ q ((L₀ : ℤ) + ((v - 1 : ℕ) : ℤ) + (M : ℤ) + ((v : ℤ) - 1) * j)
            ((L₀ : ℤ) + ((v - 1 : ℕ) : ℤ) + (v : ℤ) * j) =
        (-1 : A) ^ j.natAbs * q ^ ((v : ℤ) * j * j + ((v - 1 : ℕ) : ℤ) * j).natAbs *
          qBinomZ q ((L₀ : ℤ) + (M : ℤ) - ((v : ℤ) - 1) * j) ((L₀ : ℤ) - (v : ℤ) * j) *
          qBinomZ q ((L₀ : ℤ) + ((v - 1 : ℕ) : ℤ) + (M : ℤ) + ((v : ℤ) - 1) * j)
            ((L₀ : ℤ) + ((v - 1 : ℕ) : ℤ) + (v : ℤ) * j) +
        q ^ (M + 1) * dTerm j := by
      intro j _
      have hne : (L₀ : ℤ) + (M : ℤ) + 1 - ((v : ℤ) - 1) * j ≠ 0 ∨ (L₀ : ℤ) - (v : ℤ) * j ≠ 0 := by
        by_contra h0; push Not at h0
        have hj_neg : j = -((M : ℤ) + 1) := by linarith [h0.1, h0.2]
        have hvj : (v : ℤ) * j ≤ -1 := by rw [hj_neg]; nlinarith
        linarith [h0.2]
      rw [qBinomZ_recurrence_dual q hne,
        show (L₀ : ℤ) + (M : ℤ) + 1 - ((v : ℤ) - 1) * j - 1 =
          (L₀ : ℤ) + (M : ℤ) - ((v : ℤ) - 1) * j by ring,
        show ((L₀ : ℤ) + (M : ℤ) + 1 - ((v : ℤ) - 1) * j) - ((L₀ : ℤ) - (v : ℤ) * j) =
          (M : ℤ) + 1 + j by ring]
      by_cases hMj : 0 ≤ (M : ℤ) + 1 + j
      · have hpow : q ^ ((v : ℤ) * j * j + ((v - 1 : ℕ) : ℤ) * j).natAbs *
            q ^ ((M : ℤ) + 1 + j).natAbs =
            q ^ (M + 1) * q ^ ((v : ℤ) * j * j + (v : ℤ) * j).natAbs := by
          rw [← pow_add, ← pow_add]
          congr 1; zify
          rw [abs_of_nonneg (quad_lin_nonneg (v := v) (Δ := v - 1) (by omega) j),
            abs_of_nonneg hMj, abs_of_nonneg (quad_same_nonneg v j), hv1]
          ring
        dsimp only [dTerm]
        linear_combination
          ((-1 : A) ^ j.natAbs *
            qBinomZ q ((L₀ : ℤ) + (M : ℤ) - ((v : ℤ) - 1) * j) ((L₀ : ℤ) - (v : ℤ) * j - 1) *
            qBinomZ q ((L₀ : ℤ) + ((v - 1 : ℕ) : ℤ) + (M : ℤ) + ((v : ℤ) - 1) * j)
              ((L₀ : ℤ) + ((v - 1 : ℕ) : ℤ) + (v : ℤ) * j)) * hpow
      · dsimp only [dTerm]
        rw [qBinomZ_of_lt q
          (by linarith : (L₀ : ℤ) + (M : ℤ) - ((v : ℤ) - 1) * j < (L₀ : ℤ) - (v : ℤ) * j - 1)]
        ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    suffices hzero : ∑ j ∈ Finset.Icc (-(B : ℤ) - 1) (B : ℤ), dTerm j = 0 by
      rw [hzero, mul_zero, add_zero]
    have hpart : Finset.Icc (-(B : ℤ) - 1) (B : ℤ) =
        Finset.Icc (-(B : ℤ) - 1) (-1 : ℤ) ∪ Finset.Icc (0 : ℤ) (B : ℤ) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (-(B : ℤ) - 1) (-1 : ℤ)) (Finset.Icc (0 : ℤ) (B : ℤ)) := by
      rw [Finset.disjoint_left]; intro j h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hpart, Finset.sum_union hdisj]
    have hneg_sum : ∑ j ∈ Finset.Icc (-(B : ℤ) - 1) (-1 : ℤ), dTerm j =
        ∑ j ∈ Finset.Icc (0 : ℤ) (B : ℤ), -dTerm j := by
      refine Finset.sum_bij (fun j _ ↦ -j - 1)
        (fun j hj ↦ Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega))
        (fun _ _ _ _ h ↦ by omega)
        (fun j hj ↦ ⟨-j - 1, Finset.mem_Icc.mpr (by have := Finset.mem_Icc.mp hj; omega),
          by omega⟩)
        (fun j _ ↦ ?_)
      dsimp only [dTerm]
      have hexp : (v : ℤ) * j * j + (v : ℤ) * j =
          (v : ℤ) * (-j - 1) * (-j - 1) + (v : ℤ) * (-j - 1) := by ring
      have ht1 : (L₀ : ℤ) + (M : ℤ) - ((v : ℤ) - 1) * j =
          (L₀ : ℤ) + ((v - 1 : ℕ) : ℤ) + (M : ℤ) + ((v : ℤ) - 1) * (-j - 1) := by rw [hv1]; ring
      have hb1 : (L₀ : ℤ) - (v : ℤ) * j - 1 =
          (L₀ : ℤ) + ((v - 1 : ℕ) : ℤ) + (v : ℤ) * (-j - 1) := by rw [hv1]; ring
      have ht2 : (L₀ : ℤ) + ((v - 1 : ℕ) : ℤ) + (M : ℤ) + ((v : ℤ) - 1) * j =
          (L₀ : ℤ) + (M : ℤ) - ((v : ℤ) - 1) * (-j - 1) := by rw [hv1]; ring
      have hb2 : (L₀ : ℤ) + ((v - 1 : ℕ) : ℤ) + (v : ℤ) * j =
          (L₀ : ℤ) - (v : ℤ) * (-j - 1) - 1 := by rw [hv1]; ring
      have hsgn := neg_one_pow_neg_sub_one_natAbs (A := A) (-j - 1)
      rw [show -(-j - 1) - 1 = j by ring] at hsgn
      rw [hexp, ht1, hb1, ht2, hb2, hsgn]
      ring
    rw [hneg_sum, Finset.sum_neg_distrib, neg_add_cancel]

private lemma dbFodaQuano_sum_step_one {A : Type*} [CommRing A] (q : A) {v : ℕ} (hv : 1 ≤ v)
    (L M : ℕ) :
    ∑ k ∈ Finset.range (M + 1),
      q ^ (k ^ 2 + k) *
        qBinomZ q (2 * (L : ℤ) + (v : ℤ) + (M : ℤ) - (k : ℤ)) ((M : ℤ) - (k : ℤ)) *
        dbFodaQuanoRhs q v (v - 1) ((L : ℤ) - (k : ℤ)) (k : ℤ) =
      dbFodaQuanoRhs q (v + 1) v (L : ℤ) (M : ℤ) := by
  let B : ℕ := L + M + v + 1
  have hv1 : ((v - 1 : ℕ) : ℤ) = (v : ℤ) - 1 := by omega
  have hinner : ∀ k ∈ Finset.range (M + 1),
      q ^ (k ^ 2 + k) *
        qBinomZ q (2 * (L : ℤ) + (v : ℤ) + (M : ℤ) - (k : ℤ)) ((M : ℤ) - (k : ℤ)) *
        dbFodaQuanoRhs q v (v - 1) ((L : ℤ) - (k : ℤ)) (k : ℤ) =
      ∑ j ∈ Finset.Icc (-(B : ℤ) - 1) (B : ℤ),
        (-1 : A) ^ j.natAbs * q ^ ((v : ℤ) * j * j + ((v - 1 : ℕ) : ℤ) * j).natAbs *
          (q ^ (k * k + ((1 : ℤ) + 0).natAbs * k) *
            qBinomZ q (2 * (L : ℤ) + (v : ℤ) + (M : ℤ) - (k : ℤ)) ((M : ℤ) - (k : ℤ)) *
            qBinomZ q ((L : ℤ) + 1 - ((v : ℤ) - 1) * j) ((k : ℤ) + j + 1) *
            qBinomZ q ((L : ℤ) + ((v - 1 : ℕ) : ℤ) + ((v : ℤ) - 1) * j) ((k : ℤ) - j + 0)) := by
    intro k hk
    have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [← dbFodaQuanoRhs_shift_top q hv ((L : ℤ) - (k : ℤ)) k (B := B) (by dsimp [B]; omega),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hb1 : qBinomZ q ((L : ℤ) - (k : ℤ) + (k : ℤ) + 1 - ((v : ℤ) - 1) * j)
        ((L : ℤ) - (k : ℤ) - (v : ℤ) * j) =
        qBinomZ q ((L : ℤ) + 1 - ((v : ℤ) - 1) * j) ((k : ℤ) + j + 1) := by
      rw [show (L : ℤ) - (k : ℤ) + (k : ℤ) + 1 - ((v : ℤ) - 1) * j =
        (L : ℤ) + 1 - ((v : ℤ) - 1) * j by ring,
        ← qBinomZ_sub_self q ((L : ℤ) + 1 - ((v : ℤ) - 1) * j) ((k : ℤ) + j + 1)]
      congr 1; ring
    have hb2 : qBinomZ q ((L : ℤ) - (k : ℤ) + ((v - 1 : ℕ) : ℤ) + (k : ℤ) + ((v : ℤ) - 1) * j)
        ((L : ℤ) - (k : ℤ) + ((v - 1 : ℕ) : ℤ) + (v : ℤ) * j) =
        qBinomZ q ((L : ℤ) + ((v - 1 : ℕ) : ℤ) + ((v : ℤ) - 1) * j) ((k : ℤ) - j + 0) := by
      rw [show (L : ℤ) - (k : ℤ) + ((v - 1 : ℕ) : ℤ) + (k : ℤ) + ((v : ℤ) - 1) * j =
        (L : ℤ) + ((v - 1 : ℕ) : ℤ) + ((v : ℤ) - 1) * j by ring,
        ← qBinomZ_sub_self q ((L : ℤ) + ((v - 1 : ℕ) : ℤ) + ((v : ℤ) - 1) * j) ((k : ℤ) - j + 0)]
      congr 1; rw [hv1]; ring
    rw [hb1, hb2, show k ^ 2 + k = k * k + ((1 : ℤ) + 0).natAbs * k by simp [sq]]
    ring
  have hshift_rhs := dbFodaQuanoRhs_shift_top q (v := v + 1) (by omega) (L : ℤ) M (B := B)
    (by dsimp [B]; omega)
  simp only [Nat.add_sub_cancel] at hshift_rhs
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm, ← hshift_rhs]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum]
  let m₁Z : ℤ := (L : ℤ) + 1 - ((v : ℤ) - 1) * j
  let m₂Z : ℤ := (L : ℤ) + ((v - 1 : ℕ) : ℤ) + ((v : ℤ) - 1) * j
  by_cases hm : 0 ≤ m₁Z ∧ 0 ≤ m₂Z
  · obtain ⟨m₁, hm₁⟩ := Int.eq_ofNat_of_zero_le hm.1
    obtain ⟨m₂, hm₂⟩ := Int.eq_ofNat_of_zero_le hm.2
    have hsum_m : ((m₁ + m₂ + M : ℕ) : ℤ) = 2 * (L : ℤ) + (v : ℤ) + (M : ℤ) := by
      have : (m₁ : ℤ) + (m₂ : ℤ) = 2 * (L : ℤ) + (v : ℤ) := by
        rw [← hm₁, ← hm₂]; dsimp [m₁Z, m₂Z]; rw [hv1]; ring
      push_cast; linarith
    have hlhs_eq :
        (∑ k ∈ Finset.range (M + 1),
          q ^ (k * k + ((1 : ℤ) + 0).natAbs * k) *
            qBinomZ q (2 * (L : ℤ) + (v : ℤ) + (M : ℤ) - (k : ℤ)) ((M : ℤ) - (k : ℤ)) *
            qBinomZ q m₁Z ((k : ℤ) + j + 1) * qBinomZ q m₂Z ((k : ℤ) - j + 0)) =
        q ^ ((j + 1) * (j - 0)).natAbs *
          qBinomZ q (((m₁ + M : ℕ) : ℤ) - j + 0) ((M : ℤ) + j + 1) *
          qBinomZ q (((m₂ + M : ℕ) : ℤ) + j + 1) ((M : ℤ) - j + 0) := by
      simpa only [hsum_m, ← hm₁, ← hm₂] using
        burge_sum_range q m₁ m₂ M (α := 1) (β := 0) (by omega) (by omega)
          (by omega : j + 1 ≤ 0 ∨ 0 ≤ j)
    dsimp only [m₁Z, m₂Z] at hlhs_eq
    rw [hlhs_eq]
    have hpow : q ^ ((v : ℤ) * j * j + ((v - 1 : ℕ) : ℤ) * j).natAbs *
        q ^ ((j + 1) * (j - 0)).natAbs =
        q ^ (((v + 1 : ℕ) : ℤ) * j * j + (v : ℤ) * j).natAbs := by
      rw [← pow_add]; congr 1
      have hq1 := quad_lin_nonneg (v := v) (Δ := v - 1) (by omega) j
      have hj1 : 0 ≤ (j + 1) * (j - 0) := by
        rcases le_or_gt 0 j with h | h
        · positivity
        · have : j + 1 ≤ 0 := by omega
          nlinarith
      have hq3 := quad_lin_nonneg (v := v + 1) (Δ := v) (by omega) j
      push_cast at hq3
      zify; rw [abs_of_nonneg hq1, abs_of_nonneg hj1, abs_of_nonneg hq3, hv1]; ring
    have hbin1 : qBinomZ q (((m₁ + M : ℕ) : ℤ) - j + 0) ((M : ℤ) + j + 1) =
        qBinomZ q ((L : ℤ) + (M : ℤ) + 1 - (((v + 1 : ℕ) : ℤ) - 1) * j)
          ((L : ℤ) - ((v + 1 : ℕ) : ℤ) * j) := by
      have ht : ((m₁ + M : ℕ) : ℤ) - j + 0 =
          (L : ℤ) + (M : ℤ) + 1 - (((v + 1 : ℕ) : ℤ) - 1) * j := by
        push_cast; rw [← hm₁]; dsimp [m₁Z]; ring
      rw [ht, ← qBinomZ_sub_self q _ ((M : ℤ) + j + 1)]; congr 1; push_cast; ring
    have hbin2 : qBinomZ q (((m₂ + M : ℕ) : ℤ) + j + 1) ((M : ℤ) - j + 0) =
        qBinomZ q ((L : ℤ) + (v : ℤ) + (M : ℤ) + (((v + 1 : ℕ) : ℤ) - 1) * j)
          ((L : ℤ) + (v : ℤ) + ((v + 1 : ℕ) : ℤ) * j) := by
      have ht : ((m₂ + M : ℕ) : ℤ) + j + 1 =
          (L : ℤ) + (v : ℤ) + (M : ℤ) + (((v + 1 : ℕ) : ℤ) - 1) * j := by
        push_cast; rw [← hm₂]; dsimp [m₂Z]; rw [hv1]; ring
      rw [ht, ← qBinomZ_sub_self q _ ((M : ℤ) - j + 0)]; congr 1; push_cast; ring
    rw [hbin1, hbin2]
    linear_combination
      ((-1 : A) ^ j.natAbs *
        qBinomZ q ((L : ℤ) + (M : ℤ) + 1 - (((v + 1 : ℕ) : ℤ) - 1) * j)
          ((L : ℤ) - ((v + 1 : ℕ) : ℤ) * j) *
        qBinomZ q ((L : ℤ) + (v : ℤ) + (M : ℤ) + (((v + 1 : ℕ) : ℤ) - 1) * j)
          ((L : ℤ) + (v : ℤ) + ((v + 1 : ℕ) : ℤ) * j)) * hpow
  · push Not at hm
    rcases lt_or_ge m₁Z 0 with hm1 | hm1
    · have hj_pos : 0 < j := by dsimp [m₁Z] at hm1; nlinarith
      rw [Finset.sum_eq_zero (fun k _ ↦ by
        rw [qBinomZ_of_neg_left q hm1, mul_zero, zero_mul]), mul_zero,
        qBinomZ_of_neg_right q _
          (by dsimp [m₁Z] at hm1; push_cast; linarith : (L : ℤ) - ((v + 1 : ℕ) : ℤ) * j < 0),
        mul_zero, zero_mul]
    · have hm2 : m₂Z < 0 := hm hm1
      have hj_neg : j < 0 := by dsimp [m₂Z] at hm2; nlinarith
      rw [Finset.sum_eq_zero (fun k _ ↦ by
        rw [qBinomZ_of_neg_left q hm2, mul_zero]), mul_zero,
        qBinomZ_of_neg_right q _
          (by dsimp [m₂Z] at hm2; rw [hv1] at hm2; push_cast; linarith :
            (L : ℤ) + (v : ℤ) + ((v + 1 : ℕ) : ℤ) * j < 0),
        mul_zero]

private lemma dbFodaQuano_sum_step_succ {A : Type*} [CommRing A] (q : A) {v Δ : ℕ}
    (hΔ : Δ < v) (L M : ℕ) :
    ∑ k ∈ Finset.range (M + 1),
      q ^ (k ^ 2) *
        qBinomZ q (2 * (L : ℤ) + (Δ : ℤ) + (M : ℤ) - (k : ℤ)) ((M : ℤ) - (k : ℤ)) *
        dbFodaQuanoRhs q v Δ ((L : ℤ) - (k : ℤ)) (k : ℤ) =
      dbFodaQuanoRhs q (v + 1) Δ (L : ℤ) (M : ℤ) := by
  let B : ℕ := L + M + Δ + 1
  have hinner : ∀ k ∈ Finset.range (M + 1),
      q ^ (k ^ 2) *
        qBinomZ q (2 * (L : ℤ) + (Δ : ℤ) + (M : ℤ) - (k : ℤ)) ((M : ℤ) - (k : ℤ)) *
        dbFodaQuanoRhs q v Δ ((L : ℤ) - (k : ℤ)) (k : ℤ) =
      ∑ j ∈ Finset.Icc (-(B : ℤ)) (B : ℤ),
        (-1 : A) ^ j.natAbs * q ^ ((v : ℤ) * j * j + (Δ : ℤ) * j).natAbs *
          (q ^ (k * k) *
            qBinomZ q (2 * (L : ℤ) + (Δ : ℤ) + (M : ℤ) - (k : ℤ)) ((M : ℤ) - (k : ℤ)) *
            qBinomZ q ((L : ℤ) - ((v : ℤ) - 1) * j) ((k : ℤ) + j) *
            qBinomZ q ((L : ℤ) + (Δ : ℤ) + ((v : ℤ) - 1) * j) ((k : ℤ) - j)) := by
    intro k hk
    have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [dbFodaQuanoRhs_eq_sum_Icc_int q hΔ ((L : ℤ) - (k : ℤ)) (k : ℤ) (B := B)
      (by dsimp [B]; omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hb1 : qBinomZ q ((L : ℤ) - (k : ℤ) + (k : ℤ) - ((v : ℤ) - 1) * j)
        ((L : ℤ) - (k : ℤ) - (v : ℤ) * j) =
        qBinomZ q ((L : ℤ) - ((v : ℤ) - 1) * j) ((k : ℤ) + j) := by
      rw [show (L : ℤ) - (k : ℤ) + (k : ℤ) - ((v : ℤ) - 1) * j =
        (L : ℤ) - ((v : ℤ) - 1) * j by ring,
        ← qBinomZ_sub_self q ((L : ℤ) - ((v : ℤ) - 1) * j) ((k : ℤ) + j)]
      congr 1; ring
    have hb2 : qBinomZ q ((L : ℤ) - (k : ℤ) + (Δ : ℤ) + (k : ℤ) + ((v : ℤ) - 1) * j)
        ((L : ℤ) - (k : ℤ) + (Δ : ℤ) + (v : ℤ) * j) =
        qBinomZ q ((L : ℤ) + (Δ : ℤ) + ((v : ℤ) - 1) * j) ((k : ℤ) - j) := by
      rw [show (L : ℤ) - (k : ℤ) + (Δ : ℤ) + (k : ℤ) + ((v : ℤ) - 1) * j =
        (L : ℤ) + (Δ : ℤ) + ((v : ℤ) - 1) * j by ring,
        ← qBinomZ_sub_self q ((L : ℤ) + (Δ : ℤ) + ((v : ℤ) - 1) * j) ((k : ℤ) - j)]
      congr 1; ring
    rw [hb1, hb2, sq]; ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm,
    dbFodaQuanoRhs_eq_sum_Icc q (by omega : Δ < v + 1) L (M : ℤ) (B := B) (by dsimp [B]; omega)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.mul_sum]
  let m₁Z : ℤ := (L : ℤ) - ((v : ℤ) - 1) * j
  let m₂Z : ℤ := (L : ℤ) + (Δ : ℤ) + ((v : ℤ) - 1) * j
  by_cases hm : 0 ≤ m₁Z ∧ 0 ≤ m₂Z
  · obtain ⟨m₁, hm₁⟩ := Int.eq_ofNat_of_zero_le hm.1
    obtain ⟨m₂, hm₂⟩ := Int.eq_ofNat_of_zero_le hm.2
    have hsum_m : ((m₁ + m₂ + M : ℕ) : ℤ) = 2 * (L : ℤ) + (Δ : ℤ) + (M : ℤ) := by
      have : (m₁ : ℤ) + (m₂ : ℤ) = 2 * (L : ℤ) + (Δ : ℤ) := by
        rw [← hm₁, ← hm₂]; dsimp [m₁Z, m₂Z]; ring
      push_cast; linarith
    have hlhs_eq :
        (∑ k ∈ Finset.range (M + 1),
          q ^ (k * k) *
            qBinomZ q (2 * (L : ℤ) + (Δ : ℤ) + (M : ℤ) - (k : ℤ)) ((M : ℤ) - (k : ℤ)) *
            qBinomZ q m₁Z ((k : ℤ) + j) * qBinomZ q m₂Z ((k : ℤ) - j)) =
        q ^ (j * j).natAbs *
          qBinomZ q (((m₁ + M : ℕ) : ℤ) - j) ((M : ℤ) + j) *
          qBinomZ q (((m₂ + M : ℕ) : ℤ) + j) ((M : ℤ) - j) := by
      simpa only [hsum_m, ← hm₁, ← hm₂] using burge_sum_zero q m₁ m₂ M j
    dsimp only [m₁Z, m₂Z] at hlhs_eq
    rw [hlhs_eq]
    have hpow : q ^ ((v : ℤ) * j * j + (Δ : ℤ) * j).natAbs * q ^ (j * j).natAbs =
        q ^ (((v + 1 : ℕ) : ℤ) * j * j + (Δ : ℤ) * j).natAbs := by
      rw [← pow_add]; congr 1
      have hq1 := quad_lin_nonneg hΔ j
      have hq2 := mul_self_nonneg j
      have hq3 := quad_lin_nonneg (v := v + 1) (Δ := Δ) (by omega) j
      push_cast at hq3
      zify; rw [abs_of_nonneg hq1, abs_of_nonneg hq2, abs_of_nonneg hq3]; ring
    have hbin1 : qBinomZ q (((m₁ + M : ℕ) : ℤ) - j) ((M : ℤ) + j) =
        qBinomZ q ((L : ℤ) + (M : ℤ) - (((v + 1 : ℕ) : ℤ) - 1) * j)
          ((L : ℤ) - ((v + 1 : ℕ) : ℤ) * j) := by
      have ht : ((m₁ + M : ℕ) : ℤ) - j =
          (L : ℤ) + (M : ℤ) - (((v + 1 : ℕ) : ℤ) - 1) * j := by
        push_cast; rw [← hm₁]; dsimp [m₁Z]; ring
      rw [ht, ← qBinomZ_sub_self q _ ((M : ℤ) + j)]; congr 1; push_cast; ring
    have hbin2 : qBinomZ q (((m₂ + M : ℕ) : ℤ) + j) ((M : ℤ) - j) =
        qBinomZ q ((L : ℤ) + (Δ : ℤ) + (M : ℤ) + (((v + 1 : ℕ) : ℤ) - 1) * j)
          ((L : ℤ) + (Δ : ℤ) + ((v + 1 : ℕ) : ℤ) * j) := by
      have ht : ((m₂ + M : ℕ) : ℤ) + j =
          (L : ℤ) + (Δ : ℤ) + (M : ℤ) + (((v + 1 : ℕ) : ℤ) - 1) * j := by
        push_cast; rw [← hm₂]; dsimp [m₂Z]; ring
      rw [ht, ← qBinomZ_sub_self q _ ((M : ℤ) - j)]; congr 1; push_cast; ring
    rw [hbin1, hbin2]
    linear_combination
      ((-1 : A) ^ j.natAbs *
        qBinomZ q ((L : ℤ) + (M : ℤ) - (((v + 1 : ℕ) : ℤ) - 1) * j)
          ((L : ℤ) - ((v + 1 : ℕ) : ℤ) * j) *
        qBinomZ q ((L : ℤ) + (Δ : ℤ) + (M : ℤ) + (((v + 1 : ℕ) : ℤ) - 1) * j)
          ((L : ℤ) + (Δ : ℤ) + ((v + 1 : ℕ) : ℤ) * j)) * hpow
  · push Not at hm
    rcases lt_or_ge m₁Z 0 with hm1 | hm1
    · have hj_pos : 0 < j := by dsimp [m₁Z] at hm1; nlinarith
      rw [Finset.sum_eq_zero (fun k _ ↦ by
        rw [qBinomZ_of_neg_left q hm1, mul_zero, zero_mul]), mul_zero,
        qBinomZ_of_neg_right q _
          (by dsimp [m₁Z] at hm1; push_cast; linarith : (L : ℤ) - ((v + 1 : ℕ) : ℤ) * j < 0),
        mul_zero, zero_mul]
    · have hm2 : m₂Z < 0 := hm hm1
      have hj_neg : j < 0 := by dsimp [m₂Z] at hm2; nlinarith
      rw [Finset.sum_eq_zero (fun k _ ↦ by
        rw [qBinomZ_of_neg_left q hm2, mul_zero]), mul_zero,
        qBinomZ_of_neg_right q _
          (by dsimp [m₂Z] at hm2; push_cast; linarith :
            (L : ℤ) + (Δ : ℤ) + ((v + 1 : ℕ) : ℤ) * j < 0),
        mul_zero]

private lemma fodaQuanoProd_congr_min {A : Type*} [CommSemiring A] {d : ℕ} (hd : 0 < d) (q : A)
    {Δ₁ Δ₂ : ℕ} (h : min Δ₁ (d - 1) = min Δ₂ (d - 1)) (L : ℤ) (n : Fin d → ℕ) :
    fodaQuanoProd q Δ₁ L n = fodaQuanoProd q Δ₂ L n := by
  rw [fodaQuanoProd_of_pos hd, fodaQuanoProd_of_pos hd]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  congr 1; omega

private lemma finsum_cons_fodaQuano_regroup {A : Type*} [CommRing A] (q : A) {d : ℕ} (hd : 0 < d)
    (Δ Δ' i_new i_old : ℕ) (e : ℕ → ℕ)
    (hmin1 : min Δ d = Δ') (hmin2 : min Δ (d - 1) = min Δ' (d - 1))
    (hexp : ∀ (n₀ : ℕ) (n' : Fin d → ℕ),
      quadTailExp (Fin.cons n₀ n') + linTailExp i_new (Fin.cons n₀ n') =
        e (n₀ + ∑ r : Fin d, n' r) + (quadTailExp n' + linTailExp i_old n'))
    (hih : ∀ L' M' : ℕ,
      (∑ᶠ n' : Fin d → ℕ,
        q ^ (quadTailExp n' + linTailExp i_old n') *
          qBinomZ q (2 * (L' : ℤ) + (Δ' : ℤ) + (M' : ℤ) - ((∑ r : Fin d, n' r : ℕ) : ℤ))
            ((M' : ℤ) - ((∑ r : Fin d, n' r : ℕ) : ℤ)) *
          fodaQuanoProd q Δ' (L' : ℤ) n') =
        dbFodaQuanoRhs q (d + 1) Δ' (L' : ℤ) (M' : ℤ))
    (hΔ' : Δ' < d + 1) (L M : ℕ) :
    (∑ᶠ n : Fin (d + 1) → ℕ,
      q ^ (quadTailExp n + linTailExp i_new n) *
        qBinomZ q (2 * (L : ℤ) + (Δ : ℤ) + (M : ℤ) - ((∑ r : Fin (d + 1), n r : ℕ) : ℤ))
          ((M : ℤ) - ((∑ r : Fin (d + 1), n r : ℕ) : ℤ)) *
        fodaQuanoProd q Δ (L : ℤ) n) =
      ∑ k ∈ Finset.range (M + 1),
        q ^ e k *
          qBinomZ q (2 * (L : ℤ) + (Δ : ℤ) + (M : ℤ) - (k : ℤ)) ((M : ℤ) - (k : ℤ)) *
          dbFodaQuanoRhs q (d + 1) Δ' ((L : ℤ) - (k : ℤ)) (k : ℤ) := by
  let termL : ℕ → (Fin d → ℕ) → A := fun n₀ n' ↦
    let c : Fin (d + 1) → ℕ := Fin.cons n₀ n'
    q ^ (quadTailExp c + linTailExp i_new c) *
      qBinomZ q (2 * (L : ℤ) + (Δ : ℤ) + (M : ℤ) - ((∑ r : Fin (d + 1), c r : ℕ) : ℤ))
        ((M : ℤ) - ((∑ r : Fin (d + 1), c r : ℕ) : ℤ)) *
      fodaQuanoProd q Δ (L : ℤ) c
  let termR : ℕ → (Fin d → ℕ) → A := fun k n' ↦
    q ^ e k *
      qBinomZ q (2 * (L : ℤ) + (Δ : ℤ) + (M : ℤ) - (k : ℤ)) ((M : ℤ) - (k : ℤ)) *
      (q ^ (quadTailExp n' + linTailExp i_old n') *
        qBinomZ q
          (2 * ((L : ℤ) - (k : ℤ)) + (Δ' : ℤ) + (k : ℤ) - ((∑ r : Fin d, n' r : ℕ) : ℤ))
          ((k : ℤ) - ((∑ r : Fin d, n' r : ℕ) : ℤ)) *
        fodaQuanoProd q Δ' ((L : ℤ) - (k : ℤ)) n')
  rw [finsum_eq_sum_piFinset_of_gt_sum M _ fun n hgt ↦ by
    rw [qBinomZ_of_neg_right q _ (by omega), mul_zero, zero_mul]]
  rw [sum_piFinset_cons, Finset.sum_comm]
  have hfiber : ∀ n' ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.range (M + 1)),
      ∑ n₀ ∈ Finset.range (M + 1), termL n₀ n' = ∑ k ∈ Finset.range (M + 1), termR k n' := by
    intro n' _
    set S : ℕ := ∑ r : Fin d, n' r
    have hcs : ∀ n₀ : ℕ, ∑ r : Fin (d + 1), (Fin.cons (α := fun _ ↦ ℕ) n₀ n') r = n₀ + S :=
      fun n₀ ↦ by rw [Fin.sum_univ_succ]; simp [S]
    have hsum_lhs : ∑ n₀ ∈ Finset.range (M + 1), termL n₀ n' =
        ∑ n₀ ∈ (Finset.range (M + 1)).filter (fun n₀ ↦ n₀ + S ≤ M), termL n₀ n' := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun n₀ hn₀ hnot ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hn₀ hnot
      dsimp only [termL]; rw [hcs n₀, qBinomZ_of_neg_right q _ (by omega), mul_zero, zero_mul]
    have hsum_rhs : ∑ k ∈ Finset.range (M + 1), termR k n' =
        ∑ k ∈ (Finset.range (M + 1)).filter (fun k ↦ S ≤ k), termR k n' := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun k hk hnot ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hk hnot
      dsimp only [termR]
      rw [qBinomZ_of_neg_right q _ (by omega : (k : ℤ) - (S : ℤ) < 0), mul_zero, zero_mul,
        mul_zero]
    rw [hsum_lhs, hsum_rhs]
    refine Finset.sum_bij (fun n₀ _ ↦ n₀ + S)
      (fun n₀ hn₀ ↦ by simp only [Finset.mem_filter, Finset.mem_range] at hn₀ ⊢; omega)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - S, by simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢; omega,
        by simp only [Finset.mem_filter] at hk; omega⟩)
      (fun n₀ _ ↦ ?_)
    dsimp only [termL, termR]
    have hmin1Z : min (Δ : ℤ) (d : ℤ) = (Δ' : ℤ) := by exact_mod_cast hmin1
    rw [hexp n₀ n', hcs n₀, pow_add, fodaQuanoProd_cons hd q Δ (L : ℤ) n₀ n', hmin1Z,
      fodaQuanoProd_congr_min hd q (Δ₁ := min Δ (d - 1)) (Δ₂ := Δ') (by omega)]
    dsimp only [S]
    have ht : 2 * ((L : ℤ) - ((n₀ + ∑ r : Fin d, n' r : ℕ) : ℤ)) + (Δ' : ℤ) + (n₀ : ℤ) =
        2 * ((L : ℤ) - ((n₀ + ∑ r : Fin d, n' r : ℕ) : ℤ)) + (Δ' : ℤ) +
          ((n₀ + ∑ r : Fin d, n' r : ℕ) : ℤ) - ((∑ r : Fin d, n' r : ℕ) : ℤ) := by
      push_cast; ring
    have hb : (n₀ : ℤ) =
        ((n₀ + ∑ r : Fin d, n' r : ℕ) : ℤ) - ((∑ r : Fin d, n' r : ℕ) : ℤ) := by omega
    rw [ht, hb]; ring
  change ∑ n' ∈ _, ∑ n₀ ∈ _, termL n₀ n' = _
  rw [Finset.sum_congr rfl hfiber, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  dsimp only [termR]; rw [← Finset.mul_sum]; congr 1
  rcases lt_or_ge L k with hLk | hLk
  · rw [dbFodaQuanoRhs_eq_zero_of_neg q hΔ' (by omega : (L : ℤ) - (k : ℤ) < 0)]
    refine Finset.sum_eq_zero fun n' _ ↦ ?_
    rw [fodaQuanoProd_eq_zero_of_lt_sum hd q Δ' ((L : ℤ) - (k : ℤ)) n' (by omega), mul_zero]
  · have hsub_L : (L : ℤ) - (k : ℤ) = ((L - k : ℕ) : ℤ) := by omega
    rw [hsub_L, ← hih (L - k) k]
    symm
    exact finsum_eq_sum_piFinset_of_gt_sum M _ fun n' hgt ↦ by
      rw [qBinomZ_of_neg_right q _ (by omega), mul_zero, zero_mul]

private theorem dbFodaQuano_identity {A : Type*} [CommRing A] (q : A) {v i : ℕ} (hv : 2 ≤ v)
    (hi1 : 1 ≤ i) (hiv : i ≤ v) (L M : ℕ) :
    (∑ᶠ n : Fin (v - 1) → ℕ,
      q ^ (quadTailExp n + linTailExp i n) *
        qBinomZ q (2 * (L : ℤ) + ((v - i : ℕ) : ℤ) + (M : ℤ) - ((∑ r, n r : ℕ) : ℤ))
          ((M : ℤ) - ((∑ r, n r : ℕ) : ℤ)) *
        fodaQuanoProd q (v - i) (L : ℤ) n) =
      dbFodaQuanoRhs q v (v - i) (L : ℤ) (M : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, v = m + 2 := ⟨v - 2, by omega⟩
  clear hv
  induction m generalizing i L M with
  | zero =>
    rw [finsum_eq_sum_piFinset_of_gt_sum M _ fun n hgt ↦ by
      rw [qBinomZ_of_neg_right q _ (by omega), mul_zero, zero_mul]]
    rw [sum_piFinset_one]
    have hi_cases : i = 1 ∨ i = 2 := by omega
    rcases hi_cases with rfl | rfl
    · rw [← dbFodaQuano_sum_step_one q (v := 1) le_rfl L M]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [quadTailExp_one, linTailExp_one_dim_one, fodaQuanoProd_one, dbFodaQuanoRhs_one, sq]
    · rw [show 2 - 2 = 0 from rfl, ← dbFodaQuano_sum_step_succ q (v := 1) (Δ := 0) (by omega) L M]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [quadTailExp_one, fodaQuanoProd_one, dbFodaQuanoRhs_one, sq]
  | succ m ih =>
    have hd : 0 < m + 1 := Nat.succ_pos m
    rcases eq_or_lt_of_le hi1 with rfl | hi2
    · have hih1 : ∀ L' M' : ℕ,
          (∑ᶠ n' : Fin (m + 1) → ℕ,
            q ^ (quadTailExp n' + linTailExp 1 n') *
              qBinomZ q (2 * (L' : ℤ) + ((m + 1 : ℕ) : ℤ) + (M' : ℤ) - ((∑ r, n' r : ℕ) : ℤ))
                ((M' : ℤ) - ((∑ r, n' r : ℕ) : ℤ)) *
              fodaQuanoProd q (m + 1) (L' : ℤ) n') =
            dbFodaQuanoRhs q (m + 2) (m + 1) (L' : ℤ) (M' : ℤ) := fun L' M' ↦ by
        simpa [show m + 2 - 1 = m + 1 by omega] using ih (i := 1) le_rfl L' M' (by omega)
      have hreg := finsum_cons_fodaQuano_regroup q hd (m + 2) (m + 1) 1 1
        (fun k ↦ k ^ 2 + k) (by omega) (by omega)
        (fun n₀ n' ↦ by rw [quadTailExp_cons, linTailExp_one_cons]; ring) hih1 (by omega) L M
      change (∑ᶠ n : Fin ((m + 1) + 1) → ℕ,
        q ^ (quadTailExp n + linTailExp 1 n) *
          qBinomZ q (2 * (L : ℤ) + ((m + 2 : ℕ) : ℤ) + (M : ℤ) - ((∑ r, n r : ℕ) : ℤ))
            ((M : ℤ) - ((∑ r, n r : ℕ) : ℤ)) *
          fodaQuanoProd q (m + 2) (L : ℤ) n) =
        dbFodaQuanoRhs q ((m + 2) + 1) (m + 2) (L : ℤ) (M : ℤ)
      exact hreg.trans (dbFodaQuano_sum_step_one q (v := m + 2) (by omega) L M)
    · obtain ⟨i', rfl⟩ : ∃ i' : ℕ, i = i' + 1 := ⟨i - 1, by omega⟩
      have hi'1 : 1 ≤ i' := by omega
      have hi'v : i' ≤ m + 2 := by omega
      have hih2 : ∀ L' M' : ℕ,
          (∑ᶠ n' : Fin (m + 1) → ℕ,
            q ^ (quadTailExp n' + linTailExp i' n') *
              qBinomZ q
                (2 * (L' : ℤ) + ((m + 2 - i' : ℕ) : ℤ) + (M' : ℤ) - ((∑ r, n' r : ℕ) : ℤ))
                ((M' : ℤ) - ((∑ r, n' r : ℕ) : ℤ)) *
              fodaQuanoProd q (m + 2 - i') (L' : ℤ) n') =
            dbFodaQuanoRhs q (m + 2) (m + 2 - i') (L' : ℤ) (M' : ℤ) := fun L' M' ↦ by
        simpa [show m + 2 - 1 = m + 1 by omega] using ih hi'1 L' M' hi'v
      have hreg := finsum_cons_fodaQuano_regroup q hd (m + 2 - i') (m + 2 - i') (i' + 1) i'
        (fun k ↦ k ^ 2) (by omega) rfl
        (fun n₀ n' ↦ by rw [quadTailExp_cons, linTailExp_succ_cons hi'1]; ring) hih2 (by omega) L M
      have hsub : m + 1 + 2 - (i' + 1) = m + 2 - i' := by omega
      rw [hsub]
      change (∑ᶠ n : Fin ((m + 1) + 1) → ℕ,
        q ^ (quadTailExp n + linTailExp (i' + 1) n) *
          qBinomZ q (2 * (L : ℤ) + ((m + 2 - i' : ℕ) : ℤ) + (M : ℤ) - ((∑ r, n r : ℕ) : ℤ))
            ((M : ℤ) - ((∑ r, n r : ℕ) : ℤ)) *
          fodaQuanoProd q (m + 2 - i') (L : ℤ) n) =
        dbFodaQuanoRhs q ((m + 2) + 1) (m + 2 - i') (L : ℤ) (M : ℤ)
      exact hreg.trans (dbFodaQuano_sum_step_succ q (v := m + 2) (Δ := m + 2 - i') (by omega) L M)

private lemma fodaQuano_identity_complex {q : ℂ} (hq : ‖q‖ < 1) {v i : ℕ} (hv : 2 ≤ v)
    (hi1 : 1 ≤ i) (hiv : i ≤ v) (L : ℕ) :
    (∑ n ∈ Fintype.piFinset (fun _ : Fin (v - 1) ↦ Finset.range (L + 1)),
      q ^ (quadTailExp n + linTailExp i n) * fodaQuanoProd q (v - i) (L : ℤ) n) =
      ∑ j ∈ Finset.Icc (-((L + (v - i) : ℕ) : ℤ)) ((L + (v - i) : ℕ) : ℤ),
        (-1 : ℂ) ^ j.natAbs * q ^ ((v : ℤ) * j * j + ((v - i : ℕ) : ℤ) * j).natAbs *
          qBinomZ q (2 * (L : ℤ) + ((v - i : ℕ) : ℤ)) ((L : ℤ) - (v : ℤ) * j) := by
  set Δ : ℕ := v - i
  have hΔ : Δ < v := by omega
  let P : ℂ := TauCeti.qPochhammer q q (2 * L + Δ)
  have hP_ne : P ≠ 0 := QCalculus.qPochhammer_self_ne_zero_of_norm_lt_one hq (2 * L + Δ)
  let S_L := Fintype.piFinset (fun _ : Fin (v - 1) ↦ Finset.range (L + 1))
  let I_L := Finset.Icc (-((L + Δ : ℕ) : ℤ)) ((L + Δ : ℕ) : ℤ)
  have hlhs_lim :
      Filter.Tendsto
        (fun M : ℕ ↦ P * ∑ᶠ n : Fin (v - 1) → ℕ,
          q ^ (quadTailExp n + linTailExp i n) *
            qBinomZ q (2 * (L : ℤ) + (Δ : ℤ) + (M : ℤ) - ((∑ r, n r : ℕ) : ℤ))
              ((M : ℤ) - ((∑ r, n r : ℕ) : ℤ)) *
            fodaQuanoProd q Δ (L : ℤ) n)
        Filter.atTop
        (nhds (∑ n ∈ S_L, q ^ (quadTailExp n + linTailExp i n) * fodaQuanoProd q Δ (L : ℤ) n)) := by
    have hrew : ∀ M : ℕ,
        (P * ∑ᶠ n : Fin (v - 1) → ℕ,
          q ^ (quadTailExp n + linTailExp i n) *
            qBinomZ q (2 * (L : ℤ) + (Δ : ℤ) + (M : ℤ) - ((∑ r, n r : ℕ) : ℤ))
              ((M : ℤ) - ((∑ r, n r : ℕ) : ℤ)) *
            fodaQuanoProd q Δ (L : ℤ) n) =
        ∑ n ∈ S_L,
          P * qBinomZ q ((M : ℤ) + (2 * (L : ℤ) + (Δ : ℤ) - ((∑ r, n r : ℕ) : ℤ)))
              (2 * (L : ℤ) + (Δ : ℤ)) *
            (q ^ (quadTailExp n + linTailExp i n) * fodaQuanoProd q Δ (L : ℤ) n) := fun M ↦ by
      rw [finsum_mul_fodaQuanoProd_eq_sum (by omega : 0 < v - 1) q Δ L le_rfl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← qBinomZ_sub_self q ((M : ℤ) + (2 * (L : ℤ) + (Δ : ℤ) - ((∑ r, n r : ℕ) : ℤ)))
        (2 * (L : ℤ) + (Δ : ℤ))]
      have hsub : (M : ℤ) + (2 * (L : ℤ) + (Δ : ℤ) - ((∑ r, n r : ℕ) : ℤ)) -
          (2 * (L : ℤ) + (Δ : ℤ)) = (M : ℤ) - ((∑ r, n r : ℕ) : ℤ) := by ring
      have htop : (M : ℤ) + (2 * (L : ℤ) + (Δ : ℤ) - ((∑ r, n r : ℕ) : ℤ)) =
          2 * (L : ℤ) + (Δ : ℤ) + (M : ℤ) - ((∑ r, n r : ℕ) : ℤ) := by ring
      rw [hsub, htop]; ring
    simp_rw [hrew]
    refine tendsto_finsetSum S_L fun n _ ↦ ?_
    have hlim := tendsto_qBinomZ_add_const_left_atTop hq
      (2 * (L : ℤ) + (Δ : ℤ) - ((∑ r, n r : ℕ) : ℤ)) (2 * (L : ℤ) + (Δ : ℤ))
    have hc : 0 ≤ 2 * (L : ℤ) + (Δ : ℤ) := by positivity
    have hto : (2 * (L : ℤ) + (Δ : ℤ)).toNat = 2 * L + Δ := by omega
    simp only [hc, ↓reduceIte, hto] at hlim
    simpa [P, mul_inv_cancel₀ hP_ne] using (tendsto_const_nhds (x := P).mul hlim).mul_const
      (q ^ (quadTailExp n + linTailExp i n) * fodaQuanoProd q Δ (L : ℤ) n)
  have hrhs_lim :
      Filter.Tendsto
        (fun M : ℕ ↦ P * dbFodaQuanoRhs q v Δ (L : ℤ) (M : ℤ))
        Filter.atTop
        (nhds (∑ j ∈ I_L,
          (-1 : ℂ) ^ j.natAbs * q ^ ((v : ℤ) * j * j + (Δ : ℤ) * j).natAbs *
            qBinomZ q (2 * (L : ℤ) + (Δ : ℤ)) ((L : ℤ) - (v : ℤ) * j))) := by
    have hrew : ∀ M : ℕ,
        P * dbFodaQuanoRhs q v Δ (L : ℤ) (M : ℤ) =
          ∑ j ∈ I_L,
            (-1 : ℂ) ^ j.natAbs * q ^ ((v : ℤ) * j * j + (Δ : ℤ) * j).natAbs *
              (P *
                qBinomZ q ((M : ℤ) + ((L : ℤ) - ((v : ℤ) - 1) * j)) ((L : ℤ) - (v : ℤ) * j) *
                qBinomZ q ((M : ℤ) + ((L : ℤ) + (Δ : ℤ) + ((v : ℤ) - 1) * j))
                  ((L : ℤ) + (Δ : ℤ) + (v : ℤ) * j)) := fun M ↦ by
      rw [dbFodaQuanoRhs_eq_sum_Icc q hΔ L (M : ℤ) (B := L + Δ) le_rfl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (L : ℤ) + (M : ℤ) - ((v : ℤ) - 1) * j =
          (M : ℤ) + ((L : ℤ) - ((v : ℤ) - 1) * j) by ring,
        show (L : ℤ) + (Δ : ℤ) + (M : ℤ) + ((v : ℤ) - 1) * j =
          (M : ℤ) + ((L : ℤ) + (Δ : ℤ) + ((v : ℤ) - 1) * j) by ring]; ring
    simp_rw [hrew]
    refine tendsto_finsetSum I_L fun j _ ↦ ?_
    refine (tendsto_const_nhds (x :=
      (-1 : ℂ) ^ j.natAbs * q ^ ((v : ℤ) * j * j + (Δ : ℤ) * j).natAbs)).mul ?_
    have hlim1 := tendsto_qBinomZ_add_const_left_atTop hq
      ((L : ℤ) - ((v : ℤ) - 1) * j) ((L : ℤ) - (v : ℤ) * j)
    have hlim2 := tendsto_qBinomZ_add_const_left_atTop hq
      ((L : ℤ) + (Δ : ℤ) + ((v : ℤ) - 1) * j) ((L : ℤ) + (Δ : ℤ) + (v : ℤ) * j)
    have hprod := (tendsto_const_nhds (x := P).mul hlim1).mul hlim2
    by_cases hc : 0 ≤ (L : ℤ) - (v : ℤ) * j ∧ 0 ≤ (L : ℤ) + (Δ : ℤ) + (v : ℤ) * j
    · simp only [hc.1, hc.2, ↓reduceIte] at hprod
      set a : ℕ := ((L : ℤ) - (v : ℤ) * j).toNat
      set b : ℕ := ((L : ℤ) + (Δ : ℤ) + (v : ℤ) * j).toNat
      have hbin : qBinomZ q (2 * (L : ℤ) + (Δ : ℤ)) ((L : ℤ) - (v : ℤ) * j) =
          P * (TauCeti.qPochhammer q q a)⁻¹ * (TauCeti.qPochhammer q q b)⁻¹ := by
        rw [show 2 * (L : ℤ) + (Δ : ℤ) = ((2 * L + Δ : ℕ) : ℤ) by omega,
          show (L : ℤ) - (v : ℤ) * j = (a : ℤ) by omega, qBinomZ_natCast,
          QCalculus.qBinom_eq_qPochhammer_div_of_norm_lt_one hq (by omega : a ≤ 2 * L + Δ),
          ← (by omega : b = 2 * L + Δ - a), div_eq_mul_inv, mul_inv, ← mul_assoc]
      rwa [hbin]
    · push Not at hc
      rcases lt_or_ge ((L : ℤ) - (v : ℤ) * j) 0 with hc1 | hc1
      · simp only [not_le.mpr hc1, ↓reduceIte, mul_zero, zero_mul] at hprod
        rwa [qBinomZ_of_neg_right q _ hc1]
      · have hc2 := hc hc1
        simp only [not_le.mpr hc2, ↓reduceIte, mul_zero] at hprod
        rwa [qBinomZ_of_lt q (by omega : 2 * (L : ℤ) + (Δ : ℤ) < (L : ℤ) - (v : ℤ) * j)]
  exact tendsto_nhds_unique hlhs_lim
    (hrhs_lim.congr fun M ↦ congrArg (P * ·) (dbFodaQuano_identity q hv hi1 hiv L M).symm)

private lemma finsum_fodaQuano_rhs_eq_sum_Icc {A : Type*} [CommRing A] (q : A) {v Δ : ℕ}
    (hv : 1 ≤ v) (L : ℕ) (e : ℤ → ℕ) :
    (∑ᶠ j : ℤ,
      (-1 : A) ^ j.natAbs * q ^ e j *
        qBinomZ q (2 * (L : ℤ) + (Δ : ℤ)) ((L : ℤ) - (v : ℤ) * j)) =
      ∑ j ∈ Finset.Icc (-((L + Δ : ℕ) : ℤ)) ((L + Δ : ℕ) : ℤ),
        (-1 : A) ^ j.natAbs * q ^ e j *
          qBinomZ q (2 * (L : ℤ) + (Δ : ℤ)) ((L : ℤ) - (v : ℤ) * j) := by
  refine finsum_eq_sum_of_support_subset _ fun j hj ↦ ?_
  rw [Function.mem_support] at hj
  by_contra hnot
  simp only [Finset.mem_coe, Finset.mem_Icc] at hnot
  have hv1 : (1 : ℤ) ≤ (v : ℤ) := by omega
  rcases lt_or_ge j (-((L + Δ : ℕ) : ℤ)) with hjl | hjr
  · have hjl' : j < -((L : ℤ) + (Δ : ℤ)) := by omega
    exact hj (by rw [qBinomZ_of_lt q (by nlinarith), mul_zero])
  · have hjg : (L : ℤ) + (Δ : ℤ) < j := by omega
    exact hj (by rw [qBinomZ_of_neg_right q _ (by nlinarith), mul_zero])

/-- Foda–Quano polynomial refinement `\eqref{1.2}` of Bressoud's even-moduli identities over any
commutative ring `A`: for $v \ge 2$, $1 \le i \le v$, and $L \in \mathbb{N}$,
$\sum_{n \in \mathbb{N}^{v - 1}} q^{\sum_{j = 1}^{v - 1} N_j^2 + \sum_{t = i}^{v - 1} N_t}
  \mathrm{fodaQuanoProd}_q(v - i, L, n) =
\sum_{j \in \mathbb{Z}} (-1)^{|j|} q^{v j^2 + (v - i) j} \binom{2 L + v - i}{L - v j}_q$. -/
theorem fodaQuano_identity {A : Type*} [CommRing A] (q : A) {v i : ℕ} (hv : 2 ≤ v)
    (hi1 : 1 ≤ i) (hiv : i ≤ v) (L : ℕ) :
    (∑ᶠ n : Fin (v - 1) → ℕ,
      q ^ (quadTailExp n + linTailExp i n) * fodaQuanoProd q (v - i) (L : ℤ) n) =
      ∑ᶠ j : ℤ,
        (-1 : A) ^ j.natAbs * q ^ ((v : ℤ) * j * j + ((v - i : ℕ) : ℤ) * j).natAbs *
          qBinomZ q (2 * (L : ℤ) + ((v - i : ℕ) : ℤ)) ((L : ℤ) - (v : ℤ) * j) := by
  let S_L := Fintype.piFinset (fun _ : Fin (v - 1) ↦ Finset.range (L + 1))
  let I_L := Finset.Icc (-((L + (v - i) : ℕ) : ℤ)) ((L + (v - i) : ℕ) : ℤ)
  let P_poly : ℤ[X] :=
    ∑ n ∈ S_L,
      (Polynomial.X : ℤ[X]) ^ (quadTailExp n + linTailExp i n) *
        fodaQuanoProd (Polynomial.X : ℤ[X]) (v - i) (L : ℤ) n
  let Q_poly : ℤ[X] :=
    ∑ j ∈ I_L,
      (-1 : ℤ[X]) ^ j.natAbs *
        (Polynomial.X : ℤ[X]) ^ ((v : ℤ) * j * j + ((v - i : ℕ) : ℤ) * j).natAbs *
        qBinomZ (Polynomial.X : ℤ[X]) (2 * (L : ℤ) + ((v - i : ℕ) : ℤ)) ((L : ℤ) - (v : ℤ) * j)
  have hPQ : P_poly = Q_poly := by
    refine eq_of_aeval_complex_norm_lt_one fun z hz ↦ ?_
    have hP : Polynomial.aeval z P_poly =
        ∑ n ∈ S_L, z ^ (quadTailExp n + linTailExp i n) * fodaQuanoProd z (v - i) (L : ℤ) n := by
      dsimp [P_poly]; simp only [map_sum, map_mul, map_pow, Polynomial.aeval_X]
      refine Finset.sum_congr rfl fun n _ ↦ congrArg _ ?_
      simpa using
        map_fodaQuanoProd (Polynomial.aeval z).toRingHom (Polynomial.X : ℤ[X]) (v - i) (L : ℤ) n
    have hQ : Polynomial.aeval z Q_poly =
        ∑ j ∈ I_L,
          (-1 : ℂ) ^ j.natAbs * z ^ ((v : ℤ) * j * j + ((v - i : ℕ) : ℤ) * j).natAbs *
            qBinomZ z (2 * (L : ℤ) + ((v - i : ℕ) : ℤ)) ((L : ℤ) - (v : ℤ) * j) := by
      dsimp [Q_poly]
      simp only [map_sum, map_mul, map_pow, map_neg, map_one, Polynomial.aeval_X]
      refine Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
      simpa using map_qBinomZ (Polynomial.aeval z).toRingHom (Polynomial.X : ℤ[X])
        (2 * (L : ℤ) + ((v - i : ℕ) : ℤ)) ((L : ℤ) - (v : ℤ) * j)
    rw [hP, hQ]
    exact fodaQuano_identity_complex hz hv hi1 hiv L
  have hPA : Polynomial.aeval q P_poly =
      ∑ n ∈ S_L, q ^ (quadTailExp n + linTailExp i n) * fodaQuanoProd q (v - i) (L : ℤ) n := by
    dsimp [P_poly]; simp only [map_sum, map_mul, map_pow, Polynomial.aeval_X]
    refine Finset.sum_congr rfl fun n _ ↦ congrArg _ ?_
    simpa using
      map_fodaQuanoProd (Polynomial.aeval q).toRingHom (Polynomial.X : ℤ[X]) (v - i) (L : ℤ) n
  have hQA : Polynomial.aeval q Q_poly =
      ∑ j ∈ I_L,
        (-1 : A) ^ j.natAbs * q ^ ((v : ℤ) * j * j + ((v - i : ℕ) : ℤ) * j).natAbs *
          qBinomZ q (2 * (L : ℤ) + ((v - i : ℕ) : ℤ)) ((L : ℤ) - (v : ℤ) * j) := by
    dsimp [Q_poly]
    simp only [map_sum, map_mul, map_pow, map_neg, map_one, Polynomial.aeval_X]
    refine Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
    simpa using map_qBinomZ (Polynomial.aeval q).toRingHom (Polynomial.X : ℤ[X])
      (2 * (L : ℤ) + ((v - i : ℕ) : ℤ)) ((L : ℤ) - (v : ℤ) * j)
  rw [finsum_mul_fodaQuanoProd_eq_sum (by omega : 0 < v - 1) q (v - i) L le_rfl,
    finsum_fodaQuano_rhs_eq_sum_Icc q (by omega : 1 ≤ v) L]
  exact hPA.symm.trans ((congrArg (Polynomial.aeval q) hPQ).trans hQA)

end FodaQuanoIdentity

/-! ### Part 2: Positivity `\eqref{1.2star}`, $v = 1$ errata disproof, and admissibility -/

section FodaQuanoPositivity

/-- Explicit evaluation of `polyBressoudG ℤ 1 1 1 1 1` (the $(v, i, L) = (1, 1, 1)$ instance of
`\eqref{1.2star}` on `line 150`), showing $G(1, 1, 1, 1, 1, X) = 1 - X$. -/
theorem polyBressoudG_one_one_one_one_one_eq :
    polyBressoudG ℤ 1 1 1 1 1 = 1 - Polynomial.X := by
  have he : ∀ j : ℤ, (((j * j).natAbs : ℕ) : ℚ) = bressoudExpRat 1 1 1 j := fun j ↦ by
    rw [bressoudExpRat_def, ← Int.cast_natCast, Int.natAbs_of_nonneg (mul_self_nonneg j)]
    push_cast; ring
  rw [polyBressoudG_def, bressoudG_eq_sum_Icc_of_mul_eq (Polynomial.X : ℤ[X]) 1 1
    (K := 1) (a := 1) (b := 1) (by decide) (by norm_num) (by norm_num) 2 (by decide)
    (fun j ↦ (j * j).natAbs) he]
  rw [show Finset.Icc (-((2 : ℕ) : ℤ)) (2 : ℕ) = {-2, -1, 0, 1, 2} by decide]
  simp only [Finset.sum_insert (by decide : (-2 : ℤ) ∉ ({-1, 0, 1, 2} : Finset ℤ)),
    Finset.sum_insert (by decide : (-1 : ℤ) ∉ ({0, 1, 2} : Finset ℤ)),
    Finset.sum_insert (by decide : (0 : ℤ) ∉ ({1, 2} : Finset ℤ)),
    Finset.sum_insert (by decide : (1 : ℤ) ∉ ({2} : Finset ℤ)),
    Finset.sum_singleton, Nat.cast_one, one_mul]
  have h23 : qBinomZ (Polynomial.X : ℤ[X]) 2 (1 - -2) = 0 := qBinomZ_of_lt _ (by omega)
  have h2m1 : qBinomZ (Polynomial.X : ℤ[X]) 2 (1 - 2) = 0 := qBinomZ_of_neg_right _ _ (by omega)
  have h22 : qBinomZ (Polynomial.X : ℤ[X]) 2 (1 - -1) = 1 := qBinomZ_self _ (by omega)
  have h20 : qBinomZ (Polynomial.X : ℤ[X]) 2 (1 - 1) = 1 := qBinomZ_zero_right _ (by omega)
  have h21 : qBinomZ (Polynomial.X : ℤ[X]) 2 (1 - 0) = 1 + Polynomial.X := by
    rw [sub_zero, qBinomZ_one_right _ (by omega)]; simp [qInt_succ]
  rw [show (1 : ℤ) + 1 = 2 from rfl, h23, h2m1, h22, h20, h21]
  simp only [Int.natAbs_neg, Int.natAbs_one, Int.natAbs_zero, mul_zero, pow_one, pow_zero]
  ring

/-- Counterexample to the $v = 1$ boundary of `\eqref{1.2star}` (`line 150`): at
$(v, i, L) = (1, 1, 1)$, $G(L, L + v - i, 2 - i/v, i/v, v, X) = 1 - X \notin \mathbb{Z}_{\ge 0}[X]$.
-/
theorem not_hasNonnegCoeffs_fodaQuano_v_eq_one :
    ¬ (polyBressoudG ℤ (1 : ℤ) ((1 : ℤ) + ((1 - 1 : ℕ) : ℤ))
      (2 - (1 : ℚ) / (1 : ℚ)) ((1 : ℚ) / (1 : ℚ)) 1).HasNonnegCoeffs := by
  have heq : polyBressoudG ℤ (1 : ℤ) ((1 : ℤ) + ((1 - 1 : ℕ) : ℤ))
      (2 - (1 : ℚ) / (1 : ℚ)) ((1 : ℚ) / (1 : ℚ)) 1 = 1 - Polynomial.X := by
    norm_num [polyBressoudG_one_one_one_one_one_eq]
  rw [heq]
  intro h
  have hc := h 1
  simp only [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X] at hc
  norm_num at hc

/-- Identification of `bressoudG q L (L + v - i) (2 - i/v) (i/v) v` with the bilateral alternating
`finsum` of `\eqref{1.2}` for $1 \le i \le v$. -/
theorem bressoudG_fodaQuano_eq_finsum {A : Type*} [CommRing A] (q : A) {v i : ℕ}
    (hi1 : 1 ≤ i) (hiv : i ≤ v) (L : ℕ) :
    bressoudG q (L : ℤ) ((L : ℤ) + ((v - i : ℕ) : ℤ))
      (2 - (i : ℚ) / (v : ℚ)) ((i : ℚ) / (v : ℚ)) v =
      ∑ᶠ j : ℤ,
        (-1 : A) ^ j.natAbs * q ^ ((v : ℤ) * j * j + ((v - i : ℕ) : ℤ) * j).natAbs *
          qBinomZ q (2 * (L : ℤ) + ((v - i : ℕ) : ℤ)) ((L : ℤ) - (v : ℤ) * j) := by
  have hv_pos : 0 < v := by omega
  have hvQ : (v : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hv_pos.ne'
  have ha : (2 - (i : ℚ) / (v : ℚ)) * (v : ℚ) = ((2 * v - i : ℕ) : ℚ) := by
    rw [Nat.cast_sub (by omega : i ≤ 2 * v), Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hvQ]
  have hb : ((i : ℚ) / (v : ℚ)) * (v : ℚ) = (i : ℚ) := div_mul_cancel₀ _ hvQ
  rw [bressoudG_eq_finsum q _ _ _ _ hv_pos]
  refine finsum_congr fun j ↦ ?_
  have hexp : bressoudExp (2 - (i : ℚ) / (v : ℚ)) ((i : ℚ) / (v : ℚ)) v j =
      ((v : ℤ) * j * j + ((v - i : ℕ) : ℤ) * j).natAbs := by
    have hnn := quad_lin_nonneg (v := v) (Δ := v - i) (by omega) j
    have hQ : ((bressoudExp (2 - (i : ℚ) / (v : ℚ)) ((i : ℚ) / (v : ℚ)) v j : ℕ) : ℚ) =
        ((((v : ℤ) * j * j + ((v - i : ℕ) : ℤ) * j).natAbs : ℕ) : ℚ) := by
      rw [bressoudExp_nonneg_of_mul ha hb j, bressoudExpRat_def,
        ← Int.cast_natCast (n := ((v : ℤ) * j * j + ((v - i : ℕ) : ℤ) * j).natAbs),
        Int.natAbs_of_nonneg hnn]
      push_cast [Nat.cast_sub hiv]
      field_simp [hvQ]; ring
    exact_mod_cast hQ
  rw [hexp, show (L : ℤ) + ((L : ℤ) + ((v - i : ℕ) : ℤ)) = 2 * (L : ℤ) + ((v - i : ℕ) : ℤ) by ring]

/-- Repaired Foda–Quano positivity `\eqref{1.2star}` (`lines 150–154`): for $v \ge 2$,
$1 \le i \le v$, and $L \in \mathbb{N}$, $G(L, L + v - i, 2 - i/v, i/v, v, X) \in R[X]$ has
nonnegative coefficients over any ordered commutative ring `R`. -/
theorem hasNonnegCoeffs_fodaQuano_bressoudG (R : Type*) [CommRing R] [PartialOrder R]
    [IsOrderedRing R] {v i : ℕ} (hv : 2 ≤ v) (hi1 : 1 ≤ i) (hiv : i ≤ v) (L : ℕ) :
    (polyBressoudG R (L : ℤ) ((L : ℤ) + ((v - i : ℕ) : ℤ))
      (2 - (i : ℚ) / (v : ℚ)) ((i : ℚ) / (v : ℚ)) v).HasNonnegCoeffs := by
  rw [polyBressoudG_def, bressoudG_fodaQuano_eq_finsum _ hi1 hiv L,
    ← fodaQuano_identity (Polynomial.X : R[X]) hv hi1 hiv L,
    finsum_mul_fodaQuanoProd_eq_sum (by omega : 0 < v - 1) (Polynomial.X : R[X]) (v - i) L le_rfl]
  exact Polynomial.HasNonnegCoeffs.sum _ fun n _ ↦
    (Polynomial.hasNonnegCoeffs_X_pow _).mul (hasNonnegCoeffs_fodaQuanoProd R (v - i) (L : ℤ) n)

/-- Verification that `\eqref{1.2star}` satisfies Bressoud's admissibility conditions in
`Conjecture 1.1` (`line 159`) for all $v \ge 2$, $1 \le i \le v$, and $L \in \mathbb{N}$. -/
theorem isBressoudAdmissible_fodaQuano {v i : ℕ} (hv : 2 ≤ v) (hi1 : 1 ≤ i) (hiv : i ≤ v)
    (L : ℕ) :
    IsBressoudAdmissible (L : ℤ) ((L : ℤ) + ((v - i : ℕ) : ℤ))
      (2 - (i : ℚ) / (v : ℚ)) ((i : ℚ) / (v : ℚ)) v := by
  rcases eq_or_lt_of_le hv with rfl | hv3
  · rw [isBressoudAdmissible_of_two]
    have hi_cases : i = 1 ∨ i = 2 := by omega
    rcases hi_cases with rfl | rfl
    · refine ⟨by positivity, by positivity, ⟨3, 1, by norm_num, by norm_num⟩,
        by norm_num, by norm_num, ?_, ?_⟩ <;> push_cast <;> linarith
    · refine ⟨by positivity, by positivity, ⟨2, 2, by norm_num, by norm_num⟩,
        by norm_num, by norm_num, ?_, ?_⟩ <;> push_cast <;> linarith
  · rw [isBressoudAdmissible_of_ne_two (by omega : v ≠ 2)]
    have hv_pos : (0 : ℚ) < (v : ℚ) := by exact_mod_cast (by omega : 0 < v)
    have hvQ : (v : ℚ) ≠ 0 := hv_pos.ne'
    have hi_div_pos : (0 : ℚ) < (i : ℚ) / (v : ℚ) :=
      div_pos (by exact_mod_cast (by omega : 0 < i)) hv_pos
    have hi_div_le : (i : ℚ) / (v : ℚ) ≤ 1 :=
      (div_le_one hv_pos).mpr (by exact_mod_cast hiv)
    have hv3Q : (3 : ℚ) ≤ (v : ℚ) := by exact_mod_cast hv3
    have hivQ : (i : ℚ) ≤ (v : ℚ) := by exact_mod_cast hiv
    have hi1Q : (1 : ℚ) ≤ (i : ℚ) := by exact_mod_cast hi1
    refine ⟨by omega, by positivity, by positivity, ⟨2 * v - i, i, ?_, div_mul_cancel₀ _ hvQ⟩,
      by linarith, by linarith, ?_, ?_⟩
    · rw [Nat.cast_sub (by omega : i ≤ 2 * v), Nat.cast_mul, Nat.cast_ofNat]
      field_simp [hvQ]
    · push_cast [Nat.cast_sub hiv]; linarith
    · push_cast [Nat.cast_sub hiv]; linarith

end FodaQuanoPositivity

end Papers.arxiv_2111_13994
