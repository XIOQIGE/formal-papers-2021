module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabien Le Floc'h, "Entropy of
   Mersenne-Twisters", arXiv:2101.11350, https://arxiv.org/abs/2101.11350. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_11350.BlockDet
public import Papers.arxiv_2101_11350.Defs

import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-!
# Characteristic Polynomials of Twisted GFSR and Mersenne-Twister Generators

This module formalizes the characteristic polynomial formulas in Appendices A and B of
Fabien Le Floc'h, *"Entropy of Mersenne-Twisters"* (`arXiv:2101.11350`):

## Main results

- `Papers.arxiv_2101_11350.charpoly_twistedGFSRMatrix`: for any commutative ring `R`,
  $m < n$, and $S \in M_w(R)$, the twisted GFSR transition matrix satisfies
  $\phi_B(t) = \phi_S(t^n - t^m)$ (Appendix A, Eq. (5), `main.tex:328-330`).
- `Papers.arxiv_2101_11350.charpoly_twistedGFSRMatrix_charTwo`: in characteristic $2$
  (e.g., $\mathbb{F}_2$), this reduces to Matsumoto–Kurita's $\phi_B(t) = \phi_S(t^n + t^m)$
  (Appendix A, `main.tex:323, 327`).
- `Papers.arxiv_2101_11350.charpoly_twistedGFSRMatrix_ne_add`: over $\mathbb{Z}$ (and any
  commutative ring with $2w \neq 0$), for $1 \le m < n$ and $w \ge 1$, the $\mathbb{F}_2$ formula
  $\phi_S(t^n + t^m)$ disagrees with $\phi_B(t)$ for every $S$ (Appendix A, `main.tex:327`).
- `Papers.arxiv_2101_11350.det_twistedGFSRMatrix`: determinant formula for twisted GFSR
  matrices when $1 \le m < n$.
- `Papers.arxiv_2101_11350.charpoly_mtMatrixB` and `charpoly_mtMatrixB_range`: the general
  Mersenne-Twister characteristic polynomial formula over any commutative ring `R`
  (Appendix B, Eq. (6), `main.tex:464-466`).
- `Papers.arxiv_2101_11350.charpoly_mt19937` and `det_mt19937`: the explicit 16-term
  characteristic polynomial of MT19937 (`main.tex:468-474`) and its unimodularity $\det B = 1$.
-/

public section

namespace Papers.arxiv_2101_11350

open Matrix Polynomial Finset

/-! ### Appendix A: Twisted GFSR characteristic polynomial -/

/-- **Appendix A (`main.tex:328-330`)**: For any commutative ring `R`, block count `n`,
middle offset `m < n`, and $w \times w$ twist block `S`, the characteristic polynomial of the
twisted GFSR transition matrix $B$ is $\phi_B(t) = \phi_S(t^n - t^m)$. -/
theorem charpoly_twistedGFSRMatrix {R : Type*} [CommRing R] {w : ℕ} {n m : ℕ}
    (hm : m < n) (S : Matrix (Fin w) (Fin w) R) :
    (twistedGFSRMatrix n m S).charpoly = S.charpoly.comp (X ^ n - X ^ m) := by
  by_cases hw0 : w = 0
  · subst hw0; simp [Matrix.charpoly]
  · have hw_pos : 0 < w := Nat.pos_of_ne_zero hw0
    have hN_ge : w ≤ n * w := by
      have : 1 * w ≤ n * w := Nat.mul_le_mul_right w (by omega)
      simpa using this
    have hNw : n * w - w = (n - 1) * w := by rw [Nat.sub_mul, one_mul]
    have hred := charpoly_blockShiftFeedback (R := R) hw_pos hN_ge hm (twistedGFSRMatrix n m S)
      (fun hj ↦ twistedGFSRMatrix_apply_col_ge n m S hj)
      (fun hi hj ↦ twistedGFSRMatrix_apply_top_left n m S (by omega) hj)
    have hsign_even : Even ((w + 1) * (n * w - w)) := by
      rw [hNw]
      have hww : Even ((w + 1) * w) := by
        rcases Nat.even_or_odd w with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨(w + 1) * k, by rw [hk]; ring⟩
        · exact ⟨(k + 1) * w, by rw [hk]; ring⟩
      rw [show (w + 1) * ((n - 1) * w) = (n - 1) * ((w + 1) * w) by ring]
      exact Even.mul_left hww _
    rw [hred, hsign_even.neg_one_pow, one_mul]
    have hC_eq : (Matrix.of fun (p q : Fin w) ↦
        (twistedGFSRMatrix n m S).charmatrix ⟨n * w - w + p.val, by omega⟩ ⟨q.val, by omega⟩ +
          ∑ k : Fin (n * w - w),
            (twistedGFSRMatrix n m S).charmatrix ⟨n * w - w + p.val, by omega⟩
              ⟨w + k.val, by omega⟩ *
              (if k.val % w = q.val then mtElimPoly R n m (k.val / w + 1) else 0)) =
        S.charmatrix.map (Polynomial.aeval (X ^ n - X ^ m : R[X])) := by
      refine Matrix.ext fun p q ↦ ?_
      simp only [Matrix.of_apply, Matrix.map_apply]
      let i : Fin (n * w) := ⟨n * w - w + p.val, by omega⟩
      have hi_val : i.val = (n - 1) * w + p.val := by dsimp [i]; omega
      have hB_iq : twistedGFSRMatrix n m S i ⟨q.val, by omega⟩ =
          (if m = 0 ∧ p = q then 1 else 0) + S p q := by
        rw [twistedGFSRMatrix_apply_bot_left n m S hi_val rfl]
        have hiff : i.val = (n - 1 - m) * w + q.val ↔ m = 0 ∧ p = q := by
          rw [hi_val]
          constructor
          · intro h
            have hm0 : m = 0 := by
              by_contra hm_ne
              have hle : (n - 1 - m + 1) * w ≤ (n - 1) * w :=
                Nat.mul_le_mul_right w (by omega)
              rw [Nat.add_one_mul] at hle
              omega
            subst hm0
            exact ⟨rfl, Fin.ext (by simp at h; omega)⟩
          · rintro ⟨rfl, rfl⟩
            simp
        simp [hiff]
      by_cases hn1 : n = 1
      · subst hn1
        have hm0 : m = 0 := by omega
        subst hm0
        have hsum0 : ∑ k : Fin (1 * w - w),
            (twistedGFSRMatrix 1 0 S).charmatrix i ⟨w + k.val, by omega⟩ *
              (if k.val % w = q.val then mtElimPoly R 1 0 (k.val / w + 1) else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          exact absurd k.isLt (by omega)
        change (twistedGFSRMatrix 1 0 S).charmatrix i ⟨q.val, by omega⟩ +
            ∑ k : Fin (1 * w - w),
              (twistedGFSRMatrix 1 0 S).charmatrix i ⟨w + k.val, by omega⟩ *
                (if k.val % w = q.val then mtElimPoly R 1 0 (k.val / w + 1) else 0) = _
        rw [hsum0, add_zero]
        by_cases hpq : p = q
        · subst hpq
          have heq : i = ⟨p.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
          have hcm_eq : (twistedGFSRMatrix 1 0 S).charmatrix i ⟨p.val, by omega⟩ =
              X - C (twistedGFSRMatrix 1 0 S i ⟨p.val, by omega⟩) := by
            rw [heq, Matrix.charmatrix_apply_eq]
          rw [hcm_eq, hB_iq, Matrix.charmatrix_apply_eq]
          simp [pow_one, pow_zero]
          ring
        · have hne : i ≠ ⟨q.val, by omega⟩ := by
            intro h; apply hpq; apply Fin.ext
            have := congrArg Fin.val h; dsimp [i] at this; omega
          rw [Matrix.charmatrix_apply_ne _ _ _ hne, hB_iq, Matrix.charmatrix_apply_ne _ _ _ hpq]
          simp [hpq]
      · have hn2 : 2 ≤ n := by omega
        have hi_ge : w ≤ i.val := by
          have : 1 * w ≤ (n - 1) * w := Nat.mul_le_mul_right w (by omega)
          omega
        have hne_iq : i ≠ ⟨q.val, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp [i] at this; omega
        have hM_iq : (twistedGFSRMatrix n m S).charmatrix i ⟨q.val, by omega⟩ =
            -(if m = 0 ∧ p = q then (1 : R[X]) else 0) - C (S p q) := by
          rw [Matrix.charmatrix_apply_ne _ _ _ hne_iq, hB_iq, map_add]
          by_cases h0 : m = 0 ∧ p = q
          · rw [ite_eq_left h0, ite_eq_left h0, map_one]; ring
          · rw [ite_eq_right h0, ite_eq_right h0, map_zero]; ring
        let kPrev : Fin (n * w - w) := ⟨i.val - w, by omega⟩
        have hsum : ∑ k : Fin (n * w - w),
            (twistedGFSRMatrix n m S).charmatrix i ⟨w + k.val, by omega⟩ *
              (if k.val % w = q.val then mtElimPoly R n m (k.val / w + 1) else 0) =
            X * (if kPrev.val % w = q.val then mtElimPoly R n m (kPrev.val / w + 1) else 0) := by
          rw [Finset.sum_eq_single kPrev]
          · have heq : i = ⟨w + kPrev.val, by omega⟩ := Fin.ext (by dsimp [kPrev]; omega)
            rw [heq, Matrix.charmatrix_apply_eq,
              twistedGFSRMatrix_apply_col_ge n m S (by dsimp [kPrev]; omega)]
            simp [hw0]
          · intro k _ hk
            have hne : i ≠ ⟨w + k.val, by omega⟩ := by
              intro h; apply hk; apply Fin.ext
              have := congrArg Fin.val h; dsimp [kPrev] at this ⊢; omega
            have hne2 : i.val + w ≠ w + k.val := by
              have hklt := k.isLt; dsimp [i]; omega
            rw [Matrix.charmatrix_apply_ne _ _ _ hne,
              twistedGFSRMatrix_apply_col_ge n m S (by dsimp; omega)]
            simp [hne2]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        have hkPrev_val : kPrev.val = (n - 2) * w + p.val := by
          have : (n - 2) * w + w = (n - 1) * w := by
            rw [← Nat.add_one_mul, show n - 2 + 1 = n - 1 by omega]
          dsimp [kPrev]; omega
        have hkPrev_mod : kPrev.val % w = p.val := by
          rw [hkPrev_val, mul_comm (n - 2) w, Nat.mul_add_mod, Nat.mod_eq_of_lt p.isLt]
        have hkPrev_div : kPrev.val / w + 1 = n - 1 := by
          rw [hkPrev_val, mul_comm (n - 2) w, Nat.mul_add_div hw_pos,
            Nat.div_eq_of_lt p.isLt, add_zero]
          omega
        change (twistedGFSRMatrix n m S).charmatrix i ⟨q.val, by omega⟩ +
            ∑ k : Fin (n * w - w),
              (twistedGFSRMatrix n m S).charmatrix i ⟨w + k.val, by omega⟩ *
                (if k.val % w = q.val then mtElimPoly R n m (k.val / w + 1) else 0) = _
        rw [hM_iq, hsum, hkPrev_mod, hkPrev_div]
        by_cases hpq : p = q
        · subst hpq
          rw [Matrix.charmatrix_apply_eq]
          simp only [↓reduceIte, and_true, map_sub, aeval_X, aeval_C, Polynomial.algebraMap_eq]
          have hlast := mtElimPoly_last (R := R) hm
          linear_combination hlast
        · have hpq' : p.val ≠ q.val := fun h ↦ hpq (Fin.ext h)
          rw [Matrix.charmatrix_apply_ne _ _ _ hpq]
          simp [hpq, hpq']
    rw [hC_eq]
    have hmap : (S.charmatrix.map (Polynomial.aeval (X ^ n - X ^ m : R[X]))).det =
        (Polynomial.aeval (X ^ n - X ^ m : R[X])) S.charpoly := by
      simpa [Matrix.charpoly] using
        (RingHom.map_det (Polynomial.aeval (X ^ n - X ^ m : R[X])).toRingHom S.charmatrix).symm
    rw [hmap, Polynomial.aeval_def, Polynomial.algebraMap_eq]
    rfl

/-- Over a commutative ring of characteristic $2$ (such as $\mathbb{F}_2 = \mathrm{ZMod}\,2$),
the twisted GFSR characteristic polynomial reduces to Matsumoto–Kurita's formula
$\phi_B(t) = \phi_S(t^n + t^m)$ (Appendix A, `main.tex:323, 327`). -/
theorem charpoly_twistedGFSRMatrix_charTwo {R : Type*} [CommRing R] [CharP R 2]
    {w n m : ℕ} (hm : m < n) (S : Matrix (Fin w) (Fin w) R) :
    (twistedGFSRMatrix n m S).charpoly = S.charpoly.comp (X ^ n + X ^ m) := by
  rw [charpoly_twistedGFSRMatrix hm S]
  congr 1
  have hneg : -(X ^ m : R[X]) = X ^ m := CharTwo.neg_eq _
  rw [sub_eq_add_neg, hneg]

private lemma coeff_comp_X_pow_add_C_mul_X_pow {R : Type*} [CommRing R]
    {p : R[X]} {w n m : ℕ} (hp_monic : p.Monic) (hp_deg : p.natDegree = w)
    (hw : 1 ≤ w) (hm1 : 1 ≤ m) (hmn : m < n) (c : R) :
    (p.comp (X ^ n + C c * X ^ m)).coeff (n * (w - 1) + m) = c * (w : R) := by
  let g : R[X] := X ^ n + C c * X ^ m
  have hg_deg : g.natDegree ≤ n := by
    refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
    · exact Polynomial.natDegree_X_pow_le n
    · exact le_trans (Polynomial.natDegree_C_mul_le c _)
        (le_trans (Polynomial.natDegree_X_pow_le m) (le_of_lt hmn))
  have hcoeff_sum : ∀ (s : Finset ℕ) (f : ℕ → R[X]) (d : ℕ),
      (∑ k ∈ s, f k).coeff d = ∑ k ∈ s, (f k).coeff d :=
    fun s f d ↦ map_sum (Polynomial.lcoeff R d) f s
  by_cases h10 : (1 : R) = 0
  · have h0 : ∀ x : R, x = 0 := fun x ↦ by rw [← one_mul x, h10, zero_mul]
    exact (h0 _).trans (h0 _).symm
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, hcoeff_sum]
  have hw_mem : w ∈ p.support := by
    rw [Polynomial.mem_support_iff, ← hp_deg, ← Polynomial.leadingCoeff, hp_monic.leadingCoeff]
    exact h10
  rw [← Finset.add_sum_erase _ _ hw_mem]
  have hrest : ∑ k ∈ p.support.erase w,
      (C (p.coeff k) * g ^ k).coeff (n * (w - 1) + m) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk_ne : k ≠ w := (Finset.mem_erase.mp hk).1
    have hk_le : k ≤ w :=
      hp_deg ▸ Polynomial.le_natDegree_of_mem_supp k (Finset.mem_erase.mp hk).2
    have hk_lt : k ≤ w - 1 := by omega
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    calc (C (p.coeff k) * g ^ k).natDegree
        ≤ (g ^ k).natDegree := Polynomial.natDegree_C_mul_le _ _
      _ ≤ k * g.natDegree := Polynomial.natDegree_pow_le
      _ ≤ (w - 1) * n := Nat.mul_le_mul hk_lt hg_deg
      _ = n * (w - 1) := mul_comm _ _
      _ < n * (w - 1) + m := by omega
  rw [hrest, add_zero]
  have hcoeff_w : p.coeff w = 1 := by rw [← hp_deg]; exact hp_monic.leadingCoeff
  rw [hcoeff_w, map_one, one_mul]
  rw [add_pow, hcoeff_sum]
  rw [Finset.sum_eq_single (w - 1)]
  · have hsub : w - (w - 1) = 1 := by omega
    rw [hsub, pow_one]
    rw [show (X ^ n) ^ (w - 1) * (C c * X ^ m) * (w.choose (w - 1) : R[X]) =
        C (c * (w.choose (w - 1) : R)) * X ^ (n * (w - 1) + m) by
      rw [← pow_mul, map_mul, map_natCast, pow_add]; ring]
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
    have hch : w.choose (w - 1) = w := by
      have : w.choose (w - 1) = w.choose 1 := by
        rw [← Nat.choose_symm (by omega : w - 1 ≤ w), hsub]
      rw [this, Nat.choose_one_right]
    rw [hch]
  · intro j hj hne
    simp only [Finset.mem_range] at hj
    have hexp_ne : n * j + m * (w - j) ≠ n * (w - 1) + m := by
      intro heq
      by_cases hjw : j = w
      · rw [hjw] at heq
        have : n * w = n * (w - 1) + n := by
          rw [← Nat.mul_add_one, Nat.sub_add_cancel hw]
        omega
      · have h1 : n * j + m * (w - j) < n * (w - 1) + m := by
          have hd : w - j = (w - 1 - j) + 1 := by omega
          rw [hd, mul_add, mul_one]
          have hmul : m * (w - 1 - j) < n * (w - 1 - j) :=
            Nat.mul_lt_mul_of_pos_right hmn (by omega)
          have hadd : n * j + n * (w - 1 - j) = n * (w - 1) := by
            rw [← mul_add, show j + (w - 1 - j) = w - 1 by omega]
          omega
        omega
    have hterm : (X ^ n) ^ j * (C c * X ^ m) ^ (w - j) * (w.choose j : R[X]) =
        C (c ^ (w - j) * (w.choose j : R)) * X ^ (n * j + m * (w - j)) := by
      rw [mul_pow, ← pow_mul, ← pow_mul, ← map_pow, map_mul, map_natCast, pow_add]
      ring
    rw [hterm, Polynomial.coeff_C_mul_X_pow, ite_eq_right hexp_ne.symm]
  · intro hmem
    exact absurd (Finset.mem_range.mpr (by omega)) hmem

/-- **Appendix A (`main.tex:327`)**: Over any commutative ring `R` with `2 * (w : R) ≠ 0`
(in particular over `ℤ`, `ℚ`, `ℝ`, or `ℂ` whenever `1 ≤ w`), for `1 ≤ m < n`, the characteristic
polynomial of the twisted GFSR transition matrix never coincides with the $\mathbb{F}_2$ formula
$\phi_S(t^n + t^m)$. -/
theorem charpoly_twistedGFSRMatrix_ne_add {R : Type*} [CommRing R] {w n m : ℕ}
    (hw : 1 ≤ w) (hm1 : 1 ≤ m) (hmn : m < n) (h2w : (2 : R) * (w : R) ≠ 0)
    (S : Matrix (Fin w) (Fin w) R) :
    (twistedGFSRMatrix n m S).charpoly ≠ S.charpoly.comp (X ^ n + X ^ m) := by
  have : Nontrivial R := ⟨⟨2 * (w : R), 0, h2w⟩⟩
  rw [charpoly_twistedGFSRMatrix hmn S]
  intro heq
  have hdeg : S.charpoly.natDegree = w := by
    simp
  have h1 := coeff_comp_X_pow_add_C_mul_X_pow S.charpoly_monic hdeg hw hm1 hmn (-1)
  have h2 := coeff_comp_X_pow_add_C_mul_X_pow S.charpoly_monic hdeg hw hm1 hmn 1
  have hsub_eq : (X ^ n - X ^ m : R[X]) = X ^ n + C (-1 : R) * X ^ m := by
    simp [sub_eq_add_neg]
  have hadd_eq : (X ^ n + X ^ m : R[X]) = X ^ n + C (1 : R) * X ^ m := by
    simp
  rw [hsub_eq, hadd_eq] at heq
  have hcoeff := congrArg (fun p : R[X] ↦ p.coeff (n * (w - 1) + m)) heq
  rw [h1, h2] at hcoeff
  apply h2w
  linear_combination -hcoeff

/-- Determinant of the twisted GFSR transition matrix for `1 ≤ m < n`. -/
theorem det_twistedGFSRMatrix {R : Type*} [CommRing R] {w n m : ℕ}
    (hm1 : 1 ≤ m) (hmn : m < n) (S : Matrix (Fin w) (Fin w) R) :
    (twistedGFSRMatrix n m S).det = (-1 : R) ^ ((n - 1) * w) * S.det := by
  have h0 : (twistedGFSRMatrix n m S).charpoly.eval 0 = S.charpoly.eval 0 := by
    rw [charpoly_twistedGFSRMatrix hmn S, Polynomial.eval_comp]
    simp [zero_pow (show n ≠ 0 by omega), zero_pow (show m ≠ 0 by omega)]
  have h1 := Matrix.det_eq_sign_charpoly_coeff (twistedGFSRMatrix n m S)
  have h2 := Matrix.det_eq_sign_charpoly_coeff S
  simp only [Fintype.card_fin, Polynomial.coeff_zero_eq_eval_zero] at h1 h2
  rw [h1, h0, ← Polynomial.coeff_zero_eq_eval_zero]
  calc (-1 : R) ^ (n * w) * S.charpoly.coeff 0
      = (-1 : R) ^ ((n - 1) * w + w) * S.charpoly.coeff 0 := by
          congr 2
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    _ = (-1 : R) ^ ((n - 1) * w) * ((-1 : R) ^ w * S.charpoly.coeff 0) := by
          rw [pow_add, mul_assoc]
    _ = (-1 : R) ^ ((n - 1) * w) * S.det := by
          rw [h2, Polynomial.coeff_zero_eq_eval_zero]

/-! ### Appendix B: Mersenne-Twister characteristic polynomial -/

private lemma even_mul_succ_int (z : ℤ) : Even (z * (z + 1)) := by
  rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k * (k + k + 1), by ring⟩
  · exact ⟨(2 * k + 1) * (k + 1), by ring⟩

private lemma even_mt_sign_exponent {n w r : ℕ} (hn : 2 ≤ n) (hr : r ≤ w) :
    Even ((w + 1) * (n * w - r - w) + r * (w - r)) := by
  have hNw : n * w - r - w = (n - 1) * w - r := by
    have : n * w = (n - 1) * w + w := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    omega
  have hr_le_nw : r ≤ (n - 1) * w := by
    have : 1 * w ≤ (n - 1) * w := Nat.mul_le_mul_right w (by omega)
    omega
  rw [hNw, ← Int.even_natCast]
  have hz : (((w + 1) * ((n - 1) * w - r) + r * (w - r) : ℕ) : ℤ) =
      (n - 1 : ℤ) * ((w : ℤ) * ((w : ℤ) + 1)) - ((r : ℤ) * ((r : ℤ) + 1)) := by
    zify [hr_le_nw, hr, show 1 ≤ n by omega]
    ring
  rw [hz]
  exact ((even_mul_succ_int (w : ℤ)).mul_left _).sub (even_mul_succ_int (r : ℤ))

/-- **Appendix B, Eq. (6) (`main.tex:464-466`)**: Characteristic polynomial of the general
$(nw - r) \times (nw - r)$ Mersenne-Twister transition matrix $B$ over any commutative ring `R`,
for $1 \le m < n$ and $r \le w$:
$$\phi_B(t) = (t^n - t^m)^{w - r}(t^{n-1} - t^{m-1})^r
  - (t^n - t^m)^{w - r} \sum_{i+1 < r} a_i (t^{n-1} - t^{m-1})^{r - 1 - i}
  - \sum_{r \le i + 1} a_i (t^n - t^m)^{w - 1 - i}.$$ -/
theorem charpoly_mtMatrixB {R : Type*} [CommRing R] {w n m r : ℕ}
    (hm1 : 1 ≤ m) (hmn : m < n) (hr : r ≤ w) (a : Fin w → R) :
    (mtMatrixB n m r a).charpoly =
      (X ^ n - X ^ m) ^ (w - r) * (X ^ (n - 1) - X ^ (m - 1)) ^ r -
      (X ^ n - X ^ m) ^ (w - r) *
        ∑ i ∈ Finset.univ.filter (fun i : Fin w ↦ i.val + 1 < r),
          C (a i) * (X ^ (n - 1) - X ^ (m - 1)) ^ (r - 1 - i.val) -
      ∑ i ∈ Finset.univ.filter (fun i : Fin w ↦ r ≤ i.val + 1),
        C (a i) * (X ^ n - X ^ m) ^ (w - 1 - i.val) := by
  by_cases hw0 : w = 0
  · subst hw0
    have hr0 : r = 0 := by omega
    subst hr0
    simp [Matrix.charpoly]
  · have hw_pos : 0 < w := Nat.pos_of_ne_zero hw0
    have hn2 : 2 ≤ n := by omega
    have hN_ge : w ≤ n * w - r := by
      have : 2 * w ≤ n * w := Nat.mul_le_mul_right w hn2
      omega
    have hNw_eq : n * w - r - w = (n - 2) * w + (w - r) := by
      have h1 : n * w = (n - 2) * w + 2 * w := by
        rw [← add_mul, show n - 2 + 2 = n by omega]
      omega
    have hred := charpoly_blockShiftFeedback (R := R) hw_pos hN_ge hmn (mtMatrixB n m r a)
      (fun hj ↦ mtMatrixB_apply_col_ge n m r a hj)
      (fun hi hj ↦ mtMatrixB_apply_top_left n m r a hi hj)
    let d : Fin w → R[X] := fun s ↦
      if s.val < w - r then X ^ n - X ^ m else X ^ (n - 1) - X ^ (m - 1)
    have hC_eq : (Matrix.of fun (p q : Fin w) ↦
        (mtMatrixB n m r a).charmatrix ⟨n * w - r - w + p.val, by omega⟩ ⟨q.val, by omega⟩ +
          ∑ k : Fin (n * w - r - w),
            (mtMatrixB n m r a).charmatrix ⟨n * w - r - w + p.val, by omega⟩
              ⟨w + k.val, by omega⟩ *
              (if k.val % w = q.val then mtElimPoly R n m (k.val / w + 1) else 0)) =
        (Matrix.diagonal d - mtMatrixA (fun i ↦ C (a i))).submatrix (mtSwapPerm w r hr) id := by
      refine Matrix.ext fun p q ↦ ?_
      simp only [Matrix.of_apply, Matrix.submatrix_apply, id_eq, Matrix.sub_apply]
      let i : Fin (n * w - r) := ⟨n * w - r - w + p.val, by omega⟩
      have hmtA_eq : mtMatrixA (fun j ↦ C (a j)) (mtSwapPerm w r hr p) q =
          C (mtMatrixS r a p q) := by
        rw [mtMatrixS_apply hr]
        by_cases hlt : (mtSwapPerm w r hr p).val + 1 < w
        · rw [mtMatrixA_apply_of_lt _ hlt, mtMatrixA_apply_of_lt a hlt]
          split_ifs <;> simp
        · have hlast : (mtSwapPerm w r hr p).val + 1 = w := by omega
          rw [mtMatrixA_apply_last _ hlast, mtMatrixA_apply_last a hlast]
      rw [hmtA_eq]
      have hB_iq : mtMatrixB n m r a i ⟨q.val, by omega⟩ =
          (if i.val = (n - 1 - m) * w + q.val then 1 else 0) + mtMatrixS r a p q :=
        mtMatrixB_apply_bot_left n m r a (i := i) (j := ⟨q.val, by omega⟩) rfl rfl
      change (mtMatrixB n m r a).charmatrix i ⟨q.val, by omega⟩ +
          ∑ k : Fin (n * w - r - w),
            (mtMatrixB n m r a).charmatrix i ⟨w + k.val, by omega⟩ *
              (if k.val % w = q.val then mtElimPoly R n m (k.val / w + 1) else 0) = _
      by_cases hiw : i.val < w
      · have hn_eq2 : n = 2 := by
          have : (n - 2) * w = 0 := by
            have hle : (n - 2) * w ≤ i.val := by dsimp [i]; omega
            by_contra hne0
            have h1 : 1 * w ≤ (n - 2) * w := Nat.mul_le_mul_right w (by
              rcases Nat.eq_zero_or_pos (n - 2) with h0 | hpos
              · simp [h0] at hne0
              · omega)
            omega
          rcases Nat.mul_eq_zero.mp this with h0 | hw0'
          · omega
          · omega
        have hm_eq1 : m = 1 := by omega
        have hp_lt_r : p.val < r := by dsimp [i] at hiw; omega
        have hperm_val : (mtSwapPerm w r hr p).val = i.val := by
          rw [mtSwapPerm_apply_of_lt hr hp_lt_r]
          dsimp [i]; rw [hNw_eq, hn_eq2]; simp
        have hsum0 : ∑ k : Fin (n * w - r - w),
            (mtMatrixB n m r a).charmatrix i ⟨w + k.val, by omega⟩ *
              (if k.val % w = q.val then mtElimPoly R n m (k.val / w + 1) else 0) = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hne : i ≠ ⟨w + k.val, by omega⟩ := by
            intro h; have := congrArg Fin.val h; dsimp at this; omega
          have hne2 : i.val + w ≠ w + k.val := by
            intro h; have hklt := k.isLt; dsimp [i] at h; omega
          rw [Matrix.charmatrix_apply_ne _ _ _ hne,
            mtMatrixB_apply_col_ge n m r a (by dsimp; omega), ite_eq_right hne2]
          simp
        rw [hsum0, add_zero]
        have hiff_m : i.val = (n - 1 - m) * w + q.val ↔ mtSwapPerm w r hr p = q := by
          have hnm : n - 1 - m = 0 := by omega
          rw [hnm, zero_mul, zero_add, Fin.ext_iff, hperm_val]
        by_cases hpq : mtSwapPerm w r hr p = q
        · have heq : i = ⟨q.val, by omega⟩ := Fin.ext (by rw [← hperm_val, hpq])
          have hcm_eq : (mtMatrixB n m r a).charmatrix i ⟨q.val, by omega⟩ =
              X - C (mtMatrixB n m r a i ⟨q.val, by omega⟩) := by
            rw [heq, Matrix.charmatrix_apply_eq]
          rw [hcm_eq, hB_iq, ite_eq_left (hiff_m.mpr hpq), hpq, Matrix.diagonal_apply_eq]
          have hnot_lt : ¬(q.val < w - r) := by
            rw [← hpq, mtSwapPerm_apply_of_lt hr hp_lt_r]; omega
          simp [d, hnot_lt, hn_eq2, hm_eq1]
          ring
        · have hne : i ≠ ⟨q.val, by omega⟩ := fun h ↦
            hpq (Fin.ext (by rw [hperm_val]; exact congrArg Fin.val h))
          rw [Matrix.charmatrix_apply_ne _ _ _ hne, hB_iq, ite_eq_right (mt hiff_m.mp hpq),
            Matrix.diagonal_apply_ne _ hpq]
          simp
      · have hi_ge : w ≤ i.val := not_lt.mp hiw
        have hne_iq : i ≠ ⟨q.val, by omega⟩ := by
          intro h
          have hval : i.val = q.val := congrArg Fin.val h
          have hq := q.isLt
          omega
        have hM_iq : (mtMatrixB n m r a).charmatrix i ⟨q.val, by omega⟩ =
            -(if i.val = (n - 1 - m) * w + q.val then (1 : R[X]) else 0) -
              C (mtMatrixS r a p q) := by
          rw [Matrix.charmatrix_apply_ne _ _ _ hne_iq, hB_iq, map_add]
          by_cases h0 : i.val = (n - 1 - m) * w + q.val
          · rw [ite_eq_left h0, ite_eq_left h0, map_one]; ring
          · rw [ite_eq_right h0, ite_eq_right h0, map_zero]; ring
        let kPrev : Fin (n * w - r - w) := ⟨i.val - w, by
          have hilt := i.isLt; omega⟩
        have hsum : ∑ k : Fin (n * w - r - w),
            (mtMatrixB n m r a).charmatrix i ⟨w + k.val, by omega⟩ *
              (if k.val % w = q.val then mtElimPoly R n m (k.val / w + 1) else 0) =
            X * (if kPrev.val % w = q.val then mtElimPoly R n m (kPrev.val / w + 1) else 0) := by
          rw [Finset.sum_eq_single kPrev]
          · have heq : i = ⟨w + kPrev.val, by omega⟩ := Fin.ext (by dsimp [kPrev]; omega)
            rw [heq, Matrix.charmatrix_apply_eq,
              mtMatrixB_apply_col_ge n m r a (by dsimp [kPrev]; omega)]
            simp [hw0]
          · intro k _ hk
            have hne : i ≠ ⟨w + k.val, by omega⟩ := by
              intro h; apply hk; apply Fin.ext
              have := congrArg Fin.val h; dsimp [kPrev] at this ⊢; omega
            have hne2 : i.val + w ≠ w + k.val := by
              have hklt := k.isLt; dsimp [i]; omega
            rw [Matrix.charmatrix_apply_ne _ _ _ hne,
              mtMatrixB_apply_col_ge n m r a (by dsimp; omega)]
            simp [hne2]
          · intro hmem; exact absurd (Finset.mem_univ _) hmem
        rw [hM_iq, hsum]
        by_cases hpr : p.val < r
        · have hi_decomp : i.val = (n - 2) * w + (mtSwapPerm w r hr p).val := by
            rw [mtSwapPerm_apply_of_lt hr hpr]
            dsimp [i]; omega
          have hkPrev_mod : kPrev.val % w = (mtSwapPerm w r hr p).val := by
            have hsub : kPrev.val + w = i.val := Nat.sub_add_cancel hi_ge
            have hmod : (kPrev.val + w) % w = kPrev.val % w := Nat.add_mod_right _ _
            rw [← hmod, hsub, hi_decomp, mul_comm (n - 2) w, Nat.mul_add_mod,
              Nat.mod_eq_of_lt (mtSwapPerm w r hr p).isLt]
          have hkPrev_div : kPrev.val / w + 1 = n - 2 := by
            have hsub : kPrev.val + w = i.val := Nat.sub_add_cancel hi_ge
            have hdiv : (kPrev.val + w) / w = kPrev.val / w + 1 := Nat.add_div_right _ hw_pos
            rw [← hdiv, hsub, hi_decomp, mul_comm (n - 2) w, Nat.mul_add_div hw_pos,
              Nat.div_eq_of_lt (mtSwapPerm w r hr p).isLt, add_zero]
          have hnot_lt : ¬((mtSwapPerm w r hr p).val < w - r) := by
            rw [mtSwapPerm_apply_of_lt hr hpr]; omega
          rw [hkPrev_mod, hkPrev_div]
          by_cases hpq : mtSwapPerm w r hr p = q
          · have hiff_m : i.val = (n - 1 - m) * w + q.val ↔ n - 2 = n - 1 - m := by
              rw [hi_decomp, hpq]
              constructor
              · intro h
                have hd : ((n - 2) * w + q.val) / w = ((n - 1 - m) * w + q.val) / w :=
                  congrArg (· / w) h
                rw [mul_comm (n - 2) w, mul_comm (n - 1 - m) w,
                  Nat.mul_add_div hw_pos, Nat.mul_add_div hw_pos,
                  Nat.div_eq_of_lt q.isLt, add_zero, add_zero] at hd
                exact hd
              · intro h; rw [h]
            have hval_eq : (mtSwapPerm w r hr p).val = q.val := congrArg Fin.val hpq
            rw [ite_eq_left hval_eq, hpq, Matrix.diagonal_apply_eq]
            simp only [d, hiff_m, hpq ▸ hnot_lt, ↓reduceIte]
            have hpen := mtElimPoly_penult (R := R) hm1 hmn
            linear_combination hpen
          · have hval_ne : (mtSwapPerm w r hr p).val ≠ q.val := fun h ↦ hpq (Fin.ext h)
            have hne_m : i.val ≠ (n - 1 - m) * w + q.val := by
              intro h
              have hm_mod : i.val % w = ((n - 1 - m) * w + q.val) % w := congrArg (· % w) h
              rw [hi_decomp, mul_comm (n - 2) w, mul_comm (n - 1 - m) w,
                Nat.mul_add_mod, Nat.mul_add_mod,
                Nat.mod_eq_of_lt (mtSwapPerm w r hr p).isLt, Nat.mod_eq_of_lt q.isLt] at hm_mod
              exact hval_ne hm_mod
            rw [ite_eq_right hval_ne, ite_eq_right hne_m, Matrix.diagonal_apply_ne _ hpq]
            simp
        · have hrp : r ≤ p.val := not_lt.mp hpr
          have hi_decomp : i.val = (n - 1) * w + (mtSwapPerm w r hr p).val := by
            rw [mtSwapPerm_apply_of_le hr hrp]
            have : (n - 2) * w + w = (n - 1) * w := by
              rw [← Nat.add_one_mul, show n - 2 + 1 = n - 1 by omega]
            dsimp [i]; omega
          have hkPrev_mod : kPrev.val % w = (mtSwapPerm w r hr p).val := by
            have hsub : kPrev.val + w = i.val := Nat.sub_add_cancel hi_ge
            have hmod : (kPrev.val + w) % w = kPrev.val % w := Nat.add_mod_right _ _
            rw [← hmod, hsub, hi_decomp, mul_comm (n - 1) w, Nat.mul_add_mod,
              Nat.mod_eq_of_lt (mtSwapPerm w r hr p).isLt]
          have hkPrev_div : kPrev.val / w + 1 = n - 1 := by
            have hsub : kPrev.val + w = i.val := Nat.sub_add_cancel hi_ge
            have hdiv : (kPrev.val + w) / w = kPrev.val / w + 1 := Nat.add_div_right _ hw_pos
            rw [← hdiv, hsub, hi_decomp, mul_comm (n - 1) w, Nat.mul_add_div hw_pos,
              Nat.div_eq_of_lt (mtSwapPerm w r hr p).isLt, add_zero]
          have hne_m : i.val ≠ (n - 1 - m) * w + q.val := by
            have hle : (n - 1 - m + 1) * w ≤ (n - 1) * w := Nat.mul_le_mul_right w (by omega)
            rw [Nat.add_one_mul] at hle
            omega
          have hlt_wr : (mtSwapPerm w r hr p).val < w - r := by
            rw [mtSwapPerm_apply_of_le hr hrp]; omega
          rw [hkPrev_mod, hkPrev_div, ite_eq_right hne_m]
          by_cases hpq : mtSwapPerm w r hr p = q
          · have hval_eq : (mtSwapPerm w r hr p).val = q.val := congrArg Fin.val hpq
            rw [ite_eq_left hval_eq, hpq, Matrix.diagonal_apply_eq]
            simp only [d, hpq ▸ hlt_wr, ↓reduceIte]
            have hlast := mtElimPoly_last (R := R) hmn
            have hm0 : m ≠ 0 := by omega
            simp only [hm0, ↓reduceIte, sub_zero] at hlast
            linear_combination hlast
          · have hval_ne : (mtSwapPerm w r hr p).val ≠ q.val := fun h ↦ hpq (Fin.ext h)
            rw [ite_eq_right hval_ne, Matrix.diagonal_apply_ne _ hpq]
            simp
    rw [hred, hC_eq, Matrix.det_permute, sign_mtSwapPerm hr]
    have hsign_prod :
        (-1 : R[X]) ^ ((w + 1) * (n * w - r - w)) *
          ((((-1 : ℤˣ) ^ (r * (w - r)) : ℤˣ) : ℤ) : R[X]) = 1 := by
      simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow,
        Int.cast_neg, Int.cast_one, ← pow_add]
      exact (even_mt_sign_exponent hn2 hr).neg_one_pow
    rw [← mul_assoc, hsign_prod, one_mul, det_diagonal_sub_mtMatrixA]
    have hprod_all : (∏ s : Fin w, d s) =
        (X ^ n - X ^ m) ^ (w - r) * (X ^ (n - 1) - X ^ (m - 1)) ^ r := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun s : Fin w ↦ s.val < w - r)]
      have h1 : ∏ s ∈ Finset.univ.filter (fun s : Fin w ↦ s.val < w - r), d s =
          (X ^ n - X ^ m) ^ (w - r) := by
        have hcongr : ∀ s ∈ Finset.univ.filter (fun s : Fin w ↦ s.val < w - r),
            d s = X ^ n - X ^ m := by
          intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs; simp [d, hs]
        rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
        congr 1
        have hcard : (Finset.univ.filter (fun s : Fin w ↦ s.val < w - r)).card =
            (Finset.range (w - r)).card := by
          refine Finset.card_bij (fun s _ ↦ s.val) ?_ ?_ ?_
          · intro s hs
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hs ⊢
            exact hs
          · intro s₁ _ s₂ _ h; exact Fin.ext h
          · intro k hk; simp at hk; exact ⟨⟨k, by omega⟩, by simp; omega, rfl⟩
        rw [hcard, Finset.card_range]
      have h2 : ∏ s ∈ Finset.univ.filter (fun s : Fin w ↦ ¬s.val < w - r), d s =
          (X ^ (n - 1) - X ^ (m - 1)) ^ r := by
        have hcongr : ∀ s ∈ Finset.univ.filter (fun s : Fin w ↦ ¬s.val < w - r),
            d s = X ^ (n - 1) - X ^ (m - 1) := by
          intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs; simp [d, hs]
        rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
        congr 1
        have hcard : (Finset.univ.filter (fun s : Fin w ↦ ¬s.val < w - r)).card =
            (Finset.range r).card := by
          refine Finset.card_bij (fun s _ ↦ s.val - (w - r)) ?_ ?_ ?_
          · intro s hs; simp at hs ⊢; omega
          · intro s₁ hs₁ s₂ hs₂ h; simp at hs₁ hs₂; apply Fin.ext; omega
          · intro k hk; simp at hk
            refine ⟨⟨w - r + k, by omega⟩, by simp; omega, ?_⟩
            dsimp; omega
        rw [hcard, Finset.card_range]
      rw [h1, h2]
    rw [hprod_all]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin w ↦ i.val + 1 < r)]
    have hnot_eq : Finset.univ.filter (fun i : Fin w ↦ ¬i.val + 1 < r) =
        Finset.univ.filter (fun i : Fin w ↦ r ≤ i.val + 1) := by
      ext i; simp [not_lt]
    rw [hnot_eq, sub_add_eq_sub_sub]
    congr 1
    · congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hprod_i : ∏ s ∈ Finset.univ.filter (fun s : Fin w ↦ s.val + i.val + 1 < w), d s =
          (X ^ n - X ^ m) ^ (w - r) * (X ^ (n - 1) - X ^ (m - 1)) ^ (r - 1 - i.val) := by
        rw [← Finset.prod_filter_mul_prod_filter_not _ (fun s : Fin w ↦ s.val < w - r)]
        have hA : ∏ s ∈ (Finset.univ.filter (fun s : Fin w ↦ s.val + i.val + 1 < w)).filter
            (fun s : Fin w ↦ s.val < w - r), d s = (X ^ n - X ^ m) ^ (w - r) := by
          have hcongr : ∀ s ∈ (Finset.univ.filter (fun s : Fin w ↦ s.val + i.val + 1 < w)).filter
              (fun s : Fin w ↦ s.val < w - r), d s = X ^ n - X ^ m := by
            intro s hs; simp at hs; simp [d, hs.2]
          rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
          congr 1
          have hcard : ((Finset.univ.filter (fun s : Fin w ↦ s.val + i.val + 1 < w)).filter
              (fun s : Fin w ↦ s.val < w - r)).card = (Finset.range (w - r)).card := by
            refine Finset.card_bij (fun s _ ↦ s.val) ?_ ?_ ?_
            · intro s hs
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hs ⊢
              exact hs.2
            · intro s₁ _ s₂ _ h; exact Fin.ext h
            · intro k hk; simp at hk
              exact ⟨⟨k, by omega⟩, by simp; omega, rfl⟩
          rw [hcard, Finset.card_range]
        have hB : ∏ s ∈ (Finset.univ.filter (fun s : Fin w ↦ s.val + i.val + 1 < w)).filter
            (fun s : Fin w ↦ ¬s.val < w - r), d s =
            (X ^ (n - 1) - X ^ (m - 1)) ^ (r - 1 - i.val) := by
          have hcongr : ∀ s ∈ (Finset.univ.filter (fun s : Fin w ↦ s.val + i.val + 1 < w)).filter
              (fun s : Fin w ↦ ¬s.val < w - r), d s = X ^ (n - 1) - X ^ (m - 1) := by
            intro s hs
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
            simp [d, hs.2]
          rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
          congr 1
          have hcard : ((Finset.univ.filter (fun s : Fin w ↦ s.val + i.val + 1 < w)).filter
              (fun s : Fin w ↦ ¬s.val < w - r)).card = (Finset.range (r - 1 - i.val)).card := by
            refine Finset.card_bij (fun s _ ↦ s.val - (w - r)) ?_ ?_ ?_
            · intro s hs; simp at hs ⊢; omega
            · intro s₁ hs₁ s₂ hs₂ h; simp at hs₁ hs₂; apply Fin.ext; omega
            · intro k hk; simp at hk
              refine ⟨⟨w - r + k, by omega⟩, by simp; omega, ?_⟩
              dsimp; omega
          rw [hcard, Finset.card_range]
        rw [hA, hB]
      rw [hprod_i]
      ring
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      congr 1
      have hcongr : ∀ s ∈ Finset.univ.filter (fun s : Fin w ↦ s.val + i.val + 1 < w),
          d s = X ^ n - X ^ m := by
        intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        have hlt : s.val < w - r := by omega
        simp [d, hlt]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const]
      congr 1
      have hcard : (Finset.univ.filter (fun s : Fin w ↦ s.val + i.val + 1 < w)).card =
          (Finset.range (w - 1 - i.val)).card := by
        refine Finset.card_bij (fun s _ ↦ s.val) ?_ ?_ ?_
        · intro s hs; simp at hs ⊢; omega
        · intro s₁ _ s₂ _ h; exact Fin.ext h
        · intro k hk; simp at hk
          exact ⟨⟨k, by omega⟩, by simp; omega, rfl⟩
      rw [hcard, Finset.card_range]

/-- Explicit index-range form of Appendix B, Eq. (6) (`main.tex:465`) using
$\sum_{i=0}^{r-2}$ (`Finset.range (r - 1)`) and $\sum_{i=r-1}^{w-1}$ (`Finset.Ico (r - 1) w`)
under `1 ≤ r` and `r ≤ w`. -/
theorem charpoly_mtMatrixB_range {R : Type*} [CommRing R] {w n m r : ℕ}
    (hm1 : 1 ≤ m) (hmn : m < n) (hr1 : 1 ≤ r) (hrw : r ≤ w) (a : ℕ → R) :
    (mtMatrixB n m r (fun i : Fin w ↦ a i.val)).charpoly =
      (X ^ n - X ^ m) ^ (w - r) * (X ^ (n - 1) - X ^ (m - 1)) ^ r -
      (X ^ n - X ^ m) ^ (w - r) *
        ∑ i ∈ Finset.range (r - 1),
          C (a i) * (X ^ (n - 1) - X ^ (m - 1)) ^ (r - 1 - i) -
      ∑ i ∈ Finset.Ico (r - 1) w,
        C (a i) * (X ^ n - X ^ m) ^ (w - 1 - i) := by
  rw [charpoly_mtMatrixB hm1 hmn hrw]
  congr 1
  · congr 2
    refine Finset.sum_bij (fun i _ ↦ i.val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro i hi; simp at hi ⊢; omega
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro k hk; simp at hk; exact ⟨⟨k, by omega⟩, by simp; omega, rfl⟩
  · refine Finset.sum_bij (fun i _ ↦ i.val) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro i hi; simp at hi ⊢; omega
    · intro i₁ _ i₂ _ h; exact Fin.ext h
    · intro k hk; simp at hk; exact ⟨⟨k, by omega⟩, by simp; omega, rfl⟩

/-! ### Explicit MT19937 characteristic polynomial and unimodularity -/

/-- **Appendix B (`main.tex:467-474`)**: Explicit 16-term characteristic polynomial of the
original 32-bit Mersenne-Twister MT19937 ($n = 624, m = 397, w = 32, r = 31$,
$a = \texttt{0x9908B0DF}$) over any commutative ring `R`. -/
theorem charpoly_mt19937 {R : Type*} [CommRing R] :
    (mt19937MatrixB R).charpoly =
      (X ^ 624 - X ^ 397) * (X ^ 623 - X ^ 396) ^ 31 -
      (X ^ 624 - X ^ 397) * (X ^ 623 - X ^ 396) ^ 30 -
      (X ^ 624 - X ^ 397) * (X ^ 623 - X ^ 396) ^ 29 -
      (X ^ 624 - X ^ 397) * (X ^ 623 - X ^ 396) ^ 28 -
      (X ^ 624 - X ^ 397) * (X ^ 623 - X ^ 396) ^ 27 -
      (X ^ 624 - X ^ 397) * (X ^ 623 - X ^ 396) ^ 26 -
      (X ^ 624 - X ^ 397) * (X ^ 623 - X ^ 396) ^ 24 -
      (X ^ 624 - X ^ 397) * (X ^ 623 - X ^ 396) ^ 23 -
      (X ^ 624 - X ^ 397) * (X ^ 623 - X ^ 396) ^ 18 -
      (X ^ 624 - X ^ 397) * (X ^ 623 - X ^ 396) ^ 17 -
      (X ^ 624 - X ^ 397) * (X ^ 623 - X ^ 396) ^ 15 -
      (X ^ 624 - X ^ 397) * (X ^ 623 - X ^ 396) ^ 11 -
      (X ^ 624 - X ^ 397) * (X ^ 623 - X ^ 396) ^ 6 -
      (X ^ 624 - X ^ 397) * (X ^ 623 - X ^ 396) ^ 3 -
      (X ^ 624 - X ^ 397) * (X ^ 623 - X ^ 396) ^ 2 - 1 := by
  rw [mt19937MatrixB_eq]
  have h := charpoly_mtMatrixB (R := R) (w := 32) (n := 624) (m := 397) (r := 31)
    (by decide) (by decide) (by decide) (mt19937ParamA R)
  rw [h]
  have hsum1 : ∑ i ∈ Finset.univ.filter (fun i : Fin 32 ↦ i.val + 1 < 31),
      C (mt19937ParamA R i) * (X ^ 623 - X ^ 396 : R[X]) ^ (30 - i.val) =
      (X ^ 623 - X ^ 396) ^ 30 + (X ^ 623 - X ^ 396) ^ 29 + (X ^ 623 - X ^ 396) ^ 28 +
      (X ^ 623 - X ^ 396) ^ 27 + (X ^ 623 - X ^ 396) ^ 26 + (X ^ 623 - X ^ 396) ^ 24 +
      (X ^ 623 - X ^ 396) ^ 23 + (X ^ 623 - X ^ 396) ^ 18 + (X ^ 623 - X ^ 396) ^ 17 +
      (X ^ 623 - X ^ 396) ^ 15 + (X ^ 623 - X ^ 396) ^ 11 + (X ^ 623 - X ^ 396) ^ 6 +
      (X ^ 623 - X ^ 396) ^ 3 + (X ^ 623 - X ^ 396) ^ 2 := by
    have hfilt : Finset.univ.filter (fun i : Fin 32 ↦ i.val + 1 < 31) =
        Finset.Iio (⟨30, by decide⟩ : Fin 32) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
      omega
    rw [hfilt]
    have hbij : ∑ i ∈ Finset.Iio (⟨30, by decide⟩ : Fin 32),
        C (mt19937ParamA R i) * (X ^ 623 - X ^ 396 : R[X]) ^ (30 - i.val) =
        ∑ k ∈ Finset.range 30,
          C (if Nat.testBit 0x9908B0DF k then (1 : R) else 0) *
            (X ^ 623 - X ^ 396 : R[X]) ^ (30 - k) := by
      refine Finset.sum_bij (fun i _ ↦ i.val) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_Iio, Fin.lt_def] at hi
        exact Finset.mem_range.mpr hi
      · intro i₁ _ i₂ _ h; exact Fin.ext h
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨⟨k, by omega⟩, Finset.mem_Iio.mpr hk, rfl⟩
      · intro i _; rw [mt19937ParamA_apply]
    rw [hbij]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.testBit]
  have hsum2 : ∑ i ∈ Finset.univ.filter (fun i : Fin 32 ↦ 31 ≤ i.val + 1),
      C (mt19937ParamA R i) * (X ^ 624 - X ^ 397 : R[X]) ^ (31 - i.val) = 1 := by
    have hfilt : Finset.univ.filter (fun i : Fin 32 ↦ 31 ≤ i.val + 1) =
        {⟨30, by decide⟩, ⟨31, by decide⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt, Finset.sum_pair (by decide)]
    simp only [mt19937ParamA_apply]
    norm_num [Nat.testBit]
  rw [show (32 - 31 : ℕ) = 1 by rfl, pow_one,
    show (624 - 1 : ℕ) = 623 by rfl, show (397 - 1 : ℕ) = 396 by rfl,
    show (31 - 1 : ℕ) = 30 by rfl, hsum1, hsum2]
  ring

/-- The MT19937 state transition matrix is unimodular over every commutative ring `R`:
$\det(B_{\mathrm{MT19937}}) = 1$. In particular, over $\mathbb{C}$ all $19937$ eigenvalues are
nonzero and their product is $1$. -/
theorem det_mt19937 {R : Type*} [CommRing R] :
    (mt19937MatrixB R).det = 1 := by
  have h0 : (mt19937MatrixB R).charpoly.eval 0 = -1 := by
    rw [charpoly_mt19937]
    simp
  have hdet := Matrix.det_eq_sign_charpoly_coeff (mt19937MatrixB R)
  rw [Polynomial.coeff_zero_eq_eval_zero, h0, Fintype.card_fin] at hdet
  rw [hdet]
  have hpow : (-1 : R) ^ (624 * 32 - 31) = -1 := by
    have hodd : Odd (624 * 32 - 31) := ⟨9968, by decide⟩
    exact hodd.neg_one_pow
  rw [hpow]
  ring

end Papers.arxiv_2101_11350
