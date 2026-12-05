module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John McKay, Yang-Hui He, "Kashiwa Lectures
   on "New Approaches to the Monster"", arXiv:2106.01162 (v1), https://arxiv.org/abs/2106.01162.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ModularForms.FaberPolynomial
public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Papers.arxiv_2106_01162.Defs

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import TauCeti.RingTheory.HahnSeries.Map
import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary
import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# Faber Polynomials, Grunsky Coefficients, and Symmetric Functions

This module formalizes the Faber polynomial, Hessenberg determinant, Grunsky coefficient, and
symmetric-function theory from John McKay and Yang-Hui He, *Kashiwa Lectures on "New Approaches
to the Monster"* (`arXiv:2106.01162v1`), working under standard Lean axioms.

## Main results

- `eq_faberPoly_iff_coeff_nonpos`, `basisFaberPoly_repr_eq_coeff_eval₂`: uniqueness and basis
  coordinates of Faber polynomials over any commutative ring.
- `faberPoly_zero_eq`, `faberPoly_one_of_zero`, `faberPoly_two_of_zero`,
  `faberPoly_three_of_zero`, `faberPoly_four_of_zero`: explicit low-degree Faber polynomials
  when $c_0 = 0$.
- `faberPoly_eq_charpoly_faberHessenberg`, `faberPoly_comp_C_mul_X`, `faberPoly_isobaric`:
  Hessenberg determinant identity $F_n(z) = \det(z I - A_n)$ and isobaricity.
- `nortonGrunsky_recurrence`, `nortonGrunsky_eq_add_lower_mvPoly`,
  `exists_int_eq_gcd_mul_nortonGrunsky`: Norton's symmetric recursion, universal lower-grade
  polynomial structure $h_{r,s}(c) = c_{r+s-1} + P_{r,s}(c)$, and $\gcd(r, s)$ denominator bound.
- `grunskyDiffSeries`, `grunskyLogSeries`, `grunskyDiffSeries_mul_sub_eq`,
  `grunskyDiffSeries_logDeriv`, `grunskyDiffSeries_eq_exp`: bivariate formal difference-quotient
  and exponential generating-series identities for Grunsky coefficients.
- `hsymm_generating_series_mul_prod_one_sub`, `hsymm_generating_series_logDeriv`,
  `hsymm_generating_series_eq_exp`, `esymm_generating_series_eq_prod_one_add`,
  `esymm_generating_series_logDeriv`, `esymm_generating_series_eq_exp`: formal generating-series,
  logarithmic-derivative, and exponential identities for $h_n$ and $e_n$.
- `det_newtonGirardMatrix_rec`, `det_newtonGirardMatrix_esymm`, `det_newtonGirardMatrix_isobaric`,
  `det_newtonGirardMatrix_one`, `det_newtonGirardMatrix_two`, `det_newtonGirardMatrix_three`:
  Newton–Girard recurrence, isobaricity, explicit low-order values, and power-sum evaluation of
  $\det(A_n)$.
- `footnote_ftFn_recursion_counterexample`, `elem_symm_gen_sign_counterexample`,
  `newtonGirard_shifted_F3_counterexample`: counterexamples to printed sign/index discrepancies.

## Source correspondence

- `kashiwa-lect.tex` (`arXiv:2106.01162v1`):
  - §2.5–2.6, Footnote 28 (L616–644): uniqueness, low-degree $F_n$, Hessenberg formula
  - §2.6 Footnote 25 (L574) and §3.1 (L804–819, Eqs. (21)–(23)): Grunsky exponential generating
    series, recursion, and denominator bound
  - §3.3 (L966–1010, Eqs. (29)–(30)): symmetric generating series, Newton–Girard matrix
    determinant, and isobaricity
  - Formalization Notes (L587–588, L980–981, L1004): counterexamples
-/

public section

open Polynomial
open scoped LaurentSeries Matrix PowerSeries

namespace Papers.arxiv_2106_01162

/-! ### Uniqueness and Explicit Low-Degree Faber Polynomials -/

section UniquenessAndLowDegree

variable {R : Type*} [CommRing R]

/-- The $m$-th coordinate of a polynomial $P \in R[X]$ in the Faber polynomial basis equals the
$q^{-m}$-coefficient of $P(\mathfrak{f}_c(q))$. -/
theorem basisFaberPoly_repr_eq_coeff_eval₂ (c : ℕ → R) (P : R[X]) (m : ℕ) :
    ((Polynomial.basisFaberPoly c).repr P) m =
      (P.eval₂ HahnSeries.C (LaurentSeries.simplePoleLaurent c)).coeff (-(m : ℤ)) := by
  refine (Polynomial.basisFaberPoly c).repr_apply_eq
    (fun Q k ↦ (Q.eval₂ HahnSeries.C (LaurentSeries.simplePoleLaurent c)).coeff (-(k : ℤ)))
    (fun Q₁ Q₂ ↦ by ext k; simp [Polynomial.eval₂_add, HahnSeries.coeff_add])
    (fun r Q ↦ by
      ext k
      simp [Polynomial.smul_eq_C_mul, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        HahnSeries.coeff_smul])
    (fun i ↦ by
      ext k
      rw [Polynomial.coe_basisFaberPoly,
        Polynomial.coeff_eval₂_faberPoly_simplePoleLaurent_of_nonpos c i (by omega),
        Finsupp.single_apply]
      split_ifs with h1 h2 h2 <;> first | rfl | omega)
    P m

/-- Uniqueness of Faber polynomials over any commutative ring: $P = \Phi_{c,n}$ if and only if
$P(\mathfrak{f}_c(q))$ has $q^k$-coefficient $\delta_{k, -n}$ for all $k \le 0$. -/
theorem eq_faberPoly_iff_coeff_nonpos (c : ℕ → R) (n : ℕ) (P : R[X]) :
    P = Polynomial.faberPoly c n ↔
      ∀ k : ℤ, k ≤ 0 →
        (P.eval₂ HahnSeries.C (LaurentSeries.simplePoleLaurent c)).coeff k =
          if k = -(n : ℤ) then 1 else 0 := by
  refine ⟨fun h k hk ↦ ?_, fun h ↦ ?_⟩
  · subst h
    exact Polynomial.coeff_eval₂_faberPoly_simplePoleLaurent_of_nonpos c n hk
  · apply (Polynomial.basisFaberPoly c).repr.injective
    ext m
    rw [basisFaberPoly_repr_eq_coeff_eval₂, ← Polynomial.coe_basisFaberPoly c,
      Module.Basis.repr_self, Finsupp.single_apply, h (-(m : ℤ)) (by omega)]
    split_ifs with h1 h2 h2 <;> first | rfl | omega

/-- Explicit zeroth Faber polynomial: $F_0(X) = 1$. -/
theorem faberPoly_zero_eq (c : ℕ → R) : Polynomial.faberPoly c 0 = 1 :=
  Polynomial.faberPoly_zero c

/-- Explicit first Faber polynomial for $c_0 = 0$: $F_1(X) = X$. -/
theorem faberPoly_one_of_zero {c : ℕ → R} (hc0 : c 0 = 0) :
    Polynomial.faberPoly c 1 = X := by
  rw [Polynomial.faberPoly_one, hc0, map_zero, sub_zero]

/-- Explicit second Faber polynomial for $c_0 = 0$: $F_2(X) = X^2 - 2 c_1$. -/
theorem faberPoly_two_of_zero {c : ℕ → R} (hc0 : c 0 = 0) :
    Polynomial.faberPoly c 2 = X ^ 2 - C (2 * c 1) := by
  rw [Polynomial.faberPoly_succ_succ c 0, hc0, map_zero, sub_zero, faberPoly_one_of_zero hc0,
    Finset.Icc_eq_empty (by decide), Finset.sum_empty, sub_zero]
  push_cast
  ring

/-- Explicit third Faber polynomial for $c_0 = 0$: $F_3(X) = X^3 - 3 c_1 X - 3 c_2$. -/
theorem faberPoly_three_of_zero {c : ℕ → R} (hc0 : c 0 = 0) :
    Polynomial.faberPoly c 3 = X ^ 3 - C (3 * c 1) * X - C (3 * c 2) := by
  rw [Polynomial.faberPoly_succ_succ c 1, hc0, map_zero, sub_zero, faberPoly_two_of_zero hc0,
    show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton, faberPoly_one_of_zero hc0]
  simp only [Nat.reduceAdd, Nat.cast_ofNat, map_mul, map_ofNat]
  ring

/-- Explicit fourth Faber polynomial for $c_0 = 0$:
$F_4(X) = X^4 - 4 c_1 X^2 - 4 c_2 X + (2 c_1^2 - 4 c_3)$. -/
theorem faberPoly_four_of_zero {c : ℕ → R} (hc0 : c 0 = 0) :
    Polynomial.faberPoly c 4 =
      X ^ 4 - C (4 * c 1) * X ^ 2 - C (4 * c 2) * X + C (2 * c 1 ^ 2 - 4 * c 3) := by
  rw [Polynomial.faberPoly_succ_succ c 2, hc0, map_zero, sub_zero, faberPoly_three_of_zero hc0,
    show Finset.Icc 1 2 = {1, 2} from by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2),
    faberPoly_two_of_zero hc0, faberPoly_one_of_zero hc0]
  simp only [Nat.reduceAdd, Nat.cast_ofNat, map_sub, map_mul, map_pow, map_ofNat]
  ring

end UniquenessAndLowDegree

/-! ### Lower-Hessenberg Determinant Formula and Isobaricity -/

section HessenbergAndIsobaricity

variable {R : Type*} [CommRing R]

/-- Block-triangular cofactor expansion along the last row of an $(n + 1) \times (n + 1)$
lower-Hessenberg matrix with constant superdiagonal `s`. -/
private lemma det_lowerHessenberg_eq_sum {S : Type*} [CommRing S] {n : ℕ} (s : S)
    (H : Matrix (Fin (n + 1)) (Fin (n + 1)) S)
    (hsup : ∀ i j : Fin (n + 1), j.1 = i.1 + 1 → H i j = s)
    (hzero : ∀ i j : Fin (n + 1), i.1 + 1 < j.1 → H i j = 0) :
    H.det = ∑ j : Fin (n + 1), (-1) ^ (n + j.1) * s ^ (n - j.1) * H (Fin.last n) j *
      (H.submatrix (Fin.castLE j.2.le) (Fin.castLE j.2.le)).det := by
  rw [Matrix.det_succ_row H (Fin.last n)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hminor :
      (H.submatrix (Fin.last n).succAbove j.succAbove).det =
        (H.submatrix (Fin.castLE j.2.le) (Fin.castLE j.2.le)).det * s ^ (n - j.1) := by
    let e : Fin j.1 ⊕ Fin (n - j.1) ≃ Fin n :=
      finSumFinEquiv.trans (finCongr (by omega))
    rw [← Matrix.det_submatrix_equiv_self e]
    set M := (H.submatrix (Fin.last n).succAbove j.succAbove).submatrix e e
    have hrow_l (u : Fin j.1) :
        ((Fin.last n).succAbove (Fin.cast (by omega) (Fin.castAdd (n - j.1) u))).1 = u.1 := by
      rw [Fin.succAbove_last]; simp
    have hrow_r (u : Fin (n - j.1)) :
        ((Fin.last n).succAbove (Fin.cast (by omega) (Fin.natAdd j.1 u))).1 = j.1 + u.1 := by
      rw [Fin.succAbove_last]; simp
    have hcol_r (v : Fin (n - j.1)) :
        (j.succAbove (Fin.cast (by omega) (Fin.natAdd j.1 v))).1 = j.1 + v.1 + 1 := by
      rw [Fin.succAbove_of_le_castSucc] <;> simp [Fin.le_def]
    have hM11 : M.toBlocks₁₁ = H.submatrix (Fin.castLE j.2.le) (Fin.castLE j.2.le) := by
      ext u v
      simp only [M, Matrix.toBlocks₁₁, Matrix.submatrix_apply, Matrix.of_apply, e,
        Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply]
      congr 1
      · exact Fin.ext (hrow_l u)
      · apply Fin.ext
        rw [Fin.succAbove_of_castSucc_lt] <;> simp [Fin.lt_def, v.2]
    have hM12 : M.toBlocks₁₂ = 0 := by
      ext u v
      simp only [M, Matrix.toBlocks₁₂, Matrix.submatrix_apply, Matrix.of_apply,
        Matrix.zero_apply, e, Equiv.trans_apply, finSumFinEquiv_apply_left,
        finSumFinEquiv_apply_right, finCongr_apply]
      exact hzero _ _ (by rw [hrow_l u, hcol_r v]; omega)
    have hM22_lt : M.toBlocks₂₂.IsLowerTriangular := fun u v huv ↦ by
      simp only [M, Matrix.toBlocks₂₂, Matrix.submatrix_apply, Matrix.of_apply, e,
        Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply]
      have huv' : u.1 < v.1 := huv
      exact hzero _ _ (by rw [hrow_r u, hcol_r v]; omega)
    have hM22_diag (u : Fin (n - j.1)) : M.toBlocks₂₂ u u = s := by
      simp only [M, Matrix.toBlocks₂₂, Matrix.submatrix_apply, Matrix.of_apply, e,
        Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply]
      exact hsup _ _ (by rw [hrow_r u, hcol_r u])
    rw [← Matrix.fromBlocks_toBlocks M, hM12, Matrix.det_fromBlocks_zero₁₂, hM11,
      Matrix.det_of_isLowerTriangular _ hM22_lt]; simp [hM22_diag]
  rw [hminor, Fin.val_last]; ring

private lemma submatrix_charmatrix_faberHessenberg (a : ℕ → R) {k n : ℕ} (hkn : k ≤ n) :
    (Matrix.charmatrix (faberHessenberg a n)).submatrix (Fin.castLE hkn) (Fin.castLE hkn) =
      Matrix.charmatrix (faberHessenberg a k) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Matrix.charmatrix_apply_eq, faberHessenberg_apply]
  · have hij' : Fin.castLE hkn i ≠ Fin.castLE hkn j := fun h ↦ hij (Fin.castLE_injective hkn h)
    simp [Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.charmatrix_apply_ne _ _ _ hij',
      faberHessenberg_apply]

/-- Hessenberg determinant formula for Faber polynomials: for every coefficient sequence
$a : \mathbb{N} \to R$ and every $n \in \mathbb{N}$,
$$F_n(X) = \det(X I - A_n) = \mathrm{charpoly}(A_n).$$ -/
theorem faberPoly_eq_charpoly_faberHessenberg (a : ℕ → R) (n : ℕ) :
    Polynomial.faberPoly a n = (faberHessenberg a n).charpoly := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | m
    · rw [Polynomial.faberPoly_zero, Matrix.charpoly_isEmpty]
    · rw [Polynomial.faberPoly_one, Matrix.charpoly, Matrix.det_fin_one,
        Matrix.charmatrix_apply_eq, faberHessenberg_apply]; simp
    · rw [Matrix.charpoly]
      have hdet := det_lowerHessenberg_eq_sum (-1 : R[X])
        (Matrix.charmatrix (faberHessenberg a (m + 2)))
        (fun i j hij ↦ by
          have hne : i ≠ j := fun h ↦ by subst h; omega
          rw [Matrix.charmatrix_apply_ne _ _ _ hne, faberHessenberg_apply,
            ite_eq_left_iff.mpr (fun h ↦ absurd hij h), map_one])
        (fun i j hij ↦ by
          have hne : i ≠ j := fun h ↦ by subst h; omega
          rw [Matrix.charmatrix_apply_ne _ _ _ hne, faberHessenberg_apply]
          split_ifs <;> first | omega | simp)
      rw [hdet]
      have hrew (j : Fin (m + 2)) :
          (-1 : R[X]) ^ (m + 1 + j.1) * (-1 : R[X]) ^ (m + 1 - j.1) *
            Matrix.charmatrix (faberHessenberg a (m + 2)) (Fin.last (m + 1)) j *
            ((Matrix.charmatrix (faberHessenberg a (m + 2))).submatrix
              (Fin.castLE j.2.le) (Fin.castLE j.2.le)).det =
          Matrix.charmatrix (faberHessenberg a (m + 2)) (Fin.last (m + 1)) j *
            Polynomial.faberPoly a j.1 := by
        have hsign : (-1 : R[X]) ^ (m + 1 + j.1) * (-1 : R[X]) ^ (m + 1 - j.1) = 1 := by
          rw [← pow_add, show m + 1 + j.1 + (m + 1 - j.1) = 2 * (m + 1) by omega,
            pow_mul, neg_one_sq, one_pow]
        rw [hsign, one_mul, submatrix_charmatrix_faberHessenberg a j.2.le]
        change _ * (faberHessenberg a j.1).charpoly = _
        rw [ih j.1 j.2]
      rw [Finset.sum_congr rfl fun j _ ↦ hrew j, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
      simp only [Fin.val_last, Fin.val_castSucc, Fin.val_zero, Fin.val_succ,
        Polynomial.faberPoly_zero, mul_one]
      have hlast : Matrix.charmatrix (faberHessenberg a (m + 2)) (Fin.last (m + 1))
          (Fin.last (m + 1)) = X - C (a 0) := by
        rw [Matrix.charmatrix_apply_eq, faberHessenberg_apply]; simp
      have hzero : Matrix.charmatrix (faberHessenberg a (m + 2)) (Fin.last (m + 1))
          (Fin.castSucc 0) = -C (((m + 2 : ℕ) : R) * a (m + 1)) := by
        have hne : Fin.last (m + 1) ≠ Fin.castSucc (0 : Fin (m + 1)) := fun h ↦ by
          have := congrArg Fin.val h; simp at this
        rw [Matrix.charmatrix_apply_ne _ _ _ hne, faberHessenberg_apply]
        simp only [Fin.val_castSucc, Fin.val_zero, Fin.val_last,
          show ¬(0 : ℕ) = m + 1 + 1 by omega, ↓reduceIte, map_mul, map_natCast]
      have hmid :
          ∑ i : Fin m,
            Matrix.charmatrix (faberHessenberg a (m + 2)) (Fin.last (m + 1))
              (Fin.castSucc i.succ) * Polynomial.faberPoly a (i.1 + 1) =
          -∑ k ∈ Finset.Icc 1 m, C (a k) * Polynomial.faberPoly a (m + 1 - k) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_bij (fun (i : Fin m) _ ↦ m - i.1)
          (fun i _ ↦ by rw [Finset.mem_Icc]; omega)
          (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
          (fun k hk ↦ by
            rw [Finset.mem_Icc] at hk
            exact ⟨⟨m - k, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩)
          (fun i _ ↦ ?_)
        have hne : Fin.last (m + 1) ≠ Fin.castSucc i.succ := fun h ↦ by
          have := congrArg Fin.val h; simp at this; omega
        rw [Matrix.charmatrix_apply_ne _ _ _ hne, faberHessenberg_apply]
        have h1 : ¬(Fin.castSucc i.succ).1 = (Fin.last (m + 1)).1 + 1 := by simp; omega
        have h2 : ¬(Fin.castSucc i.succ).1 = 0 := by simp
        have h3 : (Fin.castSucc i.succ).1 ≤ (Fin.last (m + 1)).1 := by simp
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
          ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
          ite_eq_left_iff.mpr (fun h ↦ absurd h3 h)]
        simp only [Fin.val_last, Fin.val_castSucc, Fin.val_succ, neg_mul]
        congr 2 <;> [congr 2; congr 1] <;> omega
      rw [hlast, hzero, hmid, Polynomial.faberPoly_succ_succ]
      ring

/-- Polynomial-composition form of isobaricity for Faber polynomials: scaling $c_k \mapsto
t^{k+1} c_k$ and composing with $X \mapsto t X$ scales $F_n$ by $t^n$. -/
theorem faberPoly_comp_C_mul_X (c : ℕ → R) (t : R) (n : ℕ) :
    (Polynomial.faberPoly (fun k ↦ t ^ (k + 1) * c k) n).comp (C t * X) =
      C (t ^ n) * Polynomial.faberPoly c n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | m
    · simp [Polynomial.faberPoly_zero]
    · rw [Polynomial.faberPoly_one, Polynomial.faberPoly_one, sub_comp, X_comp, C_comp]
      simp only [zero_add, pow_one, map_mul]; ring
    · rw [Polynomial.faberPoly_succ_succ, Polynomial.faberPoly_succ_succ]
      simp only [sub_comp, mul_comp, sum_comp, X_comp, C_comp]
      rw [ih (m + 1) (by omega)]
      have hsum :
          ∑ k ∈ Finset.Icc 1 m,
            C (t ^ (k + 1) * c k) *
              (Polynomial.faberPoly (fun j ↦ t ^ (j + 1) * c j) (m + 1 - k)).comp (C t * X) =
          C (t ^ (m + 2)) *
            ∑ k ∈ Finset.Icc 1 m, C (c k) * Polynomial.faberPoly c (m + 1 - k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        rw [ih (m + 1 - k) (by omega), map_mul, ← mul_assoc, ← mul_assoc,
          mul_right_comm (C (t ^ (k + 1))) (C (c k)) (C (t ^ (m + 1 - k))),
          ← map_mul, ← pow_add, show k + 1 + (m + 1 - k) = m + 2 by omega]
      rw [hsum]
      simp only [zero_add, pow_succ, pow_zero, one_mul, map_mul]; ring

/-- Isobaricity of Faber polynomials: scaling $c_k \mapsto t^{k+1} c_k$ and $x \mapsto t x$ scales
$F_n(x)$ by $t^n$. -/
theorem faberPoly_isobaric (c : ℕ → R) (t x : R) (n : ℕ) :
    (Polynomial.faberPoly (fun k ↦ t ^ (k + 1) * c k) n).eval (t * x) =
      t ^ n * (Polynomial.faberPoly c n).eval x := by
  simpa [Polynomial.eval_comp] using congrArg (Polynomial.eval x) (faberPoly_comp_C_mul_X c t n)

end HessenbergAndIsobaricity

/-! ### Norton–Grunsky Recursion and Universal Lower-Grade Polynomials -/

section NortonGrunsky

/-- Norton's symmetric recursion for Grunsky coefficients: for all $r, s \ge 1$,
$$h_{r,s}(c) = c_{r+s-1} + \frac{1}{r+s} \sum_{m=1}^{r-1} \sum_{n=1}^{s-1}
  c_{m+n-1}\,(r + s - m - n)\,h_{r-m, s-n}(c).$$ -/
theorem nortonGrunsky_recurrence {R : Type*} [CommRing R] [Algebra ℚ R] (c : ℕ → R)
    {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ModularForm.nortonGrunsky c r s =
      c (r + s - 1) +
        algebraMap ℚ R ((r + s : ℕ) : ℚ)⁻¹ *
          ∑ m ∈ Finset.Icc 1 (r - 1), ∑ n ∈ Finset.Icc 1 (s - 1),
            c (m + n - 1) * ((r + s - m - n : ℕ) : R) *
              ModularForm.nortonGrunsky c (r - m) (s - n) :=
  ModularForm.nortonGrunsky_rec c hr hs

private lemma vars_nortonGrunsky_sub_X {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ∀ v ∈ (ModularForm.nortonGrunsky (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ) r s -
        MvPolynomial.X (r + s - 1)).vars,
      1 ≤ v ∧ v < r + s - 1 := by
  suffices h : ∀ N r s : ℕ, r + s = N → 1 ≤ r → 1 ≤ s →
      ∀ v ∈ (ModularForm.nortonGrunsky (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ) r s -
          MvPolynomial.X (r + s - 1)).vars,
        1 ≤ v ∧ v < r + s - 1 from h (r + s) r s rfl hr hs
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro r s hN hr hs v hv
    have hdiff : ModularForm.nortonGrunsky (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ) r s -
        MvPolynomial.X (r + s - 1) =
        MvPolynomial.C ((r + s : ℕ) : ℚ)⁻¹ *
          ∑ m ∈ Finset.Icc 1 (r - 1), ∑ n ∈ Finset.Icc 1 (s - 1),
            MvPolynomial.X (m + n - 1) * MvPolynomial.C ((r + s - m - n : ℕ) : ℚ) *
              ModularForm.nortonGrunsky (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ)
                (r - m) (s - n) := by
      rw [ModularForm.nortonGrunsky_rec (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ) hr hs,
        add_sub_cancel_left]; rfl
    rw [hdiff] at hv
    have hv1 := MvPolynomial.vars_mul _ _ hv
    rw [MvPolynomial.vars_C, Finset.empty_union] at hv1
    rcases Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hv1) with ⟨m, hm, hvm⟩
    rcases Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hvm) with ⟨n, hn, hvn⟩
    rw [Finset.mem_Icc] at hm hn
    rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hvn) with hv_l | hv_r
    · have hv5 := MvPolynomial.vars_mul _ _ hv_l
      rw [MvPolynomial.vars_X, MvPolynomial.vars_C, Finset.union_empty,
        Finset.mem_singleton] at hv5
      omega
    · have hdecomp : ModularForm.nortonGrunsky (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ)
          (r - m) (s - n) =
        MvPolynomial.X (r - m + (s - n) - 1) +
          (ModularForm.nortonGrunsky (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ)
            (r - m) (s - n) - MvPolynomial.X (r - m + (s - n) - 1)) := by ring
      rw [hdecomp] at hv_r
      rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hv_r) with hvX | hvP
      · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hvX; omega
      · have := ih ((r - m) + (s - n)) (by omega) (r - m) (s - n) rfl (by omega) (by omega) v hvP
        omega

/-- Universal lower-grade polynomial representation of Norton–Grunsky coefficients: for all
$r, s \ge 1$, there is a universal polynomial $P \in \mathbb{Q}[X_1, \dots, X_{r+s-2}]$ such that
$h_{r,s}(c) = c_{r+s-1} + P(c)$ over every commutative $\mathbb{Q}$-algebra $R$ and every sequence
$c : \mathbb{N} \to R$. -/
theorem nortonGrunsky_eq_add_lower_mvPoly.{u} {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ∃ P : MvPolynomial ℕ ℚ,
      (∀ v ∈ P.vars, 1 ≤ v ∧ v < r + s - 1) ∧
      ∀ {R : Type u} [CommRing R] [Algebra ℚ R] (c : ℕ → R),
        ModularForm.nortonGrunsky c r s = c (r + s - 1) + MvPolynomial.aeval c P := by
  refine ⟨ModularForm.nortonGrunsky (MvPolynomial.X : ℕ → MvPolynomial ℕ ℚ) r s -
      MvPolynomial.X (r + s - 1), vars_nortonGrunsky_sub_X hr hs, ?_⟩
  intro R _ _ c
  rw [map_sub, MvPolynomial.aeval_X,
    ModularForm.map_nortonGrunsky (MvPolynomial.aeval c) MvPolynomial.X r s,
    show ((MvPolynomial.aeval c : MvPolynomial ℕ ℚ →ₐ[ℚ] R) ∘ MvPolynomial.X) = c from
      funext (MvPolynomial.aeval_X c), add_sub_cancel]

private lemma cast_grunskyCoeff_int (c : ℕ → ℤ) (m n : ℕ) :
    ((Polynomial.grunskyCoeff c m n : ℤ) : ℚ) =
      Polynomial.grunskyCoeff ((Int.cast : ℤ → ℚ) ∘ c) m n := by
  rw [Polynomial.grunskyCoeff_def, Polynomial.grunskyCoeff_def]
  have hmap : HahnSeries.mapRingHom (Int.castRingHom ℚ) (LaurentSeries.simplePoleLaurent c) =
      LaurentSeries.simplePoleLaurent ((Int.cast : ℤ → ℚ) ∘ c) := by
    ext k; simp only [HahnSeries.coeff_mapRingHom]
    rcases lt_trichotomy k (-1) with hlt | rfl | hgt
    · simp [LaurentSeries.coeff_simplePoleLaurent_of_lt_neg_one _ hlt]
    · simp
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) := ⟨k.toNat, by omega⟩; simp
  have hC : (HahnSeries.mapRingHom (Int.castRingHom ℚ)).comp (HahnSeries.C : ℤ →+* ℤ⸨X⸩) =
      (HahnSeries.C : ℚ →+* ℚ⸨X⸩).comp (Int.castRingHom ℚ) := by
    ext a (k : ℤ)
    simp only [RingHom.comp_apply, HahnSeries.coeff_mapRingHom, HahnSeries.C_apply,
      HahnSeries.coeff_single]
    split_ifs <;> simp
  have hev := congrArg (fun s : ℚ⸨X⸩ ↦ s.coeff (n : ℤ))
    (Polynomial.hom_eval₂ (Polynomial.faberPoly c m) (HahnSeries.C : ℤ →+* ℤ⸨X⸩)
      (HahnSeries.mapRingHom (Int.castRingHom ℚ)) (LaurentSeries.simplePoleLaurent c))
  rw [hmap, hC, ← Polynomial.eval₂_map, Polynomial.map_faberPoly] at hev
  simpa [HahnSeries.coeff_mapRingHom] using hev

/-- Denominator bound for integral Norton–Grunsky coefficients: for every integer sequence
$c : \mathbb{N} \to \mathbb{Z}$ and all $r, s \ge 1$, the product $\gcd(r, s) \cdot h_{r,s}(c)$
is an integer. -/
theorem exists_int_eq_gcd_mul_nortonGrunsky (c : ℕ → ℤ) {r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) :
    ∃ z : ℤ, ((Nat.gcd r s : ℕ) : ℚ) *
        ModularForm.nortonGrunsky ((Int.cast : ℤ → ℚ) ∘ c) r s = (z : ℚ) := by
  refine ⟨Nat.gcdA r s * Polynomial.grunskyCoeff c r s +
      Nat.gcdB r s * Polynomial.grunskyCoeff c s r, ?_⟩
  have hbez : ((Nat.gcd r s : ℕ) : ℚ) =
      (r : ℚ) * (Nat.gcdA r s : ℚ) + (s : ℚ) * (Nat.gcdB r s : ℚ) := by
    exact_mod_cast Nat.gcd_eq_gcd_ab r s
  have hr_mul : (r : ℚ) * ModularForm.nortonGrunsky ((Int.cast : ℤ → ℚ) ∘ c) r s =
      ((Polynomial.grunskyCoeff c r s : ℤ) : ℚ) := by
    rw [ModularForm.nortonGrunsky_symm _ hr hs,
      ModularForm.natCast_mul_nortonGrunsky _ s (by omega), cast_grunskyCoeff_int]
  have hs_mul : (s : ℚ) * ModularForm.nortonGrunsky ((Int.cast : ℤ → ℚ) ∘ c) r s =
      ((Polynomial.grunskyCoeff c s r : ℤ) : ℚ) := by
    rw [ModularForm.natCast_mul_nortonGrunsky _ r (by omega), cast_grunskyCoeff_int]
  push_cast
  calc
    ((Nat.gcd r s : ℕ) : ℚ) * ModularForm.nortonGrunsky ((Int.cast : ℤ → ℚ) ∘ c) r s
        = (Nat.gcdA r s : ℚ) *
            ((r : ℚ) * ModularForm.nortonGrunsky ((Int.cast : ℤ → ℚ) ∘ c) r s) +
          (Nat.gcdB r s : ℚ) *
            ((s : ℚ) * ModularForm.nortonGrunsky ((Int.cast : ℤ → ℚ) ∘ c) r s) := by
          rw [hbez]; ring
    _ = (Nat.gcdA r s : ℚ) * ((Polynomial.grunskyCoeff c r s : ℤ) : ℚ) +
          (Nat.gcdB r s : ℚ) * ((Polynomial.grunskyCoeff c s r : ℤ) : ℚ) := by
          rw [hr_mul, hs_mul]

end NortonGrunsky

/-! ### Symmetric Function Generating Series and Newton–Girard Determinant -/

section SymmetricFunctionsAndNewtonGirard

variable {R : Type*} [CommRing R]

private lemma derivative_prod_of_logDeriv {ι : Type*} (s : Finset ι)
    (f q : ι → PowerSeries R) (hf : ∀ i ∈ s, d⁄dX (f i) = f i * q i) :
    d⁄dX (∏ i ∈ s, f i) = (∏ i ∈ s, f i) * ∑ i ∈ s, q i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, Finset.sum_insert ha,
      hf a (Finset.mem_insert_self a s), ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))]
    simp only [smul_eq_mul]
    ring

private lemma algebraMap_inv_succ_mul [Algebra ℚ R] (n : ℕ) :
    algebraMap ℚ R ((n + 1 : ℕ) : ℚ)⁻¹ * ((n : R) + 1) = 1 := by
  rw [show ((n : R) + 1) = ((n + 1 : ℕ) : R) by push_cast; rfl,
    ← map_natCast (algebraMap ℚ R), ← map_mul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), map_one]

private lemma eq_exp_subst_of_logDeriv [Algebra ℚ R] {F L P : PowerSeries R}
    (hF0 : PowerSeries.constantCoeff F = 1) (hL0 : PowerSeries.constantCoeff L = 0)
    (hLP : d⁄dX L = P) (hF : d⁄dX F = F * P) :
    F = (PowerSeries.exp R).subst L := by
  have hsub : PowerSeries.HasSubst L := PowerSeries.HasSubst.of_constantCoeff_zero' hL0
  have hsub_neg : PowerSeries.HasSubst (-L) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hL0])
  set E : PowerSeries R := (PowerSeries.exp R).subst L
  set G : PowerSeries R := (PowerSeries.exp R).subst (-L)
  have hE_d : d⁄dX E = E * P := by
    rw [PowerSeries.derivative_subst hsub, PowerSeries.derivative_exp, hLP]
  have hG_d : d⁄dX G = -(G * P) := by
    rw [PowerSeries.derivative_subst hsub_neg, PowerSeries.derivative_exp, map_neg, hLP]; ring
  have hE0 : PowerSeries.constantCoeff E = 1 := by
    change MvPowerSeries.constantCoeff ((PowerSeries.exp R).subst L) = 1
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero hL0,
      PowerSeries.constantCoeff_exp, map_one]
  have hG0 : PowerSeries.constantCoeff G = 1 := by
    change MvPowerSeries.constantCoeff ((PowerSeries.exp R).subst (-L)) = 1
    rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero
        (by rw [map_neg]; exact neg_eq_zero.mpr hL0),
      PowerSeries.constantCoeff_exp, map_one]
  have hconst : ∀ H : PowerSeries R, d⁄dX H = 0 → PowerSeries.constantCoeff H = 1 → H = 1 := by
    intro H hHD hH0
    ext n
    rcases n with _ | n
    · simpa [PowerSeries.coeff_zero_eq_constantCoeff] using hH0
    · have h1 := congrArg (PowerSeries.coeff n) hHD
      rw [PowerSeries.coeff_derivative, map_zero] at h1
      have hmul := congrArg (fun z : R ↦ algebraMap ℚ R ((n + 1 : ℕ) : ℚ)⁻¹ * z) h1
      rw [mul_zero, ← mul_assoc, mul_comm _ (PowerSeries.coeff (n + 1) H), mul_assoc,
        algebraMap_inv_succ_mul, mul_one] at hmul
      simpa using hmul
  have hFG : F * G = 1 := hconst (F * G)
    (by rw [Derivation.leibniz, hF, hG_d]; simp only [smul_eq_mul]; ring)
    (by rw [map_mul, hF0, hG0, one_mul])
  have hEG : E * G = 1 := hconst (E * G)
    (by rw [Derivation.leibniz, hE_d, hG_d]; simp only [smul_eq_mul]; ring)
    (by rw [map_mul, hE0, hG0, one_mul])
  calc F = F * (G * E) := by rw [mul_comm G E, hEG, mul_one]
    _ = (F * G) * E := by rw [mul_assoc]
    _ = E := by rw [hFG, one_mul]

/-- Generating-series identity for complete homogeneous symmetric polynomials:
$\left(\sum_{n \ge 0} h_n(x) t^n\right) \prod_i (1 - x_i t) = 1$. -/
theorem hsymm_generating_series_mul_prod_one_sub {m : ℕ} (x : Fin m → R) :
    PowerSeries.mk (fun n ↦ MvPolynomial.eval x (MvPolynomial.hsymm (Fin m) R n)) *
      ∏ i : Fin m, (1 - PowerSeries.C (x i) * PowerSeries.X) = 1 := by
  have h1 : PowerSeries.mk (fun n ↦ MvPolynomial.eval x (MvPolynomial.hsymm (Fin m) R n)) =
      ∏ i : Fin m, PowerSeries.mk (fun n ↦ x i ^ n) :=
    TauCeti.mk_aeval_hsymm_eq_prod_mk_pow (R := R) x
  rw [h1, ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ ↦
    TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (x i)

/-- Formal logarithmic derivative of the complete homogeneous symmetric generating series:
$H'(t) = H(t) \sum_{n \ge 0} p_{n+1}(x)\, t^n$. -/
theorem hsymm_generating_series_logDeriv {m : ℕ} (x : Fin m → R) :
    d⁄dX (PowerSeries.mk (fun n ↦ MvPolynomial.eval x (MvPolynomial.hsymm (Fin m) R n))) =
      PowerSeries.mk (fun n ↦ MvPolynomial.eval x (MvPolynomial.hsymm (Fin m) R n)) *
        PowerSeries.mk (fun n ↦ ∑ i : Fin m, x i ^ (n + 1)) := by
  have hH : PowerSeries.mk (fun n ↦ MvPolynomial.eval x (MvPolynomial.hsymm (Fin m) R n)) =
      ∏ i : Fin m, PowerSeries.mk (fun n ↦ x i ^ n) :=
    TauCeti.mk_aeval_hsymm_eq_prod_mk_pow (R := R) x
  rw [hH, derivative_prod_of_logDeriv Finset.univ
    (fun i ↦ PowerSeries.mk (fun n ↦ x i ^ n))
    (fun i ↦ PowerSeries.mk (fun n ↦ x i ^ (n + 1)))]
  · congr 1; ext n; simp [map_sum]
  · intro i _
    set f : PowerSeries R := PowerSeries.mk (fun n ↦ x i ^ n)
    set g : PowerSeries R := 1 - PowerSeries.C (x i) * PowerSeries.X
    have hfg : f * g = 1 := TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one (x i)
    have hdg : d⁄dX g = -PowerSeries.C (x i) := by simp [g, Derivation.leibniz]
    have hd : d⁄dX f * g = f * PowerSeries.C (x i) := by
      have h0 := congrArg (fun p : PowerSeries R ↦ d⁄dX p) hfg
      rw [Derivation.leibniz, hdg, Derivation.map_one_eq_zero] at h0
      exact eq_of_sub_eq_zero
        (by simpa [smul_eq_mul, sub_eq_add_neg, mul_comm, add_comm] using h0)
    have hCf : PowerSeries.C (x i) * f = PowerSeries.mk (fun n ↦ x i ^ (n + 1)) := by
      ext n; simp [f, pow_succ']
    calc d⁄dX f = d⁄dX f * (g * f) := by rw [mul_comm g f, hfg, mul_one]
      _ = (d⁄dX f * g) * f := by rw [mul_assoc]
      _ = f * PowerSeries.mk (fun n ↦ x i ^ (n + 1)) := by rw [hd, mul_assoc, hCf]

/-- Formal exponential identity for complete homogeneous symmetric polynomials over any
commutative $\mathbb{Q}$-algebra:
$\sum_{n \ge 0} h_n(x) t^n = \exp\!\left(\sum_{n \ge 1} \frac{p_n(x)}{n} t^n\right)$. -/
theorem hsymm_generating_series_eq_exp [Algebra ℚ R] {m : ℕ} (x : Fin m → R) :
    PowerSeries.mk (fun n ↦ MvPolynomial.eval x (MvPolynomial.hsymm (Fin m) R n)) =
      (PowerSeries.exp R).subst
        (PowerSeries.mk fun n ↦
          if n = 0 then 0 else algebraMap ℚ R (n : ℚ)⁻¹ * ∑ i : Fin m, x i ^ n) := by
  refine eq_exp_subst_of_logDeriv (by simp) (by simp) ?_ (hsymm_generating_series_logDeriv x)
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)), mul_assoc,
    mul_comm (∑ i : Fin m, x i ^ (n + 1)), ← mul_assoc, algebraMap_inv_succ_mul, one_mul]

/-- Generating-series identity for elementary symmetric polynomials:
$\sum_{n \ge 0} e_n(x) t^n = \prod_i (1 + x_i t)$. -/
theorem esymm_generating_series_eq_prod_one_add {m : ℕ} (x : Fin m → R) :
    PowerSeries.mk (fun n ↦ MvPolynomial.eval x (MvPolynomial.esymm (Fin m) R n)) =
      ∏ i : Fin m, (1 + PowerSeries.C (x i) * PowerSeries.X) := by
  have hmap := congrArg (PowerSeries.map (MvPolynomial.eval x))
    (TauCeti.mk_esymm_eq_prod_one_add_X (σ := Fin m) (R := R))
  have hlhs : PowerSeries.map (MvPolynomial.eval x)
      (PowerSeries.mk (fun n ↦ MvPolynomial.esymm (Fin m) R n)) =
      PowerSeries.mk (fun n ↦ MvPolynomial.eval x (MvPolynomial.esymm (Fin m) R n)) := by
    ext n; simp
  rw [hlhs, map_prod] at hmap
  simpa [PowerSeries.map_C, PowerSeries.map_X] using hmap

/-- Formal logarithmic derivative of the elementary symmetric generating series:
$E'(t) = E(t) \sum_{n \ge 0} (-1)^n p_{n+1}(x)\, t^n$. -/
theorem esymm_generating_series_logDeriv {m : ℕ} (x : Fin m → R) :
    d⁄dX (PowerSeries.mk (fun n ↦ MvPolynomial.eval x (MvPolynomial.esymm (Fin m) R n))) =
      PowerSeries.mk (fun n ↦ MvPolynomial.eval x (MvPolynomial.esymm (Fin m) R n)) *
        PowerSeries.mk (fun n ↦ (-1 : R) ^ n * ∑ i : Fin m, x i ^ (n + 1)) := by
  rw [esymm_generating_series_eq_prod_one_add x,
    derivative_prod_of_logDeriv Finset.univ
      (fun i ↦ 1 + PowerSeries.C (x i) * PowerSeries.X)
      (fun i ↦ PowerSeries.mk (fun n ↦ (-1 : R) ^ n * x i ^ (n + 1)))]
  · congr 1; ext n; simp [map_sum, Finset.mul_sum]
  · intro i _
    rw [show d⁄dX (1 + PowerSeries.C (x i) * PowerSeries.X) = PowerSeries.C (x i) by
      simp [Derivation.leibniz]]
    ext n
    rw [add_mul, one_mul, map_add, PowerSeries.coeff_C, mul_assoc, PowerSeries.coeff_C_mul]
    rcases n with _ | n
    · simp [PowerSeries.coeff_zero_X_mul]
    · simp only [Nat.succ_ne_zero, ↓reduceIte, PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul]
      rw [pow_succ, pow_succ]; ring

/-- Formal exponential identity for elementary symmetric polynomials over any commutative
$\mathbb{Q}$-algebra with alternating signs:
$E(t) = \exp\!\left(\sum_{n \ge 1} \frac{(-1)^{n-1} p_n(x)}{n} t^n\right)$. -/
theorem esymm_generating_series_eq_exp [Algebra ℚ R] {m : ℕ} (x : Fin m → R) :
    PowerSeries.mk (fun n ↦ MvPolynomial.eval x (MvPolynomial.esymm (Fin m) R n)) =
      (PowerSeries.exp R).subst
        (PowerSeries.mk fun n ↦
          if n = 0 then 0
          else (-1 : R) ^ (n - 1) * algebraMap ℚ R (n : ℚ)⁻¹ * ∑ i : Fin m, x i ^ n) := by
  refine eq_exp_subst_of_logDeriv (by simp) (by simp) ?_ (esymm_generating_series_logDeriv x)
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)), Nat.add_sub_cancel]
  calc (-1 : R) ^ n * algebraMap ℚ R ((n + 1 : ℕ) : ℚ)⁻¹ *
          (∑ i : Fin m, x i ^ (n + 1)) * ((n : R) + 1)
      = (-1 : R) ^ n * (algebraMap ℚ R ((n + 1 : ℕ) : ℚ)⁻¹ * ((n : R) + 1)) *
          ∑ i : Fin m, x i ^ (n + 1) := by ring
    _ = (-1 : R) ^ n * ∑ i : Fin m, x i ^ (n + 1) := by rw [algebraMap_inv_succ_mul, mul_one]

/-- Bivariate formal difference-quotient series
$\Psi_c(p, q) = 1 - \sum_{s \ge 1}\sum_{r \ge 1} c_{r + s - 1} q^r p^s \in R\llbracket q
\rrbracket\llbracket p \rrbracket$, representing $(f(p) - f(q)) / (p^{-1} - q^{-1})$. -/
noncomputable def grunskyDiffSeries (c : ℕ → R) : PowerSeries (PowerSeries R) :=
  PowerSeries.mk fun s ↦
    if s = 0 then 1 else -PowerSeries.mk fun r ↦ if r = 0 then 0 else c (r + s - 1)

/-- Explicit defining formula for `grunskyDiffSeries`. -/
theorem grunskyDiffSeries_def (c : ℕ → R) :
    grunskyDiffSeries c =
      PowerSeries.mk fun s ↦
        if s = 0 then 1 else -PowerSeries.mk fun r ↦ if r = 0 then 0 else c (r + s - 1) := by
  rw [grunskyDiffSeries]

/-- Coefficient formula for `grunskyDiffSeries` at $p^s$. -/
@[simp, grind =]
theorem coeff_grunskyDiffSeries (c : ℕ → R) (s : ℕ) :
    PowerSeries.coeff s (grunskyDiffSeries c) =
      if s = 0 then 1 else -PowerSeries.mk fun r ↦ if r = 0 then 0 else c (r + s - 1) := by
  rw [grunskyDiffSeries_def, PowerSeries.coeff_mk]

/-- Bivariate formal logarithmic Grunsky series
$L_c(p, q) = -\sum_{s \ge 1}\sum_{r \ge 1} h_{r, s}(c)\, q^r p^s \in R\llbracket q
\rrbracket\llbracket p \rrbracket$. -/
noncomputable def grunskyLogSeries [Algebra ℚ R] (c : ℕ → R) : PowerSeries (PowerSeries R) :=
  PowerSeries.mk fun s ↦
    if s = 0 then 0
    else -PowerSeries.mk fun r ↦ if r = 0 then 0 else ModularForm.nortonGrunsky c r s

/-- Explicit defining formula for `grunskyLogSeries`. -/
theorem grunskyLogSeries_def [Algebra ℚ R] (c : ℕ → R) :
    grunskyLogSeries c =
      PowerSeries.mk fun s ↦
        if s = 0 then 0
        else -PowerSeries.mk fun r ↦ if r = 0 then 0 else ModularForm.nortonGrunsky c r s := by
  rw [grunskyLogSeries]

/-- Coefficient formula for `grunskyLogSeries` at $p^s$. -/
@[simp, grind =]
theorem coeff_grunskyLogSeries [Algebra ℚ R] (c : ℕ → R) (s : ℕ) :
    PowerSeries.coeff s (grunskyLogSeries c) =
      if s = 0 then 0
      else -PowerSeries.mk fun r ↦ if r = 0 then 0 else ModularForm.nortonGrunsky c r s := by
  rw [grunskyLogSeries_def, PowerSeries.coeff_mk]

/-- Difference-quotient identity in $R\llbracket q \rrbracket\llbracket p \rrbracket$:
$$(q - p)\,\Psi_c(p, q) = q\Bigl(1 + \sum_{k \ge 1} c_k p^{k+1}\Bigr) -
  p\Bigl(1 + \sum_{k \ge 1} c_k q^{k+1}\Bigr),$$
equivalently $(f(p) - f(q)) / (p^{-1} - q^{-1}) = \Psi_c(p, q) =
1 - pq \sum_{k \ge 1} c_k \frac{p^k - q^k}{p - q}$. -/
theorem grunskyDiffSeries_mul_sub_eq (c : ℕ → R) :
    (PowerSeries.C PowerSeries.X - PowerSeries.X) * grunskyDiffSeries c =
      PowerSeries.C PowerSeries.X *
          PowerSeries.mk (fun n ↦
            PowerSeries.C (if n = 0 then 1 else if n = 1 then 0 else c (n - 1))) -
        PowerSeries.X *
          PowerSeries.C (PowerSeries.mk fun m ↦
            if m = 0 then 1 else if m = 1 then 0 else c (m - 1)) := by
  refine PowerSeries.ext fun n ↦ ?_
  rw [sub_mul, map_sub, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
  ext m
  rcases n with _ | _ | k
  · simp [PowerSeries.coeff_zero_X_mul]
  · simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C, coeff_grunskyDiffSeries,
      Nat.succ_ne_zero, ↓reduceIte, PowerSeries.coeff_mk, map_zero, mul_zero, zero_sub]
    rcases m with _ | _ | j
    · simp
    · simp [PowerSeries.coeff_succ_X_mul]
    · simp [PowerSeries.coeff_succ_X_mul]
  · simp only [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C, coeff_grunskyDiffSeries,
      Nat.succ_ne_zero, ↓reduceIte, PowerSeries.coeff_mk, sub_zero]
    rcases m with _ | _ | j
    · simp
    · simp [PowerSeries.coeff_succ_X_mul, Nat.add_comm]
    · simp only [map_sub, map_neg, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
        Nat.succ_ne_zero, ↓reduceIte, PowerSeries.coeff_C, show j + 1 + (k + 2) - 1 =
          j + 2 + (k + 1) - 1 by omega]
      ring

/-- Formal logarithmic derivative of `grunskyDiffSeries` with respect to $p$:
$\partial_p \Psi_c = \Psi_c \cdot \partial_p L_c$. -/
theorem grunskyDiffSeries_logDeriv [Algebra ℚ R] (c : ℕ → R) :
    d⁄dX (grunskyDiffSeries c) = grunskyDiffSeries c * d⁄dX (grunskyLogSeries c) := by
  refine PowerSeries.ext fun k ↦ ?_
  rw [PowerSeries.coeff_derivative, coeff_grunskyDiffSeries,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k)), PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ',
    coeff_grunskyDiffSeries, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), one_mul,
    Nat.sub_zero, PowerSeries.coeff_derivative, coeff_grunskyLogSeries,
    ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero k))]
  ext r
  rw [map_add, map_sum]
  rcases r with _ | r'
  · simp only [map_neg, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
      PowerSeries.coeff_mk, ↓reduceIte, zero_mul, neg_zero, add_zero]
    symm
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [coeff_grunskyDiffSeries, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)),
      PowerSeries.coeff_derivative, coeff_grunskyLogSeries,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero _))]
    simp
  · have hcast (m : ℕ) (f : PowerSeries R) :
        (f * ((m : PowerSeries R) + 1)).coeff (r' + 1) =
          f.coeff (r' + 1) * ((m + 1 : ℕ) : R) := by
      rw [show ((m : PowerSeries R) + 1) = PowerSeries.C ((m + 1 : ℕ) : R) by
        simp only [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one],
        mul_comm, PowerSeries.coeff_C_mul, mul_comm]
    rw [neg_mul, map_neg, hcast, PowerSeries.coeff_mk,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero r')),
      neg_mul, map_neg, hcast, PowerSeries.coeff_mk,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero r')),
      mul_comm (ModularForm.nortonGrunsky c (r' + 1) (k + 1)),
      ModularForm.natCast_mul_nortonGrunsky c (r' + 1) (Nat.succ_ne_zero k)]
    have hsum :
        (∑ n ∈ Finset.range k,
          (PowerSeries.coeff (n + 1) (grunskyDiffSeries c) *
            PowerSeries.coeff (k - (n + 1)) (d⁄dX (grunskyLogSeries c))).coeff (r' + 1)) =
        ∑ m ∈ Finset.Icc 1 r', ∑ n ∈ Finset.Icc 1 k,
          c (m + n - 1) * Polynomial.grunskyCoeff c (k + 1 - n) (r' + 1 - m) := by
      rw [Finset.sum_comm]
      refine Finset.sum_bij (fun n _ ↦ n + 1)
        (fun n hn ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hn; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun n hn ↦ ⟨n - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hn; omega),
          by rw [Finset.mem_Icc] at hn; omega⟩)
        (fun n hn ↦ ?_)
      have hnk : n < k := Finset.mem_range.mp hn
      rw [coeff_grunskyDiffSeries, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)),
        PowerSeries.coeff_derivative, coeff_grunskyLogSeries,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero _)),
        neg_mul, neg_mul, mul_neg, neg_neg, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ, Nat.sub_self,
        Finset.sum_range_succ']
      have h0 :
          (PowerSeries.mk (fun r ↦ if r = 0 then 0 else c (r + (n + 1) - 1))).coeff 0 = 0 := by
        simp
      have h0' : (PowerSeries.mk (fun r ↦ if r = 0 then 0 else
          ModularForm.nortonGrunsky c r (k - (n + 1) + 1)) *
            (((k - (n + 1) : ℕ) : PowerSeries R) + 1)).coeff 0 = 0 := by
        rw [show (((k - (n + 1) : ℕ) : PowerSeries R) + 1) =
            PowerSeries.C ((k - (n + 1) + 1 : ℕ) : R) by
              simp only [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one],
          mul_comm, PowerSeries.coeff_C_mul]
        simp
      rw [h0, zero_mul, add_zero, h0', mul_zero, add_zero]
      refine Finset.sum_bij (fun m _ ↦ m + 1)
        (fun m hm ↦ Finset.mem_Icc.mpr ⟨by omega, by rw [Finset.mem_range] at hm; omega⟩)
        (fun _ _ _ _ h ↦ by omega)
        (fun m hm ↦ ⟨m - 1, Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hm; omega),
          by rw [Finset.mem_Icc] at hm; omega⟩)
        (fun m hm ↦ ?_)
      have hmr : m < r' := Finset.mem_range.mp hm
      have hsub_ne : r' + 1 - (m + 1) ≠ 0 := by omega
      have hkn_eq : k - (n + 1) + 1 = k + 1 - (n + 1) := by omega
      rw [PowerSeries.coeff_mk, ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero m)),
        show (((k - (n + 1) : ℕ) : PowerSeries R) + 1) =
          PowerSeries.C ((k - (n + 1) + 1 : ℕ) : R) by
            simp only [Nat.cast_add, Nat.cast_one, map_add, map_natCast, map_one],
        mul_comm _ (PowerSeries.C _), PowerSeries.coeff_C_mul,
        PowerSeries.coeff_mk, ite_eq_right_iff.mpr (fun h ↦ absurd h hsub_ne), hkn_eq,
        ModularForm.natCast_mul_nortonGrunsky c (r' + 1 - (m + 1)) (by omega)]
    rw [hsum, ModularForm.grunskyCoeff_rec c (Nat.succ_pos r') (Nat.succ_pos k)]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    ring

/-- Formal exponential identity for the Grunsky generating series over any commutative
$\mathbb{Q}$-algebra $R$:
$$\Psi_c(p, q) = \exp\!\left(-\sum_{s \ge 1} \sum_{r \ge 1} h_{r, s}(c)\, q^r p^s\right).$$ -/
theorem grunskyDiffSeries_eq_exp [Algebra ℚ R] (c : ℕ → R) :
    grunskyDiffSeries c = (PowerSeries.exp (PowerSeries R)).subst (grunskyLogSeries c) :=
  eq_exp_subst_of_logDeriv
    (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_grunskyDiffSeries]; simp)
    (by rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_grunskyLogSeries]; simp)
    rfl (grunskyDiffSeries_logDeriv c)

private lemma submatrix_newtonGirardMatrix (b : ℕ → R) {k n : ℕ} (hkn : k ≤ n) :
    (newtonGirardMatrix b n).submatrix (Fin.castLE hkn) (Fin.castLE hkn) =
      newtonGirardMatrix b k := by
  ext i j; simp [newtonGirardMatrix_apply]

/-- Newton–Girard recurrence for the determinant of `newtonGirardMatrix`:
$$\det(A_{n+1}) = \sum_{k=1}^{n} (-1)^{k-1} b_k \det(A_{n+1-k}) + (-1)^n (n+1) b_{n+1}.$$ -/
theorem det_newtonGirardMatrix_rec (b : ℕ → R) (n : ℕ) :
    (newtonGirardMatrix b (n + 1)).det =
      ∑ k ∈ Finset.Icc 1 n, (-1) ^ (k - 1) * b k * (newtonGirardMatrix b (n + 1 - k)).det +
        (-1) ^ n * ((n + 1 : ℕ) : R) * b (n + 1) := by
  have hdet := det_lowerHessenberg_eq_sum (1 : R) (newtonGirardMatrix b (n + 1))
    (fun i j hij ↦ by
      rw [newtonGirardMatrix_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hij h)])
    (fun i j hij ↦ by rw [newtonGirardMatrix_apply]; split_ifs <;> first | omega | rfl)
  rw [hdet]
  have hrew (j : Fin (n + 1)) :
      (-1 : R) ^ (n + j.1) * (1 : R) ^ (n - j.1) *
        newtonGirardMatrix b (n + 1) (Fin.last n) j *
        ((newtonGirardMatrix b (n + 1)).submatrix
          (Fin.castLE j.2.le) (Fin.castLE j.2.le)).det =
      (-1 : R) ^ (n + j.1) * newtonGirardMatrix b (n + 1) (Fin.last n) j *
        (newtonGirardMatrix b j.1).det := by
    rw [one_pow, mul_one, submatrix_newtonGirardMatrix b j.2.le]
  have hdet0 : (newtonGirardMatrix b (0 : Fin (n + 1)).1).det = 1 :=
    Matrix.det_eq_one_of_card_eq_zero ((Fintype.card_fin _).trans (Fin.val_zero (n + 1)))
  rw [Finset.sum_congr rfl fun j _ ↦ hrew j, Fin.sum_univ_succ, hdet0]
  simp only [Fin.val_zero, add_zero, mul_one, Fin.val_succ]
  rw [add_comm]
  congr 1
  · refine Finset.sum_bij (fun (i : Fin n) _ ↦ n - i.1)
      (fun i _ ↦ by rw [Finset.mem_Icc]; omega)
      (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        exact ⟨⟨n - k, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩)
      (fun i _ ↦ ?_)
    rw [newtonGirardMatrix_apply]
    have h1 : ¬i.succ.1 = (Fin.last n).1 + 1 := by simp; omega
    have h2 : ¬i.succ.1 = 0 := by simp
    have h3 : i.succ.1 ≤ (Fin.last n).1 := by simp
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
      ite_eq_left_iff.mpr (fun h ↦ absurd h3 h)]
    have hpow : (-1 : R) ^ (n + (i.1 + 1)) = (-1 : R) ^ (n - i.1 - 1) := by
      rw [show n + (i.1 + 1) = (n - i.1 - 1) + 2 * (i.1 + 1) by omega,
        pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
    rw [hpow, show (Fin.last n).1 + 1 - i.succ.1 = n - i.1 by simp,
      show n + 1 - (n - i.1) = i.1 + 1 by omega]
  · have h0 : ¬(0 : Fin (n + 1)).1 = (Fin.last n).1 + 1 := by simp
    rw [newtonGirardMatrix_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h h0)]
    simp [mul_assoc]

/-- Explicit $1 \times 1$ Newton–Girard determinant: $\det(A_1) = b_1$. -/
theorem det_newtonGirardMatrix_one (b : ℕ → R) :
    (newtonGirardMatrix b 1).det = b 1 := by
  rw [det_newtonGirardMatrix_rec b 0, Finset.Icc_eq_empty (by decide), Finset.sum_empty]; simp

/-- Explicit $2 \times 2$ Newton–Girard determinant: $\det(A_2) = b_1^2 - 2 b_2$. -/
theorem det_newtonGirardMatrix_two (b : ℕ → R) :
    (newtonGirardMatrix b 2).det = b 1 ^ 2 - 2 * b 2 := by
  rw [det_newtonGirardMatrix_rec b 1, show Finset.Icc 1 1 = {1} from rfl,
    Finset.sum_singleton, det_newtonGirardMatrix_one]
  norm_num; ring

/-- Explicit $3 \times 3$ Newton–Girard determinant:
$\det(A_3) = b_1^3 - 3 b_2 b_1 + 3 b_3$. -/
theorem det_newtonGirardMatrix_three (b : ℕ → R) :
    (newtonGirardMatrix b 3).det = b 1 ^ 3 - 3 * b 2 * b 1 + 3 * b 3 := by
  rw [det_newtonGirardMatrix_rec b 2, show Finset.Icc 1 2 = {1, 2} from by decide,
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), det_newtonGirardMatrix_two,
    det_newtonGirardMatrix_one]
  norm_num; ring

/-- Evaluating the $n \times n$ Newton–Girard determinant at the elementary symmetric polynomials
$b_k = e_k(x)$ yields the $n$-th power sum $p_n(x) = \sum_i x_i^n$ for every $n \ge 1$. -/
theorem det_newtonGirardMatrix_esymm {m : ℕ} (x : Fin m → R) {n : ℕ} (hn : 1 ≤ n) :
    (newtonGirardMatrix (fun k ↦ MvPolynomial.eval x (MvPolynomial.esymm (Fin m) R k)) n).det =
      ∑ i : Fin m, x i ^ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [det_newtonGirardMatrix_rec]
    have hsum :
        ∑ k ∈ Finset.Icc 1 r,
          (-1) ^ (k - 1) * MvPolynomial.eval x (MvPolynomial.esymm (Fin m) R k) *
            (newtonGirardMatrix
              (fun j ↦ MvPolynomial.eval x (MvPolynomial.esymm (Fin m) R j))
              (r + 1 - k)).det =
        ∑ k ∈ Finset.Icc 1 r,
          (-1) ^ (k - 1) * MvPolynomial.eval x (MvPolynomial.esymm (Fin m) R k) *
            ∑ i : Fin m, x i ^ (r + 1 - k) :=
      Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; rw [ih (r + 1 - k) (by omega) (by omega)]
    rw [hsum]
    have hnewton := congrArg (MvPolynomial.eval x)
      (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin m) R (r + 1) (Nat.succ_pos r))
    have hpsum (d : ℕ) : MvPolynomial.eval x (MvPolynomial.psum (Fin m) R d) =
        ∑ i : Fin m, x i ^ d := by simp [MvPolynomial.psum]
    rw [hpsum, map_sub, map_mul, map_mul, map_pow, map_neg, map_one, map_natCast, map_sum]
      at hnewton
    rw [hnewton, show (-1 : R) ^ (r + 1 + 1) = (-1 : R) ^ r by rw [pow_succ, pow_succ]; ring,
      sub_eq_add_neg, add_comm]
    congr 1
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ ↦ (k, r + 1 - k))
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_Ioo]
        omega)
      (fun k₁ _ k₂ _ h ↦ (Prod.mk.inj h).1)
      (fun a ha ↦ by
        simp only [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal, Set.mem_Ioo] at ha
        refine ⟨a.1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
        ext
        · rfl
        · dsimp; omega)
      (fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        simp only [map_mul, map_pow, map_neg, map_one, hpsum]
        have hkpow : (-1 : R) ^ k = -((-1 : R) ^ (k - 1)) := by
          conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
          ring
        rw [hkpow]; ring)

/-- Isobaricity of the Newton–Girard matrix determinant: scaling $b_k \mapsto t^k b_k$ scales
$\det(A_n)$ by $t^n$. -/
theorem det_newtonGirardMatrix_isobaric (b : ℕ → R) (t : R) (n : ℕ) :
    (newtonGirardMatrix (fun k ↦ t ^ k * b k) n).det =
      t ^ n * (newtonGirardMatrix b n).det := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | m
    · simp
    · rw [det_newtonGirardMatrix_rec, det_newtonGirardMatrix_rec, mul_add]
      congr 1
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        rw [ih (m + 1 - k) (by omega)]
        calc
          (-1 : R) ^ (k - 1) * (t ^ k * b k) *
              (t ^ (m + 1 - k) * (newtonGirardMatrix b (m + 1 - k)).det)
              = (t ^ k * t ^ (m + 1 - k)) *
                  ((-1 : R) ^ (k - 1) * b k * (newtonGirardMatrix b (m + 1 - k)).det) := by ring
          _ = t ^ (m + 1) *
                ((-1 : R) ^ (k - 1) * b k * (newtonGirardMatrix b (m + 1 - k)).det) := by
                rw [← pow_add, show k + (m + 1 - k) = m + 1 by omega]
      · ring

end SymmetricFunctionsAndNewtonGirard

/-! ### Source Discrepancy Counterexamples -/

section SourceCounterexamples

/-- Counterexample to the printed Faber polynomial recursion
$F_n(w) = (w - a_0) F_{n-1}(w) - n a_n - \sum_{i=0}^{n-1} a_{n-i} F_i(w)$: for the normalized
univalent Joukowsky sequence $a_1 = 1$, $a_k = 0$ ($k \ne 1$), the printed right-hand side
disagrees with the true Faber polynomial already at $n = 1$ ($X \ne X - 2$) and $n = 2$
($X^2 - 2 \ne X^2 - X$). -/
theorem footnote_ftFn_recursion_counterexample :
    let a : ℕ → ℤ := fun k ↦ if k = 1 then 1 else 0
    Polynomial.faberPoly a 1 ≠
      (X - C (a 0)) * Polynomial.faberPoly a 0 - C ((1 : ℤ) * a 1) -
        ∑ i ∈ Finset.range 1, C (a (1 - i)) * Polynomial.faberPoly a i ∧
    Polynomial.faberPoly a 2 ≠
      (X - C (a 0)) * Polynomial.faberPoly a 1 - C ((2 : ℤ) * a 2) -
        ∑ i ∈ Finset.range 2, C (a (2 - i)) * Polynomial.faberPoly a i := by
  intro a
  have ha0 : a 0 = 0 := rfl
  constructor
  · rw [Finset.sum_range_one, faberPoly_one_of_zero ha0, faberPoly_zero_eq]
    intro h; have h0 := congrArg (Polynomial.eval 0) h; simp [a] at h0
  · rw [Finset.sum_range_succ, Finset.sum_range_one, faberPoly_two_of_zero ha0,
      faberPoly_one_of_zero ha0, faberPoly_zero_eq]
    intro h; have h0 := congrArg (Polynomial.eval 0) h; simp [a] at h0

/-- Counterexample to the printed exponent sign in the elementary symmetric generating series:
for $x = (1)$, the product $\prod_i (1 + x_i t)$ has $t^1$-coefficient $+1$, whereas
$\exp\!\left(\sum_{n \ge 1} \frac{-t^n}{n} \sum_i x_i^n\right)$ has $t^1$-coefficient $-1$. -/
theorem elem_symm_gen_sign_counterexample :
    let x : Fin 1 → ℚ := ![1]
    let L : PowerSeries ℚ :=
      PowerSeries.mk fun n ↦ if n = 0 then 0 else -((n : ℚ)⁻¹) * ∑ i : Fin 1, x i ^ n
    PowerSeries.coeff 1 (∏ i : Fin 1, (1 + PowerSeries.C (x i) * PowerSeries.X)) = 1 ∧
      PowerSeries.coeff 1 ((PowerSeries.exp ℚ).subst L) = -1 ∧
      (∏ i : Fin 1, (1 + PowerSeries.C (x i) * PowerSeries.X)) ≠
        (PowerSeries.exp ℚ).subst L := by
  intro x L
  have hc_prod :
      PowerSeries.coeff 1 (∏ i : Fin 1, (1 + PowerSeries.C (x i) * PowerSeries.X)) = 1 := by
    rw [show ∏ i : Fin 1, (1 + PowerSeries.C (x i) * PowerSeries.X) = 1 + PowerSeries.X by
      simp [x]]; simp
  have hL0 : PowerSeries.constantCoeff L = 0 := by simp [L]
  have hsub : PowerSeries.HasSubst L := PowerSeries.HasSubst.of_constantCoeff_zero' hL0
  have hc_exp : PowerSeries.coeff 1 ((PowerSeries.exp ℚ).subst L) = -1 := by
    have hderiv := congrArg (PowerSeries.coeff 0)
      (PowerSeries.derivative_subst (f := PowerSeries.exp ℚ) hsub)
    have hcE0 : PowerSeries.constantCoeff ((PowerSeries.exp ℚ).subst L) = 1 := by
      change MvPowerSeries.constantCoeff ((PowerSeries.exp ℚ).subst L) = 1
      rw [PowerSeries.constantCoeff_subst_of_constantCoeff_zero hL0,
        PowerSeries.constantCoeff_exp, map_one]
    rw [PowerSeries.coeff_derivative, PowerSeries.derivative_exp,
      PowerSeries.coeff_zero_eq_constantCoeff, map_mul, hcE0, one_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_derivative] at hderiv
    simp only [Nat.cast_zero, zero_add, mul_one] at hderiv
    rw [hderiv]; simp [L, x]
  refine ⟨hc_prod, hc_exp, fun heq ↦ ?_⟩
  have h1 := congrArg (PowerSeries.coeff 1) heq
  rw [hc_prod, hc_exp] at h1; norm_num at h1

/-- Counterexample to the shifted third Faber polynomial sign: setting $b_1 = z$ in $\det(A_3)$
produces $z^3 - 3 b_2 z + 3 b_3$, which disagrees with the printed formula
$z^3 - 3 b_2 z - 3 b_3$ (and with the actual third Faber polynomial of $q^{-1}(1 + \sum b_n q^n)$)
at $z = 0, b_2 = 0, b_3 = 1$ ($3 \ne -3$). -/
theorem newtonGirard_shifted_F3_counterexample :
    let b : ℕ → ℤ := fun k ↦ if k = 3 then 1 else 0
    (newtonGirardMatrix b 3).det = 3 ∧
      b 1 ^ 3 - 3 * b 2 * b 1 - 3 * b 3 = -3 ∧
      (Polynomial.faberPoly (fun k ↦ if k = 0 then 0 else b (k + 1)) 3).eval (b 1) = -3 ∧
      (newtonGirardMatrix b 3).det ≠ b 1 ^ 3 - 3 * b 2 * b 1 - 3 * b 3 := by
  intro b
  have hdet : (newtonGirardMatrix b 3).det = 3 := by
    rw [det_newtonGirardMatrix_three]; norm_num [b]
  have hclaimed : b 1 ^ 3 - 3 * b 2 * b 1 - 3 * b 3 = -3 := by norm_num [b]
  have hfaber :
      (Polynomial.faberPoly (fun k ↦ if k = 0 then 0 else b (k + 1)) 3).eval (b 1) = -3 := by
    rw [faberPoly_three_of_zero (by rfl)]; norm_num [b]
  exact ⟨hdet, hclaimed, hfaber, by omega⟩

end SourceCounterexamples

end Papers.arxiv_2106_01162
