module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neil J. Y. Fan, Yao Li, "On the Ehrhart
   Polynomial of Schubert Matroids", arXiv:2110.11549, https://arxiv.org/abs/2110.11549, DOI:
   https://doi.org/10.1007/s00454-023-00495-z. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2110_11549.SparsePavingClass
public import Papers.arxiv_2110_11549.FourBlock

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ehrhart Positivity and Bounds for Sparse Paving Schubert Matroids

Symmetry and difference formulas (`Lemma \ref{umk}`), counterexamples to errata in the source's
proof of `Theorem \ref{spp}` and unguarded `F(0, 0, 0, 1)`, unconditional polynomial proof of
`Theorem \ref{spp}` (Ehrhart positivity and coefficient-wise minimal/uniform bounds for
$\mathrm{Sp}_{k,n}$), and the complete classification corollary showing every sparse paving
Schubert matroid is Ehrhart positive for Neil J. Y. Fan and Yao Li, *On the Ehrhart Polynomial of
Schubert Matroids* (`arXiv:2110.11549`).

## Main declarations

- **Symmetry and difference formulas (`Lemma \ref{umk}`)**:
  `sparsePavingSchubert_ehrhartCount_symm`, `sparsePavingSchubert_ehrhartCount_eq_sub`,
  `sparsePavingSchubert_ehrhartCount_eq_sub_of_pos`, `schubertMatroidEhrhartPoly_spSet`,
  `schubertMatroidEhrhartPoly_spSet_dual`, `unifEhrhartPoly_dual`, `minimalEhrhartPoly_dual`.
- **Source discrepancy counterexamples**: `spp_proof_g_neg_counterexample`,
  `spp_proof_step_neg_counterexample`, `fFabct_zero_zero_counterexample`,
  `paperChoose_neg_one_zero_eq_zero`.
- **Polynomial upper and lower bounds**: `ascShift`, `ascShiftComp`, `pU2`, `pT`, `pTm1`,
  `factorial_mul_unifEhrhartPoly_two`, `factorial_mul_minimalEhrhartPoly`,
  `factorial_mul_minimalEhrhartPoly_comp`, `isPolyCoeffNonneg_minimalEhrhartPoly_comp`,
  `coeff_sparsePavingSchubert_le_unif`, `fDiff`, `pU2Extra`, `qPos`, `gDiff`, `p2`,
  `qPos_eq_sum_ascShift`, `isPolyCoeffNonneg_fDiff_step`, `isPolyCoeffNonneg_gDiff_step`,
  `isPolyCoeffNonneg_gDiff_diag`, `isPolyCoeffNonneg_gDiff`, `fDiff_two_four_eq_zero`,
  `fDiff_diag_sub_one_eq`, `isPolyCoeffNonneg_fDiff`, `coeff_minimal_le_sparsePavingSchubert`.
- **Main theorem and classification (`Theorem \ref{spp}`)**: `theorem_spp`,
  `isEhrhartPositive_of_isSparsePaving`.

## Source correspondence

- `main.tex` (`106-110, 314-322, 1513-1552, 1655-1790`).

## Formalization Notes

- In `main.tex:1735, 1765`, the induction for `f(n, m)` and `g(n, m)` begins at `n = 4` instead
  of `n = 2 * k`; at `(k, n, m) = (3, 5, 1)` we have `g(3, 5, 1) = -1 < 0`
  (`spp_proof_g_neg_counterexample`).
- In `main.tex:1781-1788`, the termwise inequalities fail when `j ≤ k - 3`, e.g., at
  `(k, n, j) = (3, 6, 0)` (`spp_proof_step_neg_counterexample`).
- In `main.tex:106-110`, `\eqref{Fabct}` is stated for all `a, b ≥ 0`, but at `(a, b, c, t) =`
  `(0, 0, 0, 1)` it gives `0` instead of `1` (`fFabct_zero_zero_counterexample`,
  `paperChoose_neg_one_zero_eq_zero`).
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2110_11549

/-! ### 1. Symmetry and Difference Formulas (`Lemma \ref{umk}`) -/

section LemmaUmk

private lemma ascShift_eval_neg_one {d : ℕ} (hd : 1 ≤ d) :
    (∏ i ∈ Finset.Icc 1 d, ((X : ℝ[X]) + C (i : ℝ))).eval (-1) = 0 := by
  rw [Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨le_rfl, hd⟩) (by simp)

private lemma binomPoly_eval_neg_one {d : ℕ} (hd : 1 ≤ d) : (binomPoly d).eval (-1) = 0 := by
  rw [binomPoly_def, Polynomial.eval_mul, ascShift_eval_neg_one hd, mul_zero]

/-- Symmetry of Ehrhart counts for sparse paving Schubert matroids:
`i(Sp_{k,n}, t) = i(Sp_{n-k,n}, t)` for `2 ≤ k` and `k + 2 ≤ n` (`main.tex:1541, 1552`). -/
theorem sparsePavingSchubert_ehrhartCount_symm {k n : ℕ} (hk : 2 ≤ k) (hkn : k + 2 ≤ n)
    (t : ℕ) :
    (sparsePavingSchubert k n).ehrhartCount t =
      (sparsePavingSchubert (n - k) n).ehrhartCount t := by
  rw [ehrhartCount_sparsePavingSchubert_eq_blocksSchubert hk hkn t,
    ehrhartCount_sparsePavingSchubert_eq_blocksSchubert (k := n - k) (n := n)
      (by omega) (by omega) t,
    ehrhartCount_fourBlock_symm, show n - (n - k) - 1 = k - 1 by omega]

private lemma sparsePavingSchubert_add_minimalMatroid_eq {k n : ℕ} (hk : 2 ≤ k) (hkn : k + 2 ≤ n)
    (t : ℕ) :
    (sparsePavingSchubert k n).ehrhartCount t + (minimalMatroid k n).ehrhartCount t =
      (Matroid.unif k n).ehrhartCount t +
        (t + n - k - 1).choose (n - k - 1) * (k + t - 1).choose t := by
  rw [ehrhartCount_sparsePavingSchubert_eq_blocksSchubert hk hkn t,
    ehrhartCount_minimalMatroid_eq_blocksSchubert hk (by omega) t,
    ehrhartCount_fourBlock_add (k - 1) 1 1 (n - k - 1) t,
    show k - 1 + 1 = k by omega, show 1 + (n - k - 1) = n - k by omega]
  have hunif : fCount k (n - k) 0 t = (Matroid.unif k n).ehrhartCount t := by
    rw [fCount_swap]
    exact Nat.cast_injective (R := ℝ) (ehrhartCount_unif_eq_fCount (by omega) (by omega) t).symm
  have hf1 : fCount (k - 1) 1 0 t = (k + t - 1).choose t := by
    rw [fCount_one_middle, show k - 1 + t = k + t - 1 by omega,
      ← Nat.choose_symm (by omega : t ≤ k + t - 1), show k + t - 1 - t = k - 1 by omega]
  have hf2 : fCount 1 (n - k - 1) 0 t = (t + n - k - 1).choose (n - k - 1) := by
    rw [fCount_swap, neg_zero, fCount_one_middle, show n - k - 1 + t = t + n - k - 1 by omega]
  rw [hunif, hf1, hf2, Nat.mul_comm ((k + t - 1).choose t)]

/-- Difference formula for `1 ≤ t` (`main.tex:1541`):
`i(Sp_{k,n}, t) = i(U_{k,n}, t) - i(T_{k,n}, t - 1)`. -/
theorem sparsePavingSchubert_ehrhartCount_eq_sub_of_pos {k n : ℕ} (hk : 2 ≤ k)
    (hkn : k + 2 ≤ n) {t : ℕ} (ht : 1 ≤ t) : ((sparsePavingSchubert k n).ehrhartCount t : ℝ) =
      ((Matroid.unif k n).ehrhartCount t : ℝ) -
        ((minimalMatroid k n).ehrhartCount (t - 1) : ℝ) := by
  have hadd := sparsePavingSchubert_add_minimalMatroid_eq hk hkn t
  have hmin : (minimalMatroid k n).ehrhartCount t = (minimalMatroid k n).ehrhartCount (t - 1) +
      (t + n - k - 1).choose (n - k - 1) * (k + t - 1).choose t := by
    rw [ehrhartCount_minimalMatroid_eq_sum hk (by omega) t,
      ehrhartCount_minimalMatroid_eq_sum hk (by omega) (t - 1),
      show t + 1 = (t - 1 + 1) + 1 by omega, Finset.sum_range_succ, show t - 1 + 1 = t by omega]
  have hR := congrArg (Nat.cast (R := ℝ)) (by omega : (sparsePavingSchubert k n).ehrhartCount t +
    (minimalMatroid k n).ehrhartCount (t - 1) = (Matroid.unif k n).ehrhartCount t)
  push_cast at hR; linarith

/-- Real-valued difference formula for all `t : ℕ` (`main.tex:1541`):
`i(Sp_{k,n}, t) = i(U_{k,n}, t) - minimalEhrhartPoly k n (t - 1)`. -/
theorem sparsePavingSchubert_ehrhartCount_eq_sub {k n : ℕ} (hk : 2 ≤ k) (hkn : k + 2 ≤ n)
    (t : ℕ) : ((sparsePavingSchubert k n).ehrhartCount t : ℝ) =
      ((Matroid.unif k n).ehrhartCount t : ℝ) - (minimalEhrhartPoly k n).eval ((t : ℝ) - 1) := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp only [Matroid.ehrhartCount_zero, Nat.cast_one, Nat.cast_zero, zero_sub]
    rw [minimalEhrhartPoly_def, ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hk, by omega⟩ h),
      Polynomial.eval_mul, Polynomial.eval_mul, binomPoly_eval_neg_one (by omega),
      mul_zero, zero_mul, sub_zero]
  · rw [sparsePavingSchubert_ehrhartCount_eq_sub_of_pos hk hkn (Nat.pos_of_ne_zero ht0),
      ← isEhrhartPoly_minimalMatroid hk (by omega : k < n) (t - 1)]
    congr 2; rw [Nat.cast_sub (Nat.pos_of_ne_zero ht0), Nat.cast_one]

private lemma eq_of_nat_eval_eq (p q : ℝ[X]) (h : ∀ t : ℕ, p.eval (t : ℝ) = q.eval (t : ℝ)) :
    p = q := Polynomial.eq_of_infinite_eval_eq p q
  ((Set.infinite_range_of_injective Nat.cast_injective).mono (by rintro _ ⟨t, rfl⟩; exact h t))

/-- Polynomial identity for `Sp_{k,n}` (`2 ≤ k`, `k + 2 ≤ n`, `main.tex:1541`):
`schubertMatroidEhrhartPoly (spSet k n)` equals
`Matroid.unifEhrhartPoly k n - (minimalEhrhartPoly k n).comp (X - 1)`. -/
theorem schubertMatroidEhrhartPoly_spSet {k n : ℕ} (hk : 2 ≤ k) (hkn : k + 2 ≤ n) :
    schubertMatroidEhrhartPoly (spSet k n) =
      Matroid.unifEhrhartPoly k n - (minimalEhrhartPoly k n).comp (X - 1) := by
  refine eq_of_nat_eval_eq _ _ fun t ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_X, Polynomial.eval_one]
  rw [isEhrhartPoly_schubertMatroidEhrhartPoly (spSet k n) t, Matroid.isEhrhartPoly_unif k n t,
    ← sparsePavingSchubert_def, sparsePavingSchubert_ehrhartCount_eq_sub hk hkn t]

/-- Polynomial duality for `Sp_{k,n}` (`main.tex:1541`). -/
theorem schubertMatroidEhrhartPoly_spSet_dual {k n : ℕ} (hk : 2 ≤ k) (hkn : k + 2 ≤ n) :
    schubertMatroidEhrhartPoly (spSet k n) = schubertMatroidEhrhartPoly (spSet (n - k) n) := by
  refine eq_of_nat_eval_eq _ _ fun t ↦ ?_
  rw [isEhrhartPoly_schubertMatroidEhrhartPoly (spSet k n) t,
    isEhrhartPoly_schubertMatroidEhrhartPoly (spSet (n - k) n) t, ← sparsePavingSchubert_def,
    ← sparsePavingSchubert_def, sparsePavingSchubert_ehrhartCount_symm hk hkn t]

/-- Polynomial duality for uniform matroids `U_{k,n}` (`k ≤ n`). -/
theorem unifEhrhartPoly_dual {k n : ℕ} (hkn : k ≤ n) :
    Matroid.unifEhrhartPoly k n = Matroid.unifEhrhartPoly (n - k) n := by
  refine eq_of_nat_eval_eq _ _ fun t ↦ ?_
  rw [Matroid.isEhrhartPoly_unif k n t, Matroid.isEhrhartPoly_unif (n - k) n t,
    ← Matroid.unif_dual_eq hkn, ehrhartCount_dual_eq (Matroid.unif k n) (Matroid.unif_ground k n) t]

/-- Polynomial duality for minimal matroids `T_{k,n}` (`2 ≤ k`, `k + 2 ≤ n`). -/
theorem minimalEhrhartPoly_dual {k n : ℕ} (hk : 2 ≤ k) (hkn : k + 2 ≤ n) :
    minimalEhrhartPoly k n = minimalEhrhartPoly (n - k) n := by
  refine eq_of_nat_eval_eq _ _ fun t ↦ ?_
  rw [isEhrhartPoly_minimalMatroid hk (by omega) t,
    isEhrhartPoly_minimalMatroid (k := n - k) (by omega) (by omega) t,
    ehrhartCount_minimalMatroid_eq_blocksSchubert hk (by omega) t,
    ehrhartCount_minimalMatroid_eq_blocksSchubert (k := n - k) (by omega) (by omega) t,
    ehrhartCount_fourBlock_symm 1 (k - 1) (n - k - 1) 1 t, show n - (n - k) - 1 = k - 1 by omega]

end LemmaUmk

/-! ### 2. Counterexamples to Source Proof Steps and Unguarded `F(0, 0, 0, 1)` -/

section ErrataCounterexamples

/-- Counterexample to `g(n, m) ≥ 0` for `n ≥ 4` (`main.tex:1763-1765`): at `(k, n, m) = (3, 5, 1)`,
the quantity `g(3, 5, 1)` equals `-1 < 0`. -/
theorem spp_proof_g_neg_counterexample :
    let h351 : ℝ :=
      ∑ j ∈ Finset.range 3, ∑ l ∈ Finset.range (j + 1),
        (((3 - 1).factorial / j.factorial * (5 - 3 - 2 + j).choose j : ℕ) : ℝ) *
          ((j : ℝ) - 3 + 2 + (j : ℝ) / ((5 - 3 - 1 : ℕ) : ℝ)) *
          (Nat.stirlingFirst (5 - 3) (1 + 1 - l) : ℝ) *
          (Nat.stirlingFirst (j + 1) (l + 1) : ℝ)
    let g351 : ℝ :=
      (2 ^ 1 : ℝ) * (Nat.stirlingFirst (5 - 1) (1 + 1) : ℝ) -
        ((5 - 2 : ℕ) : ℝ) * (Nat.stirlingFirst (5 - 2) 1 : ℝ) - h351
    g351 = -1 ∧ g351 < 0 := by
  have hst : Nat.stirlingFirst 4 2 = 11 ∧ Nat.stirlingFirst 3 1 = 2 ∧
      Nat.stirlingFirst 3 2 = 3 ∧ Nat.stirlingFirst 2 1 = 1 ∧
      Nat.stirlingFirst 2 2 = 1 ∧ Nat.stirlingFirst 1 1 = 1 := by decide
  dsimp only; simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  norm_num [Nat.choose]; rw [hst.1, hst.2.1, hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2.1, hst.2.2.2.2.2]
  norm_num

/-- Counterexample to the termwise inequalities in `main.tex:1781-1788` for `j ≤ k - 3`: at
`(k, n, j) = (3, 6, 0)`, the weight `j - k + 2 + j / (n - k - 1)` equals `-1 < 0` and both
displayed inequalities fail (`-2 > -4` and `-1 > -2`). -/
theorem spp_proof_step_neg_counterexample :
    let w1 : ℝ := (0 : ℝ) - 3 + 2 + (0 : ℝ) / ((6 - 3 - 1 : ℕ) : ℝ)
    let w2 : ℝ := (0 : ℝ) - 3 + 2 + (0 : ℝ) / ((6 - 3 - 2 : ℕ) : ℝ)
    w1 = -1 ∧ w1 < 0 ∧
      ¬ (w1 * (((6 - 3 - 2 + 0 : ℕ) : ℝ) / ((6 - 3 - 2 : ℕ) : ℝ)) *
          ((6 - 3 - 1 : ℕ) : ℝ) ≤ w2 * ((6 - 2 : ℕ) : ℝ)) ∧
      ¬ (w1 * (((6 - 3 - 2 + 0 : ℕ) : ℝ) / ((6 - 3 - 2 : ℕ) : ℝ)) ≤ 2 * w2) := by norm_num

/-- Counterexample to applying the alternating binomial formula for `F(a, b, c, t)` at
`a = b = 0` (`main.tex:106-110`): `fFabct 0 0 0 1 = 0` whereas `fCount 0 0 0 1 = 1`. -/
theorem fFabct_zero_zero_counterexample :
    fFabct 0 0 0 1 = 0 ∧ fCount 0 0 0 1 = 1 ∧ fFabct 0 0 0 1 ≠ (fCount 0 0 0 1 : ℝ) := by
  have hF : fFabct 0 0 0 1 = 0 := by simp [fFabct_def, paperChoose_def]
  have hC : fCount 0 0 0 1 = 1 := by simp
  exact ⟨hF, hC, by rw [hF, hC]; norm_num⟩

/-- Boundary value `paperChoose (-1) 0 = 0` (`main.tex:110`). -/
theorem paperChoose_neg_one_zero_eq_zero : paperChoose (-1) 0 = 0 := by simp [paperChoose_def]

end ErrataCounterexamples

/-! ### 3. Polynomial Representations and the Upper Bound -/

section PolynomialSetupAndUpperBound

private lemma isPolyCoeffNonneg_zero : IsPolyCoeffNonneg 0 :=
  isPolyCoeffNonneg_iff.mpr fun _ ↦ by simp

private lemma isPolyCoeffNonneg_one : IsPolyCoeffNonneg 1 :=
  isPolyCoeffNonneg_iff.mpr fun m ↦ by simp [Polynomial.coeff_one]; split_ifs <;> norm_num

private lemma isPolyCoeffNonneg_X : IsPolyCoeffNonneg X :=
  isPolyCoeffNonneg_iff.mpr fun m ↦ by simp [Polynomial.coeff_X]; split_ifs <;> norm_num

private lemma isPolyCoeffNonneg_C {c : ℝ} (hc : 0 ≤ c) : IsPolyCoeffNonneg (C c) :=
  isPolyCoeffNonneg_iff.mpr fun m ↦ by rcases m with _ | m <;> simp [hc]

private lemma isPolyCoeffNonneg_add {p q : ℝ[X]} (hp : IsPolyCoeffNonneg p)
    (hq : IsPolyCoeffNonneg q) : IsPolyCoeffNonneg (p + q) :=
  isPolyCoeffNonneg_iff.mpr fun m ↦ Polynomial.coeff_add p q m ▸
    add_nonneg (isPolyCoeffNonneg_iff.mp hp m) (isPolyCoeffNonneg_iff.mp hq m)

private lemma isPolyCoeffNonneg_mul {p q : ℝ[X]} (hp : IsPolyCoeffNonneg p)
    (hq : IsPolyCoeffNonneg q) : IsPolyCoeffNonneg (p * q) :=
  isPolyCoeffNonneg_iff.mpr fun m ↦ Polynomial.coeff_mul p q m ▸ Finset.sum_nonneg fun x _ ↦
    mul_nonneg (isPolyCoeffNonneg_iff.mp hp x.1) (isPolyCoeffNonneg_iff.mp hq x.2)

private lemma isPolyCoeffNonneg_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ[X])
    (hf : ∀ i ∈ s, IsPolyCoeffNonneg (f i)) : IsPolyCoeffNonneg (∑ i ∈ s, f i) :=
  isPolyCoeffNonneg_iff.mpr fun m ↦ Polynomial.finsetSum_coeff s f m ▸
    Finset.sum_nonneg fun i hi ↦ isPolyCoeffNonneg_iff.mp (hf i hi) m

private lemma isPolyCoeffNonneg_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ[X])
    (hf : ∀ i ∈ s, IsPolyCoeffNonneg (f i)) : IsPolyCoeffNonneg (∏ i ∈ s, f i) :=
  Finset.prod_induction f IsPolyCoeffNonneg (fun _ _ ↦ isPolyCoeffNonneg_mul)
    isPolyCoeffNonneg_one hf

private lemma isPolyCoeffNonneg_of_C_mul_pos {c : ℝ} (hc : 0 < c) {p : ℝ[X]}
    (hp : IsPolyCoeffNonneg (C c * p)) : IsPolyCoeffNonneg p :=
  isPolyCoeffNonneg_iff.mpr fun m ↦
    nonneg_of_mul_nonneg_right (by simpa using isPolyCoeffNonneg_iff.mp hp m) hc

private lemma isPolyCoeffNonneg_lin {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IsPolyCoeffNonneg (C a * X + C b) :=
  isPolyCoeffNonneg_add (isPolyCoeffNonneg_mul (isPolyCoeffNonneg_C ha) isPolyCoeffNonneg_X)
    (isPolyCoeffNonneg_C hb)

private lemma isPolyCoeffNonneg_two_X_add (b : ℕ) : IsPolyCoeffNonneg (2 * X + C (b : ℝ)) := by
  simpa using isPolyCoeffNonneg_lin (a := 2) (by norm_num) (Nat.cast_nonneg b)

private lemma isPolyCoeffNonneg_four_X_add (b : ℕ) : IsPolyCoeffNonneg (4 * X + C (b : ℝ)) := by
  simpa using isPolyCoeffNonneg_lin (a := 4) (by norm_num) (Nat.cast_nonneg b)

private lemma isPolyCoeffNonneg_mul_X {p : ℝ[X]} (hp : IsPolyCoeffNonneg p) :
    IsPolyCoeffNonneg (p * X) := isPolyCoeffNonneg_mul hp isPolyCoeffNonneg_X

private lemma isPolyCoeffNonneg_mul_X_sq {p : ℝ[X]} (hp : IsPolyCoeffNonneg p) :
    IsPolyCoeffNonneg (p * X ^ 2) := by
  rw [sq, ← mul_assoc]; exact isPolyCoeffNonneg_mul_X (isPolyCoeffNonneg_mul_X hp)

private lemma factorial_div_succ {m j : ℕ} (hj : j + 1 ≤ m) :
    (j + 1) * (m.factorial / (j + 1).factorial) = m.factorial / j.factorial := by
  refine Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos j) ?_
  rw [show (j + 1) * (m.factorial / (j + 1).factorial) * j.factorial =
      m.factorial / (j + 1).factorial * (j + 1).factorial by rw [Nat.factorial_succ]; ring,
    Nat.div_mul_cancel (Nat.factorial_dvd_factorial hj),
    Nat.div_mul_cancel (Nat.factorial_dvd_factorial (Nat.le_of_succ_le hj))]

private lemma choose_succ_left_mul {a b : ℕ} (ha : 1 ≤ a) :
    a * (a + b).choose b = (a + b) * (a - 1 + b).choose b := by
  have h := Nat.add_one_mul_choose_eq (a - 1 + b) (a - 1)
  rw [show a - 1 + b + 1 = a + b by omega, show a - 1 + 1 = a by omega,
    Nat.choose_symm_of_eq_add rfl, Nat.choose_symm_of_eq_add rfl] at h; linarith

private lemma choose_succ_left_div {a b : ℕ} (ha : 1 ≤ a) :
    ((a + b).choose b : ℝ) = ((a + b : ℕ) : ℝ) / (a : ℝ) * ((a - 1 + b).choose b : ℝ) := by
  have h : (a : ℝ) * ((a + b).choose b : ℝ) = ((a + b : ℕ) : ℝ) * ((a - 1 + b).choose b : ℝ) := by
    exact_mod_cast choose_succ_left_mul (a := a) (b := b) ha
  field_simp [Nat.cast_ne_zero.mpr (by omega : a ≠ 0)]; linarith

private lemma choose_mul_right_eq {a b : ℕ} (hb : 1 ≤ b) :
    b * (a + b).choose b = (a + 1) * (a + b).choose (b - 1) := by
  have h := Nat.choose_succ_right_eq (a + b) (b - 1)
  rw [show b - 1 + 1 = b by omega, show a + b - (b - 1) = a + 1 by omega] at h; linarith

private lemma fac_div_mul_choose_succ {m j a : ℕ} (ha : 1 ≤ a) :
    ((m.factorial / j.factorial * (a + j).choose j : ℕ) : ℝ) =
      ((m.factorial / j.factorial * (a - 1 + j).choose j : ℕ) : ℝ) / (a : ℝ) *
        ((a + j : ℕ) : ℝ) := by rw [Nat.cast_mul, Nat.cast_mul, choose_succ_left_div ha]; ring

/-- Rising factorial polynomial `∏ i ∈ Icc 1 d, (X + C (i : ℝ))`. -/
noncomputable def ascShift (d : ℕ) : ℝ[X] := ∏ i ∈ Finset.Icc 1 d, (X + C (i : ℝ))

theorem ascShift_def (d : ℕ) :
    ascShift d = ∏ i ∈ Finset.Icc 1 d, (X + C (i : ℝ)) := by simp only [ascShift]

@[simp]
theorem ascShift_zero : ascShift 0 = 1 := by simp [ascShift_def]

theorem ascShift_succ (d : ℕ) : ascShift (d + 1) = ascShift d * (X + C ((d + 1 : ℕ) : ℝ)) := by
  have hIcc : Finset.Icc 1 (d + 1) = insert (d + 1) (Finset.Icc 1 d) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [ascShift_def, ascShift_def, hIcc, Finset.prod_insert (by simp), mul_comm]

private lemma ascShift_pred_mul {d : ℕ} (hd : 1 ≤ d) :
    ascShift d = ascShift (d - 1) * (X + C (d : ℝ)) := by
  have h := ascShift_succ (d - 1); rwa [Nat.sub_add_cancel hd] at h

private lemma isPolyCoeffNonneg_ascShift (d : ℕ) : IsPolyCoeffNonneg (ascShift d) :=
  ascShift_def d ▸ isPolyCoeffNonneg_prod _ _ fun i _ ↦
    isPolyCoeffNonneg_add isPolyCoeffNonneg_X (isPolyCoeffNonneg_C (Nat.cast_nonneg i))

private lemma isPolyCoeffNonneg_mul_ascShift {p : ℝ[X]} (hp : IsPolyCoeffNonneg p) (d : ℕ) :
    IsPolyCoeffNonneg (p * ascShift d) := isPolyCoeffNonneg_mul hp (isPolyCoeffNonneg_ascShift d)

private lemma coeff_sum_C_mul_X_pow (N : ℕ) (f : ℕ → ℝ) (k : ℕ) :
    (∑ r ∈ Finset.range N, C (f r) * X ^ r).coeff k = if k < N then f k else 0 := by
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Finset.sum_ite_eq,
    Finset.mem_range]

private lemma ascShift_eq_sum_stirlingFirst (d : ℕ) :
    ascShift d =
      ∑ r ∈ Finset.range (d + 1), C (Nat.stirlingFirst (d + 1) (r + 1) : ℝ) * X ^ r := by
  induction d with
  | zero => simp [ascShift_zero, Nat.stirlingFirst_self]
  | succ d ih =>
      rw [ascShift_succ, ih]; ext m
      set P := ∑ r ∈ Finset.range (d + 1), C (Nat.stirlingFirst (d + 1) (r + 1) : ℝ) * X ^ r
      rw [mul_add, Polynomial.coeff_add, mul_comm P (C _), Polynomial.coeff_C_mul]
      cases m with
      | zero =>
          rw [mul_comm P X, Polynomial.coeff_X_mul_zero, zero_add]
          simp [P, Nat.stirlingFirst_succ_succ, Nat.stirlingFirst_succ_zero]
      | succ m =>
          rw [mul_comm P X, Polynomial.coeff_X_mul]; simp only [P, coeff_sum_C_mul_X_pow]
          by_cases hm : m < d
          · simp [show m + 1 < d + 1 by omega, show m < d + 1 by omega,
              show m + 1 < d + 2 by omega, Nat.stirlingFirst_succ_succ]; ring
          · by_cases hmd : m = d
            · subst hmd; simp [Nat.stirlingFirst_self]
            · simp [show ¬ (m < d + 1) by omega, show ¬ (m + 1 < d + 1) by omega,
                show ¬ (m + 1 < d + 2) by omega]

/-- Composed rising factorial polynomial `(ascShift d).comp (X - 1)`. -/
noncomputable def ascShiftComp (d : ℕ) : ℝ[X] := if d = 0 then 1 else X * ascShift (d - 1)

theorem ascShiftComp_def (d : ℕ) :
    ascShiftComp d = if d = 0 then 1 else X * ascShift (d - 1) := by simp only [ascShiftComp]

private lemma isPolyCoeffNonneg_ascShiftComp (d : ℕ) : IsPolyCoeffNonneg (ascShiftComp d) := by
  rw [ascShiftComp_def]; split_ifs
  · exact isPolyCoeffNonneg_one
  · exact isPolyCoeffNonneg_mul isPolyCoeffNonneg_X (isPolyCoeffNonneg_ascShift (d - 1))

private lemma isPolyCoeffNonneg_mul_ascShiftComp {p : ℝ[X]} (hp : IsPolyCoeffNonneg p) (d : ℕ) :
    IsPolyCoeffNonneg (p * ascShiftComp d) :=
  isPolyCoeffNonneg_mul hp (isPolyCoeffNonneg_ascShiftComp d)

theorem ascShift_comp_X_sub_one (d : ℕ) : (ascShift d).comp (X - 1) = ascShiftComp d := by
  rw [ascShiftComp_def]
  cases d with
  | zero => simp
  | succ d =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      induction d with
      | zero => simp [ascShift_succ]
      | succ d ih =>
          rw [ascShift_succ, Polynomial.mul_comp, ih, Polynomial.add_comp, Polynomial.X_comp,
            Polynomial.C_comp, mul_assoc, ascShift_succ]
          congr 1; push_cast; simp only [map_add, map_one]; ring

/-- Cleared uniform-2 polynomial `(n - 1)! * Matroid.unifEhrhartPoly 2 n`. -/
noncomputable def pU2 (n : ℕ) : ℝ[X] :=
  (∏ i ∈ Finset.Icc 1 (n - 1), (2 * X + C (i : ℝ))) - C (n : ℝ) * X * ascShift (n - 2)

theorem pU2_def (n : ℕ) : pU2 n = (∏ i ∈ Finset.Icc 1 (n - 1), (2 * X + C (i : ℝ))) -
    C (n : ℝ) * X * ascShift (n - 2) := by simp only [pU2]

/-- Exact cleared polynomial identity `(n - 1)! * unifEhrhartPoly 2 n = pU2 n` (`3 ≤ n`). -/
theorem factorial_mul_unifEhrhartPoly_two {n : ℕ} (hn : 3 ≤ n) :
    C (((n - 1).factorial : ℕ) : ℝ) * Matroid.unifEhrhartPoly 2 n = pU2 n := by
  ext m
  rw [Polynomial.coeff_C_mul, factorial_mul_coeff_unifEhrhartPoly_two hn m, pU2_def,
    Polynomial.coeff_sub]
  have hcomp :
      ∏ i ∈ Finset.Icc 1 (n - 1), (2 * X + C (i : ℝ)) = (ascShift (n - 1)).comp (2 * X) := by
    rw [ascShift_def, Polynomial.prod_comp]
    exact Finset.prod_congr rfl fun i _ ↦ by simp [Polynomial.add_comp, Polynomial.X_comp]
  have h1 : (∏ i ∈ Finset.Icc 1 (n - 1), (2 * X + C (i : ℝ))).coeff m =
      ((2 ^ m * Nat.stirlingFirst n (m + 1) : ℕ) : ℝ) := by
    rw [hcomp, ascShift_eq_sum_stirlingFirst (n - 1), show n - 1 + 1 = n by omega,
      Polynomial.sum_comp]
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      mul_pow, ← Polynomial.C_ofNat, ← map_pow, ← mul_assoc, ← map_mul, coeff_sum_C_mul_X_pow]
    split_ifs with hmn
    · push_cast; ring
    · rw [Nat.stirlingFirst_eq_zero_of_lt (by omega)]; simp
  have h2 : (C (n : ℝ) * X * ascShift (n - 2)).coeff m =
      ((n * Nat.stirlingFirst (n - 1) m : ℕ) : ℝ) := by
    rw [mul_assoc, Polynomial.coeff_C_mul]
    cases m with
    | zero =>
        rw [Polynomial.coeff_X_mul_zero, mul_zero]
        obtain ⟨d, hd⟩ : ∃ d, n - 1 = d + 1 := ⟨n - 2, by omega⟩
        rw [hd, Nat.stirlingFirst_succ_zero]; simp
    | succ m =>
        rw [Polynomial.coeff_X_mul, ascShift_eq_sum_stirlingFirst (n - 2),
          show n - 2 + 1 = n - 1 by omega, coeff_sum_C_mul_X_pow]
        split_ifs with hmn
        · push_cast; ring
        · rw [Nat.stirlingFirst_eq_zero_of_lt (by omega)]; simp
  rw [h1, h2]

/-- Cleared minimal matroid Ehrhart polynomial `(n - 1)! • minimalEhrhartPoly k n`. -/
noncomputable def pT (k n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range k,
    C (((k - 1).factorial / j.factorial * (n - k - 1 + j).choose j : ℕ) : ℝ) *
      ascShift (n - k) * ascShift j

theorem pT_def (k n : ℕ) : pT k n = ∑ j ∈ Finset.range k,
    C (((k - 1).factorial / j.factorial * (n - k - 1 + j).choose j : ℕ) : ℝ) *
      ascShift (n - k) * ascShift j := by simp only [pT]

/-- Exact cleared polynomial identity `((n - 1)! : ℝ) • minimalEhrhartPoly k n = pT k n`
for `2 ≤ k < n`. -/
theorem factorial_mul_minimalEhrhartPoly {k n : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    ((n - 1).factorial : ℝ) • minimalEhrhartPoly k n = pT k n := by
  rw [Polynomial.smul_eq_C_mul, minimalEhrhartPoly_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hk, hkn⟩ h), pT_def, binomPoly_def]
  simp_rw [mul_assoc, Finset.mul_sum]; symm
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < k := Finset.mem_range.mp hj
  rw [binomPoly_def]
  have hch : (((n - 1).choose (k - 1) : ℕ) : ℝ) * ((k - 1).factorial : ℝ) *
      ((n - k).factorial : ℝ) = ((n - 1).factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (by omega : k - 1 ≤ n - 1)
    rw [show n - 1 - (k - 1) = n - k by omega] at hnat; exact_mod_cast hnat
  have hdvd : (((k - 1).factorial / j.factorial : ℕ) : ℝ) * (j.factorial : ℝ) =
      ((k - 1).factorial : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel (Nat.factorial_dvd_factorial (by omega : j ≤ k - 1))
  have hscalar : (((k - 1).factorial / j.factorial * (n - k - 1 + j).choose j : ℕ) : ℝ) =
      ((n - 1).factorial : ℝ) * (((n - 1).choose (k - 1) : ℝ)⁻¹ *
        (((n - k).factorial : ℝ)⁻¹ * (((n - k + j - 1).choose j : ℝ) * (j.factorial : ℝ)⁻¹))) := by
    rw [show n - k + j - 1 = n - k - 1 + j by omega, Nat.cast_mul]
    field_simp [Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega : k - 1 ≤ n - 1)).ne',
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - k)),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)]
    rw [← hch, ← hdvd]; ring
  rw [← ascShift_def (n - k), ← ascShift_def j, hscalar]; simp only [map_mul]; ring

/-- Cleared shifted minimal matroid polynomial
`((n - 1)! : ℝ) • (minimalEhrhartPoly k n).comp (X - 1)`. -/
noncomputable def pTm1 (k n : ℕ) : ℝ[X] :=
  ∑ j ∈ Finset.range k,
    C (((k - 1).factorial / j.factorial * (n - k - 1 + j).choose j : ℕ) : ℝ) *
      ascShiftComp (n - k) * ascShiftComp j

theorem pTm1_def (k n : ℕ) : pTm1 k n = ∑ j ∈ Finset.range k,
    C (((k - 1).factorial / j.factorial * (n - k - 1 + j).choose j : ℕ) : ℝ) *
      ascShiftComp (n - k) * ascShiftComp j := by simp only [pTm1]

/-- Exact cleared polynomial identity
`((n - 1)! : ℝ) • (minimalEhrhartPoly k n).comp (X - 1) = pTm1 k n` for `2 ≤ k < n`. -/
theorem factorial_mul_minimalEhrhartPoly_comp {k n : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    ((n - 1).factorial : ℝ) • (minimalEhrhartPoly k n).comp (X - 1) = pTm1 k n := by
  have h := congrArg (fun p : ℝ[X] ↦ p.comp (X - 1)) (factorial_mul_minimalEhrhartPoly hk hkn)
  rw [Polynomial.smul_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp,
    ← Polynomial.smul_eq_C_mul] at h
  rw [h, pT_def, pTm1_def, Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.C_comp,
    ascShift_comp_X_sub_one, ascShift_comp_X_sub_one]

/-- Coefficient nonnegativity of `(minimalEhrhartPoly k n).comp (X - 1)` for `2 ≤ k < n`. -/
theorem isPolyCoeffNonneg_minimalEhrhartPoly_comp {k n : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    IsPolyCoeffNonneg ((minimalEhrhartPoly k n).comp (X - 1)) := by
  have hnn : IsPolyCoeffNonneg (pTm1 k n) := by
    rw [pTm1_def]
    refine isPolyCoeffNonneg_sum _ _ fun j _ ↦ isPolyCoeffNonneg_mul_ascShiftComp
      (isPolyCoeffNonneg_mul_ascShiftComp (isPolyCoeffNonneg_C (Nat.cast_nonneg _)) (n - k)) j
  rw [← factorial_mul_minimalEhrhartPoly_comp hk hkn, Polynomial.smul_eq_C_mul] at hnn
  exact isPolyCoeffNonneg_of_C_mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) hnn

/-- Coefficient-wise upper bound `i(Sp_{k,n}, t) ≤ i(U_{k,n}, t)` (`2 ≤ k`, `k + 2 ≤ n`). -/
theorem coeff_sparsePavingSchubert_le_unif {k n : ℕ} (hk : 2 ≤ k) (hkn : k + 2 ≤ n) (m : ℕ) :
    (schubertMatroidEhrhartPoly (spSet k n)).coeff m ≤ (Matroid.unifEhrhartPoly k n).coeff m := by
  rw [schubertMatroidEhrhartPoly_spSet hk hkn, Polynomial.coeff_sub]
  linarith [isPolyCoeffNonneg_iff.mp
    (isPolyCoeffNonneg_minimalEhrhartPoly_comp hk (n := n) (by omega)) m]

end PolynomialSetupAndUpperBound

/-! ### 4. Difference Polynomials, Algebraic Lemmas, and the Lower Bound -/

section DifferencePolynomialsAndLowerBound

private lemma prod_Icc_two_X_succ {d : ℕ} (hd : 1 ≤ d) :
    ∏ i ∈ Finset.Icc 1 d, (2 * X + C (i : ℝ)) =
      (∏ i ∈ Finset.Icc 1 (d - 1), (2 * X + C (i : ℝ))) * (2 * X + C (d : ℝ)) := by
  have hIcc : Finset.Icc 1 d = insert d (Finset.Icc 1 (d - 1)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), mul_comm]

/-- Cleared difference polynomial `pU2 n - pTm1 k n - pT k n`. -/
noncomputable def fDiff (k n : ℕ) : ℝ[X] := pU2 n - pTm1 k n - pT k n

theorem fDiff_def (k n : ℕ) : fDiff k n = pU2 n - pTm1 k n - pT k n := by simp only [fDiff]

/-- Auxiliary extra polynomial
`∏ i ∈ Icc 1 (n - 2), (2 * X + i) - (n - 2) * X * ascShift (n - 3)`. -/
noncomputable def pU2Extra (n : ℕ) : ℝ[X] :=
  (∏ i ∈ Finset.Icc 1 (n - 2), (2 * X + C (i : ℝ))) - C ((n - 2 : ℕ) : ℝ) * X * ascShift (n - 3)

theorem pU2Extra_def (n : ℕ) : pU2Extra n = (∏ i ∈ Finset.Icc 1 (n - 2), (2 * X + C (i : ℝ))) -
    C ((n - 2 : ℕ) : ℝ) * X * ascShift (n - 3) := by simp only [pU2Extra]

/-- Positive-coefficient polynomial `qPos k n` representing the `H` remainder divided by
`ascShift (n - k - 1)`. -/
noncomputable def qPos (k n : ℕ) : ℝ[X] :=
  C (((n - 2).choose (k - 1) : ℕ) : ℝ) * ascShift (k - 1) +
    ∑ r ∈ Finset.Ico 1 (k - 1),
      C ((((k - 1).factorial / r.factorial) * (k - 1 - r) *
        (n - k + r - 2).choose (r - 1) : ℕ) : ℝ) * X * ascShift (r - 1)

theorem qPos_def (k n : ℕ) : qPos k n = C (((n - 2).choose (k - 1) : ℕ) : ℝ) * ascShift (k - 1) +
    ∑ r ∈ Finset.Ico 1 (k - 1),
      C ((((k - 1).factorial / r.factorial) * (k - 1 - r) *
        (n - k + r - 2).choose (r - 1) : ℕ) : ℝ) * X * ascShift (r - 1) := by simp only [qPos]

/-- Auxiliary difference polynomial `pU2Extra n - ascShift (n - k - 1) * qPos k n`. -/
noncomputable def gDiff (k n : ℕ) : ℝ[X] := pU2Extra n - ascShift (n - k - 1) * qPos k n

theorem gDiff_def (k n : ℕ) :
    gDiff k n = pU2Extra n - ascShift (n - k - 1) * qPos k n := by simp only [gDiff]

/-- Diagonal quotient polynomial satisfying `pU2Extra (2 * k) = ascShift (k - 1) * p2 k`. -/
noncomputable def p2 (k : ℕ) : ℝ[X] :=
  C (2 ^ (k - 1) : ℝ) * (∏ r ∈ Finset.Icc 1 (k - 1), (2 * X + C (2 * (r : ℝ) - 1))) -
    C ((2 * k - 2 : ℕ) : ℝ) * X * (∏ r ∈ Finset.Ico k (2 * k - 2), (X + C (r : ℝ)))

theorem p2_def (k : ℕ) :
    p2 k = C (2 ^ (k - 1) : ℝ) * (∏ r ∈ Finset.Icc 1 (k - 1), (2 * X + C (2 * (r : ℝ) - 1))) -
      C ((2 * k - 2 : ℕ) : ℝ) * X * (∏ r ∈ Finset.Ico k (2 * k - 2), (X + C (r : ℝ))) := by
  simp only [p2]

/-- Telescoping identity expressing `qPos k n` in the `ascShift j` basis (`2 ≤ k`, `k + 2 ≤ n`). -/
theorem qPos_eq_sum_ascShift {k n : ℕ} (hk : 2 ≤ k) (hkn : k + 2 ≤ n) : qPos k n =
      ∑ j ∈ Finset.range k,
        C ((((k - 1).factorial / j.factorial * (n - k - 2 + j).choose j : ℕ) : ℝ) *
          ((j : ℝ) - k + 2 + (j : ℝ) / ((n - k - 1 : ℕ) : ℝ))) * ascShift j := by
  let s : ℕ := n - k - 1
  have hs1 : 1 ≤ s := by dsimp [s]; omega
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let B : ℕ → ℝ := fun r ↦ if 1 ≤ r ∧ r < k - 1 then
    ((((k - 1).factorial / r.factorial) * (k - 1 - r) *
      (n - k + r - 2).choose (r - 1) : ℕ) : ℝ) else 0
  have hsum_eq :
      ∑ r ∈ Finset.Ico 1 (k - 1),
          C ((((k - 1).factorial / r.factorial) * (k - 1 - r) *
            (n - k + r - 2).choose (r - 1) : ℕ) : ℝ) * X * ascShift (r - 1) =
        ∑ r ∈ Finset.Ico 1 (k - 1), C (B r) * ascShift r -
          ∑ r ∈ Finset.Ico 1 (k - 1), C ((r : ℝ) * B r) * ascShift (r - 1) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    obtain ⟨hr1, hr2⟩ := Finset.mem_Ico.mp hr
    have hB : B r = ((((k - 1).factorial / r.factorial) * (k - 1 - r) *
        (n - k + r - 2).choose (r - 1) : ℕ) : ℝ) := ite_eq_left_iff.mpr fun h ↦ absurd ⟨hr1, hr2⟩ h
    have hasc : X * ascShift (r - 1) = ascShift r - C (r : ℝ) * ascShift (r - 1) := by
      rw [ascShift_pred_mul hr1]; ring
    rw [hB, mul_assoc, hasc, map_mul]; ring
  have hfirst : ∑ r ∈ Finset.Ico 1 (k - 1), C (B r) * ascShift r =
      ∑ j ∈ Finset.range (k - 1), C (B j) * ascShift j := by
    rw [show Finset.range (k - 1) = insert 0 (Finset.Ico 1 (k - 1)) by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp), show B 0 = 0 from by simp [B], map_zero, zero_mul, zero_add]
  have hsecond : ∑ r ∈ Finset.Ico 1 (k - 1), C ((r : ℝ) * B r) * ascShift (r - 1) =
      ∑ j ∈ Finset.range (k - 1), C (((j + 1 : ℕ) : ℝ) * B (j + 1)) * ascShift j := by
    have hbij : ∑ r ∈ Finset.Ico 1 (k - 1), C ((r : ℝ) * B r) * ascShift (r - 1) =
        ∑ j ∈ Finset.range (k - 2), C (((j + 1 : ℕ) : ℝ) * B (j + 1)) * ascShift j :=
      Finset.sum_bij (s := Finset.Ico 1 (k - 1)) (t := Finset.range (k - 2)) (fun r _ ↦ r - 1)
        (fun r hr ↦ Finset.mem_range.mpr (by rw [Finset.mem_Ico] at hr; omega))
        (fun _ hr₁ _ hr₂ h ↦ by rw [Finset.mem_Ico] at hr₁ hr₂; omega)
        (fun j hj ↦ ⟨j + 1, Finset.mem_Ico.mpr ⟨by omega, by rw [Finset.mem_range] at hj; omega⟩,
          by omega⟩) (fun r hr ↦ by rw [Finset.mem_Ico] at hr; rw [show r - 1 + 1 = r by omega])
    rw [hbij]; refine Finset.sum_subset (Finset.range_mono (by omega)) fun j hj1 hj2 ↦ ?_
    rw [Finset.mem_range] at hj1 hj2; simp [B, show ¬ (j + 1 < k - 1) by omega]
  have htop : C (((n - 2).choose (k - 1) : ℕ) : ℝ) * ascShift (k - 1) =
      C ((((k - 1).factorial / (k - 1).factorial * (n - k - 2 + (k - 1)).choose (k - 1) : ℕ) : ℝ) *
        (((k - 1 : ℕ) : ℝ) - k + 2 + ((k - 1 : ℕ) : ℝ) / (s : ℝ))) * ascShift (k - 1) := by
    congr 2
    rw [Nat.div_self (Nat.factorial_pos _), one_mul, show n - k - 2 + (k - 1) = n - 3 by omega]
    have hch := choose_succ_left_div (a := s) (b := k - 1) hs1
    rw [show s + (k - 1) = n - 2 by dsimp [s]; omega,
      show s - 1 + (k - 1) = n - 3 by dsimp [s]; omega] at hch
    rw [hch, mul_comm _ (((n - 3).choose (k - 1) : ℕ) : ℝ)]; congr 1
    field_simp [hs_ne]; dsimp only [s]; push_cast [Nat.cast_sub (by omega : 2 ≤ n),
      Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 1 ≤ n - k),
      Nat.cast_sub (by omega : k ≤ n)]; ring
  have hrng : Finset.range k = insert (k - 1) (Finset.range (k - 1)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert]; omega
  rw [qPos_def, hsum_eq, hfirst, hsecond, ← Finset.sum_sub_distrib, hrng,
    Finset.sum_insert (by simp), htop]
  congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_lt : j < k - 1 := Finset.mem_range.mp hj
  rw [← sub_mul, ← map_sub]; congr 2
  by_cases hj0 : j = 0
  · subst hj0; rw [show B 0 = 0 from ite_eq_right_iff.mpr fun h ↦ by omega, zero_sub]
    by_cases hk2 : k = 2
    · subst hk2; simp [B]
    · have hB1 : B 1 = (((k - 1).factorial * (k - 2) : ℕ) : ℝ) := by
        dsimp only [B]; rw [ite_eq_left_iff.mpr fun h ↦ by omega]
        simp [show k - 1 - 1 = k - 2 by omega]
      rw [Nat.cast_zero, Nat.cast_one, one_mul, hB1, Nat.factorial_zero, Nat.div_one,
        Nat.choose_zero_right, mul_one, zero_div, zero_sub]
      push_cast [Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub (by omega : 1 ≤ k)]; ring
  · have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
    have hBj : B j = ((((k - 1).factorial / j.factorial) * (k - 1 - j) *
        (n - k + j - 2).choose (j - 1) : ℕ) : ℝ) := ite_eq_left_iff.mpr fun h ↦ by omega
    have hch1 : (j : ℝ) * ((n - k - 2 + j).choose j : ℝ) =
        (s : ℝ) * ((n - k - 2 + j).choose (j - 1) : ℝ) := by
      have h := choose_mul_right_eq (a := n - k - 2) hj1
      rw [show n - k - 2 + 1 = s by dsimp [s]; omega] at h; exact_mod_cast h
    have hBj_s : (s : ℝ) * B j = ((k - 1).factorial / j.factorial : ℕ) *
        ((k - 1 - j : ℕ) : ℝ) * (j : ℝ) * ((n - k - 2 + j).choose j : ℝ) := by
      rw [hBj, show n - k + j - 2 = n - k - 2 + j by omega]; push_cast
      linear_combination -((((k - 1).factorial / j.factorial : ℕ) : ℝ) *
        ((k - 1 - j : ℕ) : ℝ)) * hch1
    apply mul_right_cancel₀ hs_ne; rw [mul_comm _ (s : ℝ), mul_sub]
    by_cases hj_top : j + 1 < k - 1
    · have hBj1 : B (j + 1) = ((((k - 1).factorial / (j + 1).factorial) * (k - 2 - j) *
          (n - k - 1 + j).choose j : ℕ) : ℝ) := by
        dsimp only [B]; rw [ite_eq_left_iff.mpr fun h ↦ by omega, Nat.add_sub_cancel,
          show k - 1 - (j + 1) = k - 2 - j by omega,
          show n - k + (j + 1) - 2 = n - k - 1 + j by omega]
      have hfac : ((j + 1 : ℕ) : ℝ) * ((k - 1).factorial / (j + 1).factorial : ℕ) =
          ((k - 1).factorial / j.factorial : ℕ) := by
        exact_mod_cast factorial_div_succ (by omega : j + 1 ≤ k - 1)
      have hch2 : (s : ℝ) * ((n - k - 1 + j).choose j : ℝ) =
          ((s + j : ℕ) : ℝ) * ((n - k - 2 + j).choose j : ℝ) := by
        have h := choose_succ_left_mul (a := s) (b := j) hs1
        rw [show s - 1 + j = n - k - 2 + j by dsimp [s]; omega] at h; exact_mod_cast h
      have hB1_s : (s : ℝ) * (((j + 1 : ℕ) : ℝ) * B (j + 1)) =
          ((k - 1).factorial / j.factorial : ℕ) * ((k - 2 - j : ℕ) : ℝ) *
            ((s + j : ℕ) : ℝ) * ((n - k - 2 + j).choose j : ℝ) := by
        rw [hBj1]; simp only [Nat.cast_mul]
        linear_combination (s : ℝ) * ((k - 2 - j : ℕ) : ℝ) *
            ((n - k - 1 + j).choose j : ℝ) * hfac +
          ((k - 1).factorial / j.factorial : ℕ) * ((k - 2 - j : ℕ) : ℝ) * hch2
      rw [hBj_s, hB1_s]; dsimp only [s]; push_cast [Nat.cast_sub (by omega : j ≤ k - 1),
        Nat.cast_sub (by omega : j ≤ k - 2), Nat.cast_sub (by omega : 2 ≤ k),
        Nat.cast_sub (by omega : 1 ≤ k)]
      field_simp [show ((n - k - 1 : ℕ) : ℝ) ≠ 0 from hs_ne]; ring
    · have hB0 : B (j + 1) = 0 := ite_eq_right_iff.mpr fun h ↦ by omega
      have hj_eq : j = k - 2 := by omega
      rw [hB0, mul_zero, mul_zero, sub_zero, hBj_s, hj_eq, show k - 1 - (k - 2) = 1 by omega]
      dsimp only [s]; push_cast [Nat.cast_sub (by omega : 2 ≤ k)]
      field_simp [show ((n - k - 1 : ℕ) : ℝ) ≠ 0 from hs_ne]; ring

/-- Inductive step for `fDiff` (`2 ≤ k`, `2 * k ≤ n`):
`fDiff k n - (2 * X + (n - 2)) * fDiff k (n - 1) - gDiff k n` has nonnegative coefficients. -/
theorem isPolyCoeffNonneg_fDiff_step {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) :
    IsPolyCoeffNonneg
      (fDiff k n - (2 * X + C ((n - 2 : ℕ) : ℝ)) * fDiff k (n - 1) - gDiff k n) := by
  let lin : ℝ[X] := 2 * X + C ((n - 2 : ℕ) : ℝ)
  let s : ℕ := n - k - 1
  have hs1 : 1 ≤ s := by dsimp [s]; omega
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hU : pU2 n - lin * pU2 (n - 1) - pU2Extra n =
      C ((n - 2 : ℕ) : ℝ) * X ^ 2 * ascShift (n - 3) := by
    rw [pU2_def n, pU2_def (n - 1), pU2Extra_def n, prod_Icc_two_X_succ (by omega : 1 ≤ n - 1),
      ascShift_pred_mul (by omega : 1 ≤ n - 2), show n - 1 - 1 = n - 2 by omega,
      show n - 1 - 2 = n - 3 by omega, show n - 2 - 1 = n - 3 by omega]
    dsimp only [lin]; push_cast [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ n)]
    simp only [map_sub, map_one, Polynomial.C_ofNat]; ring
  have hTm1 : lin * pTm1 k (n - 1) - pTm1 k n = ∑ j ∈ Finset.range k,
      C ((((k - 1).factorial / j.factorial * (n - k - 2 + j).choose j : ℕ) : ℝ) / (s : ℝ)) *
        (C ((n - k - 1 - j : ℕ) : ℝ) * X + C (((n - k - 1) * (k - 1 - j) : ℕ) : ℝ)) *
        X * ascShift (n - k - 2) * ascShiftComp j := by
    rw [pTm1_def k (n - 1), pTm1_def k n, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < k := Finset.mem_range.mp hj
    have hasc1 : ascShiftComp (n - 1 - k) = X * ascShift (n - k - 2) := by
      rw [ascShiftComp_def, ite_eq_right_iff.mpr fun h ↦ by omega,
        show n - 1 - k - 1 = n - k - 2 by omega]
    have hasc2 : ascShiftComp (n - k) =
        X * ascShift (n - k - 2) * (X + C ((n - k - 1 : ℕ) : ℝ)) := by
      rw [ascShiftComp_def, ite_eq_right_iff.mpr fun h ↦ by omega,
        ascShift_pred_mul (by omega : 1 ≤ n - k - 1), show n - k - 1 - 1 = n - k - 2 by omega]; ring
    let F : ℝ := (((k - 1).factorial / j.factorial * (n - k - 2 + j).choose j : ℕ) : ℝ)
    have hCF : C F = C (F / (s : ℝ)) * C (s : ℝ) := by rw [← map_mul, div_mul_cancel₀ F hs_ne]
    have hCF1 : C (((k - 1).factorial / j.factorial * (n - k - 1 + j).choose j : ℕ) : ℝ) =
        C (F / (s : ℝ)) * C ((n - k - 1 + j : ℕ) : ℝ) := by
      have h := fac_div_mul_choose_succ (m := k - 1) (j := j) hs1
      rw [show s - 1 + j = n - k - 2 + j by dsimp [s]; omega] at h; rw [← map_mul, h]
    rw [show n - 1 - k - 1 + j = n - k - 2 + j by omega, hasc1, hasc2]
    change lin * (C F * (X * ascShift (n - k - 2)) * ascShiftComp j) -
        C (((k - 1).factorial / j.factorial * (n - k - 1 + j).choose j : ℕ) : ℝ) *
          (X * ascShift (n - k - 2) * (X + C ((n - k - 1 : ℕ) : ℝ))) * ascShiftComp j =
      C (F / (s : ℝ)) * (C ((n - k - 1 - j : ℕ) : ℝ) * X +
        C (((n - k - 1) * (k - 1 - j) : ℕ) : ℝ)) * X * ascShift (n - k - 2) * ascShiftComp j
    rw [hCF, hCF1]; dsimp only [lin, s]
    push_cast [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : j ≤ n - k - 1),
      Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_sub (by omega : k ≤ n),
      Nat.cast_sub (by omega : j ≤ k - 1), Nat.cast_sub (by omega : 1 ≤ k)]
    simp only [map_add, map_sub, map_mul, map_one, Polynomial.C_ofNat]; ring
  have hTH : lin * pT k (n - 1) - pT k n + ascShift (n - k - 1) * qPos k n =
      ∑ j ∈ Finset.range k,
        C ((((k - 1).factorial / j.factorial * (n - k - 2 + j).choose j : ℕ) : ℝ) /
          (s : ℝ) * ((n - k - 1 - j : ℕ) : ℝ)) * X * ascShift (n - k - 1) * ascShift j := by
    rw [pT_def k (n - 1), pT_def k n, qPos_eq_sum_ascShift hk (by omega),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < k := Finset.mem_range.mp hj
    let F : ℝ := (((k - 1).factorial / j.factorial * (n - k - 2 + j).choose j : ℕ) : ℝ)
    have hCF : C F = C (F / (s : ℝ)) * C (s : ℝ) := by rw [← map_mul, div_mul_cancel₀ F hs_ne]
    have hCF1 : C (((k - 1).factorial / j.factorial * (n - k - 1 + j).choose j : ℕ) : ℝ) =
        C (F / (s : ℝ)) * C ((n - k - 1 + j : ℕ) : ℝ) := by
      have h := fac_div_mul_choose_succ (m := k - 1) (j := j) hs1
      rw [show s - 1 + j = n - k - 2 + j by dsimp [s]; omega] at h; rw [← map_mul, h]
    have hCFq : C (F * ((j : ℝ) - k + 2 + (j : ℝ) / (s : ℝ))) =
        C (F / (s : ℝ)) * C (((j : ℝ) - k + 2) * (s : ℝ) + (j : ℝ)) := by
      rw [← map_mul]; congr 1; field_simp [hs_ne]
    have hCFrhs : C (F / (s : ℝ) * ((n - k - 1 - j : ℕ) : ℝ)) =
        C (F / (s : ℝ)) * C ((n - k - 1 - j : ℕ) : ℝ) := map_mul _ _ _
    rw [show n - 1 - k = n - k - 1 by omega, show n - k - 1 - 1 + j = n - k - 2 + j by omega,
      ascShift_pred_mul (by omega : 1 ≤ n - k)]
    change lin * (C F * ascShift (n - k - 1) * ascShift j) -
        C (((k - 1).factorial / j.factorial * (n - k - 1 + j).choose j : ℕ) : ℝ) *
          (ascShift (n - k - 1) * (X + C ((n - k : ℕ) : ℝ))) * ascShift j +
        ascShift (n - k - 1) * (C (F * ((j : ℝ) - k + 2 + (j : ℝ) / (s : ℝ))) * ascShift j) =
      C (F / (s : ℝ) * ((n - k - 1 - j : ℕ) : ℝ)) * X * ascShift (n - k - 1) * ascShift j
    rw [hCF, hCF1, hCFq, hCFrhs]; dsimp only [lin, s]
    push_cast [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : j ≤ n - k - 1),
      Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_sub (by omega : k ≤ n)]
    simp only [map_add, map_sub, map_mul, map_one, Polynomial.C_ofNat]; ring
  rw [show fDiff k n - lin * fDiff k (n - 1) - gDiff k n =
    (pU2 n - lin * pU2 (n - 1) - pU2Extra n) + (lin * pTm1 k (n - 1) - pTm1 k n) +
      (lin * pT k (n - 1) - pT k n + ascShift (n - k - 1) * qPos k n) by
    rw [fDiff_def k n, fDiff_def k (n - 1), gDiff_def k n]; ring, hU, hTm1, hTH]
  refine isPolyCoeffNonneg_add (isPolyCoeffNonneg_add (isPolyCoeffNonneg_mul_ascShift
      (isPolyCoeffNonneg_mul_X_sq (isPolyCoeffNonneg_C (by positivity))) _)
    (isPolyCoeffNonneg_sum _ _ fun j _ ↦ isPolyCoeffNonneg_mul_ascShiftComp
      (isPolyCoeffNonneg_mul_ascShift (isPolyCoeffNonneg_mul_X (isPolyCoeffNonneg_mul
        (isPolyCoeffNonneg_C (by positivity))
        (isPolyCoeffNonneg_lin (by positivity) (by positivity)))) _) _))
    (isPolyCoeffNonneg_sum _ _ fun j _ ↦ isPolyCoeffNonneg_mul_ascShift
      (isPolyCoeffNonneg_mul_ascShift (isPolyCoeffNonneg_mul_X
        (isPolyCoeffNonneg_C (by positivity))) _) _)

/-- Inductive step for `gDiff` (`2 ≤ k`, `2 * k + 1 ≤ n`):
`gDiff k n - (2 * X + (n - 2)) * gDiff k (n - 1)` has nonnegative coefficients. -/
theorem isPolyCoeffNonneg_gDiff_step {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k + 1 ≤ n) :
    IsPolyCoeffNonneg (gDiff k n - (2 * X + C ((n - 2 : ℕ) : ℝ)) * gDiff k (n - 1)) := by
  let lin : ℝ[X] := 2 * X + C ((n - 2 : ℕ) : ℝ)
  let s : ℕ := n - k - 1
  have hs1 : 1 ≤ s := by dsimp [s]; omega
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hU : pU2Extra n - lin * pU2Extra (n - 1) =
      C ((n - 4 : ℕ) : ℝ) * X ^ 2 * ascShift (n - 4) := by
    rw [pU2Extra_def n, pU2Extra_def (n - 1), prod_Icc_two_X_succ (by omega : 1 ≤ n - 2),
      ascShift_pred_mul (by omega : 1 ≤ n - 3), show n - 1 - 2 = n - 3 by omega,
      show n - 1 - 3 = n - 4 by omega, show n - 2 - 1 = n - 3 by omega,
      show n - 3 - 1 = n - 4 by omega]
    dsimp only [lin]; push_cast [Nat.cast_sub (by omega : 4 ≤ n),
      Nat.cast_sub (by omega : 3 ≤ n), Nat.cast_sub (by omega : 2 ≤ n)]
    simp only [map_sub, Polynomial.C_ofNat]; ring
  have hQ : lin * qPos k (n - 1) - (X + C ((n - k - 1 : ℕ) : ℝ)) * qPos k n =
      C ((((n - 3).choose (k - 1) : ℕ) : ℝ) / (s : ℝ) * ((n - 2 * k : ℕ) : ℝ)) * X *
        ascShift (k - 1) +
      ∑ r ∈ Finset.Ico 1 (k - 1),
        C ((((k - 1).factorial / r.factorial * (k - 1 - r) *
          (n - k + r - 3).choose (r - 1) : ℕ) : ℝ) / (s : ℝ)) *
          (C ((n - k - r : ℕ) : ℝ) * X + C (((k - r) * s : ℕ) : ℝ)) * X * ascShift (r - 1) := by
    have hlead :
        lin * (C (((n - 1 - 2).choose (k - 1) : ℕ) : ℝ) * ascShift (k - 1)) -
          (X + C ((n - k - 1 : ℕ) : ℝ)) *
            (C (((n - 2).choose (k - 1) : ℕ) : ℝ) * ascShift (k - 1)) =
          C ((((n - 3).choose (k - 1) : ℕ) : ℝ) / (s : ℝ) * ((n - 2 * k : ℕ) : ℝ)) * X *
            ascShift (k - 1) := by
      let F0 : ℝ := ((n - 3).choose (k - 1) : ℝ)
      have hCF0 : C F0 = C (F0 / (s : ℝ)) * C (s : ℝ) := by
        rw [← map_mul, div_mul_cancel₀ F0 hs_ne]
      have hCF0' : C (((n - 2).choose (k - 1) : ℕ) : ℝ) =
          C (F0 / (s : ℝ)) * C ((n - 2 : ℕ) : ℝ) := by
        have hch := choose_succ_left_div (a := s) (b := k - 1) hs1
        rw [show s + (k - 1) = n - 2 by dsimp [s]; omega,
          show s - 1 + (k - 1) = n - 3 by dsimp [s]; omega] at hch
        rw [← map_mul]; congr 1; dsimp only [F0]; rw [hch]; ring
      have hCF0rhs : C (F0 / (s : ℝ) * ((n - 2 * k : ℕ) : ℝ)) =
          C (F0 / (s : ℝ)) * C ((n - 2 * k : ℕ) : ℝ) := map_mul _ _ _
      rw [show n - 1 - 2 = n - 3 by omega]
      change lin * (C F0 * ascShift (k - 1)) - _ =
        C (F0 / (s : ℝ) * ((n - 2 * k : ℕ) : ℝ)) * X * ascShift (k - 1)
      rw [hCF0, hCF0', hCF0rhs]; dsimp only [lin, s]
      push_cast [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ n - k),
        Nat.cast_sub (by omega : k ≤ n), Nat.cast_sub (by omega : 2 * k ≤ n)]
      simp only [map_sub, map_mul, map_one, Polynomial.C_ofNat]; ring
    have hsum :
        (∑ r ∈ Finset.Ico 1 (k - 1),
          lin * (C ((((k - 1).factorial / r.factorial) * (k - 1 - r) *
            (n - 1 - k + r - 2).choose (r - 1) : ℕ) : ℝ) * X * ascShift (r - 1))) -
        (∑ r ∈ Finset.Ico 1 (k - 1),
          (X + C ((n - k - 1 : ℕ) : ℝ)) * (C ((((k - 1).factorial / r.factorial) * (k - 1 - r) *
            (n - k + r - 2).choose (r - 1) : ℕ) : ℝ) * X * ascShift (r - 1))) =
        ∑ r ∈ Finset.Ico 1 (k - 1),
          C ((((k - 1).factorial / r.factorial * (k - 1 - r) *
            (n - k + r - 3).choose (r - 1) : ℕ) : ℝ) / (s : ℝ)) *
            (C ((n - k - r : ℕ) : ℝ) * X + C (((k - r) * s : ℕ) : ℝ)) * X * ascShift (r - 1) := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      obtain ⟨hr1, _⟩ := Finset.mem_Ico.mp hr
      let Fr : ℝ := ((((k - 1).factorial / r.factorial) * (k - 1 - r) *
        (n - k + r - 3).choose (r - 1) : ℕ) : ℝ)
      have hFr_s : C Fr = C (Fr / (s : ℝ)) * C (s : ℝ) := by
        rw [← map_mul, div_mul_cancel₀ Fr hs_ne]
      have hFr1 : C ((((k - 1).factorial / r.factorial) * (k - 1 - r) *
          (n - k + r - 2).choose (r - 1) : ℕ) : ℝ) =
          C (Fr / (s : ℝ)) * C ((n - k + r - 2 : ℕ) : ℝ) := by
        have hch := choose_succ_left_div (a := s) (b := r - 1) hs1
        rw [show s + (r - 1) = n - k + r - 2 by dsimp [s]; omega,
          show s - 1 + (r - 1) = n - k + r - 3 by dsimp [s]; omega] at hch
        rw [← map_mul]; congr 1; dsimp only [Fr]; simp only [Nat.cast_mul]; rw [hch]; ring
      have hFr_rhs : C ((((k - 1).factorial / r.factorial * (k - 1 - r) *
          (n - k + r - 3).choose (r - 1) : ℕ) : ℝ) / (s : ℝ)) = C (Fr / (s : ℝ)) := rfl
      rw [show n - 1 - k + r - 2 = n - k + r - 3 by omega, hFr_s, hFr1, hFr_rhs]
      dsimp only [lin, s]
      push_cast [Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_sub (by omega : 1 ≤ n - k),
        Nat.cast_sub (by omega : k ≤ n), Nat.cast_sub (by omega : 2 ≤ n - k + r),
        Nat.cast_sub (by omega : r ≤ n - k), Nat.cast_sub (by omega : r ≤ k)]
      simp only [map_add, map_sub, map_mul, map_one, Polynomial.C_ofNat]; ring
    rw [qPos_def k (n - 1), qPos_def k n, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
    linear_combination hlead + hsum
  rw [show gDiff k n - lin * gDiff k (n - 1) =
    (pU2Extra n - lin * pU2Extra (n - 1)) + ascShift (n - k - 2) *
      (lin * qPos k (n - 1) - (X + C ((n - k - 1 : ℕ) : ℝ)) * qPos k n) by
    rw [gDiff_def k n, gDiff_def k (n - 1), show n - 1 - k - 1 = n - k - 2 by omega,
      ascShift_pred_mul (by omega : 1 ≤ n - k - 1), show n - k - 1 - 1 = n - k - 2 by omega]; ring,
    hU, hQ]
  refine isPolyCoeffNonneg_add (isPolyCoeffNonneg_mul_ascShift
      (isPolyCoeffNonneg_mul_X_sq (isPolyCoeffNonneg_C (by positivity))) _)
    (isPolyCoeffNonneg_mul (isPolyCoeffNonneg_ascShift _) (isPolyCoeffNonneg_add
      (isPolyCoeffNonneg_mul_ascShift (isPolyCoeffNonneg_mul_X
        (isPolyCoeffNonneg_C (by positivity))) _)
      (isPolyCoeffNonneg_sum _ _ fun r _ ↦ isPolyCoeffNonneg_mul_ascShift (isPolyCoeffNonneg_mul_X
        (isPolyCoeffNonneg_mul (isPolyCoeffNonneg_C (by positivity))
          (isPolyCoeffNonneg_lin (by positivity) (by positivity)))) _)))

private lemma prod_Icc_two_mul_eq (m : ℕ) :
    ∏ i ∈ Finset.Icc 1 (2 * m), (2 * X + C (i : ℝ)) =
      C (2 ^ m : ℝ) * ascShift m * ∏ r ∈ Finset.Icc 1 m, (2 * X + C (2 * (r : ℝ) - 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      have h1 : Finset.Icc 1 (2 * (m + 1)) =
          insert (2 * m + 2) (insert (2 * m + 1) (Finset.Icc 1 (2 * m))) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have h2 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.prod_insert (by simp), Finset.prod_insert (by simp), ih, h2,
        Finset.prod_insert (by simp), ascShift_succ, pow_succ]
      push_cast; simp only [map_add, map_sub, map_mul, map_one, Polynomial.C_ofNat]; ring

private lemma gDiff_diag_eq {k : ℕ} (hk : 2 ≤ k) :
    gDiff k (2 * k) = ascShift (k - 1) * (p2 k - qPos k (2 * k)) := by
  rw [gDiff_def, pU2Extra_def, show 2 * k - 2 = 2 * (k - 1) by omega, prod_Icc_two_mul_eq,
    show 2 * k - k - 1 = k - 1 by omega]
  have hsplit : Finset.Icc 1 (2 * k - 3) = Finset.Icc 1 (k - 1) ∪ Finset.Ico k (2 * k - 2) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]; omega
  have hdisj : Disjoint (Finset.Icc 1 (k - 1)) (Finset.Ico k (2 * k - 2)) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      simp only [Finset.mem_Icc, Finset.mem_Ico] at h1 h2; omega
  rw [ascShift_def (2 * k - 3), hsplit, Finset.prod_union hdisj, ← ascShift_def (k - 1),
    p2_def, show 2 * (k - 1) = 2 * k - 2 by omega]; ring

private lemma isPolyCoeffNonneg_p2_step {k : ℕ} (hk : 2 ≤ k) :
    IsPolyCoeffNonneg (p2 (k + 1) - (4 * X + C ((4 * k - 2 : ℕ) : ℝ)) * p2 k) := by
  let lin : ℝ[X] := 4 * X + C ((4 * k - 2 : ℕ) : ℝ)
  have hlin_eq : lin = C 2 * (2 * X + C (2 * (k : ℝ) - 1)) := by
    dsimp [lin]; rw [Nat.cast_sub (by omega : 2 ≤ 4 * k)]; push_cast
    simp only [map_sub, map_mul, map_one, Polynomial.C_ofNat]; ring
  have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩; rw [pow_succ', Nat.add_sub_cancel]
  have hfirst : C (2 ^ k : ℝ) * (∏ r ∈ Finset.Icc 1 k, (2 * X + C (2 * (r : ℝ) - 1))) =
      lin * (C (2 ^ (k - 1) : ℝ) *
        (∏ r ∈ Finset.Icc 1 (k - 1), (2 * X + C (2 * (r : ℝ) - 1)))) := by
    have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), hpow, hlin_eq]
    simp only [map_mul, Polynomial.C_ofNat]; ring
  have hsplit : p2 (k + 1) - lin * p2 k =
      lin * (C ((2 * k - 2 : ℕ) : ℝ) * X * ∏ r ∈ Finset.Ico k (2 * k - 2), (X + C (r : ℝ))) -
        C ((2 * k : ℕ) : ℝ) * X * ∏ r ∈ Finset.Ico (k + 1) (2 * k), (X + C (r : ℝ)) := by
    rw [p2_def (k + 1), p2_def k, Nat.add_sub_cancel, show 2 * (k + 1) - 2 = 2 * k by omega,
      hfirst]; push_cast; ring
  rw [hsplit]
  by_cases hk2 : k = 2
  · subst hk2
    rw [show Finset.Ico (2 : ℕ) (2 * 2 - 2) = ∅ by decide,
      show Finset.Ico (2 + 1 : ℕ) (2 * 2) = {3} by decide,
      Finset.prod_empty, mul_one, Finset.prod_singleton]
    rw [show lin * (C ((2 * 2 - 2 : ℕ) : ℝ) * X) -
        C ((2 * 2 : ℕ) : ℝ) * X * (X + C ((3 : ℕ) : ℝ)) = C 4 * X ^ 2 by
      dsimp only [lin]; norm_num [Polynomial.C_ofNat]; ring]
    exact isPolyCoeffNonneg_mul_X_sq (isPolyCoeffNonneg_C (by norm_num))
  · have hk3 : 3 ≤ k := by omega
    let M : ℝ[X] := ∏ r ∈ Finset.Ico (k + 1) (2 * k - 2), (X + C (r : ℝ))
    have hM_nn : IsPolyCoeffNonneg M := isPolyCoeffNonneg_prod _ _ fun r _ ↦
      isPolyCoeffNonneg_add isPolyCoeffNonneg_X (isPolyCoeffNonneg_C (Nat.cast_nonneg _))
    have hP1 : ∏ r ∈ Finset.Ico k (2 * k - 2), (X + C (r : ℝ)) = (X + C (k : ℝ)) * M := by
      rw [show Finset.Ico k (2 * k - 2) = insert k (Finset.Ico (k + 1) (2 * k - 2)) by
          ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
        Finset.prod_insert (by simp only [Finset.mem_Ico]; omega)]
    have hP2 : ∏ r ∈ Finset.Ico (k + 1) (2 * k), (X + C (r : ℝ)) =
        (X + C ((2 * k - 2 : ℕ) : ℝ)) * (X + C ((2 * k - 1 : ℕ) : ℝ)) * M := by
      rw [show Finset.Ico (k + 1) (2 * k) =
          insert (2 * k - 1) (insert (2 * k - 2) (Finset.Ico (k + 1) (2 * k - 2))) by
          ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
        Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_Ico]; omega),
        Finset.prod_insert (by simp only [Finset.mem_Ico]; omega)]; dsimp only [M]; ring
    rw [show lin * (C ((2 * k - 2 : ℕ) : ℝ) * X *
          ∏ r ∈ Finset.Ico k (2 * k - 2), (X + C (r : ℝ))) -
        C ((2 * k : ℕ) : ℝ) * X * ∏ r ∈ Finset.Ico (k + 1) (2 * k), (X + C (r : ℝ)) =
      (C ((6 * k - 8 : ℕ) : ℝ) * X + C (((k - 2) * (8 * k + 2) + 8 : ℕ) : ℝ)) * X ^ 2 * M by
      rw [hP1, hP2]; dsimp only [lin]; push_cast [Nat.cast_sub (by omega : 2 ≤ 4 * k),
        Nat.cast_sub (by omega : 2 ≤ 2 * k), Nat.cast_sub (by omega : 1 ≤ 2 * k),
        Nat.cast_sub (by omega : 8 ≤ 6 * k), Nat.cast_sub (by omega : 2 ≤ k)]
      simp only [map_add, map_sub, map_mul, map_one, Polynomial.C_ofNat]; ring]
    exact isPolyCoeffNonneg_mul (isPolyCoeffNonneg_mul_X_sq
      (isPolyCoeffNonneg_lin (by positivity) (by positivity))) hM_nn

private lemma isPolyCoeffNonneg_qPos_diag_step {k : ℕ} (hk : 2 ≤ k) :
    IsPolyCoeffNonneg ((4 * X + C ((4 * k - 2 : ℕ) : ℝ)) * qPos k (2 * k) -
      qPos (k + 1) (2 * k + 2)) := by
  let lin : ℝ[X] := 4 * X + C ((4 * k - 2 : ℕ) : ℝ)
  by_cases hk2 : k = 2
  · subst hk2
    have h2 : qPos 2 4 = C 2 * (X + 1) := by
      rw [qPos_def]; simp [ascShift_succ, ascShift_zero, Polynomial.C_ofNat]
    have h3 : qPos 3 6 = C 6 * ((X + 1) * (X + 2)) + C 2 * X := by
      rw [qPos_def, show Finset.Ico 1 (3 - 1) = {1} by decide, Finset.sum_singleton,
        show (4 : ℕ).choose 2 = 6 by decide, show 3 - 1 = 2 by rfl, ascShift_succ, ascShift_succ,
        ascShift_zero]; norm_num [Polynomial.C_ofNat]
    rw [show (4 * X + C ((4 * 2 - 2 : ℕ) : ℝ)) * qPos 2 4 - qPos 3 6 = C 2 * X ^ 2 by
      rw [h2, h3]; norm_num [Polynomial.C_ofNat]; ring]
    exact isPolyCoeffNonneg_mul_X_sq (isPolyCoeffNonneg_C (by norm_num))
  · have hk3 : 3 ≤ k := by omega
    let B : ℕ → ℕ → ℝ := fun k' r ↦ ((((k' - 1).factorial / r.factorial) * (k' - 1 - r) *
      (k' + r - 2).choose (r - 1) : ℕ) : ℝ)
    let T : ℕ → ℝ := fun k' ↦ (((2 * k' - 2).choose (k' - 1) : ℕ) : ℝ)
    have hq_k : qPos k (2 * k) = C (T k) * ascShift (k - 1) +
        ∑ r ∈ Finset.Ico 1 (k - 1), C (B k r) * X * ascShift (r - 1) := by
      rw [qPos_def]; exact congrArg (C (T k) * ascShift (k - 1) + ·) (Finset.sum_congr rfl
        fun r _ ↦ by dsimp only [B]; rw [show 2 * k - k + r - 2 = k + r - 2 by omega])
    have hq_k1 : qPos (k + 1) (2 * k + 2) = C (T (k + 1)) * ascShift k +
        ∑ r ∈ Finset.Ico 1 k, C (B (k + 1) r) * X * ascShift (r - 1) := by
      rw [qPos_def, show 2 * k + 2 - 2 = 2 * k by omega, Nat.add_sub_cancel]
      dsimp only [T]; rw [show 2 * (k + 1) - 2 = 2 * k by omega, Nat.add_sub_cancel]
      exact congrArg _ (Finset.sum_congr rfl fun r _ ↦ by
        dsimp only [B]
        rw [Nat.add_sub_cancel, show 2 * k + 2 - (k + 1) + r - 2 = k + 1 + r - 2 by omega])
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h3_ne : ((2 * k - 3 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hT_step : T (k + 1) = T k * (((4 * k - 2 : ℕ) : ℝ) / (k : ℝ)) := by
      have h1 := Nat.add_one_mul_choose_eq (2 * k - 1) (k - 1)
      have h2 := choose_succ_left_mul (a := k) (b := k - 1) (by omega)
      rw [show 2 * k - 1 + 1 = 2 * k by omega, show k - 1 + 1 = k by omega] at h1
      rw [show k + (k - 1) = 2 * k - 1 by omega, show k - 1 + (k - 1) = 2 * k - 2 by omega] at h2
      have hR : (k : ℝ) * T (k + 1) = ((4 * k - 2 : ℕ) : ℝ) * T k := by
        dsimp only [T]; rw [show 2 * (k + 1) - 2 = 2 * k by omega, Nat.add_sub_cancel]
        exact_mod_cast (by
          rw [show 4 * k - 2 = 2 * (2 * k - 1) by omega, mul_assoc, ← h2]; linarith :
          k * (2 * k).choose k = (4 * k - 2) * (2 * k - 2).choose (k - 1))
      field_simp [hk_ne]; linarith
    have hB_top_sub : B (k + 1) (k - 1) = ((k - 1 : ℕ) : ℝ) * T k := by
      have hfac : k.factorial / (k - 1).factorial = k := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        rw [Nat.add_sub_cancel, Nat.factorial_succ, Nat.mul_div_cancel _ (Nat.factorial_pos _)]
      have hch := choose_mul_right_eq (a := k - 1) (b := k - 1) (by omega)
      rw [show k - 1 + (k - 1) = 2 * k - 2 by omega, show k - 1 + 1 = k by omega,
        show k - 1 - 1 = k - 2 by omega] at hch
      dsimp only [B, T]; rw [Nat.add_sub_cancel, show k + 1 + (k - 1) - 2 = 2 * k - 2 by omega,
        show k - 1 - 1 = k - 2 by omega, hfac, show k - (k - 1) = 1 by omega, mul_one, ← hch]
      push_cast; ring
    have hB_km2 : 4 * B k (k - 2) =
        T k * (2 * ((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ) / ((2 * k - 3 : ℕ) : ℝ)) := by
      have hfac : (k - 1).factorial / (k - 2).factorial = k - 1 := by
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
        rw [show k' + 2 - 1 = k' + 1 by omega, show k' + 2 - 2 = k' by omega,
          Nat.factorial_succ, Nat.mul_div_cancel _ (Nat.factorial_pos _)]
      have h1 := Nat.add_one_mul_choose_eq (2 * k - 3) (k - 2)
      have h2 := choose_mul_right_eq (a := k - 1) (b := k - 2) (by omega)
      have h3 := choose_succ_left_mul (a := k) (b := k - 3) (by omega)
      rw [show 2 * k - 3 + 1 = 2 * k - 2 by omega, show k - 2 + 1 = k - 1 by omega] at h1
      rw [show k - 1 + (k - 2) = 2 * k - 3 by omega, show k - 1 + 1 = k by omega,
        show k - 2 - 1 = k - 3 by omega] at h2
      rw [show k + (k - 3) = 2 * k - 3 by omega, show k - 1 + (k - 3) = 2 * k - 4 by omega] at h3
      have hR : 4 * B k (k - 2) * ((2 * k - 3 : ℕ) : ℝ) =
          T k * (2 * ((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ)) := by
        dsimp only [B, T]; rw [show k + (k - 2) - 2 = 2 * k - 4 by omega,
          show k - 2 - 1 = k - 3 by omega, hfac, show k - 1 - (k - 2) = 1 by omega, mul_one]
        have h1' : ((2 * k - 2 : ℕ) : ℝ) * ((2 * k - 3).choose (k - 2) : ℝ) =
            ((2 * k - 2).choose (k - 1) : ℝ) * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast h1
        have h2' : ((k - 2 : ℕ) : ℝ) * ((2 * k - 3).choose (k - 2) : ℝ) =
            (k : ℝ) * ((2 * k - 3).choose (k - 3) : ℝ) := by exact_mod_cast h2
        have h3' : (k : ℝ) * ((2 * k - 3).choose (k - 3) : ℝ) =
            ((2 * k - 3 : ℕ) : ℝ) * ((2 * k - 4).choose (k - 3) : ℝ) := by exact_mod_cast h3
        push_cast [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k),
          Nat.cast_sub (by omega : 3 ≤ 2 * k), Nat.cast_sub (by omega : 2 ≤ 2 * k)] at h1' h2' h3' ⊢
        linear_combination -4 * ((k : ℝ) - 1) * h3' - 4 * ((k : ℝ) - 1) * h2' +
          2 * ((k : ℝ) - 2) * h1'
      field_simp [h3_ne]; linarith
    let D : ℝ := T k / ((k : ℝ) * ((2 * k - 3 : ℕ) : ℝ))
    have hD_nn : 0 ≤ D := by dsimp only [D, T]; positivity
    have htop :
        lin * (C (T k) * ascShift (k - 1)) - C (T (k + 1)) * ascShift k -
            C (B (k + 1) (k - 1)) * X * ascShift (k - 2) +
            C (4 * B k (k - 2)) * X * ascShift (k - 2) =
          (C (D * (2 * ((2 * k - 3 : ℕ) : ℝ))) * X +
            C (D * (3 * ((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ)))) * X * ascShift (k - 2) := by
      have hT0 : T k = D * ((k : ℝ) * ((2 * k - 3 : ℕ) : ℝ)) := by
        dsimp [D]; field_simp [hk_ne, h3_ne]
      have hT1 : T (k + 1) = D * (((4 * k - 2 : ℕ) : ℝ) * ((2 * k - 3 : ℕ) : ℝ)) := by
        rw [hT_step]; dsimp [D]; field_simp [hk_ne, h3_ne]
      have hBtop : B (k + 1) (k - 1) =
          D * (((k - 1 : ℕ) : ℝ) * (k : ℝ) * ((2 * k - 3 : ℕ) : ℝ)) := by
        rw [hB_top_sub]; dsimp [D]; field_simp [hk_ne, h3_ne]
      have hBkm2' : 4 * B k (k - 2) =
          D * (2 * ((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ) * (k : ℝ)) := by
        rw [hB_km2]; dsimp [D]; field_simp [hk_ne, h3_ne]
      rw [ascShift_pred_mul (by omega : 1 ≤ k), ascShift_pred_mul (by omega : 1 ≤ k - 1),
        show k - 1 - 1 = k - 2 by omega, hT0, hT1, hBtop, hBkm2']
      dsimp only [lin]; push_cast [Nat.cast_sub (by omega : 2 ≤ 4 * k),
        Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_sub (by omega : 2 ≤ k),
        Nat.cast_sub (by omega : 3 ≤ 2 * k)]
      simp only [map_sub, map_mul, map_one, Polynomial.C_ofNat]; ring
    have hr1 :
        C (((4 * k - 6 : ℕ) : ℝ) * B k 1) * X * ascShift 0 - C (B (k + 1) 1) * X * ascShift 0 =
          C (((k - 1).factorial * (3 * k - 4) * (k - 3) : ℕ) : ℝ) * X * ascShift 0 := by
      have hBk1 : B k 1 = (((k - 1).factorial * (k - 2) : ℕ) : ℝ) := by
        dsimp only [B]; simp [show k - 1 - 1 = k - 2 by omega]
      have hBk1' : B (k + 1) 1 = ((k * (k - 1).factorial * (k - 1) : ℕ) : ℝ) := by
        dsimp only [B]; rw [Nat.add_sub_cancel, Nat.factorial_one, Nat.div_one, Nat.sub_self,
          Nat.choose_zero_right, mul_one, show k = (k - 1) + 1 by omega, Nat.factorial_succ]
        push_cast; ring
      rw [hBk1, hBk1']; push_cast [Nat.cast_sub (by omega : 6 ≤ 4 * k),
        Nat.cast_sub (by omega : 2 ≤ k), Nat.cast_sub (by omega : 1 ≤ k),
        Nat.cast_sub (by omega : 4 ≤ 3 * k), Nat.cast_sub (by omega : 3 ≤ k)]
      simp only [map_sub, map_mul, map_one, Polynomial.C_ofNat]; ring
    have hlin_sum :
        lin * ∑ r ∈ Finset.Ico 1 (k - 1), C (B k r) * X * ascShift (r - 1) =
          ∑ r ∈ Finset.Ico 1 (k - 1), C (4 * B k r) * X * ascShift r +
            ∑ r ∈ Finset.Ico 1 (k - 1),
              C (((4 * k - 2 - 4 * r : ℕ) : ℝ) * B k r) * X * ascShift (r - 1) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r hr ↦ ?_
      obtain ⟨hr1', _⟩ := Finset.mem_Ico.mp hr; dsimp only [lin]
      rw [ascShift_pred_mul hr1', Nat.cast_sub (by omega : 4 * r ≤ 4 * k - 2),
        Nat.cast_sub (by omega : 2 ≤ 4 * k)]
      push_cast; simp only [map_sub, map_mul, Polynomial.C_ofNat]; ring
    have hIco12 : Finset.Ico 1 (k - 1) = insert 1 (Finset.Ico 2 (k - 1)) := by
      ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hS1 : ∑ r ∈ Finset.Ico 1 (k - 1), C (4 * B k r) * X * ascShift r =
        C (4 * B k (k - 2)) * X * ascShift (k - 2) +
          ∑ r ∈ Finset.Ico 2 (k - 1), C (4 * B k (r - 1)) * X * ascShift (r - 1) := by
      rw [show Finset.Ico 1 (k - 1) = insert (k - 2) (Finset.Ico 1 (k - 2)) by
          ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]; congr 1
      exact Finset.sum_bij (s := Finset.Ico 1 (k - 2)) (t := Finset.Ico 2 (k - 1)) (fun r _ ↦ r + 1)
        (fun r hr ↦ Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hr; omega))
        (fun _ _ _ _ h ↦ by omega)
        (fun r hr ↦ ⟨r - 1, Finset.mem_Ico.mpr (by rw [Finset.mem_Ico] at hr; omega),
          by rw [Finset.mem_Ico] at hr; omega⟩) (fun _ _ ↦ by simp only [Nat.add_sub_cancel])
    have hS2 : ∑ r ∈ Finset.Ico 1 (k - 1),
          C (((4 * k - 2 - 4 * r : ℕ) : ℝ) * B k r) * X * ascShift (r - 1) =
        C (((4 * k - 6 : ℕ) : ℝ) * B k 1) * X * ascShift 0 +
          ∑ r ∈ Finset.Ico 2 (k - 1),
            C (((4 * k - 2 - 4 * r : ℕ) : ℝ) * B k r) * X * ascShift (r - 1) := by
      rw [hIco12, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega),
        show (1 : ℕ) - 1 = 0 by rfl, show 4 * k - 2 - 4 * 1 = 4 * k - 6 by omega]
    have hS3 : ∑ r ∈ Finset.Ico 1 k, C (B (k + 1) r) * X * ascShift (r - 1) =
        C (B (k + 1) (k - 1)) * X * ascShift (k - 2) + C (B (k + 1) 1) * X * ascShift 0 +
          ∑ r ∈ Finset.Ico 2 (k - 1), C (B (k + 1) r) * X * ascShift (r - 1) := by
      rw [show Finset.Ico 1 k = insert (k - 1) (Finset.Ico 1 (k - 1)) by
          ext r; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp only [Finset.mem_Ico]; omega), hIco12,
        Finset.sum_insert (by simp only [Finset.mem_Ico]; omega),
        show (k - 1) - 1 = k - 2 by omega, show (1 : ℕ) - 1 = 0 by rfl, add_assoc]
    have hcomb :
        lin * qPos k (2 * k) - qPos (k + 1) (2 * k + 2) =
          (C (D * (2 * ((2 * k - 3 : ℕ) : ℝ))) * X +
            C (D * (3 * ((k - 1 : ℕ) : ℝ) * ((k - 2 : ℕ) : ℝ)))) * X * ascShift (k - 2) +
          C (((k - 1).factorial * (3 * k - 4) * (k - 3) : ℕ) : ℝ) * X * ascShift 0 +
          ∑ r ∈ Finset.Ico 2 (k - 1),
            C (4 * B k (r - 1) + ((4 * k - 2 - 4 * r : ℕ) : ℝ) * B k r - B (k + 1) r) *
              X * ascShift (r - 1) := by
      rw [hq_k, hq_k1, mul_add, hlin_sum, hS1, hS2, hS3]
      have h3 : ∑ r ∈ Finset.Ico 2 (k - 1), C (4 * B k (r - 1)) * X * ascShift (r - 1) +
          ∑ r ∈ Finset.Ico 2 (k - 1),
            C (((4 * k - 2 - 4 * r : ℕ) : ℝ) * B k r) * X * ascShift (r - 1) -
          ∑ r ∈ Finset.Ico 2 (k - 1), C (B (k + 1) r) * X * ascShift (r - 1) =
        ∑ r ∈ Finset.Ico 2 (k - 1),
          C (4 * B k (r - 1) + ((4 * k - 2 - 4 * r : ℕ) : ℝ) * B k r - B (k + 1) r) *
            X * ascShift (r - 1) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by simp only [map_add, map_sub]; ring
      linear_combination htop + hr1 + h3
    rw [hcomb]; refine isPolyCoeffNonneg_add (isPolyCoeffNonneg_add ?_ ?_)
      (isPolyCoeffNonneg_sum _ _ fun r hr ↦ ?_)
    · exact isPolyCoeffNonneg_mul_ascShift (isPolyCoeffNonneg_mul_X
        (isPolyCoeffNonneg_lin (by positivity) (by positivity))) _
    · exact isPolyCoeffNonneg_mul_ascShift (isPolyCoeffNonneg_mul_X
        (isPolyCoeffNonneg_C (Nat.cast_nonneg _))) 0
    · obtain ⟨hr2, hrk⟩ := Finset.mem_Ico.mp hr
      let d : ℕ := k - 2 - r
      let F : ℝ := (((k - 1).factorial / r.factorial) * (k + r - 2).choose (r - 1) : ℕ)
      have hkr_ne : ((k + r - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hBr : B k r = F * ((k - 1 - r : ℕ) : ℝ) := by dsimp only [B, F]; push_cast; ring
      have hBr1 : B k (r - 1) * ((k + r - 2 : ℕ) : ℝ) =
          F * (r : ℝ) * ((k - r : ℕ) : ℝ) * ((r - 1 : ℕ) : ℝ) := by
        have hfac : (r : ℝ) * ((k - 1).factorial / r.factorial : ℕ) =
            ((k - 1).factorial / (r - 1).factorial : ℕ) := by
          have h := factorial_div_succ (m := k - 1) (j := r - 1) (by omega)
          rw [show r - 1 + 1 = r by omega] at h; exact_mod_cast h
        have hch : ((k + r - 2 : ℕ) : ℝ) * ((k + r - 3).choose (r - 2) : ℝ) =
            ((k + r - 2).choose (r - 1) : ℝ) * ((r - 1 : ℕ) : ℝ) := by
          have h := Nat.add_one_mul_choose_eq (k + r - 3) (r - 2)
          rw [show k + r - 3 + 1 = k + r - 2 by omega, show r - 2 + 1 = r - 1 by omega] at h
          exact_mod_cast h
        dsimp only [B, F]; rw [show k - 1 - (r - 1) = k - r by omega,
          show k + (r - 1) - 2 = k + r - 3 by omega, show r - 1 - 1 = r - 2 by omega]; push_cast
        linear_combination -((k - r : ℕ) : ℝ) * ((k + r - 3).choose (r - 2) : ℝ) *
          ((k + r - 2 : ℕ) : ℝ) * hfac + ((k - 1).factorial / r.factorial : ℕ) * (r : ℝ) *
          ((k - r : ℕ) : ℝ) * hch
      have hBk1r : B (k + 1) r = F * ((k - r : ℕ) : ℝ) * ((k + r - 1 : ℕ) : ℝ) := by
        have hfac : ((k.factorial / r.factorial : ℕ) : ℝ) =
            (k : ℝ) * ((k - 1).factorial / r.factorial : ℕ) := by
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          rw [Nat.add_sub_cancel, Nat.factorial_succ,
            Nat.mul_div_assoc _ (Nat.factorial_dvd_factorial (by omega)), Nat.cast_mul]
        have hch : (k : ℝ) * ((k + r - 1).choose (r - 1) : ℝ) =
            ((k + r - 1 : ℕ) : ℝ) * ((k + r - 2).choose (r - 1) : ℝ) := by
          have h := choose_succ_left_mul (a := k) (b := r - 1) (by omega)
          rw [show k + (r - 1) = k + r - 1 by omega,
            show k - 1 + (r - 1) = k + r - 2 by omega] at h
          exact_mod_cast h
        dsimp only [B, F]; rw [Nat.add_sub_cancel, show k + 1 + r - 2 = k + r - 1 by omega]
        push_cast; rw [hfac]
        linear_combination ((k - 1).factorial / r.factorial : ℕ) * ((k - r : ℕ) : ℝ) * hch
      have hcoeff_eq : 4 * B k (r - 1) + ((4 * k - 2 - 4 * r : ℕ) : ℝ) * B k r - B (k + 1) r =
          F * ((d * (3 * d ^ 2 + 4 * r * d + 7 * d + 6 * r + 4) : ℕ) : ℝ) /
            ((k + r - 2 : ℕ) : ℝ) := by
        apply mul_right_cancel₀ hkr_ne
        rw [div_mul_cancel₀ _ hkr_ne, sub_mul, add_mul, mul_assoc 4, mul_assoc _ (B k r),
          hBr1, hBr, hBk1r, show k - 1 - r = d + 1 by dsimp [d]; omega,
          show 4 * k - 2 - 4 * r = 4 * d + 6 by dsimp [d]; omega,
          show k - r = d + 2 by dsimp [d]; omega,
          show k + r - 1 = 2 * r + d + 1 by dsimp [d]; omega,
          show k + r - 2 = 2 * r + d by dsimp [d]; omega]
        push_cast [Nat.cast_sub (by omega : 1 ≤ r)]; ring
      rw [hcoeff_eq]; exact isPolyCoeffNonneg_mul_ascShift (isPolyCoeffNonneg_mul_X
        (isPolyCoeffNonneg_C (by positivity))) _

private lemma isPolyCoeffNonneg_p2_sub_qPos {k : ℕ} (hk : 2 ≤ k) :
    IsPolyCoeffNonneg (p2 k - qPos k (2 * k)) := by
  induction k, hk using Nat.le_induction with
  | base =>
      have hp : p2 2 = C 2 * (2 * X + 1) - C 2 * X := by
        rw [p2_def, show (2 - 1 : ℕ) = 1 by rfl, show (2 * 2 - 2 : ℕ) = 2 by rfl,
          Finset.Icc_self, Finset.Ico_self, Finset.prod_singleton, Finset.prod_empty]
        norm_num [Polynomial.C_ofNat]
      have hq : qPos 2 4 = C 2 * (X + 1) := by
        rw [qPos_def]; simp [ascShift_succ, ascShift_zero, Polynomial.C_ofNat]
      rw [hp, show 2 * 2 = 4 by rfl, hq]
      convert isPolyCoeffNonneg_zero using 1; simp only [Polynomial.C_ofNat]; ring
  | succ k hk ih =>
      rw [show p2 (k + 1) - qPos (k + 1) (2 * (k + 1)) =
        (4 * X + C ((4 * k - 2 : ℕ) : ℝ)) * (p2 k - qPos k (2 * k)) +
          (p2 (k + 1) - (4 * X + C ((4 * k - 2 : ℕ) : ℝ)) * p2 k) +
          ((4 * X + C ((4 * k - 2 : ℕ) : ℝ)) * qPos k (2 * k) - qPos (k + 1) (2 * k + 2)) by
        rw [show 2 * (k + 1) = 2 * k + 2 by omega]; ring]
      exact isPolyCoeffNonneg_add (isPolyCoeffNonneg_add (isPolyCoeffNonneg_mul
        (isPolyCoeffNonneg_four_X_add _) ih) (isPolyCoeffNonneg_p2_step hk))
        (isPolyCoeffNonneg_qPos_diag_step hk)

/-- Coefficient nonnegativity of `gDiff k (2 * k)` (`2 ≤ k`). -/
theorem isPolyCoeffNonneg_gDiff_diag {k : ℕ} (hk : 2 ≤ k) : IsPolyCoeffNonneg (gDiff k (2 * k)) :=
  gDiff_diag_eq hk ▸ isPolyCoeffNonneg_mul (isPolyCoeffNonneg_ascShift _)
    (isPolyCoeffNonneg_p2_sub_qPos hk)

/-- Coefficient nonnegativity of `gDiff k n` (`2 ≤ k`, `2 * k ≤ n`). -/
theorem isPolyCoeffNonneg_gDiff {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) :
    IsPolyCoeffNonneg (gDiff k n) := by
  induction n, hkn using Nat.le_induction with
  | base => exact isPolyCoeffNonneg_gDiff_diag hk
  | succ n hkn ih =>
      rw [show gDiff k (n + 1) = (2 * X + C ((n + 1 - 2 : ℕ) : ℝ)) * gDiff k n +
        (gDiff k (n + 1) - (2 * X + C ((n + 1 - 2 : ℕ) : ℝ)) * gDiff k n) by ring]
      exact isPolyCoeffNonneg_add (isPolyCoeffNonneg_mul (isPolyCoeffNonneg_two_X_add _) ih)
        (isPolyCoeffNonneg_gDiff_step hk (by omega))

/-- Base value `fDiff 2 4 = 0`. -/
theorem fDiff_two_four_eq_zero : fDiff 2 4 = 0 := by
  rw [fDiff_def, pU2_def, pTm1_def, pT_def,
    show Finset.Icc 1 (4 - 1) = {1, 2, 3} by decide, show Finset.range 2 = {0, 1} by decide]
  simp only [Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
    Finset.prod_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.prod_singleton,
    Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)), Finset.sum_singleton,
    ascShift_succ, ascShift_zero, ascShiftComp_def]
  norm_num [Nat.choose, Polynomial.C_ofNat]; ring

/-- Diagonal-adjacent symmetry `fDiff k (2 * k - 1) = fDiff (k - 1) (2 * k - 1)` (`3 ≤ k`). -/
theorem fDiff_diag_sub_one_eq {k : ℕ} (hk : 3 ≤ k) :
    fDiff k (2 * k - 1) = fDiff (k - 1) (2 * k - 1) := by
  have hdual := minimalEhrhartPoly_dual (k := k) (n := 2 * k - 1) (by omega) (by omega)
  rw [show 2 * k - 1 - k = k - 1 by omega] at hdual
  have hT : pT k (2 * k - 1) = pT (k - 1) (2 * k - 1) := by
    rw [← factorial_mul_minimalEhrhartPoly (by omega) (by omega),
      ← factorial_mul_minimalEhrhartPoly (k := k - 1) (by omega) (by omega), hdual]
  have hTm1 : pTm1 k (2 * k - 1) = pTm1 (k - 1) (2 * k - 1) := by
    rw [← factorial_mul_minimalEhrhartPoly_comp (by omega) (by omega),
      ← factorial_mul_minimalEhrhartPoly_comp (k := k - 1) (by omega) (by omega), hdual]
  rw [fDiff_def, fDiff_def, hT, hTm1]

private lemma isPolyCoeffNonneg_fDiff_succ {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n + 1)
    (ih : IsPolyCoeffNonneg (fDiff k n)) : IsPolyCoeffNonneg (fDiff k (n + 1)) := by
  rw [show fDiff k (n + 1) = (2 * X + C ((n + 1 - 2 : ℕ) : ℝ)) * fDiff k n + gDiff k (n + 1) +
    (fDiff k (n + 1) - (2 * X + C ((n + 1 - 2 : ℕ) : ℝ)) * fDiff k n - gDiff k (n + 1)) by ring]
  exact isPolyCoeffNonneg_add (isPolyCoeffNonneg_add (isPolyCoeffNonneg_mul
    (isPolyCoeffNonneg_two_X_add _) ih) (isPolyCoeffNonneg_gDiff hk hkn))
    (isPolyCoeffNonneg_fDiff_step hk hkn)

/-- Coefficient nonnegativity of `fDiff k n` (`2 ≤ k`, `2 * k ≤ n`). -/
theorem isPolyCoeffNonneg_fDiff {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) :
    IsPolyCoeffNonneg (fDiff k n) := by
  induction k, hk using Nat.le_induction generalizing n with
  | base =>
      induction n, hkn using Nat.le_induction with
      | base => rw [fDiff_two_four_eq_zero]; exact isPolyCoeffNonneg_zero
      | succ n _ ih => exact isPolyCoeffNonneg_fDiff_succ le_rfl (by omega) ih
  | succ k hk ih_k =>
      have hsub1 : IsPolyCoeffNonneg (fDiff (k + 1) (2 * k + 1)) := by
        rw [show 2 * k + 1 = 2 * (k + 1) - 1 by omega, fDiff_diag_sub_one_eq (by omega),
          Nat.add_sub_cancel]; exact ih_k (by omega)
      have hbase : IsPolyCoeffNonneg (fDiff (k + 1) (2 * (k + 1))) :=
        isPolyCoeffNonneg_fDiff_succ (by omega) le_rfl hsub1
      induction n, hkn using Nat.le_induction with
      | base => exact hbase
      | succ n _ ih_n => exact isPolyCoeffNonneg_fDiff_succ (by omega) (by omega) ih_n

/-- Coefficient-wise lower bound `i(T_{k,n}, t) ≤ i(Sp_{k,n}, t)` (`2 ≤ k`, `k + 2 ≤ n`). -/
theorem coeff_minimal_le_sparsePavingSchubert {k n : ℕ} (hk : 2 ≤ k) (hkn : k + 2 ≤ n)
    (m : ℕ) :
    (minimalEhrhartPoly k n).coeff m ≤ (schubertMatroidEhrhartPoly (spSet k n)).coeff m := by
  suffices h : ∀ k' n' : ℕ, 2 ≤ k' → k' + 2 ≤ n' → 2 * k' ≤ n' →
      (minimalEhrhartPoly k' n').coeff m ≤ (schubertMatroidEhrhartPoly (spSet k' n')).coeff m by
    rcases le_or_gt (2 * k) n with h2k | h2k
    · exact h k n hk hkn h2k
    · rw [minimalEhrhartPoly_dual hk hkn, schubertMatroidEhrhartPoly_spSet_dual hk hkn]
      exact h (n - k) n (by omega) (by omega) (by omega)
  intro k' n' hk' hkn' h2k'
  have hfac_eq : C (((n' - 1).factorial : ℕ) : ℝ) * (Matroid.unifEhrhartPoly 2 n' -
      (minimalEhrhartPoly k' n').comp (X - 1) - minimalEhrhartPoly k' n') = fDiff k' n' := by
    rw [mul_sub, mul_sub, factorial_mul_unifEhrhartPoly_two (by omega), ← Polynomial.smul_eq_C_mul,
      factorial_mul_minimalEhrhartPoly_comp hk' (by omega), ← Polynomial.smul_eq_C_mul,
      factorial_mul_minimalEhrhartPoly hk' (by omega), fDiff_def]
  have hnn : IsPolyCoeffNonneg (Matroid.unifEhrhartPoly 2 n' -
      (minimalEhrhartPoly k' n').comp (X - 1) - minimalEhrhartPoly k' n') :=
    isPolyCoeffNonneg_of_C_mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (hfac_eq ▸ isPolyCoeffNonneg_fDiff hk' h2k')
  have h2le : (Matroid.unifEhrhartPoly 2 n').coeff m ≤ (Matroid.unifEhrhartPoly k' n').coeff m :=
    (eq_or_lt_of_le hk').elim (fun h ↦ h ▸ le_rfl) fun hk3 ↦
      coeff_unifEhrhartPoly_two_le hk3 h2k' m
  have hm := isPolyCoeffNonneg_iff.mp hnn m
  rw [Polynomial.coeff_sub, Polynomial.coeff_sub] at hm
  rw [schubertMatroidEhrhartPoly_spSet hk' hkn', Polynomial.coeff_sub]; linarith

end DifferencePolynomialsAndLowerBound

/-! ### 5. Main Theorem (`Theorem \ref{spp}`) and Full Sparse Paving Classification -/

section MainTheoremAndClassification

/-- Main theorem for sparse paving Schubert matroids (`2 ≤ k`, `k + 2 ≤ n`, `main.tex:317-322`):
`sparsePavingSchubert k n` is Ehrhart positive, its Ehrhart polynomial is coefficient-wise
bounded between `minimalEhrhartPoly k n` and `Matroid.unifEhrhartPoly k n`, and its Ehrhart counts
satisfy the pointwise inequalities for all `t : ℕ`. -/
theorem theorem_spp {k n : ℕ} (hk : 2 ≤ k) (hkn : k + 2 ≤ n) :
    (sparsePavingSchubert k n).IsEhrhartPositive ∧
      (∀ m : ℕ, (minimalEhrhartPoly k n).coeff m ≤
        (schubertMatroidEhrhartPoly (spSet k n)).coeff m) ∧
      (∀ m : ℕ, (schubertMatroidEhrhartPoly (spSet k n)).coeff m ≤
        (Matroid.unifEhrhartPoly k n).coeff m) ∧
      (∀ t : ℕ, (minimalMatroid k n).ehrhartCount t ≤ (sparsePavingSchubert k n).ehrhartCount t ∧
        (sparsePavingSchubert k n).ehrhartCount t ≤ (Matroid.unif k n).ehrhartCount t) := by
  have hlb := coeff_minimal_le_sparsePavingSchubert hk hkn
  have hub := coeff_sparsePavingSchubert_le_unif hk hkn
  have hp : (sparsePavingSchubert k n).IsEhrhartPoly (schubertMatroidEhrhartPoly (spSet k n)) := by
    rw [sparsePavingSchubert_def]; exact isEhrhartPoly_schubertMatroidEhrhartPoly (spSet k n)
  have hdeg : (schubertMatroidEhrhartPoly (spSet k n)).natDegree =
      (sparsePavingSchubert k n).basePolytopeDim := by
    rw [sparsePavingSchubert_def]
    exact (isEhrhartPoly_natDegree_and_coeff_pos (isEhrhartPoly_schubertMatroidEhrhartPoly _)).1
  have hehrPos : (sparsePavingSchubert k n).IsEhrhartPositive := by
    obtain ⟨q, hq, _, hqpos⟩ := isEhrhartPositive_minimalMatroid hk (n := n) (by omega)
    refine ⟨_, hp, hdeg, fun m hm ↦ (hq.unique (isEhrhartPoly_minimalMatroid hk (by omega)) ▸
      hqpos m (by rwa [basePolytopeDim_minimalMatroid hk (by omega),
        ← basePolytopeDim_sparsePavingSchubert hk hkn])).trans_le (hlb m)⟩
  refine ⟨hehrPos, hlb, hub, fun t ↦ ?_⟩
  have hpt : ∀ {p q : ℝ[X]}, (∀ m, p.coeff m ≤ q.coeff m) →
      p.eval (t : ℝ) ≤ q.eval (t : ℝ) := fun {p q} hle ↦ by
    have hnn : 0 ≤ (q - p).eval (t : ℝ) := by
      rw [Polynomial.eval_eq_sum_range]
      exact Finset.sum_nonneg fun m _ ↦
        mul_nonneg (by rw [Polynomial.coeff_sub]; linarith [hle m]) (by positivity)
    rw [Polynomial.eval_sub] at hnn; linarith
  exact ⟨Nat.cast_le.mp (by
      rw [← isEhrhartPoly_minimalMatroid hk (by omega) t, ← hp t]; exact hpt hlb),
    Nat.cast_le.mp (by rw [← hp t, ← Matroid.isEhrhartPoly_unif k n t]; exact hpt hub)⟩

private lemma isEhrhartPositive_sparsePavingSchubert_one {n : ℕ} (hn : 2 ≤ n) :
    (sparsePavingSchubert 1 n).IsEhrhartPositive := by
  let M := sparsePavingSchubert 1 n; let x0 : Fin n := ⟨0, by omega⟩
  have hcol : Matroid.IsColoop M x0 := by
    rw [Matroid.isColoop_iff_forall_mem_isBase]
    intro B hB; obtain ⟨Bf, rfl⟩ := (Set.toFinite B).exists_finset_coe
    obtain ⟨hcard, hne⟩ := (isBase_sparsePavingSchubert_iff le_rfl (by omega) Bf).mp hB
    by_contra hx0; refine hne (Finset.eq_of_subset_of_card_le (fun i hi ↦ ?_)
      (by rw [unifSet_card (by omega), hcard]))
    rw [unifSet_def, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by
      have : (i : ℕ) ≠ 0 := fun h ↦ hx0 ((Fin.ext h : i = x0) ▸ Finset.mem_coe.mpr hi); omega⟩
  have hdel : M.delete {x0} = Matroid.unifOn (Set.univ \ {x0}) (n - 2) := by
    refine Matroid.ext_indep (by rw [Matroid.delete_ground, sparsePavingSchubert_E,
      Matroid.unifOn_ground]) fun I hIE ↦ ?_
    obtain ⟨If, rfl⟩ := (Set.toFinite I).exists_finset_coe
    have hx0If : x0 ∉ If := fun h ↦ (hIE h).2 rfl
    have hIfE : (If : Set (Fin n)) ⊆ Set.univ \ {x0} := by
      simpa [M, Matroid.delete_ground, sparsePavingSchubert_E] using hIE
    rw [Matroid.delete_indep_iff, Matroid.unifOn_indep_iff, Set.disjoint_singleton_right,
      Finset.mem_coe, and_iff_left hx0If, and_iff_right hIfE, Set.encard_coe_eq_coe_finsetCard,
      Nat.cast_le]
    refine ⟨fun hI ↦ ?_, fun hle ↦ ?_⟩
    · obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
      obtain ⟨Bf, rfl⟩ := (Set.toFinite B).exists_finset_coe
      have hcard := ((isBase_sparsePavingSchubert_iff le_rfl (by omega) Bf).mp hB).1
      have hsub : If ⊆ Bf.erase x0 := fun y hy ↦
        Finset.mem_erase.mpr ⟨fun h ↦ hx0If (h ▸ hy), Finset.coe_subset.mp hIB hy⟩
      exact (Finset.card_le_card hsub).trans_eq
        (by rw [Finset.card_erase_of_mem (hcol.mem_of_isBase hB)]; omega)
    · obtain ⟨Bf, hsub, hBcard⟩ := Finset.exists_superset_card_eq (n := n - 1) (s := insert x0 If)
        (by rw [Finset.card_insert_of_notMem hx0If]; omega) (by rw [Fintype.card_fin]; omega)
      have hB : M.IsBase (Bf : Set (Fin n)) :=
        (isBase_sparsePavingSchubert_iff le_rfl (by omega) Bf).mpr ⟨hBcard, fun hEq ↦ by
          have := hEq ▸ hsub (Finset.mem_insert_self _ _)
          simp only [unifSet_def, Finset.mem_filter, Finset.mem_univ, true_and, x0] at this; omega⟩
      exact hB.indep.subset (Finset.coe_subset.mpr ((Finset.subset_insert x0 If).trans hsub))
  rw [← Matroid.isEhrhartPositive_delete_coloop_iff hcol, hdel]
  exact Matroid.isEhrhartPositive_unifOn _ _

private lemma isEhrhartPositive_sparsePavingSchubert_sub_one {n : ℕ} (hn : 2 ≤ n) :
    (sparsePavingSchubert (n - 1) n).IsEhrhartPositive := by
  let M := sparsePavingSchubert (n - 1) n; let xL : Fin n := ⟨n - 1, by omega⟩
  have hloop : Matroid.IsLoop M xL := by
    rw [Matroid.isLoop_iff_forall_notMem_isBase (by simp [M])]
    intro B hB hxL; obtain ⟨Bf, rfl⟩ := (Set.toFinite B).exists_finset_coe
    obtain ⟨hcard, hne⟩ := (isBase_sparsePavingSchubert_iff (by omega) (by omega) Bf).mp hB
    refine hne (Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_)
      (by rw [unifSet_card (by omega), hcard]))
    obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (by omega : Bf.card = 1)
    simp only [hz, Finset.mem_coe, Finset.mem_singleton] at hxL hy
    rw [hy, ← hxL, unifSet_def, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by dsimp [xL]; omega⟩
  have hdel : M.delete {xL} = Matroid.unifOn (Set.univ \ {xL}) 1 := by
    refine Matroid.ext_indep (by rw [Matroid.delete_ground, sparsePavingSchubert_E,
      Matroid.unifOn_ground]) fun I hIE ↦ ?_
    obtain ⟨If, rfl⟩ := (Set.toFinite I).exists_finset_coe
    have hxLIf : xL ∉ If := fun h ↦ (hIE h).2 rfl
    have hIfE : (If : Set (Fin n)) ⊆ Set.univ \ {xL} := by
      simpa [M, Matroid.delete_ground, sparsePavingSchubert_E] using hIE
    rw [Matroid.delete_indep_iff, Matroid.unifOn_indep_iff, Set.disjoint_singleton_right,
      Finset.mem_coe, and_iff_left hxLIf, and_iff_right hIfE, Set.encard_coe_eq_coe_finsetCard,
      Nat.cast_le]
    refine ⟨fun hI ↦ ?_, fun hle ↦ ?_⟩
    · obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
      obtain ⟨Bf, rfl⟩ := (Set.toFinite B).exists_finset_coe
      have hcard := ((isBase_sparsePavingSchubert_iff (by omega) (by omega) Bf).mp hB).1
      exact (Finset.card_le_card (Finset.coe_subset.mp hIB)).trans (by omega)
    · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
      · rw [Finset.card_eq_zero.mp h0, Finset.coe_empty]; exact M.empty_indep
      · have hB : M.IsBase (If : Set (Fin n)) :=
          (isBase_sparsePavingSchubert_iff (by omega) (by omega) If).mpr ⟨by omega, fun hEq ↦
            hxLIf <| by
              rw [hEq, unifSet_def, Finset.mem_filter]
              exact ⟨Finset.mem_univ _, by dsimp only [xL]; omega⟩⟩
        exact hB.indep
  rw [← Matroid.isEhrhartPositive_delete_loop_iff hloop, hdel]
  exact Matroid.isEhrhartPositive_unifOn _ _

/-- Complete Ehrhart positivity classification for all sparse paving Schubert matroids: every
sparse paving `schubertMatroid S` is Ehrhart positive (`main.tex:317-322, 1518-1523`). -/
theorem isEhrhartPositive_of_isSparsePaving {n : ℕ} (S : Finset (Fin n))
    (hSP : IsSparsePaving (schubertMatroid S)) : (schubertMatroid S).IsEhrhartPositive := by
  rcases (isSparsePaving_schubertMatroid_iff S).mp hSP with ⟨r, hr, rfl⟩ | ⟨k, hk, hkn, rfl⟩
  · rw [schubertMatroid_unifSet hr]; exact Matroid.isEhrhartPositive_unif r n
  · rw [← sparsePavingSchubert_def]
    rcases eq_or_ne k 1 with rfl | hk1
    · exact isEhrhartPositive_sparsePavingSchubert_one (by omega)
    · rcases eq_or_ne k (n - 1) with rfl | hkn1
      · exact isEhrhartPositive_sparsePavingSchubert_sub_one (by omega)
      · exact (theorem_spp (by omega) (by omega)).1

end MainTheoremAndClassification

end Papers.arxiv_2110_11549
