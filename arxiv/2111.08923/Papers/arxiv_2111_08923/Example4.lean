module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chun-Yueh Chiang, Hung-Yuan Fan, "An
   efficient iteration for the extremal solutions of discrete-time algebraic Riccati equations",
   arXiv:2111.08923, https://arxiv.org/abs/2111.08923. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08923.AcceleratedFPI
public import Papers.arxiv_2111_08923.Examples

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.LinearAlgebra.Eigenspace.Matrix
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Example 5.4 and Dual Feedback Gain Discrepancy

Section 5 Example 5.4 (`\label{ex4}`, `MaxSolDARE_1022_arxiv.tex` lines 1578–1650) of Chiang and
Fan (`arXiv:2111.08923v1`) under standard Lean axioms:

1. **System and dual data (`L1581–1596`, `L1622–1623`)**: `ex4A` (`IsUnit ex4A`), `ex4B`, `R = 1`,
   `ex4H = u uᴴ`, exact dual matrices `dual1Atilde`, `dual1Btilde`, `dual1Htilde`, `dual1Ctilde`,
   `dual1Rtilde`, and `dual1Ahat`, `dual1Bhat`, `dual1Ghat`, `dual1Hhat`, `dual1Rhat`.
2. **Extremal solutions (`L1599–1612`)**: exact verification of `ex4XpM` (`= ex4Xpm`), `ex4XmM`,
   and `ex4Xmm` in `dareSolSet ex4A ex4B 1 ex4H`, their Loewner extremality, closed-loop spectra,
   `IsAlmostStabilizingSol ex4A ex4B 1 ex4H ex4XpM`, `IsAlmostAntistabilizingSol ex4A ex4B 1 ex4H
   ex4Xmm`, `minSpectrumNorm (dareClosedLoop ex4A ex4B 1 ex4Xmm) = 2`, and zero
   `dareNormalizedResidual`.
3. **Convergence guarantees (`L1614–1635`)**: `(90 : ℂ) • 1 ∈ dual2SuperSet ex4A (dareG ex4B 1)
   ex4H ∩ PSD`, controllability of `(ex4A, ex4B)`, Schur stability of `ex4F = [-0.58, -0.68]`,
   and order-2 / order-4 R-superlinear AFPI convergence (`cor4p3`, `thm4p2`, `thm4p4`).
4. **`L1624–1625` source discrepancy**: `ex4_Fhat_L1624_not_schurStable` proves that the literal
   `ex4Fhat_L1624 = [0.62, 0.52]` fails Schur stability for `(dual1Ahat, dual1Bhat)` (all
   eigenvalues have squared norm `718 / 325 > 1`), while `ex4_Fhat_corr_schurStable` verifies
   that the shifted gain `ex4Fhat_corr = [0.62 - 24/65, 0.52 - 16/65]` recovers the intended
   Schur-stable closed-loop matrix `dual1Atilde - dual1Btilde * ex4Fhat_L1624`.

## Main declarations

- `Papers.arxiv_2111_08923.ex4A`, `Papers.arxiv_2111_08923.ex4B`,
  `Papers.arxiv_2111_08923.ex4H`, `Papers.arxiv_2111_08923.ex4XpM`,
  `Papers.arxiv_2111_08923.ex4XmM`, `Papers.arxiv_2111_08923.ex4Xmm`,
  `Papers.arxiv_2111_08923.ex4F`, `Papers.arxiv_2111_08923.ex4Fhat_L1624`,
  `Papers.arxiv_2111_08923.ex4Fhat_corr`.
- `Papers.arxiv_2111_08923.ex4`,
  `Papers.arxiv_2111_08923.ex4_Fhat_L1624_not_schurStable`,
  `Papers.arxiv_2111_08923.ex4_Fhat_corr_schurStable`.

## Source correspondence

Anchored to `MaxSolDARE_1022_arxiv.tex`:
- `\label{ex4}` (`L1578–1650`): Example 5.4 and Table 1.

## Formalization notes

- `L1624–1625`: literal $\widehat{F} = [0.62, 0.52]$ stabilizes $(\widetilde{A}, \widetilde{B})$
  rather than $(\widehat{A}, \widehat{B})$ (`ex4_Fhat_L1624_not_schurStable`,
  `ex4_Fhat_corr_schurStable`; see `Papers/arxiv_2111_08923/README.md`).
-/

public section

open Filter Set
open scoped Topology Matrix MatrixOrder ComplexOrder ENNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2111_08923

/-! ### 1. Problem Data and Extremal Solutions -/

section Example4Data

/-- State matrix $A$ in Example 5.4. -/
noncomputable def ex4A : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(4 : ℂ), 3; ((-9 / 2 : ℝ) : ℂ), ((-7 / 2 : ℝ) : ℂ)]

/-- Definitional unfolding of `ex4A`. -/
theorem ex4A_def :
    ex4A = !![(4 : ℂ), 3; ((-9 / 2 : ℝ) : ℂ), ((-7 / 2 : ℝ) : ℂ)] := by rfl

/-- Input matrix $B$ in Example 5.4. -/
def ex4B : Matrix (Fin 2) (Fin 1) ℂ := !![6; -5]

/-- Definitional unfolding of `ex4B`. -/
theorem ex4B_def : ex4B = !![6; -5] := by rfl

/-- Cost matrix $H$ in Example 5.4. -/
def ex4H : Matrix (Fin 2) (Fin 2) ℂ := !![9, 6; 6, 4]

/-- Definitional unfolding of `ex4H`. -/
theorem ex4H_def : ex4H = !![9, 6; 6, 4] := by rfl

/-- Maximal and stabilizing solution $X_{+,M} = X_{+,m}$ in Example 5.4. -/
noncomputable def ex4XpM : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((9 / 2 + 9 / 8 * Real.sqrt 17 : ℝ) : ℂ), ((3 + 3 / 4 * Real.sqrt 17 : ℝ) : ℂ);
     ((3 + 3 / 4 * Real.sqrt 17 : ℝ) : ℂ), ((2 + Real.sqrt 17 / 2 : ℝ) : ℂ)]

/-- Definitional unfolding of `ex4XpM`. -/
theorem ex4XpM_def :
    ex4XpM =
      !![((9 / 2 + 9 / 8 * Real.sqrt 17 : ℝ) : ℂ), ((3 + 3 / 4 * Real.sqrt 17 : ℝ) : ℂ);
         ((3 + 3 / 4 * Real.sqrt 17 : ℝ) : ℂ), ((2 + Real.sqrt 17 / 2 : ℝ) : ℂ)] := by rfl

/-- Maximal negative semidefinite solution $X_{-,M}$ in Example 5.4. -/
noncomputable def ex4XmM : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((9 / 2 - 9 / 8 * Real.sqrt 17 : ℝ) : ℂ), ((3 - 3 / 4 * Real.sqrt 17 : ℝ) : ℂ);
     ((3 - 3 / 4 * Real.sqrt 17 : ℝ) : ℂ), ((2 - Real.sqrt 17 / 2 : ℝ) : ℂ)]

/-- Definitional unfolding of `ex4XmM`. -/
theorem ex4XmM_def :
    ex4XmM =
      !![((9 / 2 - 9 / 8 * Real.sqrt 17 : ℝ) : ℂ), ((3 - 3 / 4 * Real.sqrt 17 : ℝ) : ℂ);
         ((3 - 3 / 4 * Real.sqrt 17 : ℝ) : ℂ), ((2 - Real.sqrt 17 / 2 : ℝ) : ℂ)] := by rfl

/-- Minimal and antistabilizing solution $X_{-,m}$ in Example 5.4. -/
noncomputable def ex4Xmm : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((-103 / 12 - Real.sqrt 17 / 8 : ℝ) : ℂ), ((-39 / 4 - Real.sqrt 17 / 4 : ℝ) : ℂ);
     ((-39 / 4 - Real.sqrt 17 / 4 : ℝ) : ℂ), ((-43 / 4 - Real.sqrt 17 / 2 : ℝ) : ℂ)]

/-- Definitional unfolding of `ex4Xmm`. -/
theorem ex4Xmm_def :
    ex4Xmm =
      !![((-103 / 12 - Real.sqrt 17 / 8 : ℝ) : ℂ), ((-39 / 4 - Real.sqrt 17 / 4 : ℝ) : ℂ);
         ((-39 / 4 - Real.sqrt 17 / 4 : ℝ) : ℂ), ((-43 / 4 - Real.sqrt 17 / 2 : ℝ) : ℂ)] := by rfl

/-- Primal Schur-stabilizing gain $F = [-0.58, -0.68]$ (`L1615`). -/
noncomputable def ex4F : Matrix (Fin 1) (Fin 2) ℂ :=
  !![((-29 / 50 : ℝ) : ℂ), ((-17 / 25 : ℝ) : ℂ)]

/-- Definitional unfolding of `ex4F`. -/
theorem ex4F_def : ex4F = !![((-29 / 50 : ℝ) : ℂ), ((-17 / 25 : ℝ) : ℂ)] := by rfl

/-- Literal gain $\widehat{F} = [0.62, 0.52]$ printed at `MaxSolDARE_1022_arxiv.tex` line 1624
(stabilizing $(\widetilde{A}, \widetilde{B})$ rather than $(\widehat{A}, \widehat{B})$). -/
noncomputable def ex4Fhat_L1624 : Matrix (Fin 1) (Fin 2) ℂ :=
  !![((31 / 50 : ℝ) : ℂ), ((13 / 25 : ℝ) : ℂ)]

/-- Definitional unfolding of `ex4Fhat_L1624`. -/
theorem ex4Fhat_L1624_def :
    ex4Fhat_L1624 = !![((31 / 50 : ℝ) : ℂ), ((13 / 25 : ℝ) : ℂ)] := by rfl

/-- Corrected dual gain `ex4Fhat_L1624 - (dual1Rhat)⁻¹ * dual1Ctilde` stabilizing
`(dual1Ahat ex4A ex4B 1 ex4H, dual1Bhat ex4A ex4B)` (`L1624–1625` repair). -/
noncomputable def ex4Fhat_corr : Matrix (Fin 1) (Fin 2) ℂ :=
  !![((31 / 50 - 24 / 65 : ℝ) : ℂ), ((13 / 25 - 16 / 65 : ℝ) : ℂ)]

/-- Definitional unfolding of `ex4Fhat_corr`. -/
theorem ex4Fhat_corr_def :
    ex4Fhat_corr = !![((31 / 50 - 24 / 65 : ℝ) : ℂ), ((13 / 25 - 16 / 65 : ℝ) : ℂ)] := by rfl

end Example4Data

/-! ### 2. Private `2 × 2` Spectral, Schur-Cohn, and Positivity Helpers -/

section Example4Helpers

private lemma mem_spectrum_iff_det_sub_eq_zero {k : Type*} [Fintype k] [DecidableEq k]
    (M : Matrix k k ℂ) (lam : ℂ) :
    lam ∈ spectrum ℂ M ↔ (lam • (1 : Matrix k k ℂ) - M).det = 0 := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, Algebra.algebraMap_eq_smul_one,
    isUnit_iff_ne_zero, not_not]

private lemma spectrum_fin_two_of_charpoly {M : Matrix (Fin 2) (Fin 2) ℂ} {r₁ r₂ : ℂ}
    (hchar : ∀ lam : ℂ, (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M).det =
      (lam - r₁) * (lam - r₂)) :
    spectrum ℂ M = {r₁, r₂} := by
  ext lam
  rw [mem_spectrum_iff_det_sub_eq_zero, hchar lam, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

private lemma real_fin_two_quad_identity (a b d : ℝ) (x : Fin 2 → ℂ) :
    let M : Matrix (Fin 2) (Fin 2) ℂ := !![(a : ℂ), (b : ℂ); (b : ℂ), (d : ℂ)]
    (star x ⬝ᵥ (M *ᵥ x)).im = 0 ∧
      a * (star x ⬝ᵥ (M *ᵥ x)).re =
        ‖(a : ℂ) * x 0 + (b : ℂ) * x 1‖ ^ 2 + (a * d - b ^ 2) * ‖x 1‖ ^ 2 := by
  intro M
  have hre : (star x ⬝ᵥ (M *ᵥ x)).re =
      a * ((x 0).re ^ 2 + (x 0).im ^ 2) +
        2 * b * ((x 0).re * (x 1).re + (x 0).im * (x 1).im) +
        d * ((x 1).re ^ 2 + (x 1).im ^ 2) := by
    simp only [M, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  have him : (star x ⬝ᵥ (M *ᵥ x)).im = 0 := by
    simp only [M, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  refine ⟨him, ?_⟩
  have hnorm0 : ‖(a : ℂ) * x 0 + (b : ℂ) * x 1‖ ^ 2 =
      (a * (x 0).re + b * (x 1).re) ^ 2 + (a * (x 0).im + b * (x 1).im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hnorm1 : ‖x 1‖ ^ 2 = (x 1).re ^ 2 + (x 1).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hre, hnorm0, hnorm1]
  ring

private lemma posSemidef_real_fin_two {a b d : ℝ} (ha : 0 < a) (hdet : 0 ≤ a * d - b ^ 2) :
    (!![(a : ℂ), (b : ℂ); (b : ℂ), (d : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![(a : ℂ), (b : ℂ); (b : ℂ), (d : ℂ)]
  have hher : M.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hher fun x ↦ ?_
  obtain ⟨him, hquad⟩ := real_fin_two_quad_identity a b d x
  have hmul_nn : 0 ≤ a * (star x ⬝ᵥ (M *ᵥ x)).re := by
    rw [hquad]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg _))
  have hre_nn : 0 ≤ (star x ⬝ᵥ (M *ᵥ x)).re :=
    (mul_nonneg_iff_of_pos_left ha).mp hmul_nn
  exact Complex.nonneg_iff.mpr ⟨hre_nn, him.symm⟩

private lemma posDef_real_fin_two {a b d : ℝ} (ha : 0 < a) (hdet : 0 < a * d - b ^ 2) :
    (!![(a : ℂ), (b : ℂ); (b : ℂ), (d : ℂ)] : Matrix (Fin 2) (Fin 2) ℂ).PosDef := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := !![(a : ℂ), (b : ℂ); (b : ℂ), (d : ℂ)]
  have hher : M.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hher fun x hx ↦ ?_
  obtain ⟨him, hquad⟩ := real_fin_two_quad_identity a b d x
  have hmul_pos : 0 < a * (star x ⬝ᵥ (M *ᵥ x)).re := by
    rw [hquad]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> assumption)
      have hterm0 : 0 < ‖(a : ℂ) * x 0 + (b : ℂ) * x 1‖ ^ 2 := by
        rw [hx1, mul_zero, add_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha.le]
        exact sq_pos_of_pos (mul_pos ha (norm_pos_iff.mpr hx0))
      linarith [mul_nonneg hdet.le (sq_nonneg ‖x 1‖)]
    · have hterm1 : 0 < (a * d - b ^ 2) * ‖x 1‖ ^ 2 :=
        mul_pos hdet (sq_pos_of_pos (norm_pos_iff.mpr hx1))
      linarith [sq_nonneg ‖(a : ℂ) * x 0 + (b : ℂ) * x 1‖]
  have hre_pos : 0 < (star x ⬝ᵥ (M *ᵥ x)).re :=
    (mul_pos_iff_of_pos_left ha).mp hmul_pos
  exact Complex.pos_iff.mpr ⟨hre_pos, him.symm⟩

private lemma isComplexSchurStable_fin_two_of_real_trace_det {M : Matrix (Fin 2) (Fin 2) ℂ}
    {t d : ℝ} (hchar : ∀ lam : ℂ, (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M).det =
      lam ^ 2 - (t : ℂ) * lam + (d : ℂ))
    (hd : |d| < 1) (ht : |t| < 1 + d) :
    M.IsComplexSchurStable := by
  rw [Matrix.isComplexSchurStable_iff_forall_mem_spectrum_norm_lt_one]
  intro lam hlam
  rw [mem_spectrum_iff_det_sub_eq_zero, hchar lam] at hlam
  have hsq : (lam - ((t / 2 : ℝ) : ℂ)) ^ 2 = ((t ^ 2 / 4 - d : ℝ) : ℂ) := by
    push_cast; linear_combination hlam
  by_cases hdisc : t ^ 2 < 4 * d
  · let s : ℝ := Real.sqrt (d - t ^ 2 / 4)
    have hs_sq : s ^ 2 = d - t ^ 2 / 4 := Real.sq_sqrt (by linarith)
    have hsq_c : (lam - ((t / 2 : ℝ) : ℂ)) ^ 2 = (((s : ℂ) * Complex.I)) ^ 2 := by
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hs_sq, hsq]
      push_cast; ring
    have hsub := sq_eq_sq_iff_eq_or_eq_neg.mp hsq_c
    have hre : lam.re = t / 2 := by
      rcases hsub with h | h <;>
        have hr := congrArg Complex.re h <;>
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.neg_re, mul_zero, mul_one] at hr <;>
        linarith
    have him : lam.im = s ∨ lam.im = -s := by
      rcases hsub with h | h <;>
        have hi := congrArg Complex.im h <;>
        simp only [Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.neg_im, mul_zero, mul_one] at hi
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have hns : ‖lam‖ ^ 2 = d := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre]
      rcases him with hi | hi <;> rw [hi] <;> nlinarith
    have hd1 : d < 1 := (abs_lt.mp hd).2
    nlinarith [norm_nonneg lam]
  · let s : ℝ := Real.sqrt (t ^ 2 / 4 - d)
    have hs_sq : s ^ 2 = t ^ 2 / 4 - d := Real.sq_sqrt (by linarith)
    have hsq_c : (lam - ((t / 2 : ℝ) : ℂ)) ^ 2 = (s : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow, hs_sq, hsq]
    have hsub := sq_eq_sq_iff_eq_or_eq_neg.mp hsq_c
    have him : lam.im = 0 := by
      rcases hsub with h | h <;>
        have hi := congrArg Complex.im h <;>
        simp only [Complex.sub_im, Complex.ofReal_im, Complex.neg_im] at hi <;>
        linarith
    have hreal : lam.re ^ 2 - t * lam.re + d = 0 := by
      have hre := congrArg Complex.re hlam
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, sq, Complex.ofReal_re,
        Complex.ofReal_im, him, mul_zero, sub_zero, Complex.zero_re] at hre
      linarith
    have ⟨hd_gt, hd_lt⟩ := abs_lt.mp hd
    have ⟨ht_gt, ht_lt⟩ := abs_lt.mp ht
    have h1_sub : 0 < 1 - t + d := by linarith
    have h1_add : 0 < 1 + t + d := by linarith
    have h2_sub : 0 < 2 - t := by linarith
    have h2_add : 0 < 2 + t := by linarith
    have hlt1 : lam.re < 1 := by
      by_contra hge
      push Not at hge
      have hid : (lam.re - 1) * (lam.re + 1 - t) + (1 - t + d) = 0 := by
        linear_combination hreal
      nlinarith
    have hgt1 : -1 < lam.re := by
      by_contra hle
      push Not at hle
      have hid : (-lam.re - 1) * (-lam.re + 1 + t) + (1 + t + d) = 0 := by
        linear_combination hreal
      nlinarith
    have hnorm : ‖lam‖ = |lam.re| := by
      rw [← Real.sqrt_sq (norm_nonneg lam), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        him, mul_zero, add_zero, ← sq, Real.sqrt_sq_eq_abs]
    rw [hnorm]
    exact abs_lt.mpr ⟨hgt1, hlt1⟩

end Example4Helpers

/-! ### 3. Dual Coefficients, Extremal Solutions, Convergence, and Discrepancy (`L1624–1625`) -/

section Example4Proofs

private lemma ex4H_psd : ex4H.PosSemidef := by
  have heq : ex4H = (!![(3 : ℂ), 2])ᴴ * !![(3 : ℂ), 2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ex4H, Matrix.mul_apply] <;> norm_num
  exact heq ▸ Matrix.posSemidef_conjTranspose_mul_self _

private lemma ex4A_conj :
    ex4Aᴴ = !![(4 : ℂ), ((-9 / 2 : ℝ) : ℂ); 3, ((-7 / 2 : ℝ) : ℂ)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ex4A]

private lemma ex4B_conj : ex4Bᴴ = !![(6 : ℂ), -5] := by
  ext i j; fin_cases i; fin_cases j <;> simp [ex4B]

private lemma ex4A_inv : ex4A⁻¹ = !![7, 6; -9, -8] := by
  refine (isUnit_and_inv_eq_of_mul_eq_one ?_).2
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex4A, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma ex4A_isUnit : IsUnit ex4A := by
  refine (isUnit_and_inv_eq_of_mul_eq_one (N := !![7, 6; -9, -8]) ?_).1
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ex4A, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

private lemma ex4G_eq : dareG ex4B (1 : Matrix (Fin 1) (Fin 1) ℂ) = !![36, -30; -30, 25] := by
  rw [dareG_one_right]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ex4B, Matrix.mul_apply] <;> norm_num

private lemma ex4_dual_coeffs :
    dual1Atilde ex4A = !![7, 6; -9, -8] ∧
      dual1Btilde ex4A ex4B = !![12; -14] ∧
      dual1Htilde ex4A ex4H = ex4H ∧
      dual1Ctilde ex4A ex4B ex4H = !![24, 16] ∧
      dual1Rtilde ex4A ex4B 1 ex4H = !![65] ∧
      dual1Bhat ex4A ex4B = !![12; -14] ∧
      dual1Rhat ex4A ex4B 1 ex4H = !![65] ∧
      dual1Ahat ex4A ex4B 1 ex4H =
        !![((167 / 65 : ℝ) : ℂ), ((198 / 65 : ℝ) : ℂ);
           ((-249 / 65 : ℝ) : ℂ), ((-296 / 65 : ℝ) : ℂ)] ∧
      dual1Ghat ex4A ex4B 1 ex4H =
        !![((144 / 65 : ℝ) : ℂ), ((-168 / 65 : ℝ) : ℂ);
           ((-168 / 65 : ℝ) : ℂ), ((196 / 65 : ℝ) : ℂ)] ∧
      dual1Hhat ex4A ex4B 1 ex4H = ((1 / 65 : ℝ) : ℂ) • ex4H := by
  have hAt : dual1Atilde ex4A = !![7, 6; -9, -8] := by rw [dual1Atilde_def, ex4A_inv]
  have hBt : dual1Btilde ex4A ex4B = !![12; -14] := by
    rw [dual1Btilde_def, ex4A_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex4B, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hHt : dual1Htilde ex4A ex4H = ex4H := by
    rw [dual1Htilde_def, conjInv_def, ex4A_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex4H, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num [map_ofNat, map_neg]
  have hCt : dual1Ctilde ex4A ex4B ex4H = !![24, 16] := by
    rw [dual1Ctilde_def, hHt, ex4B_conj]
    ext i j; fin_cases i; fin_cases j <;>
      simp [ex4H, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hRt : dual1Rtilde ex4A ex4B 1 ex4H = !![65] := by
    rw [dual1Rtilde_def, hCt]
    ext i j; fin_cases i; fin_cases j
    simp [ex4B]; norm_num
  have hBh : dual1Bhat ex4A ex4B = !![12; -14] := by rw [dual1Bhat_def, ← dual1Btilde_def, hBt]
  have hRh : dual1Rhat ex4A ex4B 1 ex4H = !![65] := by
    simpa only [dual1Rhat_def, dual1Rtilde_def, dual1Ctilde_def, dual1Htilde_def] using hRt
  have hRh_inv : (dual1Rhat ex4A ex4B 1 ex4H)⁻¹ = !![((1 / 65 : ℝ) : ℂ)] := by
    refine (isUnit_and_inv_eq_of_mul_eq_one ?_).2
    rw [hRh]
    ext i j; fin_cases i; fin_cases j; simp
  have hAh : dual1Ahat ex4A ex4B 1 ex4H =
      !![((167 / 65 : ℝ) : ℂ), ((198 / 65 : ℝ) : ℂ);
         ((-249 / 65 : ℝ) : ℂ), ((-296 / 65 : ℝ) : ℂ)] := by
    rw [dual1Ahat_eq_tilde ex4A ex4B Matrix.PosDef.one ex4H_psd, hAt, hBt, hCt,
      show dual1Rtilde ex4A ex4B 1 ex4H = dual1Rhat ex4A ex4B 1 ex4H by
        simp [dual1Rtilde_def, dual1Rhat_def, dual1Ctilde_def, dual1Htilde_def], hRh_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp <;> norm_num
  have hGh : dual1Ghat ex4A ex4B 1 ex4H =
      !![((144 / 65 : ℝ) : ℂ), ((-168 / 65 : ℝ) : ℂ);
         ((-168 / 65 : ℝ) : ℂ), ((196 / 65 : ℝ) : ℂ)] := by
    rw [dual1Ghat_eq_dareG ex4A ex4B Matrix.PosDef.one ex4H_psd, dareG_def, hBh, hRh_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply] <;> norm_num
  have hHh : dual1Hhat ex4A ex4B 1 ex4H = ((1 / 65 : ℝ) : ℂ) • ex4H := by
    rw [dual1Hhat_eq_tilde ex4A ex4B Matrix.PosDef.one ex4H_psd, hHt, hCt,
      show dual1Rtilde ex4A ex4B 1 ex4H = dual1Rhat ex4A ex4B 1 ex4H by
        simp [dual1Rtilde_def, dual1Rhat_def, dual1Ctilde_def, dual1Htilde_def], hRh_inv]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex4H, Matrix.mul_apply] <;> norm_num
  exact ⟨hAt, hBt, hHt, hCt, hRt, hBh, hRh, hAh, hGh, hHh⟩

private lemma ex4_smul_H_unit_and_inv {c : ℝ} (hc : 1 + 64 * c ≠ 0) :
    IsUnit (1 + dareG ex4B (1 : Matrix (Fin 1) (Fin 1) ℂ) * ((c : ℂ) • ex4H)) ∧
      (1 + dareG ex4B (1 : Matrix (Fin 1) (Fin 1) ℂ) * ((c : ℂ) • ex4H))⁻¹ =
        1 - ((c / (1 + 64 * c) : ℝ) : ℂ) • (dareG ex4B 1 * ex4H) := by
  refine isUnit_and_inv_eq_of_mul_eq_one ?_
  have hGH : (dareG ex4B 1 * ex4H) * (dareG ex4B 1 * ex4H) = (64 : ℂ) • (dareG ex4B 1 * ex4H) := by
    rw [ex4G_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex4H, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hmul : (1 + (c : ℂ) • (dareG ex4B 1 * ex4H)) *
      (1 - ((c / (1 + 64 * c) : ℝ) : ℂ) • (dareG ex4B 1 * ex4H)) = 1 := by
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      smul_mul_smul_comm, hGH, smul_smul]
    have hcoeff : (c : ℂ) + (-((c / (1 + 64 * c) : ℝ) : ℂ) +
        -((c : ℂ) * ((c / (1 + 64 * c) : ℝ) : ℂ) * 64)) = 0 := by
      have hs : c / (1 + 64 * c) * (1 + 64 * c) = c := div_mul_cancel₀ c hc
      exact_mod_cast (by linear_combination -hs :
        c + (-(c / (1 + 64 * c)) + -(c * (c / (1 + 64 * c)) * 64)) = 0)
    trans 1 + ((c : ℂ) + (-((c / (1 + 64 * c) : ℝ) : ℂ) +
        -((c : ℂ) * ((c / (1 + 64 * c) : ℝ) : ℂ) * 64))) • (dareG ex4B 1 * ex4H)
    · module
    · rw [hcoeff, zero_smul, add_zero]
  simpa only [mul_smul_comm] using hmul

private lemma ex4_smul_H_inv {c : ℝ} (hc : 1 + 64 * c ≠ 0) :
    (1 + dareG ex4B (1 : Matrix (Fin 1) (Fin 1) ℂ) * ((c : ℂ) • ex4H))⁻¹ =
      1 - ((c / (1 + 64 * c) : ℝ) : ℂ) • (dareG ex4B 1 * ex4H) :=
  (ex4_smul_H_unit_and_inv hc).2

private lemma ex4_smul_H_dareMap {c : ℝ} (hc : 1 + 64 * c ≠ 0) :
    dareMap ex4A (dareG ex4B 1) ex4H ((c : ℂ) • ex4H) =
      ((1 + c / (1 + 64 * c) : ℝ) : ℂ) • ex4H := by
  have hAtHA : ex4Aᴴ * ex4H * ex4A = ex4H := by
    rw [ex4A_conj]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex4A, ex4H, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hGH_eq : ex4Aᴴ * (ex4H * ((dareG ex4B 1 * ex4H) * ex4A)) = (64 : ℂ) • ex4H := by
    rw [ex4G_eq, ex4A_conj]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex4A, ex4H, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [dareMap_def, ex4_smul_H_inv hc, mul_smul_comm, smul_mul_assoc]
  rw [Matrix.mul_sub, Matrix.mul_one, mul_smul_comm, smul_mul_assoc, Matrix.sub_mul, smul_mul_assoc]
  simp only [Matrix.mul_assoc] at hAtHA hGH_eq ⊢
  rw [hAtHA, hGH_eq, smul_sub, smul_smul, smul_smul]
  have h1 : ((c : ℂ) - (c : ℂ) * ((c / (1 + 64 * c) : ℝ) : ℂ) * 64) + 1 =
      ((1 + c / (1 + 64 * c) : ℝ) : ℂ) := by
    have hs : c / (1 + 64 * c) * (1 + 64 * c) = c := div_mul_cancel₀ c hc
    exact_mod_cast (by linear_combination -hs :
      (c - c * (c / (1 + 64 * c)) * 64) + 1 = 1 + c / (1 + 64 * c))
  calc (c : ℂ) • ex4H - ((c : ℂ) * ((c / (1 + 64 * c) : ℝ) : ℂ) * 64) • ex4H + ex4H
      = (((c : ℂ) - (c : ℂ) * ((c / (1 + 64 * c) : ℝ) : ℂ) * 64) + 1) • ex4H := by
          rw [add_smul, sub_smul, one_smul]
    _ = ((1 + c / (1 + 64 * c) : ℝ) : ℂ) • ex4H := by rw [h1]

private lemma ex4_smul_H_closedLoop {c : ℝ} (hc : 1 + 64 * c ≠ 0) :
    (1 + dareG ex4B 1 * ((c : ℂ) • ex4H))⁻¹ * ex4A =
      ex4A - ((c / (1 + 64 * c) : ℝ) : ℂ) • (dareG ex4B 1 * ex4H * ex4A) := by
  rw [ex4_smul_H_inv hc, Matrix.sub_mul, Matrix.one_mul, smul_mul_assoc]

private lemma ex4XpM_eq_smul : ex4XpM = ((1 / 2 + Real.sqrt 17 / 8 : ℝ) : ℂ) • ex4H := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ex4XpM, ex4H] <;> ring

private lemma ex4XmM_eq_smul : ex4XmM = ((1 / 2 - Real.sqrt 17 / 8 : ℝ) : ℂ) • ex4H := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ex4XmM, ex4H] <;> ring

private lemma ex4XpM_psd : ex4XpM.PosSemidef := by
  rw [ex4XpM_eq_smul]
  exact ex4H_psd.smul (Complex.nonneg_iff.mpr
    ⟨by rw [Complex.ofReal_re]; positivity, (Complex.ofReal_im _).symm⟩)

private lemma ex4XmM_neg_psd : (-ex4XmM).PosSemidef := by
  have h17 : (4 : ℝ) < Real.sqrt 17 := by
    have hsq : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 17]
  rw [ex4XmM_eq_smul, ← neg_smul, ← Complex.ofReal_neg]
  exact ex4H_psd.smul (Complex.nonneg_iff.mpr
    ⟨by rw [Complex.ofReal_re]; linarith, (Complex.ofReal_im _).symm⟩)

private lemma ex4XpM_sol_and_cl :
    ex4XpM ∈ dareSolSet ex4A ex4B 1 ex4H ∧
      spectrum ℂ (dareClosedLoop ex4A ex4B 1 ex4XpM) =
        {(-1 / 2 : ℂ), ((33 - 8 * Real.sqrt 17 : ℝ) : ℂ)} ∧
      (dareClosedLoop ex4A ex4B 1 ex4XpM).IsComplexSchurStable := by
  let c : ℝ := 1 / 2 + Real.sqrt 17 / 8
  have hsq17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hc_ne : 1 + 64 * c ≠ 0 := by positivity
  have hquad : 1 + c / (1 + 64 * c) = c := by
    rw [add_comm, ← eq_sub_iff_add_eq, div_eq_iff hc_ne]
    dsimp [c]
    rw [← sub_eq_zero]; ring_nf; rw [hsq17]; ring
  have hsol : ex4XpM ∈ dareSolSet ex4A ex4B 1 ex4H := by
    rw [mem_dareSolSet_iff]
    refine ⟨inDareDom_of_posSemidef Matrix.PosDef.one ex4B ex4XpM_psd, ?_⟩
    rw [dareOp_def, ex4XpM_eq_smul, ex4_smul_H_dareMap hc_ne, hquad]
  have hfrac : c / (1 + 64 * c) = (Real.sqrt 17 - 4) / 8 := by
    rw [div_eq_iff hc_ne]
    dsimp [c]
    rw [← sub_eq_zero]; ring_nf; rw [hsq17]; ring
  have hcl_eq : dareClosedLoop ex4A ex4B 1 ex4XpM =
      ex4A - (((Real.sqrt 17 - 4) / 8 : ℝ) : ℂ) •
        (dareG ex4B 1 * ex4H * ex4A) := by
    rw [dareClosedLoop_eq_inv_one_add_dareG_mul ex4A Matrix.PosDef.one
      (inDareDom_of_posSemidef Matrix.PosDef.one ex4B ex4XpM_psd), ex4XpM_eq_smul,
      ex4_smul_H_closedLoop hc_ne, hfrac]
  have hGHA : dareG ex4B 1 * ex4H * ex4A = !![144, 96; -120, -80] := by
    rw [ex4G_eq]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex4A, ex4H, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hchar : ∀ lam : ℂ,
      (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - dareClosedLoop ex4A ex4B 1 ex4XpM).det =
        (lam - (-1 / 2 : ℂ)) * (lam - ((33 - 8 * Real.sqrt 17 : ℝ) : ℂ)) := by
    intro lam
    rw [hcl_eq, hGHA, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, ex4A, smul_eq_mul, mul_one,
      mul_zero, ↓reduceIte, zero_ne_one, one_ne_zero]
    push_cast; ring
  have hspec := spectrum_fin_two_of_charpoly hchar
  have h17_bounds : (4 : ℝ) < Real.sqrt 17 ∧ Real.sqrt 17 < 33 / 8 := by
    refine ⟨?_, ?_⟩ <;> nlinarith [Real.sqrt_nonneg 17, hsq17]
  have hschur : (dareClosedLoop ex4A ex4B 1 ex4XpM).IsComplexSchurStable := by
    rw [Matrix.isComplexSchurStable_iff_forall_mem_spectrum_norm_lt_one, hspec]
    rintro lam (rfl | rfl)
    · norm_num
    · rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [h17_bounds.2])]
      linarith [h17_bounds.1]
  exact ⟨hsol, hspec, hschur⟩

private lemma ex4XpM_eq_Xpm :
    Matrix.hermitianLoewnerLim (dareFPI ex4A (dareG ex4B 1) ex4H 0) = ex4XpM := by
  let c : ℕ → ℝ := Nat.rec 0 (fun _ ck ↦ 1 + ck / (1 + 64 * ck))
  let c_lim : ℝ := 1 / 2 + Real.sqrt 17 / 8
  have hsq17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hc_lim_fp : 1 + c_lim / (1 + 64 * c_lim) = c_lim := by
    rw [add_comm, ← eq_sub_iff_add_eq, div_eq_iff (show 1 + 64 * c_lim ≠ 0 by
      dsimp [c_lim]; positivity)]
    dsimp [c_lim]
    rw [← sub_eq_zero]; ring_nf; rw [hsq17]; ring
  have hc_bounds : ∀ k : ℕ, 0 ≤ c k ∧ c k < c_lim := fun k ↦ by
    induction k with
    | zero => exact ⟨le_rfl, by dsimp [c_lim]; positivity⟩
    | succ k ih =>
        have hck0 : 0 ≤ c k := ih.1
        have h1ck : 0 < 1 + 64 * c k := by linarith
        have h1cl : 0 < 1 + 64 * c_lim := by dsimp [c_lim]; positivity
        refine ⟨show 0 ≤ 1 + c k / (1 + 64 * c k) by positivity, ?_⟩
        change 1 + c k / (1 + 64 * c k) < c_lim
        rw [← hc_lim_fp]
        have hdiff : (1 + c_lim / (1 + 64 * c_lim)) - (1 + c k / (1 + 64 * c k)) =
            (c_lim - c k) / ((1 + 64 * c_lim) * (1 + 64 * c k)) := by
          rw [add_sub_add_left_eq_sub, div_sub_div _ _ h1cl.ne' h1ck.ne']; congr 1; ring
        have hpos : 0 < (c_lim - c k) / ((1 + 64 * c_lim) * (1 + 64 * c k)) :=
          div_pos (sub_pos.mpr ih.2) (mul_pos h1cl h1ck)
        linarith
  have hFPI_eq : ∀ k : ℕ, dareFPI ex4A (dareG ex4B 1) ex4H 0 k = Complex.ofReal (c k) • ex4H := by
    intro k
    induction k with
    | zero => simp [c]
    | succ k ih =>
        rw [dareFPI_succ, ih, ex4_smul_H_dareMap (by linarith [(hc_bounds k).1])]
  let r : ℝ := 1 / (1 + 64 * c_lim)
  have hr_pos : 0 < r := by dsimp [r, c_lim]; positivity
  have hr_lt1 : r < 1 := by
    dsimp [r]
    rw [div_lt_one (by dsimp [c_lim]; positivity)]
    dsimp [c_lim]
    linarith [Real.sqrt_nonneg 17]
  have herr : ∀ k : ℕ, c_lim - c k ≤ c_lim * r ^ k := fun k ↦ by
    induction k with
    | zero => simp [c]
    | succ k ih =>
        have h1ck : 0 < 1 + 64 * c k := by linarith [(hc_bounds k).1]
        have h1cl : 0 < 1 + 64 * c_lim := by dsimp [c_lim]; positivity
        change c_lim - (1 + c k / (1 + 64 * c k)) ≤ c_lim * r ^ (k + 1)
        conv_lhs => rw [← hc_lim_fp]
        have hdiff : (1 + c_lim / (1 + 64 * c_lim)) - (1 + c k / (1 + 64 * c k)) =
            (c_lim - c k) / ((1 + 64 * c_lim) * (1 + 64 * c k)) := by
          rw [add_sub_add_left_eq_sub, div_sub_div _ _ h1cl.ne' h1ck.ne']; congr 1; ring
        rw [hdiff, pow_succ, ← mul_assoc]
        have h1 : (c_lim - c k) / ((1 + 64 * c_lim) * (1 + 64 * c k)) ≤
            (c_lim - c k) * r := by
          dsimp [r]
          rw [mul_one_div]
          exact div_le_div_of_nonneg_left (sub_nonneg.mpr (hc_bounds k).2.le) h1cl
            (by nlinarith [(hc_bounds k).1])
        exact h1.trans (mul_le_mul_of_nonneg_right ih hr_pos.le)
  have htend_c : Tendsto c atTop (𝓝 c_lim) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Tendsto (fun k : ℕ ↦ c_lim * r ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := c_lim)).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1)
    refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hzero
    rw [Real.norm_of_nonpos (sub_nonpos.mpr (hc_bounds k).2.le), neg_sub]
    exact herr k
  have htend : Tendsto (dareFPI ex4A (dareG ex4B 1) ex4H 0) atTop (𝓝 ex4XpM) := by
    have h1 : Tendsto (fun k : ℕ ↦ Complex.ofReal (c k) • ex4H) atTop (𝓝 ((c_lim : ℂ) • ex4H)) :=
      (Complex.continuous_ofReal.tendsto c_lim |>.comp htend_c).smul tendsto_const_nhds
    rw [← ex4XpM_eq_smul] at h1
    exact h1.congr fun k ↦ (hFPI_eq k).symm
  exact Matrix.hermitianLoewnerLim_eq_of_tendsto htend

private lemma ex4_dual_smul_H_dareMap {d : ℝ} (hd : 65 + 64 * d ≠ 0) :
    dareMap (dual1Ahat ex4A ex4B 1 ex4H) (dual1Ghat ex4A ex4B 1 ex4H)
        (dual1Hhat ex4A ex4B 1 ex4H) ((d : ℂ) • ex4H) =
      (((1 + d) / (65 + 64 * d) : ℝ) : ℂ) • ex4H := by
  obtain ⟨_, _, _, _, _, _, _, hAh, hGh, hHh⟩ := ex4_dual_coeffs
  have hGhatH : (dual1Ghat ex4A ex4B 1 ex4H * ex4H) * (dual1Ghat ex4A ex4B 1 ex4H * ex4H) =
      ((64 / 65 : ℝ) : ℂ) • (dual1Ghat ex4A ex4B 1 ex4H * ex4H) := by
    rw [hGh]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex4H, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hinv_d : (1 + dual1Ghat ex4A ex4B 1 ex4H * ((d : ℂ) • ex4H))⁻¹ =
      1 - ((d / (1 + (64 / 65 : ℝ) * d) : ℝ) : ℂ) • (dual1Ghat ex4A ex4B 1 ex4H * ex4H) := by
    refine (isUnit_and_inv_eq_of_mul_eq_one ?_).2
    have hne' : 1 + (64 / 65 : ℝ) * d ≠ 0 := by
      intro h; apply hd; linear_combination 65 * h
    have hs : d / (1 + (64 / 65 : ℝ) * d) * (1 + (64 / 65 : ℝ) * d) = d :=
      div_mul_cancel₀ d hne'
    have hcoeff : (d : ℂ) + (-((d / (1 + (64 / 65 : ℝ) * d) : ℝ) : ℂ) +
        -((d : ℂ) * ((d / (1 + (64 / 65 : ℝ) * d) : ℝ) : ℂ) * ((64 / 65 : ℝ) : ℂ))) = 0 :=
      mod_cast (by linear_combination -hs :
        d + (-(d / (1 + (64 / 65 : ℝ) * d)) +
          -(d * (d / (1 + (64 / 65 : ℝ) * d)) * (64 / 65 : ℝ))) = 0)
    rw [mul_smul_comm]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
      smul_mul_smul_comm, hGhatH, smul_smul]
    trans 1 + ((d : ℂ) + (-((d / (1 + (64 / 65 : ℝ) * d) : ℝ) : ℂ) +
        -((d : ℂ) * ((d / (1 + (64 / 65 : ℝ) * d) : ℝ) : ℂ) * ((64 / 65 : ℝ) : ℂ)))) •
          (dual1Ghat ex4A ex4B 1 ex4H * ex4H)
    · module
    · rw [hcoeff, zero_smul, add_zero]
  have hAh_conj : (dual1Ahat ex4A ex4B 1 ex4H)ᴴ =
      !![((167 / 65 : ℝ) : ℂ), ((-249 / 65 : ℝ) : ℂ);
         ((198 / 65 : ℝ) : ℂ), ((-296 / 65 : ℝ) : ℂ)] := by
    rw [hAh]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hAtHA : (dual1Ahat ex4A ex4B 1 ex4H)ᴴ * ex4H * dual1Ahat ex4A ex4B 1 ex4H =
      ((1 / 65 ^ 2 : ℝ) : ℂ) • ex4H := by
    rw [hAh_conj, hAh]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex4H, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hGH_eq : (dual1Ahat ex4A ex4B 1 ex4H)ᴴ *
      (ex4H * ((dual1Ghat ex4A ex4B 1 ex4H * ex4H) * dual1Ahat ex4A ex4B 1 ex4H)) =
      ((64 / 65 ^ 3 : ℝ) : ℂ) • ex4H := by
    rw [hAh_conj, hAh, hGh]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex4H, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  rw [dareMap_def, hinv_d, hHh, mul_smul_comm, smul_mul_assoc,
    Matrix.mul_sub, Matrix.mul_one, mul_smul_comm, smul_mul_assoc, Matrix.sub_mul, smul_mul_assoc]
  simp only [Matrix.mul_assoc] at hAtHA hGH_eq ⊢
  rw [hAtHA, hGH_eq, smul_sub, smul_smul, smul_smul, smul_smul, ← sub_smul, ← add_smul]
  congr 1
  have hne' : 1 + (64 / 65 : ℝ) * d ≠ 0 := by
    intro h; apply hd; linear_combination 65 * h
  have hs65 : d / (1 + (64 / 65 : ℝ) * d) * (65 + 64 * d) = 65 * d := by
    linear_combination 65 * div_mul_cancel₀ d hne'
  exact_mod_cast (by
    rw [eq_div_iff hd]
    linear_combination -(64 / 65 ^ 3 : ℝ) * d * hs65 :
      d * (1 / 65 ^ 2 : ℝ) - d * (d / (1 + (64 / 65 : ℝ) * d)) * (64 / 65 ^ 3 : ℝ) + 1 / 65 =
        (1 + d) / (65 + 64 * d))

private lemma ex4XmM_sol_and_max :
    ex4XmM ∈ dareSolSet ex4A ex4B 1 ex4H ∧
      -Matrix.hermitianLoewnerLim
        (dareFPI (dual1Ahat ex4A ex4B 1 ex4H) (dual1Ghat ex4A ex4B 1 ex4H)
          (dual1Hhat ex4A ex4B 1 ex4H) 0) = ex4XmM := by
  let c : ℝ := 1 / 2 - Real.sqrt 17 / 8
  have hsq17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have h17_gt4 : (4 : ℝ) < Real.sqrt 17 := by nlinarith [Real.sqrt_nonneg 17, hsq17]
  have hc_ne : 1 + 64 * c ≠ 0 := by
    dsimp [c]
    have hdiff : 1 + 64 * (1 / 2 - Real.sqrt 17 / 8) = 33 - 8 * Real.sqrt 17 := by ring
    intro h0
    nlinarith [Real.sqrt_nonneg 17, hsq17]
  have hquad : 1 + c / (1 + 64 * c) = c := by
    rw [add_comm, ← eq_sub_iff_add_eq, div_eq_iff hc_ne]
    dsimp [c]
    rw [← sub_eq_zero]; ring_nf; rw [hsq17]; ring
  have hsol : ex4XmM ∈ dareSolSet ex4A ex4B 1 ex4H := by
    rw [dareSolSet_eq_dareCompactSolSet _ _ _ Matrix.PosDef.one, mem_dareCompactSolSet_iff]
    refine ⟨by simpa only [neg_neg] using ex4XmM_neg_psd.isHermitian.neg, ?_, ?_⟩
    · rw [ex4XmM_eq_smul]
      exact (ex4_smul_H_unit_and_inv hc_ne).1
    · rw [ex4XmM_eq_smul, ex4_smul_H_dareMap hc_ne, hquad]
  let d : ℕ → ℝ := Nat.rec 0 (fun _ dk ↦ (1 + dk) / (65 + 64 * dk))
  let d_lim : ℝ := Real.sqrt 17 / 8 - 1 / 2
  have hd_lim_pos : 0 < d_lim := by dsimp [d_lim]; linarith
  have hd_lim_fp : (1 + d_lim) / (65 + 64 * d_lim) = d_lim := by
    rw [div_eq_iff (show 65 + 64 * (Real.sqrt 17 / 8 - 1 / 2) ≠ 0 by positivity)]
    dsimp [d_lim]
    rw [← sub_eq_zero]; ring_nf; rw [hsq17]; ring
  have hd_bounds : ∀ k : ℕ, 0 ≤ d k ∧ d k < d_lim := fun k ↦ by
    induction k with
    | zero => exact ⟨le_rfl, hd_lim_pos⟩
    | succ k ih =>
        have hdk0 : 0 ≤ d k := ih.1
        have h1dk : 0 < 65 + 64 * d k := by linarith
        have h1dl : 0 < 65 + 64 * d_lim := by positivity
        refine ⟨show 0 ≤ (1 + d k) / (65 + 64 * d k) by positivity, ?_⟩
        change (1 + d k) / (65 + 64 * d k) < d_lim
        rw [← hd_lim_fp]
        have hdiff : (1 + d_lim) / (65 + 64 * d_lim) - (1 + d k) / (65 + 64 * d k) =
            (d_lim - d k) / ((65 + 64 * d_lim) * (65 + 64 * d k)) := by
          rw [div_sub_div _ _ h1dl.ne' h1dk.ne']; congr 1; ring
        have hpos : 0 < (d_lim - d k) / ((65 + 64 * d_lim) * (65 + 64 * d k)) :=
          div_pos (sub_pos.mpr ih.2) (mul_pos h1dl h1dk)
        linarith
  have hFPI_eq : ∀ k : ℕ,
      dareFPI (dual1Ahat ex4A ex4B 1 ex4H) (dual1Ghat ex4A ex4B 1 ex4H)
          (dual1Hhat ex4A ex4B 1 ex4H) 0 k = Complex.ofReal (d k) • ex4H := by
    intro k
    induction k with
    | zero => simp [d]
    | succ k ih =>
        rw [dareFPI_succ, ih, ex4_dual_smul_H_dareMap (by linarith [(hd_bounds k).1])]
  let r : ℝ := 1 / (65 * (65 + 64 * d_lim))
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_lt1 : r < 1 := by
    dsimp [r]
    rw [div_lt_one (by positivity)]
    nlinarith
  have herr : ∀ k : ℕ, d_lim - d k ≤ d_lim * r ^ k := fun k ↦ by
    induction k with
    | zero => simp [d]
    | succ k ih =>
        have h1dk : 0 < 65 + 64 * d k := by linarith [(hd_bounds k).1]
        have h1dl : 0 < 65 + 64 * d_lim := by positivity
        change d_lim - (1 + d k) / (65 + 64 * d k) ≤ d_lim * r ^ (k + 1)
        conv_lhs => rw [← hd_lim_fp]
        have hdiff : (1 + d_lim) / (65 + 64 * d_lim) - (1 + d k) / (65 + 64 * d k) =
            (d_lim - d k) / ((65 + 64 * d_lim) * (65 + 64 * d k)) := by
          rw [div_sub_div _ _ h1dl.ne' h1dk.ne']; congr 1; ring
        rw [hdiff, pow_succ, ← mul_assoc]
        have h1 : (d_lim - d k) / ((65 + 64 * d_lim) * (65 + 64 * d k)) ≤
            (d_lim - d k) * r := by
          dsimp [r]
          rw [mul_one_div]
          exact div_le_div_of_nonneg_left (sub_nonneg.mpr (hd_bounds k).2.le) (by positivity)
            (by nlinarith [(hd_bounds k).1])
        exact h1.trans (mul_le_mul_of_nonneg_right ih hr_pos.le)
  have htend_d : Tendsto d atTop (𝓝 d_lim) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Tendsto (fun k : ℕ ↦ d_lim * r ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := d_lim)).mul
          (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt1)
    refine squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ ?_) hzero
    rw [Real.norm_of_nonpos (sub_nonpos.mpr (hd_bounds k).2.le), neg_sub]
    exact herr k
  have htend :
      Tendsto (dareFPI (dual1Ahat ex4A ex4B 1 ex4H) (dual1Ghat ex4A ex4B 1 ex4H)
          (dual1Hhat ex4A ex4B 1 ex4H) 0) atTop (𝓝 (-ex4XmM)) := by
    have h1 : Tendsto (fun k : ℕ ↦ Complex.ofReal (d k) • ex4H) atTop (𝓝 ((d_lim : ℂ) • ex4H)) :=
      (Complex.continuous_ofReal.tendsto d_lim |>.comp htend_d).smul tendsto_const_nhds
    have hneg_eq : (d_lim : ℂ) • ex4H = -ex4XmM := by
      rw [ex4XmM_eq_smul, ← neg_smul, ← Complex.ofReal_neg]
      congr 2; dsimp [d_lim]; ring
    rw [hneg_eq] at h1
    exact h1.congr fun k ↦ (hFPI_eq k).symm
  refine ⟨hsol, ?_⟩
  rw [Matrix.hermitianLoewnerLim_eq_of_tendsto htend, neg_neg]

private lemma ex4Xmm_sol_and_cl :
    ex4Xmm ∈ dareSolSet ex4A ex4B 1 ex4H ∧
      (-ex4Xmm).PosDef ∧
      spectrum ℂ (dareClosedLoop ex4A ex4B 1 ex4Xmm) =
        {(-2 : ℂ), ((33 + 8 * Real.sqrt 17 : ℝ) : ℂ)} ∧
      minSpectrumNorm (dareClosedLoop ex4A ex4B 1 ex4Xmm) = 2 ∧
      IsAlmostAntistabilizingSol ex4A ex4B 1 ex4H ex4Xmm := by
  have hsq17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hsq17c : (Real.sqrt 17 : ℂ) ^ 2 = 17 := by
    rw [← Complex.ofReal_pow, hsq17]; norm_num
  have hneg_pd : (-ex4Xmm).PosDef := by
    have heq : -ex4Xmm =
        !![((103 / 12 + Real.sqrt 17 / 8 : ℝ) : ℂ), ((39 / 4 + Real.sqrt 17 / 4 : ℝ) : ℂ);
           ((39 / 4 + Real.sqrt 17 / 4 : ℝ) : ℂ), ((43 / 4 + Real.sqrt 17 / 2 : ℝ) : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ex4Xmm] <;> ring
    have hs_gt : (268 : ℝ) / 73 < Real.sqrt 17 := by nlinarith [Real.sqrt_nonneg 17, hsq17]
    exact heq ▸ posDef_real_fin_two (by positivity) (by nlinarith)
  have hRX_eq : 1 + ex4Bᴴ * ex4Xmm * ex4B = !![((33 / 4 - 2 * Real.sqrt 17 : ℝ) : ℂ)] := by
    rw [ex4B_conj]
    ext i j; fin_cases i; fin_cases j
    simp [ex4B, ex4Xmm]; ring
  have hRX_inv_pair :
      IsUnit (1 + ex4Bᴴ * ex4Xmm * ex4B) ∧
        (1 + ex4Bᴴ * ex4Xmm * ex4B)⁻¹ = !![((132 + 32 * Real.sqrt 17 : ℝ) : ℂ)] := by
    refine isUnit_and_inv_eq_of_mul_eq_one ?_
    rw [hRX_eq]
    ext i j; fin_cases i; fin_cases j
    simp only [Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_mul,
      Complex.ofReal_add, Fin.zero_eta, Fin.isValue, Matrix.cons_mul, Nat.succ_eq_add_one,
      Nat.reduceAdd, Matrix.vecMul_cons, Matrix.head_cons, Matrix.smul_cons, smul_eq_mul,
      Matrix.smul_empty, Matrix.tail_cons, Matrix.empty_vecMul, add_zero, Matrix.empty_mul,
      Equiv.symm_apply_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.one_apply_eq]
    rw [← sub_eq_zero]; ring_nf; rw [hsq17c]; norm_num
  have hdom : inDareDom ex4B 1 ex4Xmm :=
    inDareDom_iff.mpr ⟨by simpa only [neg_neg] using hneg_pd.isHermitian.neg, hRX_inv_pair.1⟩
  have hgain : dareGain ex4A ex4B 1 ex4Xmm =
      !![((19 / 2 + 2 * Real.sqrt 17 : ℝ) : ℂ), ((35 / 2 + 4 * Real.sqrt 17 : ℝ) : ℂ)] := by
    rw [dareGain_def, hRX_inv_pair.2, ex4B_conj, ex4A_def, ex4Xmm_def]
    ext i j; fin_cases i; fin_cases j <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_add, Complex.ofReal_neg,
        Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat] <;>
      push_cast <;> (rw [← sub_eq_zero]; ring_nf; rw [hsq17c]; norm_num)
  have hsol : ex4Xmm ∈ dareSolSet ex4A ex4B 1 ex4H := by
    rw [mem_dareSolSet_iff]
    refine ⟨hdom, ?_⟩
    rw [dareOp_eq_dareOpA ex4A ex4H Matrix.PosDef.one hdom, dareOpA_def]
    have hprod : ex4Aᴴ * ex4Xmm * ex4B * (1 + ex4Bᴴ * ex4Xmm * ex4B)⁻¹ * ex4Bᴴ * ex4Xmm * ex4A =
        (ex4Aᴴ * ex4Xmm * ex4B) * dareGain ex4A ex4B 1 ex4Xmm := by
      rw [dareGain_def]; simp only [Matrix.mul_assoc]
    rw [hprod, hgain, ex4A_conj, ex4A_def, ex4B_def, ex4H_def, ex4Xmm_def]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.sum_univ_one, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_add,
        Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat] <;>
      push_cast <;> (rw [← sub_eq_zero]; ring_nf; rw [hsq17c]; norm_num)
  have hcl_eq : dareClosedLoop ex4A ex4B 1 ex4Xmm =
      !![((-53 - 12 * Real.sqrt 17 : ℝ) : ℂ), ((-102 - 24 * Real.sqrt 17 : ℝ) : ℂ);
         ((43 + 10 * Real.sqrt 17 : ℝ) : ℂ), ((84 + 20 * Real.sqrt 17 : ℝ) : ℂ)] := by
    rw [dareClosedLoop_def, hgain]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex4A, ex4B] <;> ring
  have hchar : ∀ lam : ℂ,
      (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - dareClosedLoop ex4A ex4B 1 ex4Xmm).det =
        (lam - (-2 : ℂ)) * (lam - ((33 + 8 * Real.sqrt 17 : ℝ) : ℂ)) := by
    intro lam
    rw [hcl_eq, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, smul_eq_mul, mul_one,
      mul_zero, ↓reduceIte, zero_ne_one, one_ne_zero]
    push_cast; ring
  have hspec := spectrum_fin_two_of_charpoly hchar
  have hmu : minSpectrumNorm (dareClosedLoop ex4A ex4B 1 ex4Xmm) = 2 := by
    have hge2 : ∀ lam ∈ spectrum ℂ (dareClosedLoop ex4A ex4B 1 ex4Xmm), (2 : ℝ) ≤ ‖lam‖ := by
      rw [hspec]
      rintro lam (rfl | rfl)
      · norm_num
      · rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith [Real.sqrt_nonneg 17]
    have hmem2 : (-2 : ℂ) ∈ spectrum ℂ (dareClosedLoop ex4A ex4B 1 ex4Xmm) := by
      rw [hspec]; exact Set.mem_insert _ _
    exact le_antisymm
      ((minSpectrumNorm_le_norm hmem2).trans (by norm_num))
      (le_minSpectrumNorm_iff.mpr hge2)
  have hcl_unit : IsUnit (dareClosedLoop ex4A ex4B 1 ex4Xmm) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet : (dareClosedLoop ex4A ex4B 1 ex4Xmm).det =
        (-2 : ℂ) * ((33 + 8 * Real.sqrt 17 : ℝ) : ℂ) := by
      have h0 := hchar 0
      simpa only [zero_smul, zero_sub, Matrix.det_neg, Fintype.card_fin, neg_one_pow_two,
        one_mul, zero_mul, sub_zero, add_zero, neg_mul, mul_neg, neg_neg] using h0
    rw [hdet]
    refine IsUnit.mul (by norm_num) (Ne.isUnit ?_)
    exact_mod_cast (by positivity : (33 + 8 * Real.sqrt 17 : ℝ) ≠ 0)
  have hrho_le : spectralRadiusReal (dareClosedLoop ex4A ex4B 1 ex4Xmm)⁻¹ ≤ 1 := by
    rw [spectralRadiusReal_inv hcl_unit, hmu]
    norm_num
  exact ⟨hsol, hneg_pd, hspec, hmu, isAlmostAntistabilizingSol_iff.mpr ⟨hsol, hcl_unit, hrho_le⟩⟩

private lemma ex4_dual2SuperSet_90 :
    ((90 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∈ dual2SuperSet ex4A (dareG ex4B 1) ex4H ∧
      ((90 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef := by
  let Y : Matrix (Fin 2) (Fin 2) ℂ := (90 : ℂ) • 1
  have hY_psd : Y.PosSemidef :=
    (Matrix.PosDef.one.smul (Complex.zero_lt_real.mpr (by norm_num : (0 : ℝ) < 90))).posSemidef
  have hinv_pair :
      IsUnit (1 + ex4H * Y) ∧
        (1 + ex4H * Y)⁻¹ =
          !![((361 / 1171 : ℝ) : ℂ), ((-540 / 1171 : ℝ) : ℂ);
             ((-540 / 1171 : ℝ) : ℂ), ((811 / 1171 : ℝ) : ℂ)] := by
    refine isUnit_and_inv_eq_of_mul_eq_one ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Y, ex4H, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hdiff_eq : Y - dual2Op ex4A (dareG ex4B 1) ex4H Y =
      !![((52884 / 1171 : ℝ) : ℂ), ((49845 / 1171 : ℝ) : ℂ);
         ((49845 / 1171 : ℝ) : ℂ), ((54965 / 1171 : ℝ) : ℂ)] := by
    rw [dual2Op_apply, hinv_pair.2, ex4G_eq, ex4A_conj]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Y, ex4A] <;> norm_num
  have hdiff_psd : (Y - dual2Op ex4A (dareG ex4B 1) ex4H Y).PosSemidef := by
    rw [hdiff_eq]
    exact posSemidef_real_fin_two (by norm_num) (by norm_num)
  exact ⟨mem_dual2SuperSet_iff.mpr ⟨hY_psd.isHermitian, hinv_pair.1, hdiff_psd⟩, hY_psd⟩

private lemma ex4_controllable : Matrix.IsControllable ex4A ex4B := by
  rw [Matrix.isControllable_iff, eq_top_iff]
  intro x _
  have h0 : ex4B *ᵥ (![1] : Fin 1 → ℂ) ∈ Matrix.reachableSubmodule ex4A ex4B :=
    Matrix.mulVec_mem_reachableSubmodule ex4A ex4B ![1]
  have h1 : (ex4A * ex4B) *ᵥ (![1] : Fin 1 → ℂ) ∈ Matrix.reachableSubmodule ex4A ex4B := by
    rw [← Matrix.mulVec_mulVec]
    exact Matrix.map_mulVecLin_reachableSubmodule_le ex4A ex4B ⟨_, h0, rfl⟩
  have hlin :
      x = (((19 / 24 : ℂ) * x 0 + (3 / 4 : ℂ) * x 1) • (ex4B *ᵥ ![1]) +
        ((-5 / 12 : ℂ) * x 0 + (-1 / 2 : ℂ) * x 1) • ((ex4A * ex4B) *ᵥ ![1])) := by
    ext i; fin_cases i <;> simp [ex4A, ex4B] <;> ring
  rw [hlin]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ h0) (Submodule.smul_mem _ _ h1)

private lemma ex4AF_schur : (dareFeedbackMat ex4A ex4B ex4F).IsComplexSchurStable := by
  have hchar : ∀ lam : ℂ,
      (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - dareFeedbackMat ex4A ex4B ex4F).det =
        lam ^ 2 - ((29 / 50 : ℝ) : ℂ) * lam + ((39 / 50 : ℝ) : ℂ) := by
    intro lam
    rw [dareFeedbackMat_def, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.mul_apply,
      Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      ex4A, ex4B, ex4F, smul_eq_mul, mul_one, mul_zero, ↓reduceIte, zero_ne_one, one_ne_zero]
    push_cast; ring
  exact isComplexSchurStable_fin_two_of_real_trace_det hchar (by norm_num) (by norm_num)

/-- **`L1624–1625` source discrepancy**: the literal gain `ex4Fhat_L1624 = [0.62, 0.52]` from
`MaxSolDARE_1022_arxiv.tex` line 1624 does **not** Schur-stabilize `(dual1Ahat ex4A ex4B 1 ex4H,
dual1Bhat ex4A ex4B)`: `dareFeedbackMat Ahat Bhat ex4Fhat_L1624` has determinant `718 / 325 > 1`
and all eigenvalues have squared norm `718 / 325 > 1`. -/
theorem ex4_Fhat_L1624_not_schurStable :
    (dareFeedbackMat (dual1Ahat ex4A ex4B 1 ex4H) (dual1Bhat ex4A ex4B) ex4Fhat_L1624).det =
        ((718 / 325 : ℝ) : ℂ) ∧
      (∀ lam ∈ spectrum ℂ
          (dareFeedbackMat (dual1Ahat ex4A ex4B 1 ex4H) (dual1Bhat ex4A ex4B) ex4Fhat_L1624),
        ‖lam‖ ^ 2 = 718 / 325) ∧
      ¬ (dareFeedbackMat (dual1Ahat ex4A ex4B 1 ex4H) (dual1Bhat ex4A ex4B)
          ex4Fhat_L1624).IsComplexSchurStable := by
  obtain ⟨_, _, _, _, _, hBh, _, hAh, _, _⟩ := ex4_dual_coeffs
  let M := dareFeedbackMat (dual1Ahat ex4A ex4B 1 ex4H) (dual1Bhat ex4A ex4B) ex4Fhat_L1624
  have hM : M =
      !![((-1583 / 325 : ℝ) : ℂ), ((-1038 / 325 : ℝ) : ℂ);
         ((1576 / 325 : ℝ) : ℂ), ((886 / 325 : ℝ) : ℂ)] := by
    dsimp [M]
    rw [dareFeedbackMat_def, hAh, hBh]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex4Fhat_L1624] <;> norm_num
  have hdet : M.det = ((718 / 325 : ℝ) : ℂ) := by
    rw [hM, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    push_cast; norm_num
  have hchar : ∀ lam : ℂ,
      (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M).det =
        lam ^ 2 + ((697 / 325 : ℝ) : ℂ) * lam + ((718 / 325 : ℝ) : ℂ) := by
    intro lam
    rw [hM, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, smul_eq_mul, mul_one,
      mul_zero, ↓reduceIte, zero_ne_one, one_ne_zero]
    push_cast; ring
  have heig : ∀ lam ∈ spectrum ℂ M, ‖lam‖ ^ 2 = 718 / 325 := by
    intro lam hlam
    rw [mem_spectrum_iff_det_sub_eq_zero, hchar lam] at hlam
    let s : ℝ := Real.sqrt (447591 / 422500)
    have hs_sq : s ^ 2 = 447591 / 422500 := Real.sq_sqrt (by norm_num)
    have hsq : (lam + ((697 / 650 : ℝ) : ℂ)) ^ 2 = (((s : ℂ) * Complex.I)) ^ 2 := by
      rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, hs_sq]
      push_cast at hlam ⊢
      linear_combination hlam
    have hsub := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
    have hre : lam.re = -697 / 650 := by
      rcases hsub with h | h <;>
        have hr := congrArg Complex.re h <;>
        simp only [Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re,
          Complex.I_re, Complex.I_im, Complex.neg_re, mul_zero, mul_one] at hr <;>
        linarith
    have him : lam.im = s ∨ lam.im = -s := by
      rcases hsub with h | h <;>
        have hi := congrArg Complex.im h <;>
        simp only [Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.neg_im, mul_zero, mul_one] at hi
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre]
    rcases him with hi | hi <;> rw [hi] <;> nlinarith
  have hnot_schur : ¬ M.IsComplexSchurStable := by
    intro hschur
    obtain ⟨lam, hlam_mem⟩ := nonempty_spectrum M
    have hlt1 := (Matrix.isComplexSchurStable_iff_forall_mem_spectrum_norm_lt_one.mp hschur)
      lam hlam_mem
    have heq := heig lam hlam_mem
    nlinarith [norm_nonneg lam]
  exact ⟨hdet, heig, hnot_schur⟩

/-- **`L1624–1625` repair**: the shifted dual gain `ex4Fhat_corr := [0.62 - 24/65, 0.52 - 16/65]`
satisfies `dareFeedbackMat Ahat Bhat ex4Fhat_corr = dual1Atilde - dual1Btilde * ex4Fhat_L1624 =
!![-11/25, -6/25; -8/25, -18/25]` and is Schur-stable. -/
theorem ex4_Fhat_corr_schurStable :
    dareFeedbackMat (dual1Ahat ex4A ex4B 1 ex4H) (dual1Bhat ex4A ex4B) ex4Fhat_corr =
        dareFeedbackMat (dual1Atilde ex4A) (dual1Btilde ex4A ex4B) ex4Fhat_L1624 ∧
      dareFeedbackMat (dual1Ahat ex4A ex4B 1 ex4H) (dual1Bhat ex4A ex4B) ex4Fhat_corr =
        !![((-11 / 25 : ℝ) : ℂ), ((-6 / 25 : ℝ) : ℂ);
           ((-8 / 25 : ℝ) : ℂ), ((-18 / 25 : ℝ) : ℂ)] ∧
      (dareFeedbackMat (dual1Ahat ex4A ex4B 1 ex4H) (dual1Bhat ex4A ex4B)
        ex4Fhat_corr).IsComplexSchurStable := by
  obtain ⟨hAt, hBt, _, _, _, hBh, _, hAh, _, _⟩ := ex4_dual_coeffs
  have h1 : dareFeedbackMat (dual1Ahat ex4A ex4B 1 ex4H) (dual1Bhat ex4A ex4B) ex4Fhat_corr =
      !![((-11 / 25 : ℝ) : ℂ), ((-6 / 25 : ℝ) : ℂ);
         ((-8 / 25 : ℝ) : ℂ), ((-18 / 25 : ℝ) : ℂ)] := by
    rw [dareFeedbackMat_def, hAh, hBh]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex4Fhat_corr] <;> norm_num
  have h2 : dareFeedbackMat (dual1Atilde ex4A) (dual1Btilde ex4A ex4B) ex4Fhat_L1624 =
      !![((-11 / 25 : ℝ) : ℂ), ((-6 / 25 : ℝ) : ℂ);
         ((-8 / 25 : ℝ) : ℂ), ((-18 / 25 : ℝ) : ℂ)] := by
    rw [dareFeedbackMat_def, hAt, hBt]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [ex4Fhat_L1624] <;> norm_num
  have hchar : ∀ lam : ℂ,
      (lam • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          dareFeedbackMat (dual1Ahat ex4A ex4B 1 ex4H) (dual1Bhat ex4A ex4B) ex4Fhat_corr).det =
        lam ^ 2 - ((-29 / 25 : ℝ) : ℂ) * lam + ((6 / 25 : ℝ) : ℂ) := by
    intro lam
    rw [h1, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, smul_eq_mul, mul_one,
      mul_zero, ↓reduceIte, zero_ne_one, one_ne_zero]
    push_cast; ring
  exact ⟨h1.trans h2.symm, h1,
    isComplexSchurStable_fin_two_of_real_trace_det hchar (by norm_num) (by norm_num)⟩

/-- **Example 5.4** (`\label{ex4}`, `MaxSolDARE_1022_arxiv.tex` lines 1578–1650):
for `(ex4A, ex4B, 1, ex4H)`:
1. `IsUnit ex4A` and all dual tilde/hat matrices match `L1593–1596`, `L1622–1623`;
2. `ex4XpM` (`= ex4Xpm`), `ex4XmM`, and `ex4Xmm` belong to `dareSolSet ex4A ex4B 1 ex4H` with
   zero `dareNormalizedResidual`, where `ex4XpM` is maximal, minimal positive semidefinite, and
   almost stabilizing (`T_{ex4XpM}` is Schur-stable with eigenvalues `-1/2` and `33 - 8√17`),
   `ex4XmM` is the maximal negative semidefinite solution, and `ex4Xmm` is negative definite and
   the unique almost antistabilizing / minimal solution with `minSpectrumNorm T_{ex4Xmm} = 2`;
3. `90 • 1 ∈ dual2SuperSet ex4A (dareG ex4B 1) ex4H ∩ PSD`, `(ex4A, ex4B)` is controllable,
   `ex4F` Schur-stabilizes `(ex4A, ex4B)` so `AFPI(2)` (`cor4p3`) converges order-2
   R-superlinearly to `ex4XpM` and `-ex4Xmm⁻¹`, and `ex4Fhat_corr` Schur-stabilizes `(Ahat, Bhat)`
   so `AFPI(4)` (`thm4p4`) converges order-4 R-superlinearly to `-ex4XmM` and `-ex4Xmm`. -/
theorem ex4 :
    IsUnit ex4A ∧
      (dual1Atilde ex4A = !![7, 6; -9, -8] ∧
        dual1Btilde ex4A ex4B = !![12; -14] ∧
        dual1Htilde ex4A ex4H = ex4H ∧
        dual1Ctilde ex4A ex4B ex4H = !![24, 16] ∧
        dual1Rtilde ex4A ex4B 1 ex4H = !![65]) ∧
      (ex4XpM ∈ dareSolSet ex4A ex4B 1 ex4H ∧ ex4XpM.PosSemidef ∧
        IsAlmostStabilizingSol ex4A ex4B 1 ex4H ex4XpM ∧
        spectrum ℂ (dareClosedLoop ex4A ex4B 1 ex4XpM) =
          {(-1 / 2 : ℂ), ((33 - 8 * Real.sqrt 17 : ℝ) : ℂ)} ∧
        Matrix.hermitianLoewnerLim (dareFPI ex4A (dareG ex4B 1) ex4H 0) = ex4XpM ∧
        (∀ S ∈ dareSolSet ex4A ex4B 1 ex4H, (ex4XpM - S).PosSemidef) ∧
        (∀ S ∈ dareSolSet ex4A ex4B 1 ex4H, S.PosSemidef → (S - ex4XpM).PosSemidef) ∧
        dareNormalizedResidual ex4A ex4B 1 ex4H ex4XpM = 0) ∧
      (ex4XmM ∈ dareSolSet ex4A ex4B 1 ex4H ∧ (-ex4XmM).PosSemidef ∧
        (∀ S ∈ dareSolSet ex4A ex4B 1 ex4H, (-S).PosSemidef → (ex4XmM - S).PosSemidef) ∧
        dareNormalizedResidual ex4A ex4B 1 ex4H ex4XmM = 0) ∧
      (ex4Xmm ∈ dareSolSet ex4A ex4B 1 ex4H ∧ (-ex4Xmm).PosDef ∧
        IsAlmostAntistabilizingSol ex4A ex4B 1 ex4H ex4Xmm ∧
        minSpectrumNorm (dareClosedLoop ex4A ex4B 1 ex4Xmm) = 2 ∧
        (∀ S ∈ dareSolSet ex4A ex4B 1 ex4H, (S - ex4Xmm).PosSemidef) ∧
        dareNormalizedResidual ex4A ex4B 1 ex4H ex4Xmm = 0) ∧
      (((90 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∈ dual2SuperSet ex4A (dareG ex4B 1) ex4H ∧
        ((90 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosSemidef) ∧
      Matrix.IsControllable ex4A ex4B ∧
      (dareFeedbackMat ex4A ex4B ex4F).IsComplexSchurStable ∧
      (ConvergesAtLeastRSuperlinearlyOrderTo 2
          (fun k ↦ (afpiAlgTriple 2 ⟨ex4A, dareG ex4B 1, ex4H⟩ k).H) ex4XpM ∧
        ConvergesAtLeastRSuperlinearlyOrderTo 2
          (fun k ↦ (afpiAlgTriple 2 ⟨ex4A, dareG ex4B 1, ex4H⟩ k).G) (-ex4Xmm⁻¹)) ∧
      (let X₀ : DareTriple (Fin 2) :=
        ⟨dual1Ahat ex4A ex4B 1 ex4H, dual1Ghat ex4A ex4B 1 ex4H, dual1Hhat ex4A ex4B 1 ex4H⟩
       let Xhat₀ := Matrix.hermitianSteinSeries
         (dareFeedbackMat (dual1Ahat ex4A ex4B 1 ex4H) (dual1Bhat ex4A ex4B) ex4Fhat_corr)
         (dareCostMat (dual1Hhat ex4A ex4B 1 ex4H) (dual1Rhat ex4A ex4B 1 ex4H) ex4Fhat_corr)
       ConvergesAtLeastRSuperlinearlyOrderTo 4 (fun k ↦ (afpiAlgTriple 4 X₀ k).H) (-ex4XmM) ∧
         ConvergesAtLeastRSuperlinearlyOrderTo 4 (afpiXhat 4 X₀ Xhat₀) (-ex4Xmm)) := by
  obtain ⟨hAt, hBt, hHt, hCt, hRt, _, _, _, _, _⟩ := ex4_dual_coeffs
  obtain ⟨hXpM_sol, hXpM_spec, hXpM_schur⟩ := ex4XpM_sol_and_cl
  obtain ⟨hXmM_sol, hXmM_lim⟩ := ex4XmM_sol_and_max
  obtain ⟨hXmm_sol, hXmm_neg_pd, _, hXmm_mu, hXmm_as⟩ := ex4Xmm_sol_and_cl
  have hXpM_as : IsAlmostStabilizingSol ex4A ex4B 1 ex4H ex4XpM :=
    isAlmostStabilizingSol_iff.mpr ⟨hXpM_sol,
      ((isComplexSchurStable_iff_spectralRadiusReal_lt_one _).mp hXpM_schur).le⟩
  have huniq_stab : ∀ X : Matrix (Fin 2) (Fin 2) ℂ,
      IsAlmostStabilizingSol ex4A ex4B 1 ex4H X → X = ex4XpM := by
    obtain ⟨Xs, _, hXs_uniq⟩ :=
      (thm3p3_i_iff_iii Matrix.PosDef.one ex4H_psd).mp ex4_controllable.isComplexStabilizable
    intro X hX
    exact (hXs_uniq X hX).trans (hXs_uniq ex4XpM hXpM_as).symm
  obtain ⟨_, hXpM_max, _, _, _, hXpm_min, _, _⟩ :=
    prop_positiveExtremal_comparison Matrix.PosDef.one ex4H_psd huniq_stab hXpM_as
  have hXpm_min_eq : ∀ S ∈ dareSolSet ex4A ex4B 1 ex4H, S.PosSemidef → (S - ex4XpM).PosSemidef := by
    intro S hS hS_psd
    rw [← ex4XpM_eq_Xpm]
    exact hXpm_min S (dareSolSet_subset_dareSuperSet _ _ _ _ hS) hS_psd
  have h4p3 := cor4p3 (r := 2) le_rfl Matrix.PosDef.one ex4H_psd ex4_controllable
    ⟨(90 : ℂ) • 1, ex4_dual2SuperSet_90⟩
  have hGinf_eq : Matrix.hermitianLoewnerLim (dual2FPI ex4A (dareG ex4B 1) ex4H 0) = -ex4Xmm⁻¹ := by
    have hXmm_eq : ex4Xmm = -(Matrix.hermitianLoewnerLim (dual2FPI ex4A (dareG ex4B 1) ex4H 0))⁻¹ :=
      (h4p3.1.2.2.2.2.2.2.2.2 ex4A_isUnit).2.2.2 ex4Xmm hXmm_as
    have hGinf_pd : (Matrix.hermitianLoewnerLim (dual2FPI ex4A (dareG ex4B 1) ex4H 0)).PosDef :=
      h4p3.1.2.2.1
    have hGinf_u : IsUnit (Matrix.hermitianLoewnerLim (dual2FPI ex4A (dareG ex4B 1) ex4H 0)) :=
      hGinf_pd.isUnit
    have hinv_inv : (-(Matrix.hermitianLoewnerLim (dual2FPI ex4A (dareG ex4B 1) ex4H 0))⁻¹)⁻¹ =
        -Matrix.hermitianLoewnerLim (dual2FPI ex4A (dareG ex4B 1) ex4H 0) :=
      (isUnit_and_inv_eq_of_mul_eq_one (by
        rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg,
          Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hGinf_u)])).2
    rw [hXmm_eq, hinv_inv, neg_neg]
  have hXmm_min : ∀ S ∈ dareSolSet ex4A ex4B 1 ex4H, (S - ex4Xmm).PosSemidef := by
    have hXmm_eq : ex4Xmm = -(Matrix.hermitianLoewnerLim (dual2FPI ex4A (dareG ex4B 1) ex4H 0))⁻¹ :=
      (h4p3.1.2.2.2.2.2.2.2.2 ex4A_isUnit).2.2.2 ex4Xmm hXmm_as
    have h4p3i := cor4p3_i (r := 2) le_rfl Matrix.PosDef.one ex4H_psd ex4_controllable
      ⟨(90 : ℂ) • 1, ex4_dual2SuperSet_90⟩
    simpa only [← hXmm_eq] using (h4p3i.2.2.2.2.2.2.2.2.2.2.2.2 ex4A_isUnit).2.2.2.1
  have hpbh : ∀ lam : ℂ, lam ≠ 0 → ‖lam‖ ≤ 1 →
      (Matrix.fromCols (ex4A - lam • 1) ex4B).rank = Fintype.card (Fin 2) := by
    intro lam _ _
    rw [Matrix.rank_eq_card_iff_vecMul_injective]
    intro v₁ v₂ heq
    have hsub : (v₁ - v₂) ᵥ* Matrix.fromCols (ex4A - lam • 1) ex4B = 0 := by
      change v₁ ᵥ* Matrix.fromCols (ex4A - lam • 1) ex4B =
        v₂ ᵥ* Matrix.fromCols (ex4A - lam • 1) ex4B at heq
      rw [Matrix.sub_vecMul, heq, sub_self]
    have hAt : (v₁ - v₂) ᵥ* ex4A = lam • (v₁ - v₂) := by
      have h1 : (v₁ - v₂) ᵥ* (ex4A - lam • 1) = 0 := by
        ext j; simpa using congrFun hsub (Sum.inl j)
      rwa [Matrix.vecMul_sub, Matrix.vecMul_smul, Matrix.vecMul_one, sub_eq_zero] at h1
    have hBt : (v₁ - v₂) ᵥ* ex4B = 0 := by ext j; simpa using congrFun hsub (Sum.inr j)
    have hpow : ∀ k : ℕ, (v₁ - v₂) ᵥ* (ex4A ^ k * ex4B) = 0 := fun k ↦ by
      induction k with
      | zero => simpa using hBt
      | succ k ih =>
        rw [pow_succ', Matrix.mul_assoc, ← Matrix.vecMul_vecMul, hAt, Matrix.smul_vecMul, ih,
          smul_zero]
    let S : Submodule ℂ (Fin 2 → ℂ) :=
      { carrier := {y | (v₁ - v₂) ⬝ᵥ y = 0}
        zero_mem' := by simp
        add_mem' := fun ha hb ↦ by change _ = 0; rw [dotProduct_add, ha, hb, add_zero]
        smul_mem' := fun c _ ha ↦ by change _ = 0; rw [dotProduct_smul, ha, smul_zero] }
    have hle : Matrix.reachableSubmodule ex4A ex4B ≤ S := by
      rw [Matrix.reachableSubmodule_def]
      refine iSup_le fun k ↦ ?_
      rintro _ ⟨u, rfl⟩
      change (v₁ - v₂) ⬝ᵥ ((ex4A ^ k * ex4B) *ᵥ u) = 0
      rw [Matrix.dotProduct_mulVec, hpow k, zero_dotProduct]
    exact sub_eq_zero.mp (funext fun i ↦ by
      have hi : (v₁ - v₂) ⬝ᵥ (Pi.single i (1 : ℂ)) = 0 :=
        hle (by rw [Matrix.isControllable_iff.mp ex4_controllable]; trivial)
      simpa using hi)
  have h4p4i := thm4p4_i (r := 4) (by norm_num) ex4A_isUnit Matrix.PosDef.one ex4H_psd
    ⟨-ex4XmM, dual1SolSet_subset_dual1SuperSet ex4A ex4B 1 ex4H
      ((mem_dareSolSet_iff_neg_mem_dual1SolSet ex4A_isUnit Matrix.PosDef.one ex4H_psd).mp
        hXmM_sol), ex4XmM_neg_psd⟩
  have hXmM_max : ∀ S ∈ dareSolSet ex4A ex4B 1 ex4H, (-S).PosSemidef → (ex4XmM - S).PosSemidef := by
    simpa only [hXmM_lim] using h4p4i.2.2.2.2.2.2.2.1
  have h4p4ii := thm4p4_ii (r := 4) (by norm_num) ex4A_isUnit Matrix.PosDef.one ex4H_psd hpbh
    ex4_Fhat_corr_schurStable.2.2
  have hXmm_eq2 : ex4Xmm =
      -Matrix.hermitianLoewnerLim
        (dareFPI (dual1Ahat ex4A ex4B 1 ex4H) (dual1Ghat ex4A ex4B 1 ex4H)
          (dual1Hhat ex4A ex4B 1 ex4H)
          (Matrix.hermitianSteinSeries
            (dareFeedbackMat (dual1Ahat ex4A ex4B 1 ex4H) (dual1Bhat ex4A ex4B) ex4Fhat_corr)
            (dareCostMat (dual1Hhat ex4A ex4B 1 ex4H) (dual1Rhat ex4A ex4B 1 ex4H)
              ex4Fhat_corr))) := by
    exact (h4p3.1.2.2.2.2.2.2.2.2 ex4A_isUnit).2.2.2 ex4Xmm hXmm_as |>.trans
      ((h4p3.1.2.2.2.2.2.2.2.2 ex4A_isUnit).2.2.2 _ h4p4ii.2.2.2.2.2.2.2.2.1).symm
  have hrho_inv_lt1 : spectralRadiusReal (dareClosedLoop ex4A ex4B 1 ex4Xmm)⁻¹ < 1 := by
    have hcl_unit := (isAlmostAntistabilizingSol_iff.mp hXmm_as).2.1
    rw [spectralRadiusReal_inv hcl_unit, hXmm_mu]
    norm_num
  have hT_lt1 : spectralRadiusReal (dareClosedLoop ex4A ex4B 1 ex4XpM) < 1 :=
    (isComplexSchurStable_iff_spectralRadiusReal_lt_one _).mp hXpM_schur
  have h4p2_afpi := h4p3.2.1 ex4XpM hT_lt1
  have hH_conv : ConvergesAtLeastRSuperlinearlyOrderTo 2
      (fun k ↦ (afpiAlgTriple 2 ⟨ex4A, dareG ex4B 1, ex4H⟩ k).H) ex4XpM := by
    simpa only [ex4XpM_eq_Xpm, Nat.cast_ofNat] using h4p2_afpi.2.1
  have hG_conv : ConvergesAtLeastRSuperlinearlyOrderTo 2
      (fun k ↦ (afpiAlgTriple 2 ⟨ex4A, dareG ex4B 1, ex4H⟩ k).G) (-ex4Xmm⁻¹) := by
    simpa only [hGinf_eq, Nat.cast_ofNat] using h4p3.1.2.2.2.2.2.2.2.1
  have hH4_conv : ConvergesAtLeastRSuperlinearlyOrderTo 4
      (fun k ↦ (afpiAlgTriple 4 ⟨dual1Ahat ex4A ex4B 1 ex4H, dual1Ghat ex4A ex4B 1 ex4H,
        dual1Hhat ex4A ex4B 1 ex4H⟩ k).H) (-ex4XmM) := by
    simpa only [hXmM_lim, Nat.cast_ofNat] using h4p4i.2.2.2.2.2.2.2.2.2.2.2.1
  have hX4_conv : ConvergesAtLeastRSuperlinearlyOrderTo 4
      (afpiXhat 4 ⟨dual1Ahat ex4A ex4B 1 ex4H, dual1Ghat ex4A ex4B 1 ex4H,
        dual1Hhat ex4A ex4B 1 ex4H⟩
        (Matrix.hermitianSteinSeries
          (dareFeedbackMat (dual1Ahat ex4A ex4B 1 ex4H) (dual1Bhat ex4A ex4B) ex4Fhat_corr)
          (dareCostMat (dual1Hhat ex4A ex4B 1 ex4H) (dual1Rhat ex4A ex4B 1 ex4H) ex4Fhat_corr)))
      (-ex4Xmm) := by
    simpa only [← hXmm_eq2, Nat.cast_ofNat] using
      (h4p4ii.2.2.2.2.2.2.2.2.2 (hXmm_eq2 ▸ hrho_inv_lt1)).2.2.2.1
  refine ⟨ex4A_isUnit, ⟨hAt, hBt, hHt, hCt, hRt⟩,
    ⟨hXpM_sol, ex4XpM_psd, hXpM_as, hXpM_spec, ex4XpM_eq_Xpm, hXpM_max, hXpm_min_eq,
      dareNormalizedResidual_eq_zero_of_mem_dareSolSet hXpM_sol⟩,
    ⟨hXmM_sol, ex4XmM_neg_psd, hXmM_max, dareNormalizedResidual_eq_zero_of_mem_dareSolSet hXmM_sol⟩,
    ⟨hXmm_sol, hXmm_neg_pd, hXmm_as, hXmm_mu, hXmm_min,
      dareNormalizedResidual_eq_zero_of_mem_dareSolSet hXmm_sol⟩,
    ex4_dual2SuperSet_90, ex4_controllable, ex4AF_schur, ⟨hH_conv, hG_conv⟩, ?_⟩
  dsimp only
  exact ⟨hH4_conv, hX4_conv⟩

end Example4Proofs

end Papers.arxiv_2111_08923

