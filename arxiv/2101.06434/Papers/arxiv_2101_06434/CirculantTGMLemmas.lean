module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bolten, Marco Donatelli, Paola
   Ferrari, Isabella Furci, "A Symbol-Based Analysis for Multigrid Methods for Block-Circulant
   and Block-Toeplitz Systems", arXiv:2101.06434, https://arxiv.org/abs/2101.06434, DOI:
   https://doi.org/10.1137/21m1390554. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06434.CirculantConditionII

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Theorem 4.1 Order-4 Counterexample and Remark 4.4

Formalization of the order-4 counterexample to literal Theorem 4.1 and Remark 4.4 in Section 4.1
of Bolten, Donatelli, Ferrari, and Furci (`arXiv:2101.06434v2`), under standard Lean axioms. See
`CirculantConditionIII.lean` for Lemma 4.5 counterexamples and sharp repaired Condition `(iii)`
limits.

## Main declarations

* `exists_counterexample_tgmopt_order_four`: compiling `d = 2` non-diagonal rotating-eigenvector
  counterexample showing that under the literal hypotheses `(i)`–`(iii)` of Theorem 4.1
  (`\label{th:tgmopt}`) — even with `1` a simple eigenvalue of $\mathbf{s}(\theta_0)$ and the
  faithful eigenbranch Condition `(iii)` — an order-4 zero of $\mathbf{f}$ at $\theta_0 = 2\pi / 3$
  breaks level-independent TGM approximation across $n = 2^t$ ($t \ge 1$), even though
  $\mathcal{A}_{2^t}(\mathbf{f}) > 0$ at every level.
* `firstBlockDiag` and `tendsto_mulVec_sub_smul_of_block_split`: Remark 4.4 (`\label{rmk:eig_p_pi}`,
  lines 853–948).
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder
  Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2101_06434

open Filter Matrix

/-! ### 1. Diagonal Extremal Eigenvalue Helpers -/

section DiagonalEigenvalues

private lemma diagonal_conjTranspose_eq {d : ℕ} (v : Fin d → ℂ) :
    (diagonal v)ᴴ = diagonal (star v) := by
  ext i j
  by_cases h : i = j
  · subst h; simp
  · have hne : i ≠ j := h; simp [hne, hne.symm]

private lemma inv_diagonal_ofReal {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, w i ≠ 0) :
    (diagonal fun i ↦ ((w i : ℝ) : ℂ))⁻¹ = diagonal fun i ↦ (((w i)⁻¹ : ℝ) : ℂ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst h
    rw [diagonal_apply_eq, one_apply_eq, ← Complex.ofReal_mul, mul_inv_cancel₀ (hw i),
      Complex.ofReal_one]
  · simp [h]

private lemma rclike_re_ofReal (r : ℝ) : RCLike.re (r : ℂ) = r := Complex.ofReal_re r

private lemma isHermitian_diagonal_ofReal {d : ℕ} (w : Fin d → ℝ) :
    (diagonal fun i ↦ ((w i : ℝ) : ℂ)).IsHermitian := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij, Ne.symm hij]

private lemma re_dotProduct_diagonal_ofReal {d : ℕ} (w : Fin d → ℝ) (x : Fin d → ℂ) :
    RCLike.re (star x ⬝ᵥ (diagonal (fun i ↦ ((w i : ℝ) : ℂ)) *ᵥ x)) =
      ∑ i : Fin d, w i * ‖x i‖ ^ 2 := by
  simp only [mulVec_diagonal, dotProduct, Pi.star_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq : star (x i) * (((w i : ℝ) : ℂ) * x i) = ((w i * ‖x i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_left_comm, mul_comm ((starRingEnd ℂ) (x i)), Complex.mul_conj',
      Complex.ofReal_mul, Complex.ofReal_pow]
  rw [heq, rclike_re_ofReal]

private lemma posSemidef_diagonal_ofReal {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i) :
    (diagonal fun i ↦ ((w i : ℝ) : ℂ)).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_diagonal_ofReal w, fun x ↦ RCLike.nonneg_iff.mpr ⟨?_, ?_⟩⟩
  · rw [re_dotProduct_diagonal_ofReal]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (sq_nonneg _)
  · exact (isHermitian_diagonal_ofReal w).im_star_dotProduct_mulVec_self x

private lemma posDef_diagonal_ofReal {d : ℕ} {w : Fin d → ℝ} (hw : ∀ i, 0 < w i) :
    (diagonal fun i ↦ ((w i : ℝ) : ℂ)).PosDef := by
  refine (posSemidef_diagonal_ofReal fun i ↦ (hw i).le).posDef_iff_isUnit.mpr ?_
  rw [isUnit_iff_isUnit_det, det_diagonal, Finset.prod_congr rfl fun _ _ ↦ rfl]
  exact IsUnit.mk0 _ (Finset.prod_ne_zero_iff.mpr fun i _ ↦
    Complex.ofReal_ne_zero.mpr (hw i).ne')

private lemma norm_toLp_pi_single {d : ℕ} (i : Fin d) :
    ‖WithLp.toLp 2 (Pi.single i (1 : ℂ) : Fin d → ℂ)‖ = 1 := by
  rw [EuclideanSpace.norm_eq, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma minHermitianEigenvalue_diagonal {d : ℕ} [NeZero d] (w : Fin d → ℝ) :
    minHermitianEigenvalue (diagonal fun i ↦ ((w i : ℝ) : ℂ)) =
      Finset.univ.inf' Finset.univ_nonempty w := by
  have hH := isHermitian_diagonal_ofReal w
  apply le_antisymm
  · rw [Finset.le_inf'_iff]; intro i _
    have hle := minHermitianEigenvalue_mul_norm_sq_le_re_dotProduct hH (Pi.single i 1)
    rw [norm_toLp_pi_single, one_pow, mul_one, re_dotProduct_diagonal_ofReal,
      Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
        (fun hi ↦ absurd (Finset.mem_univ i) hi)] at hle
    simpa using hle
  · obtain ⟨v, hv1, -, hv_re⟩ := exists_unit_eigenvector_minHermitianEigenvalue hH
    rw [← hv_re, re_dotProduct_diagonal_ofReal]
    set m := Finset.univ.inf' Finset.univ_nonempty w
    have hv_sum : ∑ i : Fin d, ‖v i‖ ^ 2 = 1 := by
      have h1 : ‖WithLp.toLp 2 v‖ ^ 2 = 1 := by rw [hv1, one_pow]
      rwa [EuclideanSpace.norm_sq_eq] at h1
    calc m = ∑ i : Fin d, m * ‖v i‖ ^ 2 := by rw [← Finset.mul_sum, hv_sum, mul_one]
      _ ≤ ∑ i : Fin d, w i * ‖v i‖ ^ 2 := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ i)) (sq_nonneg _)

private lemma inf_fin_two (a b : ℝ) :
    Finset.univ.inf' Finset.univ_nonempty ![a, b] = min a b := by
  apply le_antisymm
  · exact le_min (Finset.inf'_le ![a, b] (Finset.mem_univ (0 : Fin 2)))
      (Finset.inf'_le ![a, b] (Finset.mem_univ (1 : Fin 2)))
  · rw [Finset.le_inf'_iff]; intro i _; fin_cases i
    · exact min_le_left a b
    · exact min_le_right a b

private lemma isTrigPolySymbol_exp_mode {d : ℕ} (k : ℤ) (M : Matrix (Fin d) (Fin d) ℂ) :
    IsTrigPolySymbol (fun θ ↦ Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) • M) :=
  (isTrigPolySymbol_iff _).mpr ⟨{k}, fun _ ↦ M, fun θ ↦ by simp⟩

private lemma norm_sq_one_add_exp (φ : ℝ) :
    ‖(1 : ℂ) + Complex.exp (Complex.I * (φ : ℂ))‖ ^ 2 = 2 + 2 * Real.cos φ := by
  rw [← Complex.normSq_eq_norm_sq, show Complex.I * (φ : ℂ) = (φ : ℂ) * Complex.I by ring]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re,
    Complex.add_im, Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_add]
  linarith [Real.sin_sq_add_cos_sq φ]

private lemma one_add_exp_add_pi (φ : ℝ) :
    (1 : ℂ) + Complex.exp (Complex.I * ((φ + Real.pi : ℝ) : ℂ)) =
      (1 : ℂ) - Complex.exp (Complex.I * (φ : ℂ)) := by
  rw [show Complex.I * ((φ + Real.pi : ℝ) : ℂ) =
      Complex.I * (φ : ℂ) + ↑Real.pi * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I]
  ring

private lemma norm_sq_one_sub_exp (φ : ℝ) :
    ‖(1 : ℂ) - Complex.exp (Complex.I * (φ : ℂ))‖ ^ 2 = 2 - 2 * Real.cos φ := by
  have h := norm_sq_one_add_exp (φ + Real.pi)
  rw [one_add_exp_add_pi, Real.cos_add_pi] at h
  linarith

end DiagonalEigenvalues

/-! ### 2. Order-4 Counterexample to Literal Theorem 4.1 (`\label{th:tgmopt}`) -/

section OrderFourCounterexample

private lemma pow_two_not_dvd_three (t : ℕ) (m : ℤ) (i : ℕ) :
    (3 : ℤ) * (i : ℤ) ≠ (2 ^ t : ℤ) * (1 + 3 * m) := by
  have h2_pow : (2 ^ t : ℤ) % 3 = 1 ∨ (2 ^ t : ℤ) % 3 = 2 := by
    induction t with
    | zero => left; decide
    | succ t ih => rw [pow_succ, Int.mul_emod]; rcases ih with h | h <;> rw [h] <;> decide
  intro heq
  have hmod := congrArg (· % (3 : ℤ)) heq
  rw [Int.mul_emod_right 3 i, Int.mul_emod, (by omega : (1 + 3 * m) % 3 = 1), mul_one] at hmod
  rcases h2_pow with h | h <;> omega

private lemma unitary_norm_sq {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ} (hU : Uᴴ * U = 1)
    (x : Fin d → ℂ) : ‖WithLp.toLp 2 (U *ᵥ x)‖ ^ 2 = ‖WithLp.toLp 2 x‖ ^ 2 := by
  have h1 := hermitianNormSq_one (I := Fin d) (𝕜 := ℂ) (U *ᵥ x)
  have h2 := hermitianNormSq_one (I := Fin d) (𝕜 := ℂ) x
  rw [hermitianNormSq_def, one_mulVec, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hU,
    one_mulVec] at h1
  rw [hermitianNormSq_def, one_mulVec] at h2
  rw [← h1, h2]

private lemma minHermitianEigenvalue_conj_unitary {d : ℕ} [NeZero d]
    {U A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (hU_mul : U * Uᴴ = 1) (hU_hmul : Uᴴ * U = 1) :
    minHermitianEigenvalue (U * A * Uᴴ) = minHermitianEigenvalue A := by
  have hB : (U * A * Uᴴ).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hA.eq,
      Matrix.mul_assoc]
  apply le_antisymm
  · obtain ⟨v, hv1, -, hv_re⟩ := exists_unit_eigenvector_minHermitianEigenvalue hA
    have hle := minHermitianEigenvalue_mul_norm_sq_le_re_dotProduct hB (U *ᵥ v)
    rw [unitary_norm_sq hU_hmul, hv1, one_pow, mul_one] at hle
    have hq : star (U *ᵥ v) ⬝ᵥ ((U * A * Uᴴ) *ᵥ (U *ᵥ v)) = star v ⬝ᵥ (A *ᵥ v) := by
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
        show Uᴴ * (U * A * Uᴴ) * U = (Uᴴ * U) * A * (Uᴴ * U) by simp only [Matrix.mul_assoc],
        hU_hmul, Matrix.one_mul, Matrix.mul_one]
    rwa [hq, hv_re] at hle
  · obtain ⟨w, hw1, -, hw_re⟩ := exists_unit_eigenvector_minHermitianEigenvalue hB
    have hle := minHermitianEigenvalue_mul_norm_sq_le_re_dotProduct hA (Uᴴ *ᵥ w)
    rw [unitary_norm_sq (by simpa using hU_mul), hw1, one_pow, mul_one] at hle
    have hq : star (Uᴴ *ᵥ w) ⬝ᵥ (A *ᵥ (Uᴴ *ᵥ w)) = star w ⬝ᵥ ((U * A * Uᴴ) *ᵥ w) := by
      rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec,
        mulVec_mulVec, Matrix.mul_assoc]
    rwa [hq, hw_re] at hle

private lemma dotProduct_firstBlock_mulVec {d : ℕ}
    (M : Matrix (Fin 2 × Fin d) (Fin 2 × Fin d) ℂ) (v : Fin d → ℂ) :
    let u : Fin 2 × Fin d → ℂ := fun (b, i) ↦ if b = 0 then v i else 0
    star u ⬝ᵥ (M *ᵥ u) = star v ⬝ᵥ ((of fun i j ↦ M (0, i) (0, j)) *ᵥ v) := by
  intro u
  simp only [dotProduct, mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, Pi.star_apply, u,
    ↓reduceIte, one_ne_zero, star_zero, zero_mul, mul_zero, Finset.sum_const_zero, add_zero,
    of_apply]

private noncomputable def ord4Rot (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  of ![![(Real.cos φ : ℂ), -(Real.sin φ : ℂ)], ![(Real.sin φ : ℂ), (Real.cos φ : ℂ)]]

private noncomputable def ord4Diag (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal fun i ↦ ((![(2 - 2 * Real.cos φ) ^ 2, 1] i : ℝ) : ℂ)

private noncomputable def ord4F (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ord4Rot (θ - 2 * Real.pi / 3) * ord4Diag (θ - 2 * Real.pi / 3) * (ord4Rot (θ - 2 * Real.pi / 3))ᴴ

private noncomputable def ord4P (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  diagonal ![(1 + Complex.exp (Complex.I * ((θ - 2 * Real.pi / 3 : ℝ) : ℂ))) ^ 2, 1]

private noncomputable def ord4G (φ : ℝ) : ℝ :=
  (2 + 2 * Real.cos φ) ^ 2 + (2 - 2 * Real.cos φ) ^ 2

private lemma ord4G_ge (φ : ℝ) : 8 ≤ ord4G φ := by
  dsimp only [ord4G]; nlinarith [sq_nonneg (Real.cos φ)]

private lemma ord4Rot_zero : ord4Rot 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [ord4Rot]

private lemma ord4Rot_mul_conj (φ : ℝ) : ord4Rot φ * (ord4Rot φ)ᴴ = 1 := by
  have hcs : ((Real.cos φ : ℂ) * (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * (Real.sin φ : ℂ)) = 1 := by
    exact_mod_cast (by linarith [Real.cos_sq_add_sin_sq φ] :
      Real.cos φ * Real.cos φ + Real.sin φ * Real.sin φ = 1)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [ord4Rot, Matrix.mul_apply, conjTranspose_apply, of_apply, Fin.sum_univ_two,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, one_apply_eq,
      one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, map_neg,
      Complex.star_def, Complex.conj_ofReal] <;>
    first | linear_combination hcs | ring

private lemma ord4Rot_conj_mul (φ : ℝ) : (ord4Rot φ)ᴴ * ord4Rot φ = 1 := by
  have hcs : ((Real.cos φ : ℂ) * (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * (Real.sin φ : ℂ)) = 1 := by
    exact_mod_cast (by linarith [Real.cos_sq_add_sin_sq φ] :
      Real.cos φ * Real.cos φ + Real.sin φ * Real.sin φ = 1)
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [ord4Rot, Matrix.mul_apply, conjTranspose_apply, of_apply, Fin.sum_univ_two,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, one_apply_eq,
      one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, map_neg,
      Complex.star_def, Complex.conj_ofReal] <;>
    first | linear_combination hcs | ring

private lemma isTrigPolySymbol_ord4Rot : IsTrigPolySymbol ord4Rot := by
  let Ap : Matrix (Fin 2) (Fin 2) ℂ := of ![![1 / 2, Complex.I / 2], ![-Complex.I / 2, 1 / 2]]
  let Am : Matrix (Fin 2) (Fin 2) ℂ := of ![![1 / 2, -Complex.I / 2], ![Complex.I / 2, 1 / 2]]
  convert (isTrigPolySymbol_exp_mode 1 Ap).add (isTrigPolySymbol_exp_mode (-1) Am) using 1
  ext φ i j
  have hp : Complex.exp (Complex.I * (1 : ℂ) * (φ : ℂ)) =
      (Real.cos φ : ℂ) + (Real.sin φ : ℂ) * Complex.I := by
    rw [mul_one, mul_comm Complex.I, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hn : Complex.exp (Complex.I * (-1 : ℂ) * (φ : ℂ)) =
      (Real.cos φ : ℂ) - (Real.sin φ : ℂ) * Complex.I := by
    rw [show Complex.I * (-1 : ℂ) * (φ : ℂ) = (-(φ : ℂ)) * Complex.I by ring,
      Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  fin_cases i <;> fin_cases j <;>
    simp only [ord4Rot, Ap, Am, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, of_apply,
      Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one,
      Int.cast_neg, hp, hn] <;>
    first | ring1 | (ring_nf; rw [Complex.I_sq]; ring)

private lemma isTrigPolySymbol_ord4F_and_ord4P :
    IsTrigPolySymbol ord4F ∧ IsTrigPolySymbol ord4P := by
  have he1 : IsTrigPolySymbol (fun θ : ℝ ↦
      diagonal ![Complex.exp (Complex.I * (θ : ℂ)), 0]) := by
    convert isTrigPolySymbol_exp_mode 1 (diagonal ![(1 : ℂ), 0]) using 1
    ext θ i j; fin_cases i <;> fin_cases j <;> simp
  have he_neg1 : IsTrigPolySymbol (fun θ : ℝ ↦
      diagonal ![Complex.exp (-Complex.I * (θ : ℂ)), 0]) := by
    convert isTrigPolySymbol_exp_mode (-1) (diagonal ![(1 : ℂ), 0]) using 1
    ext θ i j; fin_cases i <;> fin_cases j <;> simp
  have hD : IsTrigPolySymbol ord4Diag := by
    have hbase : IsTrigPolySymbol (fun θ : ℝ ↦
        diagonal ![((2 - 2 * Real.cos θ : ℝ) : ℂ), 0]) := by
      convert (IsTrigPolySymbol.const (diagonal ![(2 : ℂ), 0])).sub (he1.add he_neg1) using 1
      ext θ i j; fin_cases i <;> fin_cases j
      · simp only [diagonal_apply_eq, Fin.zero_eta, Matrix.cons_val_zero, Matrix.sub_apply,
          Matrix.add_apply]
        rw [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos,
          show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
          show -Complex.I * (θ : ℂ) = -(θ : ℂ) * Complex.I by ring, Complex.two_cos]
      · simp
      · simp
      · simp
    convert (hbase.mul hbase).add (IsTrigPolySymbol.const (diagonal ![0, 1])) using 1
    ext θ i j; fin_cases i <;> fin_cases j <;> simp [ord4Diag, diagonal_mul_diagonal, sq]
  have hp1 : IsTrigPolySymbol (fun θ : ℝ ↦
      diagonal ![1 + Complex.exp (Complex.I * (θ : ℂ)), 0]) := by
    convert (IsTrigPolySymbol.const (diagonal ![1, 0])).add he1 using 1
    ext θ i j; fin_cases i <;> fin_cases j <;> simp
  have hp0 : IsTrigPolySymbol (fun θ : ℝ ↦
      diagonal ![(1 + Complex.exp (Complex.I * (θ : ℂ))) ^ 2, 1]) := by
    convert (hp1.mul hp1).add (IsTrigPolySymbol.const (diagonal ![0, 1])) using 1
    ext θ i j; fin_cases i <;> fin_cases j <;> simp [diagonal_mul_diagonal, sq]
  have hf_shift := ((isTrigPolySymbol_ord4Rot.mul hD).mul
    isTrigPolySymbol_ord4Rot.conjTranspose).shift (-(2 * Real.pi / 3))
  exact ⟨by simpa [ord4F, sub_eq_add_neg] using hf_shift,
    by simpa [ord4P, sub_eq_add_neg] using hp0.shift (-(2 * Real.pi / 3))⟩

private lemma satisfiesSingleZeroSymbol_ord4F :
    SatisfiesSingleZeroSymbol ord4F (2 * Real.pi / 3) ![1, 0] := by
  have hf_trig := isTrigPolySymbol_ord4F_and_ord4P.1
  have hq0 : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℂ)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp
  have hf0 : ord4F (2 * Real.pi / 3) = ord4Diag 0 := by
    simp only [ord4F, sub_self, ord4Rot_zero, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
  rw [satisfiesSingleZeroSymbol_iff]
  refine ⟨hf_trig.periodic, hf_trig.continuous, ?_, hq0, ?_, ?_, ?_⟩
  · intro θ
    have hD : (ord4Diag (θ - 2 * Real.pi / 3)).PosSemidef := posSemidef_diagonal_ofReal fun i ↦ by
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]; positivity
      · simp
    have heq : ord4F θ = ((ord4Rot (θ - 2 * Real.pi / 3))ᴴ)ᴴ *
        ord4Diag (θ - 2 * Real.pi / 3) * (ord4Rot (θ - 2 * Real.pi / 3))ᴴ := by
      simp only [ord4F, conjTranspose_conjTranspose]
    rw [heq]; exact hD.conjTranspose_mul_mul_same _
  · rw [hf0]; ext i; fin_cases i <;> simp [ord4Diag, mulVec_diagonal]
  · intro v hv; rw [hf0] at hv
    have hv1 : v 1 = 0 := by simpa [ord4Diag, mulVec_diagonal] using congrFun hv 1
    exact ⟨v 0, by ext i; fin_cases i <;> simp [hv1]⟩
  · intro θ hne
    have hD : (ord4Diag (θ - 2 * Real.pi / 3)).PosDef := posDef_diagonal_ofReal fun i ↦ by
      fin_cases i
      · simp only [Fin.zero_eta, Matrix.cons_val_zero]
        have hcos : Real.cos (θ - 2 * Real.pi / 3) ≠ 1 := fun hc ↦ by
          obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).mp hc; exact hne m (by linarith)
        exact sq_pos_of_pos (by linarith [lt_of_le_of_ne (Real.cos_le_one _) hcos])
      · simp
    have hinj : Function.Injective (ord4Rot (θ - 2 * Real.pi / 3))ᴴ.mulVec := fun x y hxy ↦ by
      simpa [mulVec_mulVec, ord4Rot_mul_conj] using congrArg (ord4Rot (θ -
        2 * Real.pi / 3)).mulVec hxy
    have heq : ord4F θ = ((ord4Rot (θ - 2 * Real.pi / 3))ᴴ)ᴴ *
        ord4Diag (θ - 2 * Real.pi / 3) * (ord4Rot (θ - 2 * Real.pi / 3))ᴴ := by
      simp only [ord4F, conjTranspose_conjTranspose]
    rw [heq]; exact hD.conjTranspose_mul_mul_same hinj

private lemma symbolGram_ord4P (θ : ℝ) :
    symbolGram ord4P θ = diagonal (fun i ↦ ((![ord4G (θ - 2 * Real.pi / 3), 2] i : ℝ) : ℂ)) := by
  set φ := θ - 2 * Real.pi / 3
  have hθ : θ - 2 * Real.pi / 3 = φ := rfl
  have hsh : θ + Real.pi - 2 * Real.pi / 3 = φ + Real.pi := by dsimp only [φ]; ring
  have hcm : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.star_def, mul_comm, Complex.mul_conj', Complex.ofReal_pow]
  ext i j; fin_cases i <;> fin_cases j
  · simp only [symbolGram_def, ord4P, diagonal_conjTranspose_eq, diagonal_mul_diagonal,
      Matrix.add_apply, diagonal_apply_eq, Fin.zero_eta, Matrix.cons_val_zero, Pi.star_apply,
      hsh, hθ]
    rw [one_add_exp_add_pi, hcm, hcm, norm_pow, norm_pow, pow_right_comm _ 2 2,
      norm_sq_one_add_exp, pow_right_comm _ 2 2, norm_sq_one_sub_exp]
    dsimp only [ord4G]; push_cast; ring
  · simp [symbolGram_def, ord4P, diagonal_mul_diagonal]
  · simp [symbolGram_def, ord4P, diagonal_mul_diagonal]
  · simp only [symbolGram_def, ord4P, diagonal_conjTranspose_eq, diagonal_mul_diagonal,
      Matrix.add_apply, diagonal_apply_eq, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero,
      Pi.star_apply, star_one, mul_one]
    norm_num

private lemma symbolProjector_ord4P (θ : ℝ) :
    symbolProjector ord4P θ = diagonal (fun i ↦
      ((![(2 + 2 * Real.cos (θ - 2 * Real.pi / 3)) ^ 2 / ord4G (θ - 2 * Real.pi / 3),
        1 / 2] i : ℝ) : ℂ)) := by
  set φ := θ - 2 * Real.pi / 3
  have hθ : θ - 2 * Real.pi / 3 = φ := rfl
  have hne : ∀ i : Fin 2, (![ord4G φ, 2] i : ℝ) ≠ 0 := fun i ↦ by
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]; linarith [ord4G_ge φ]
    · norm_num
  have hmc : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rw [symbolProjector_def, symbolGram_ord4P θ, inv_diagonal_ofReal hne]
  ext i j; fin_cases i <;> fin_cases j
  · simp only [ord4P, diagonal_conjTranspose_eq, diagonal_mul_diagonal, diagonal_apply_eq,
      Fin.zero_eta, Matrix.cons_val_zero, Pi.star_apply, hθ]
    rw [show ∀ a b : ℂ, a * b * star a = (a * star a) * b by intros; ring,
      hmc, norm_pow, pow_right_comm _ 2 2, norm_sq_one_add_exp]
    push_cast; ring
  · simp [ord4P, diagonal_mul_diagonal]
  · simp [ord4P, diagonal_mul_diagonal]
  · simp [ord4P, diagonal_mul_diagonal]

private lemma satisfiesSymbolConditionIII_ord4 :
    SatisfiesSymbolConditionIII ord4F ord4P (2 * Real.pi / 3) ![1, 0] := by
  set θ₀ : ℝ := 2 * Real.pi / 3
  let q₀ : Fin 2 → ℂ := ![1, 0]
  let μ : ℝ → ℝ := fun θ ↦ (2 + 2 * Real.cos (θ - θ₀)) ^ 2 / ord4G (θ - θ₀)
  have hq0 : ‖WithLp.toLp 2 q₀‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [q₀]
  rw [satisfiesSymbolConditionIII_iff]
  refine ⟨fun _ ↦ q₀, μ, 1 / 16, Eventually.of_forall fun θ ↦ ⟨hq0, ?_⟩, tendsto_const_nhds, ?_⟩
  · rw [symbolProjector_ord4P θ]; ext i; fin_cases i <;> simp [q₀, μ, θ₀, mulVec_diagonal]
  · have hcont : ContinuousAt (fun θ : ℝ ↦ 1 / ord4G (θ - θ₀)) θ₀ :=
      continuousAt_const.div (by dsimp only [ord4G]; fun_prop) (by linarith [ord4G_ge (θ₀ - θ₀)])
    have htend : Tendsto (fun θ : ℝ ↦ 1 / ord4G (θ - θ₀)) (𝓝[≠] θ₀) (𝓝 (1 / 16)) := by
      have hval : (1 : ℝ) / ord4G (θ₀ - θ₀) = 1 / 16 := by
        dsimp only [ord4G]; rw [sub_self, Real.cos_zero]; norm_num
      exact hval ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    rw [eventuallyEq_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨Real.pi / 3, by positivity, fun θ hdist hne ↦ ?_⟩
    rw [Real.dist_eq] at hdist
    set φ := θ - θ₀
    have hcos_gt : (1 / 2 : ℝ) < Real.cos φ := by
      rw [← Real.cos_abs φ, ← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos ⟨abs_nonneg φ, by linarith [Real.pi_pos]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hdist
    have hΔ_pos : 0 < 2 - 2 * Real.cos φ := by
      have hne1 : Real.cos φ ≠ 1 := fun hc ↦ by
        obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).mp hc
        have hm0 : m = 0 := by
          by_contra hm_ne
          have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm_ne
          have h2 : 2 * Real.pi ≤ |φ| := by
            rw [show φ = (m : ℝ) * (2 * Real.pi) by dsimp only [φ]; linarith, abs_mul,
              abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
            nlinarith [Real.pi_pos]
          linarith [Real.pi_pos]
        apply Set.mem_compl_singleton_iff.mp hne
        dsimp only [φ] at hm; rw [hm0] at hm; simp only [Int.cast_zero, zero_mul] at hm; linarith
      linarith [lt_of_le_of_ne (Real.cos_le_one φ) hne1]
    have hf_min : minHermitianEigenvalue (ord4F θ) = (2 - 2 * Real.cos φ) ^ 2 := by
      rw [show ord4F θ = ord4Rot φ * ord4Diag φ * (ord4Rot φ)ᴴ from rfl]
      dsimp only [ord4Diag]
      rw [minHermitianEigenvalue_conj_unitary (isHermitian_diagonal_ofReal _) (ord4Rot_mul_conj φ)
          (ord4Rot_conj_mul φ),
        minHermitianEigenvalue_diagonal, inf_fin_two, min_eq_left (by nlinarith)]
    have hg_pos : 0 < ord4G φ := by linarith [ord4G_ge φ]
    have h1_sub : 1 - μ θ = (2 - 2 * Real.cos φ) ^ 2 / ord4G φ := by
      change 1 - (2 + 2 * Real.cos φ) ^ 2 / ord4G φ = (2 - 2 * Real.cos φ) ^ 2 / ord4G φ
      field_simp [hg_pos.ne']; dsimp only [ord4G]; ring
    rw [hf_min, h1_sub, div_div, mul_comm (ord4G φ), ← div_div, div_self (pow_ne_zero 2 hΔ_pos.ne')]

/-- **Compiling non-diagonal `d = 2` counterexample to the literal statement of Theorem 4.1
(`\label{th:tgmopt}`, lines 503–518)**: there exist trigonometric-polynomial symbols
`f, p : ℝ → Matrix (Fin 2) (Fin 2) ℂ` with $\theta_0 = 2\pi / 3$ and $q_0 = [1, 0]^T$ satisfying
`\eqref{eqn:condition_on_f}`, Conditions `(i)`, `(ii)` with `1` a **simple** eigenvalue of
$\mathbf{s}(\theta_0)$, and faithful eigenbranch Condition `(iii)` (with constant eigenvector
$w(\theta) = q_0$ and finite limit $1 / 16$), such that $\mathcal{A}_{2^t}(\mathbf{f}) > 0$ for
every $t \ge 1$, yet the rotating null-branch $R(\theta - \theta_0) q_0$ of $\mathbf{f}(\theta)$
prevents any uniform $\gamma > 0$ from satisfying
`SatisfiesApproxProperty (blockCirculant (2 * k) f) (circulantProjector k p) γ` across all dyadic
levels $k = 2^{t - 1}$ ($t \ge 1$). -/
theorem exists_counterexample_tgmopt_order_four :
    ∃ (f p : ℝ → Matrix (Fin 2) (Fin 2) ℂ) (θ₀ : ℝ) (q₀ : Fin 2 → ℂ),
      IsTrigPolySymbol f ∧ IsTrigPolySymbol p ∧
      SatisfiesSingleZeroSymbol f θ₀ q₀ ∧
      SatisfiesSymbolConditionI p ∧
      SatisfiesSymbolConditionII p θ₀ q₀ ∧
      (∀ v : Fin 2 → ℂ, symbolProjector p θ₀ *ᵥ v = v → ∃ c : ℂ, v = c • q₀) ∧
      SatisfiesSymbolConditionIII f p θ₀ q₀ ∧
      (∀ t : ℕ, 1 ≤ t → (blockCirculant (2 ^ t) f).PosDef) ∧
      ¬ ∃ γ : ℝ, 0 < γ ∧ ∀ k : ℕ, [NeZero k] → (blockCirculant (2 * k) f).PosDef →
        SatisfiesApproxProperty (blockCirculant (2 * k) f) (circulantProjector k p) γ := by
  let θ₀ : ℝ := 2 * Real.pi / 3
  let q₀ : Fin 2 → ℂ := ![1, 0]
  have hp_condI : SatisfiesSymbolConditionI ord4P :=
    (satisfiesSymbolConditionI_iff ord4P).mpr fun θ ↦ by
      rw [symbolGram_ord4P θ]
      exact posDef_diagonal_ofReal fun i ↦ by
        fin_cases i
        · simp only [Fin.zero_eta, Matrix.cons_val_zero]; linarith [ord4G_ge (θ - θ₀)]
        · simp
  have hs0 : symbolProjector ord4P θ₀ = diagonal ![(1 : ℂ), (1 / 2 : ℂ)] := by
    rw [symbolProjector_ord4P θ₀]; ext i j; fin_cases i <;> fin_cases j <;> simp [ord4G, θ₀]
  have hp_condII : SatisfiesSymbolConditionII ord4P θ₀ q₀ := by
    rw [satisfiesSymbolConditionII_iff, hs0]; ext i; fin_cases i <;> simp [q₀, mulVec_diagonal]
  have hp_simple : ∀ v : Fin 2 → ℂ, symbolProjector ord4P θ₀ *ᵥ v = v → ∃ c : ℂ, v = c • q₀ := by
    intro v hv; rw [hs0] at hv
    have hv1 : v 1 = 0 := by
      have h1 := congrFun hv 1
      simp only [mulVec_diagonal, Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      linear_combination -2 * h1
    exact ⟨v 0, by ext i; fin_cases i <;> simp [q₀, hv1]⟩
  have hcirc_pd : ∀ t : ℕ, 1 ≤ t → (blockCirculant (2 ^ t) ord4F).PosDef := fun t _ ↦ by
    have : NeZero (2 ^ t) := ⟨pow_ne_zero t two_ne_zero⟩
    rw [posDef_blockCirculant_iff_grid_avoid satisfiesSingleZeroSymbol_ord4F]
    intro i m hgrid
    rw [fourierGridPoint_def] at hgrid
    have hrat : (i.val : ℝ) / (2 ^ t : ℝ) = 1 / 3 + (m : ℝ) := by
      refine mul_left_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0) ?_
      have hθ₀_eq : (2 * Real.pi / 3 : ℝ) = (2 * Real.pi) * (1 / 3) := by ring
      rw [hθ₀_eq, mul_div_assoc] at hgrid; push_cast at hgrid; linarith
    have hint_real : (3 * (i.val : ℤ) : ℝ) = ((2 ^ t : ℤ) * (1 + 3 * m) : ℤ) := by
      push_cast; field_simp [(by positivity : (2 ^ t : ℝ) ≠ 0)] at hrat; linarith
    exact pow_two_not_dvd_three t m i.val (by exact_mod_cast hint_real)
  refine ⟨ord4F, ord4P, θ₀, q₀, isTrigPolySymbol_ord4F_and_ord4P.1,
    isTrigPolySymbol_ord4F_and_ord4P.2, satisfiesSingleZeroSymbol_ord4F, hp_condI, hp_condII,
    hp_simple, satisfiesSymbolConditionIII_ord4, hcirc_pd, ?_⟩
  rintro ⟨γ, hγ_pos, happrox⟩
  obtain ⟨t₀, ht₀⟩ := exists_pow_lt_of_lt_one (div_pos (by positivity : (0 : ℝ) < 1 / 4)
    (mul_pos hγ_pos (by norm_num : (0 : ℝ) < 36))) (by norm_num : (1 / 4 : ℝ) < 1)
  let t : ℕ := max t₀ 2
  have ht_ge2 : 2 ≤ t := le_max_right t₀ 2
  let k : ℕ := 2 ^ (t - 1)
  have hk_eq : 2 * k = 2 ^ t := by dsimp only [k]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have : NeZero k := ⟨pow_ne_zero _ two_ne_zero⟩
  have hpd_2k : (blockCirculant (2 * k) ord4F).PosDef := hk_eq ▸ hcirc_pd t (by omega)
  have hap := happrox k hpd_2k
  rw [satisfiesApproxProperty_iff_loewner hpd_2k.isHermitian
    (hp_condI.injective_circulantProjector k)] at hap
  have hloew := (loewner_circulantProjector_iff_aliasingProjectorResidual k ord4F hp_condI γ).mp
    hap.2
  let q_nat : ℕ := (2 ^ t) / 3
  have h4 : 4 ≤ 2 ^ t := calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht_ge2
  have hblock := hloew ⟨q_nat, by dsimp only [q_nat]; omega⟩
  set θ_q := fourierGridPoint (2 * k) ⟨q_nat, by omega⟩
  set φ := θ_q - θ₀
  let v : Fin 2 → ℂ := ord4Rot φ *ᵥ q₀
  have hv_eq : v = ![(Real.cos φ : ℂ), (Real.sin φ : ℂ)] := by
    ext i; fin_cases i <;> simp [v, ord4Rot, q₀]
  let u : Fin 2 × Fin 2 → ℂ := fun (b, i) ↦ if b = 0 then v i else 0
  have hpsd_diff := (Matrix.le_iff.mp hblock).re_dotProduct_nonneg u
  have hL_eval : RCLike.re (star u ⬝ᵥ (aliasingProjectorResidual ord4P θ_q *ᵥ u)) =
      Real.cos φ ^ 2 * ((2 - 2 * Real.cos φ) ^ 2 / ord4G φ) + (1 / 2) * Real.sin φ ^ 2 := by
    rw [dotProduct_firstBlock_mulVec]
    have hsub_mat : (of fun i j ↦ aliasingProjectorResidual ord4P θ_q (0, i) (0, j)) =
        diagonal fun i ↦ ((![(2 - 2 * Real.cos φ) ^ 2 / ord4G φ, 1 / 2] i : ℝ) : ℂ) := by
      ext i j; rw [of_apply, aliasingProjectorResidual_zero_zero, Matrix.sub_apply,
        symbolProjector_ord4P θ_q]
      have hg_pos : 0 < ord4G φ := by linarith [ord4G_ge φ]
      fin_cases i <;> fin_cases j
      · simp only [one_apply_eq, diagonal_apply_eq, Fin.zero_eta, Matrix.cons_val_zero]
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub]
        congr 1
        change 1 - (2 + 2 * Real.cos φ) ^ 2 / ord4G φ = (2 - 2 * Real.cos φ) ^ 2 / ord4G φ
        field_simp [hg_pos.ne']; dsimp only [ord4G]; ring
      · simp
      · simp
      · simp only [one_apply_eq, diagonal_apply_eq, Fin.mk_one, Matrix.cons_val_one,
          Matrix.cons_val_zero]
        norm_num
    rw [hsub_mat, hv_eq]
    simp only [mulVec_diagonal, dotProduct, Fin.sum_univ_two, Pi.star_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, Complex.conj_ofReal]
    rw [show ((Real.cos φ : ℂ) * ((((2 - 2 * Real.cos φ) ^ 2 / ord4G φ : ℝ) : ℂ) *
        (Real.cos φ : ℂ)) + (Real.sin φ : ℂ) * (((1 / 2 : ℝ) : ℂ) * (Real.sin φ : ℂ))) =
        (((Real.cos φ ^ 2 * ((2 - 2 * Real.cos φ) ^ 2 / ord4G φ) +
          (1 / 2) * Real.sin φ ^ 2 : ℝ)) : ℂ) by push_cast; ring, rclike_re_ofReal]
  have hF_eval : RCLike.re (star u ⬝ᵥ ((((γ : ℝ) : ℂ) • aliasingBlockDiag ord4F θ_q) *ᵥ u)) =
      γ * (2 - 2 * Real.cos φ) ^ 2 := by
    rw [dotProduct_firstBlock_mulVec]
    have hmat : (of fun i j ↦ (((γ : ℝ) : ℂ) • aliasingBlockDiag ord4F θ_q) (0, i) (0, j)) =
        ((γ : ℝ) : ℂ) • ord4F θ_q := by ext i j; simp [aliasingBlockDiag_apply]
    have hfv : ord4F θ_q *ᵥ v = (((2 - 2 * Real.cos φ) ^ 2 : ℝ) : ℂ) • v := by
      have hRv : (ord4Rot φ)ᴴ *ᵥ v = q₀ := by
        dsimp only [v]; rw [mulVec_mulVec, ord4Rot_conj_mul φ, one_mulVec]
      rw [show ord4F θ_q = ord4Rot φ * ord4Diag φ * (ord4Rot φ)ᴴ from rfl, ← mulVec_mulVec, hRv,
        ← mulVec_mulVec, show ord4Diag φ *ᵥ q₀ = (((2 - 2 * Real.cos φ) ^ 2 : ℝ) : ℂ) • q₀ by
          ext i; fin_cases i <;> simp [ord4Diag, q₀, mulVec_diagonal], mulVec_smul]
    have hv_self : star v ⬝ᵥ v = 1 := by
      rw [hv_eq]; simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Complex.star_def, Complex.conj_ofReal]
      exact_mod_cast (by linarith [Real.cos_sq_add_sin_sq φ] :
        Real.cos φ * Real.cos φ + Real.sin φ * Real.sin φ = 1)
    rw [hmat, smul_mulVec, hfv, smul_smul, dotProduct_smul, hv_self, smul_eq_mul, mul_one,
      ← Complex.ofReal_mul, rclike_re_ofReal]
  rw [sub_mulVec, dotProduct_sub, map_sub, hF_eval, hL_eval, sub_nonneg] at hpsd_diff
  have hΔ_q_pos : 0 < 2 - 2 * Real.cos φ := by
    have havoid := (posDef_blockCirculant_iff_grid_avoid satisfiesSingleZeroSymbol_ord4F).mp hpd_2k
      ⟨q_nat, by omega⟩
    have hcos_ne : Real.cos φ ≠ 1 := fun hc ↦ by
      obtain ⟨m, hm⟩ := (Real.cos_eq_one_iff _).mp hc
      exact havoid m (by dsimp only [φ, θ₀] at hm; linarith)
    linarith [lt_of_le_of_ne (Real.cos_le_one _) hcos_ne]
  have hdiff_eq : φ = -(2 * Real.pi / 3) * (((2 ^ t) % 3 : ℕ) : ℝ) / (2 ^ t : ℝ) := by
    have hdiv_mod : 3 * q_nat + (2 ^ t) % 3 = 2 ^ t := Nat.div_add_mod (2 ^ t) 3
    dsimp only [φ, θ_q, θ₀]
    rw [fourierGridPoint_def, show ((2 * k : ℕ) : ℝ) = (2 ^ t : ℝ) by exact_mod_cast hk_eq]
    have hcast : (2 ^ t : ℝ) = 3 * (q_nat : ℝ) + (((2 ^ t) % 3 : ℕ) : ℝ) := by
      exact_mod_cast hdiv_mod.symm
    field_simp [(by positivity : (2 ^ t : ℝ) ≠ 0)]; linarith
  have hcos_nonneg : 0 ≤ Real.cos φ := by
    have h4_le : (4 : ℝ) ≤ (2 ^ t : ℝ) := by exact_mod_cast h4
    have hr_le : (((2 ^ t) % 3 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : (2 ^ t) % 3 ≤ 2)
    have habs_le : |φ| ≤ Real.pi / 2 := by
      rw [hdiff_eq, abs_div, abs_mul, abs_neg, abs_of_pos (by positivity),
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
      nlinarith [Real.pi_pos]
    exact Real.cos_nonneg_of_mem_Icc (abs_le.mp habs_le)
  have hfirst_nn : 0 ≤ Real.cos φ ^ 2 * ((2 - 2 * Real.cos φ) ^ 2 / ord4G φ) := by
    have hg_pos : 0 < ord4G φ := by linarith [ord4G_ge φ]
    exact mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) hg_pos.le)
  have hcancel : 1 / 4 ≤ γ * (2 - 2 * Real.cos φ) := by
    have hsin : (1 / 2) * Real.sin φ ^ 2 = (1 / 4) * (2 - 2 * Real.cos φ) * (1 + Real.cos φ) := by
      nlinarith [Real.sin_sq_add_cos_sq φ]
    have hlow : (1 / 4) * (2 - 2 * Real.cos φ) ≤ γ * (2 - 2 * Real.cos φ) ^ 2 := by nlinarith
    nlinarith
  have hdist_q : |φ| ≤ 6 / (2 ^ t : ℝ) := by
    rw [hdiff_eq, abs_div, abs_mul, abs_neg, abs_of_pos (by positivity),
      abs_of_nonneg (Nat.cast_nonneg _), abs_of_pos (by positivity)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hpi_lt : Real.pi < 4 := Real.pi_lt_four
    have hr_le : (((2 ^ t) % 3 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (by omega : (2 ^ t) % 3 ≤ 2)
    nlinarith [Real.pi_pos]
  have hΔ_q_le : 2 - 2 * Real.cos φ ≤ (6 / (2 ^ t : ℝ)) ^ 2 := by
    have h1 : 2 - 2 * Real.cos φ ≤ φ ^ 2 := by
      have hhalf : 2 - 2 * Real.cos φ = 4 * Real.sin (φ / 2) ^ 2 := by
        have hc := Real.cos_two_mul (φ / 2)
        rw [show 2 * (φ / 2) = φ by ring] at hc; linarith [Real.sin_sq_add_cos_sq (φ / 2)]
      have hs := pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs (x := φ / 2)) 2
      rw [sq_abs, sq_abs] at hs; linarith
    exact h1.trans ((sq_abs φ).symm ▸ pow_le_pow_left₀ (abs_nonneg _) hdist_q 2)
  have hpow_le : (1 / 4 : ℝ) ^ t ≤ (1 / 4 : ℝ) ^ t₀ :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left t₀ 2)
  have h36_eq : (6 / (2 ^ t : ℝ)) ^ 2 = 36 * (1 / 4 : ℝ) ^ t := by
    have h4p : ((2 : ℝ) ^ t) ^ 2 = (4 : ℝ) ^ t := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [div_pow, h4p, div_eq_mul_inv, ← inv_pow]; norm_num
  have hlt_quarter : γ * (2 - 2 * Real.cos φ) < 1 / 4 := by
    calc γ * (2 - 2 * Real.cos φ)
        ≤ γ * (36 * (1 / 4 : ℝ) ^ t) := by
            rw [← h36_eq]; exact mul_le_mul_of_nonneg_left hΔ_q_le hγ_pos.le
      _ = (γ * 36) * (1 / 4 : ℝ) ^ t := by ring
      _ ≤ (γ * 36) * (1 / 4 : ℝ) ^ t₀ := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ < (γ * 36) * ((1 / 4) / (γ * 36)) := mul_lt_mul_of_pos_left ht₀ (by positivity)
      _ = 1 / 4 := mul_div_cancel₀ _ (by positivity)
  linarith

end OrderFourCounterexample

/-! ### 3. Remark 4.4 (`\label{rmk:eig_p_pi}`) -/

section RemarkFourFour

/-- Block-diagonal $(d + 1) \times (d + 1)$ matrix $\mathrm{diag}(\mu, M)$ in Remark 4.4
(`\label{rmk:eig_p_pi}`), separating index `0` from the trailing $d \times d$ block `M`. -/
def firstBlockDiag {d : ℕ} (μ : ℂ) (M : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ :=
  of fun i j ↦ Fin.cases (Fin.cases μ (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ M i' j') j) i

/-- Definitional unfolding of `firstBlockDiag`. -/
theorem firstBlockDiag_def {d : ℕ} (μ : ℂ) (M : Matrix (Fin d) (Fin d) ℂ) :
    firstBlockDiag μ M = of fun i j ↦
      Fin.cases (Fin.cases μ (fun _ ↦ 0) j) (fun i' ↦ Fin.cases 0 (fun j' ↦ M i' j') j) i := by rfl

/-- `(0, 0)` entry of `firstBlockDiag`. -/
@[simp] theorem firstBlockDiag_zero_zero {d : ℕ} (μ : ℂ) (M : Matrix (Fin d) (Fin d) ℂ) :
    firstBlockDiag μ M 0 0 = μ := by rw [firstBlockDiag_def]; rfl

/-- `(0, j + 1)` entry of `firstBlockDiag`. -/
@[simp] theorem firstBlockDiag_zero_succ {d : ℕ} (μ : ℂ) (M : Matrix (Fin d) (Fin d) ℂ)
    (j : Fin d) : firstBlockDiag μ M 0 j.succ = 0 := by rw [firstBlockDiag_def]; rfl

/-- `(i + 1, 0)` entry of `firstBlockDiag`. -/
@[simp] theorem firstBlockDiag_succ_zero {d : ℕ} (μ : ℂ) (M : Matrix (Fin d) (Fin d) ℂ)
    (i : Fin d) : firstBlockDiag μ M i.succ 0 = 0 := by rw [firstBlockDiag_def]; rfl

/-- `(i + 1, j + 1)` entry of `firstBlockDiag`. -/
@[simp] theorem firstBlockDiag_succ_succ {d : ℕ} (μ : ℂ) (M : Matrix (Fin d) (Fin d) ℂ)
    (i j : Fin d) : firstBlockDiag μ M i.succ j.succ = M i j := by rw [firstBlockDiag_def]; rfl

private lemma tendsto_sum_finset {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ} {x : ℝ} {g : ι → ℂ}
    (hf : ∀ i ∈ s, Tendsto (f i) (𝓝 x) (𝓝 (g i))) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) (𝓝 x) (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Remark 4.4 (`\label{rmk:eig_p_pi}`, lines 853–948)**: if
`p θ = H θ * firstBlockDiag (lam₁ θ) (M θ) * (H θ)ᴴ` where `H`, `lam₁`, and `M` are continuous at
`θ₀ + π`, column `0` of `H (θ₀ + π)` equals the unit vector `q₀`, and columns `1, …, d` of
`H (θ₀ + π)` are orthogonal to `q₀`, then
`p (θ + π) *ᵥ q₀ - lam₁ (θ + π) • q₀ → 0` as `θ → θ₀`. -/
theorem tendsto_mulVec_sub_smul_of_block_split {d : ℕ}
    {p H : ℝ → Matrix (Fin (d + 1)) (Fin (d + 1)) ℂ} {lam₁ : ℝ → ℂ}
    {M : ℝ → Matrix (Fin d) (Fin d) ℂ} {θ₀ : ℝ} {q₀ : Fin (d + 1) → ℂ}
    (hp_eq : ∀ θ : ℝ, p θ = H θ * firstBlockDiag (lam₁ θ) (M θ) * (H θ)ᴴ)
    (hH_cont : ContinuousAt H (θ₀ + Real.pi))
    (hlam_cont : ContinuousAt lam₁ (θ₀ + Real.pi))
    (hM_cont : ContinuousAt M (θ₀ + Real.pi))
    (hq₀_norm : ‖WithLp.toLp 2 q₀‖ = 1)
    (hcol0 : (fun i ↦ H (θ₀ + Real.pi) i 0) = q₀)
    (horth : ∀ j : Fin d, star (fun i ↦ H (θ₀ + Real.pi) i j.succ) ⬝ᵥ q₀ = 0) :
    Tendsto (fun θ ↦ p (θ + Real.pi) *ᵥ q₀ - lam₁ (θ + Real.pi) • q₀) (𝓝 θ₀) (𝓝 0) := by
  have hq_self : star q₀ ⬝ᵥ q₀ = 1 := by
    have h1 := hermitianNormSq_one (I := Fin (d + 1)) (𝕜 := ℂ) q₀
    rw [hermitianNormSq_def, one_mulVec, hq₀_norm, one_pow] at h1
    have him := (isHermitian_one (n := Fin (d + 1)) (α := ℂ)).im_star_dotProduct_mulVec_self q₀
    rw [one_mulVec] at him
    exact Complex.ext h1 (by simpa using him)
  have hval0 : p (θ₀ + Real.pi) *ᵥ q₀ - lam₁ (θ₀ + Real.pi) • q₀ = 0 := by
    rw [hp_eq (θ₀ + Real.pi), Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec]
    have hHq : (H (θ₀ + Real.pi))ᴴ *ᵥ q₀ = Pi.single 0 1 := by
      ext k
      refine Fin.cases ?_ (fun j ↦ ?_) k
      · simp only [Pi.single_eq_same]
        change star (fun i ↦ H (θ₀ + Real.pi) i 0) ⬝ᵥ q₀ = 1
        rw [hcol0, hq_self]
      · simp only [Pi.single_eq_of_ne (Fin.succ_ne_zero j)]
        exact horth j
    have hBq : firstBlockDiag (lam₁ (θ₀ + Real.pi)) (M (θ₀ + Real.pi)) *ᵥ Pi.single 0 1 =
        lam₁ (θ₀ + Real.pi) • Pi.single 0 1 := by
      ext k
      refine Fin.cases ?_ (fun j ↦ ?_) k <;> simp [mulVec]
    have hH0 : H (θ₀ + Real.pi) *ᵥ Pi.single 0 1 = q₀ := by
      rw [← hcol0]; ext i; simp [mulVec]
    rw [hHq, hBq, mulVec_smul, hH0, sub_self]
  rw [← hval0, tendsto_pi_nhds]
  intro r
  have hshift : Tendsto (fun θ : ℝ ↦ θ + Real.pi) (𝓝 θ₀) (𝓝 (θ₀ + Real.pi)) :=
    tendsto_id.add tendsto_const_nhds
  have hH_entry : ∀ a b,
      Tendsto (fun θ ↦ H (θ + Real.pi) a b) (𝓝 θ₀) (𝓝 (H (θ₀ + Real.pi) a b)) := fun a b ↦
    ((continuous_apply_apply a b).continuousAt.tendsto.comp hH_cont.tendsto).comp hshift
  have hlam_sh : Tendsto (fun θ ↦ lam₁ (θ + Real.pi)) (𝓝 θ₀) (𝓝 (lam₁ (θ₀ + Real.pi))) :=
    hlam_cont.tendsto.comp hshift
  have hM_entry : ∀ a b,
      Tendsto (fun θ ↦ M (θ + Real.pi) a b) (𝓝 θ₀) (𝓝 (M (θ₀ + Real.pi) a b)) := fun a b ↦
    ((continuous_apply_apply a b).continuousAt.tendsto.comp hM_cont.tendsto).comp hshift
  have hB_entry : ∀ a b,
      Tendsto (fun θ ↦ firstBlockDiag (lam₁ (θ + Real.pi)) (M (θ + Real.pi)) a b) (𝓝 θ₀)
        (𝓝 (firstBlockDiag (lam₁ (θ₀ + Real.pi)) (M (θ₀ + Real.pi)) a b)) :=
    fun a b ↦ by
      refine Fin.cases ?_ (fun a' ↦ ?_) a <;> refine Fin.cases ?_ (fun b' ↦ ?_) b
      · simpa using hlam_sh
      · simp
      · simp
      · simpa using hM_entry a' b'
  have heq : ∀ t : ℝ, (p (t + Real.pi) *ᵥ q₀ - lam₁ (t + Real.pi) • q₀) r =
      (∑ s, (∑ u, (∑ v, H (t + Real.pi) r v *
          firstBlockDiag (lam₁ (t + Real.pi)) (M (t + Real.pi)) v u) *
            star (H (t + Real.pi) s u)) * q₀ s) - lam₁ (t + Real.pi) * q₀ r := fun t ↦ by
    simp only [hp_eq (t + Real.pi), Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
    rfl
  simp_rw [heq]
  refine Tendsto.sub ?_ (hlam_sh.mul tendsto_const_nhds)
  refine tendsto_sum_finset _ fun s _ ↦ Tendsto.mul ?_ tendsto_const_nhds
  refine tendsto_sum_finset _ fun u _ ↦ Tendsto.mul ?_
    (continuous_star.continuousAt.tendsto.comp (hH_entry s u))
  exact tendsto_sum_finset _ fun v _ ↦ (hH_entry r v).mul (hB_entry v u)

end RemarkFourFour

end Papers.arxiv_2101_06434
