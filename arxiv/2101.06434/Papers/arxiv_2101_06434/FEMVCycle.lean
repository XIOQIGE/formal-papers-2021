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

public import Papers.arxiv_2101_06434.FEMOptimality

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Section 5.5 (`r = 2`): Coarse Symbol Self-Similarity and V-Cycle Convergence

Formalization of Section 5.5 (`r = 2`, lines 1738–1809) of Bolten, Donatelli, Ferrari, and Furci
(`arXiv:2101.06434v2`), covering both linear interpolation `linInterpSymbol 2` and the geometric
FEM projector `geomProjectorSymbol 2`, under standard Lean axioms.

## Main declarations

* `femCoarseStiffnessSymbolTwo`, `satisfiesSingleZeroSymbol_femCoarseStiffnessSymbolTwo`,
  `minHermitianEigenvalue_femCoarseStiffnessSymbolTwo_ge`: coarse Galerkin symbol
  $\mathbf{f}_1(\theta) = \begin{bmatrix} 8 & -4(1 + e^{i\theta}) \\ -4(1 + e^{-i\theta}) & 8
  \end{bmatrix}$ and its quadratic zero at $\theta_0 = 0$.
* `coarseSymbol_lagrangeStiffnessSymbol_two_linInterp`,
  `coarseSymbol_femCoarseStiffnessSymbolTwo_linInterp`,
  `coarseSymbol_lagrangeStiffnessSymbol_two_geom`: exact coarse-grid self-similarity identities
  across levels $\ell \ge 0$.
* `exists_galerkinProjector_bounds_degree_two_linInterp`,
  `exists_galerkinProjector_bounds_degree_two_geom`,
  `exists_galerkinProjector_bounds_degree_two_pi_div_three`: uniform level-independent
  phase-shifted Galerkin projector operator-norm bounds (`\eqref{eq:bound_1_2_vcycle}`) for both
  projectors and their unconditional instantiation at $\theta_0 = \pi / 3$ for `¬ 3 ∣ k`.
-/

public section

open scoped BigOperators ComplexOrder InnerProductSpace Kronecker Matrix MatrixOrder
  Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2101_06434

open Filter Matrix

/-! ### 1. Coarse Stiffness Symbol `femCoarseStiffnessSymbolTwo` & Self-Similarity -/

section CoarseStiffnessDegreeTwo

/-- Auxiliary `2 × 2` matrix symbol $\mathbf{f}_1(\theta) =
\begin{bmatrix} 8 & -4(1 + e^{i\theta}) \\ -4(1 + e^{-i\theta}) & 8 \end{bmatrix}$ arising as the
exact coarse Galerkin symbol $\widehat{\mathbf{f}_{\mathbb{Q}_2}}(\theta)$ of linear
interpolation $\mathbf{p}_{L_2}$ in Section 5.5 (`r = 2`). -/
noncomputable def femCoarseStiffnessSymbolTwo (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  of ![![8, -4 * (1 + Complex.exp (Complex.I * (θ : ℂ)))],
       ![-4 * (1 + Complex.exp (-Complex.I * (θ : ℂ))), 8]]

/-- Unfolded definition of `femCoarseStiffnessSymbolTwo`. -/
theorem femCoarseStiffnessSymbolTwo_def (θ : ℝ) :
    femCoarseStiffnessSymbolTwo θ =
      of ![![8, -4 * (1 + Complex.exp (Complex.I * (θ : ℂ)))],
           ![-4 * (1 + Complex.exp (-Complex.I * (θ : ℂ))), 8]] := by rfl

private lemma conjTranspose_of_two (a b c d : ℂ) :
    (of ![![a, b], ![c, d]])ᴴ = of ![![star a, star c], ![star b, star d]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply]

private lemma star_exp_I_mul_real (t : ℝ) :
    star (Complex.exp (Complex.I * (t : ℂ))) = Complex.exp (-Complex.I * (t : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]

private lemma star_exp_neg_I_mul_real (t : ℝ) :
    star (Complex.exp (-Complex.I * (t : ℂ))) = Complex.exp (Complex.I * (t : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]; congr 1
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg]

private lemma exp_I_add_pi_real (t : ℝ) :
    Complex.exp (Complex.I * ((t + Real.pi : ℝ) : ℂ)) = -Complex.exp (Complex.I * (t : ℂ)) := by
  rw [show Complex.I * ((t + Real.pi : ℝ) : ℂ) =
      Complex.I * (t : ℂ) + (Real.pi : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_pi_mul_I]; ring

private lemma exp_neg_I_add_pi_real (t : ℝ) :
    Complex.exp (-Complex.I * ((t + Real.pi : ℝ) : ℂ)) =
      -Complex.exp (-Complex.I * (t : ℂ)) := by
  rw [show -Complex.I * ((t + Real.pi : ℝ) : ℂ) =
      -Complex.I * (t : ℂ) - (Real.pi : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]

private lemma exp_I_mul_two_eq_sq (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) ^ 2 = Complex.exp (Complex.I * ((2 * θ : ℝ) : ℂ)) := by
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma exp_neg_I_mul_two_eq_sq (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) ^ 2 = Complex.exp (-Complex.I * ((2 * θ : ℝ) : ℂ)) := by
  rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring

private lemma exp_I_mul_neg_I_eq_one (θ : ℝ) :
    Complex.exp (Complex.I * (θ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) = 1 := by
  rw [← Complex.exp_add]; ring_nf; exact Complex.exp_zero

private lemma exp_neg_I_mul_real_eq_inv (θ : ℝ) :
    Complex.exp (-Complex.I * (θ : ℂ)) = (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ := by
  rw [neg_mul, Complex.exp_neg]

private lemma matrix_fin_two_ext_iff {α : Type*} (M N : Matrix (Fin 2) (Fin 2) α) :
    M = N ↔ M 0 0 = N 0 0 ∧ M 0 1 = N 0 1 ∧ M 1 0 = N 1 0 ∧ M 1 1 = N 1 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl, rfl⟩
  · rintro ⟨h00, h01, h10, h11⟩
    ext i j
    fin_cases i <;> fin_cases j
    · exact h00
    · exact h01
    · exact h10
    · exact h11

private lemma linInterpSymbol_two_eq (θ : ℝ) :
    linInterpSymbol 2 θ =
      of ![![1 + Complex.exp (-Complex.I * (θ : ℂ)), Complex.exp (Complex.I * (θ : ℂ)) + 1],
           ![2 * Complex.exp (-Complex.I * (θ : ℂ)), 2]] := by
  rw [linInterpSymbol_two]; ext i j; fin_cases i <;> fin_cases j <;> simp

private lemma linInterpSymbol_two_add_pi_eq (θ : ℝ) :
    linInterpSymbol 2 (θ + Real.pi) =
      of ![![1 - Complex.exp (-Complex.I * (θ : ℂ)), -Complex.exp (Complex.I * (θ : ℂ)) + 1],
           ![-2 * Complex.exp (-Complex.I * (θ : ℂ)), 2]] := by
  rw [linInterpSymbol_two_eq, exp_I_add_pi_real, exp_neg_I_add_pi_real]
  ext i j; fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg]

private lemma lagrangeStiffnessSymbol_two_add_pi_eq (θ : ℝ) :
    lagrangeStiffnessSymbol 2 (θ + Real.pi) = (3⁻¹ : ℂ) •
      of ![![16, -8 * (1 - Complex.exp (Complex.I * (θ : ℂ)))],
           ![-8 * (1 - Complex.exp (-Complex.I * (θ : ℂ))),
             14 - Complex.exp (Complex.I * (θ : ℂ)) - Complex.exp (-Complex.I * (θ : ℂ))]] := by
  rw [lagrangeStiffnessSymbol_two, exp_I_add_pi_real, exp_neg_I_add_pi_real]
  ext i j; fin_cases i <;> fin_cases j <;> simp [sub_eq_add_neg]

private lemma l2_opNorm_le_iff_of_nonneg {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℂ) {c : ℝ} (hc : 0 ≤ c) :
    ‖A‖ ≤ c ↔ ∀ x : n → ℂ, ‖WithLp.toLp 2 (A *ᵥ x)‖ ≤ c * ‖WithLp.toLp 2 x‖ := by
  refine ⟨fun h x ↦ (l2_opNorm_mulVec A (WithLp.toLp 2 x)).trans
      (mul_le_mul_of_nonneg_right h (norm_nonneg _)),
    fun h ↦ ?_⟩
  rw [l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hc fun x ↦ h x.ofLp

/-- `femCoarseStiffnessSymbolTwo` is a matrix-valued trigonometric polynomial symbol. -/
theorem isTrigPolySymbol_femCoarseStiffnessSymbolTwo :
    IsTrigPolySymbol femCoarseStiffnessSymbolTwo := by
  rw [isTrigPolySymbol_iff]
  refine ⟨{-1, 0, 1}, fun s ↦
      if s = 0 then of ![![8, -4], ![-4, 8]]
      else if s = 1 then of ![![0, -4], ![0, 0]]
      else if s = -1 then of ![![0, 0], ![-4, 0]]
      else 0, fun θ ↦ ?_⟩
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [femCoarseStiffnessSymbolTwo_def] <;> ring

/-- Continuity of `femCoarseStiffnessSymbolTwo`. -/
theorem continuous_femCoarseStiffnessSymbolTwo : Continuous femCoarseStiffnessSymbolTwo :=
  isTrigPolySymbol_femCoarseStiffnessSymbolTwo.continuous

/-- `2π`-periodicity of `femCoarseStiffnessSymbolTwo`. -/
theorem periodic_femCoarseStiffnessSymbolTwo :
    Function.Periodic femCoarseStiffnessSymbolTwo (2 * Real.pi) :=
  isTrigPolySymbol_femCoarseStiffnessSymbolTwo.periodic

/-- Pointwise Hermitian symmetry of `femCoarseStiffnessSymbolTwo`. -/
theorem isHermitian_femCoarseStiffnessSymbolTwo (θ : ℝ) :
    (femCoarseStiffnessSymbolTwo θ).IsHermitian := by
  rw [IsHermitian, femCoarseStiffnessSymbolTwo_def, conjTranspose_of_two, matrix_fin_two_ext_iff]
  refine ⟨by simp, ?_, ?_, by simp⟩
  · simp only [of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, star_mul, star_add, star_neg,
      star_ofNat, star_one]
    rw [star_exp_neg_I_mul_real]; ring
  · simp [star_exp_I_mul_real]

/-- Explicit PSD positivity of `femCoarseStiffnessSymbolTwo θ`: kernel at `θ = 0` is
`span {femUnitOnes 2}` and strict `PosDef` holds away from `2πℤ`. -/
theorem satisfiesSingleZeroSymbol_femCoarseStiffnessSymbolTwo :
    SatisfiesSingleZeroSymbol femCoarseStiffnessSymbolTwo 0 (femUnitOnes 2) := by
  rw [satisfiesSingleZeroSymbol_iff]
  refine ⟨periodic_femCoarseStiffnessSymbolTwo, continuous_femCoarseStiffnessSymbolTwo,
    fun θ ↦ ?_, norm_femUnitOnes 2, ?_, ?_, fun θ hθ ↦ ?_⟩
  · rw [posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_femCoarseStiffnessSymbolTwo θ, fun v ↦
      RCLike.nonneg_iff.mpr
        ⟨?_, (isHermitian_femCoarseStiffnessSymbolTwo θ).im_star_dotProduct_mulVec_self v⟩⟩
    have hexp_zw := exp_I_mul_neg_I_eq_one θ
    have hquad_id : star v ⬝ᵥ (femCoarseStiffnessSymbolTwo θ *ᵥ v) =
        ((4 : ℂ) * (star (v 0 - v 1) * (v 0 - v 1)) +
          (4 : ℂ) * (star (v 0 - Complex.exp (Complex.I * (θ : ℂ)) * v 1) *
            (v 0 - Complex.exp (Complex.I * (θ : ℂ)) * v 1))) := by
      rw [femCoarseStiffnessSymbolTwo_def]
      simp only [dotProduct, mulVec, Fin.sum_univ_two, of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, star_sub, star_mul, star_exp_I_mul_real]
      linear_combination -(4 : ℂ) * (star (v 1) * v 1) * hexp_zw
    have hre_term : ∀ a : ℂ, (star a * a).re = ‖a‖ ^ 2 := fun a ↦ by
      rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hquad_id, RCLike.re_to_complex, Complex.add_re]
    have h4re : ∀ a : ℂ, ((4 : ℂ) * (star a * a)).re = 4 * ‖a‖ ^ 2 := fun a ↦ by
      rw [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, hre_term]
    rw [h4re, h4re]
    exact add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (mul_nonneg (by norm_num) (sq_nonneg _))
  · ext i; fin_cases i <;>
      simp [femCoarseStiffnessSymbolTwo_def, femUnitOnes_def, mulVec, dotProduct, Fin.sum_univ_two]
      <;> ring
  · intro v hv
    have h0 := congrFun hv 0
    simp only [femCoarseStiffnessSymbolTwo_def, mulVec, dotProduct, Fin.sum_univ_two, of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      one_add_one_eq_two, Pi.zero_apply] at h0
    have hv_eq : v 0 = v 1 := by linear_combination h0 / 8
    refine ⟨v 1 * (Real.sqrt (2 : ℕ) : ℂ), funext fun i ↦ ?_⟩
    fin_cases i
    · simp [femUnitOnes_def, hv_eq]
    · simp [femUnitOnes_def]
  · rw [posDef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_femCoarseStiffnessSymbolTwo θ, fun v hv ↦
      RCLike.pos_iff.mpr
        ⟨?_, (isHermitian_femCoarseStiffnessSymbolTwo θ).im_star_dotProduct_mulVec_self v⟩⟩
    have hexp_zw := exp_I_mul_neg_I_eq_one θ
    have hquad_id : star v ⬝ᵥ (femCoarseStiffnessSymbolTwo θ *ᵥ v) =
        ((4 : ℂ) * (star (v 0 - v 1) * (v 0 - v 1)) +
          (4 : ℂ) * (star (v 0 - Complex.exp (Complex.I * (θ : ℂ)) * v 1) *
            (v 0 - Complex.exp (Complex.I * (θ : ℂ)) * v 1))) := by
      rw [femCoarseStiffnessSymbolTwo_def]
      simp only [dotProduct, mulVec, Fin.sum_univ_two, of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, star_sub, star_mul, star_exp_I_mul_real]
      linear_combination -(4 : ℂ) * (star (v 1) * v 1) * hexp_zw
    have hre_term : ∀ a : ℂ, (star a * a).re = ‖a‖ ^ 2 := fun a ↦ by
      rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have h4re : ∀ a : ℂ, ((4 : ℂ) * (star a * a)).re = 4 * ‖a‖ ^ 2 := fun a ↦ by
      rw [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, hre_term]
    rw [hquad_id, RCLike.re_to_complex, Complex.add_re, h4re, h4re]
    by_contra hle; push Not at hle
    have hn1 : 4 * ‖v 0 - v 1‖ ^ 2 = 0 := by
      linarith [sq_nonneg ‖v 0 - v 1‖, sq_nonneg ‖v 0 - Complex.exp (Complex.I * (θ : ℂ)) * v 1‖]
    have hn2 : 4 * ‖v 0 - Complex.exp (Complex.I * (θ : ℂ)) * v 1‖ ^ 2 = 0 := by
      linarith [sq_nonneg ‖v 0 - v 1‖, sq_nonneg ‖v 0 - Complex.exp (Complex.I * (θ : ℂ)) * v 1‖]
    have hv01 : v 0 = v 1 := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
    have hv0e : v 0 = Complex.exp (Complex.I * (θ : ℂ)) * v 1 :=
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))
    have hv1_ne : v 1 ≠ 0 := fun h10 ↦ hv (funext fun i ↦ by fin_cases i <;> simp [hv01, h10])
    have hexp1 : Complex.exp (Complex.I * (θ : ℂ)) = 1 :=
      mul_right_cancel₀ hv1_ne (by linear_combination hv01.symm.trans hv0e |>.symm)
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp1
    have hθ_eq : θ = (m : ℝ) * (2 * Real.pi) := by
      have hm' : Complex.I * (θ : ℂ) = Complex.I * (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
        push_cast; linear_combination hm
      exact Complex.ofReal_inj.mp (mul_left_cancel₀ Complex.I_ne_zero hm')
    exact hθ m (by linarith)

/-- Quadratic zero lower bound for `femCoarseStiffnessSymbolTwo`:
`1 * (2 - 2 * Real.cos θ) ≤ minHermitianEigenvalue (femCoarseStiffnessSymbolTwo θ)` for all
`θ : ℝ` (explicitly from `‖v₀ - v₁‖² + ‖v₀ - e^{iθ} v₁‖² ≥ (1/4) |1 - e^{iθ}|² ‖v‖₂²`). -/
theorem minHermitianEigenvalue_femCoarseStiffnessSymbolTwo_ge (θ : ℝ) :
    2 - 2 * Real.cos θ ≤ minHermitianEigenvalue (femCoarseStiffnessSymbolTwo θ) := by
  have hH := isHermitian_femCoarseStiffnessSymbolTwo θ
  obtain ⟨v, hv1, -, hv_re⟩ := exists_unit_eigenvector_minHermitianEigenvalue hH
  rw [← hv_re]
  have hexp_zw := exp_I_mul_neg_I_eq_one θ
  have hquad_id : star v ⬝ᵥ (femCoarseStiffnessSymbolTwo θ *ᵥ v) =
      ((4 : ℂ) * (star (v 0 - v 1) * (v 0 - v 1)) +
        (4 : ℂ) * (star (v 0 - Complex.exp (Complex.I * (θ : ℂ)) * v 1) *
          (v 0 - Complex.exp (Complex.I * (θ : ℂ)) * v 1))) := by
    rw [femCoarseStiffnessSymbolTwo_def]
    simp only [dotProduct, mulVec, Fin.sum_univ_two, of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, star_sub, star_mul, star_exp_I_mul_real]
    linear_combination -(4 : ℂ) * (star (v 1) * v 1) * hexp_zw
  have hre_term : ∀ a : ℂ, (star a * a).re = ‖a‖ ^ 2 := fun a ↦ by
    rw [Complex.star_def, mul_comm, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have h4re : ∀ a : ℂ, ((4 : ℂ) * (star a * a)).re = 4 * ‖a‖ ^ 2 := fun a ↦ by
    rw [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, hre_term]
  rw [hquad_id, RCLike.re_to_complex, Complex.add_re, h4re, h4re]
  set z : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have hz_norm : ‖z‖ = 1 := by
    dsimp only [z]; rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I θ
  have hdiff_norm : ‖1 - z‖ ^ 2 = 2 - 2 * Real.cos θ := by
    have h : 1 - z = ((1 - Real.cos θ : ℝ) : ℂ) + ((-Real.sin θ : ℝ) : ℂ) * Complex.I := by
      dsimp only [z]; rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]; push_cast; ring
    rw [h, Complex.sq_norm, Complex.normSq_add_mul_I]
    linarith [Real.sin_sq_add_cos_sq θ]
  have hv_sum : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = 1 := by
    have h1 : ‖WithLp.toLp 2 v‖ ^ 2 = 1 := by rw [hv1, one_pow]
    rwa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
  have h_v1 : ‖(1 - z) * v 1‖ ^ 2 ≤ 2 * ‖v 0 - v 1‖ ^ 2 + 2 * ‖v 0 - z * v 1‖ ^ 2 := by
    have htri : ‖(1 - z) * v 1‖ ≤ ‖v 0 - v 1‖ + ‖v 0 - z * v 1‖ := by
      rw [show (1 - z) * v 1 = (v 0 - z * v 1) - (v 0 - v 1) by ring]
      exact (norm_sub_le _ _).trans_eq (add_comm _ _)
    calc ‖(1 - z) * v 1‖ ^ 2 ≤ (‖v 0 - v 1‖ + ‖v 0 - z * v 1‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ 2 * ‖v 0 - v 1‖ ^ 2 + 2 * ‖v 0 - z * v 1‖ ^ 2 := by
          nlinarith [sq_nonneg (‖v 0 - v 1‖ - ‖v 0 - z * v 1‖)]
  have h_v0 : ‖(1 - z) * v 0‖ ^ 2 ≤ 2 * ‖v 0 - v 1‖ ^ 2 + 2 * ‖v 0 - z * v 1‖ ^ 2 := by
    have htri : ‖(1 - z) * v 0‖ ≤ ‖v 0 - z * v 1‖ + ‖z * (v 1 - v 0)‖ := by
      rw [show (1 - z) * v 0 = (v 0 - z * v 1) + z * (v 1 - v 0) by ring]
      exact norm_add_le _ _
    have hzv : ‖z * (v 1 - v 0)‖ = ‖v 0 - v 1‖ := by
      rw [norm_mul, hz_norm, one_mul, norm_sub_rev]
    rw [hzv] at htri
    calc ‖(1 - z) * v 0‖ ^ 2 ≤ (‖v 0 - z * v 1‖ + ‖v 0 - v 1‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ 2 * ‖v 0 - v 1‖ ^ 2 + 2 * ‖v 0 - z * v 1‖ ^ 2 := by
          nlinarith [sq_nonneg (‖v 0 - v 1‖ - ‖v 0 - z * v 1‖)]
  rw [norm_mul, mul_pow, hdiff_norm] at h_v0 h_v1
  have hsum : (2 - 2 * Real.cos θ) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) ≤
      4 * ‖v 0 - v 1‖ ^ 2 + 4 * ‖v 0 - z * v 1‖ ^ 2 := by linarith
  rw [hv_sum, mul_one] at hsum
  exact hsum

/-- **Linear interpolation coarse-grid symbol at `r = 2` (level 0 → 1)**:
$\widehat{\mathbf{f}_{\mathbb{Q}_2}, \mathbf{p}_{L_2}}(2\theta) = \mathbf{f}_1(2\theta)$. -/
theorem coarseSymbol_lagrangeStiffnessSymbol_two_linInterp (θ : ℝ) :
    coarseSymbol (lagrangeStiffnessSymbol 2) (linInterpSymbol 2) (2 * θ) =
      femCoarseStiffnessSymbolTwo (2 * θ) := by
  have hzw_ne : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hw_eq := exp_neg_I_mul_real_eq_inv θ
  have hexp_sq1 := exp_I_mul_two_eq_sq θ
  have hexp_sq2 := exp_neg_I_mul_two_eq_sq θ
  rw [coarseSymbol_def, show 2 * θ / 2 = θ by ring, linInterpSymbol_two_eq θ,
    linInterpSymbol_two_add_pi_eq θ, lagrangeStiffnessSymbol_two θ,
    lagrangeStiffnessSymbol_two_add_pi_eq θ, femCoarseStiffnessSymbolTwo_def, conjTranspose_of_two,
    conjTranspose_of_two]
  rw [matrix_fin_two_ext_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, star_add, star_sub, star_one,
      star_mul, star_neg, star_ofNat, star_exp_I_mul_real, star_exp_neg_I_mul_real,
      Fin.isValue, Matrix.cons_val_fin_one]
  · rw [hw_eq]; field_simp [hzw_ne]; ring
  · rw [← hexp_sq1, hw_eq]; field_simp [hzw_ne]; ring
  · rw [← hexp_sq2, hw_eq]; field_simp [hzw_ne]; ring
  · rw [hw_eq]; field_simp [hzw_ne]; ring

/-- **Exact self-similarity of `femCoarseStiffnessSymbolTwo` under `linInterpSymbol 2`**
(levels `ℓ ≥ 1`):
`coarseSymbol femCoarseStiffnessSymbolTwo (linInterpSymbol 2) (2 * θ) =
  (2 : ℂ) • femCoarseStiffnessSymbolTwo (2 * θ)`. -/
theorem coarseSymbol_femCoarseStiffnessSymbolTwo_linInterp (θ : ℝ) :
    coarseSymbol femCoarseStiffnessSymbolTwo (linInterpSymbol 2) (2 * θ) =
      (2 : ℂ) • femCoarseStiffnessSymbolTwo (2 * θ) := by
  have hzw_ne : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hw_eq := exp_neg_I_mul_real_eq_inv θ
  have hexp_sq1 := exp_I_mul_two_eq_sq θ
  have hexp_sq2 := exp_neg_I_mul_two_eq_sq θ
  have hf1_eq : femCoarseStiffnessSymbolTwo (θ + Real.pi) =
      of ![![8, -4 * (1 - Complex.exp (Complex.I * (θ : ℂ)))],
           ![-4 * (1 - Complex.exp (-Complex.I * (θ : ℂ))), 8]] := by
    rw [femCoarseStiffnessSymbolTwo_def, exp_I_add_pi_real, exp_neg_I_add_pi_real]
    rw [matrix_fin_two_ext_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [sub_eq_add_neg]
  rw [coarseSymbol_def, show 2 * θ / 2 = θ by ring, linInterpSymbol_two_eq θ,
    linInterpSymbol_two_add_pi_eq θ, femCoarseStiffnessSymbolTwo_def, hf1_eq,
    femCoarseStiffnessSymbolTwo_def, conjTranspose_of_two, conjTranspose_of_two]
  rw [matrix_fin_two_ext_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, star_add, star_sub, star_one,
      star_mul, star_neg, star_ofNat, star_exp_I_mul_real, star_exp_neg_I_mul_real,
      Fin.isValue, Matrix.cons_val_fin_one]
  · rw [hw_eq]; field_simp [hzw_ne]; ring
  · rw [← hexp_sq1, hw_eq]; field_simp [hzw_ne]; ring
  · rw [← hexp_sq2, hw_eq]; field_simp [hzw_ne]; ring
  · rw [hw_eq]; field_simp [hzw_ne]; ring

/-- **Exact coarse-grid self-similarity of `geomProjectorSymbol 2` on `lagrangeStiffnessSymbol 2`**:
$\widehat{\mathbf{f}_{\mathbb{Q}_2}, \mathbf{p}_{G_2}}(2\theta) =
\frac{1}{2} \mathbf{f}_{\mathbb{Q}_2}(2\theta)$. -/
theorem coarseSymbol_lagrangeStiffnessSymbol_two_geom (θ : ℝ) :
    coarseSymbol (lagrangeStiffnessSymbol 2) (geomProjectorSymbol 2) (2 * θ) =
      (2⁻¹ : ℂ) • lagrangeStiffnessSymbol 2 (2 * θ) := by
  have hzw_ne : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hw_eq := exp_neg_I_mul_real_eq_inv θ
  have hexp_sq1 := exp_I_mul_two_eq_sq θ
  have hexp_sq2 := exp_neg_I_mul_two_eq_sq θ
  have hexp2_pi : Complex.exp (2 * Complex.I * ((θ + Real.pi : ℝ) : ℂ)) =
      Complex.exp (2 * Complex.I * (θ : ℂ)) := by
    rw [show 2 * Complex.I * ((θ + Real.pi : ℝ) : ℂ) =
        2 * Complex.I * (θ : ℂ) + (2 * ↑Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hp1_eq : geomProjectorSymbol 2 (θ + Real.pi) = of
      ![![(3 / 4 : ℂ) * (1 - Complex.exp (-Complex.I * (θ : ℂ))),
          (3 / 8 : ℂ) + (1 / 8 : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) -
            (3 / 8 : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) -
            (1 / 8 : ℂ) * Complex.exp (2 * Complex.I * (θ : ℂ))],
        ![-Complex.exp (-Complex.I * (θ : ℂ)), 1]] := by
    rw [geomProjectorSymbol_two, exp_I_add_pi_real, exp_neg_I_add_pi_real, hexp2_pi]
    rw [matrix_fin_two_ext_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [sub_eq_add_neg]
  have hexp2_eq : Complex.exp (2 * Complex.I * (θ : ℂ)) =
      Complex.exp (Complex.I * (θ : ℂ)) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  rw [coarseSymbol_def, show 2 * θ / 2 = θ by ring, geomProjectorSymbol_two θ, hp1_eq,
    lagrangeStiffnessSymbol_two θ, lagrangeStiffnessSymbol_two_add_pi_eq θ,
    lagrangeStiffnessSymbol_two (2 * θ), conjTranspose_of_two, conjTranspose_of_two]
  rw [matrix_fin_two_ext_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, star_add, star_sub, star_one,
      star_mul, star_neg, star_div₀, star_ofNat, star_pow, star_exp_I_mul_real,
      star_exp_neg_I_mul_real, hexp2_eq, Fin.isValue, Matrix.cons_val_fin_one]
  · rw [hw_eq]; field_simp [hzw_ne]; ring
  · rw [← hexp_sq1, hw_eq]; field_simp [hzw_ne]; ring
  · rw [← hexp_sq2, hw_eq]; field_simp [hzw_ne]; ring
  · rw [← hexp_sq1, ← hexp_sq2, hw_eq]; field_simp [hzw_ne]; ring

end CoarseStiffnessDegreeTwo

/-! ### 2. Uniform Galerkin Projector Bounds (`\eqref{eq:bound_1_2_vcycle}`) for `r = 2` -/

section GalerkinBoundsDegreeTwo

private lemma norm_exp_I_add_one_ge_sq {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2)) :
    2 ≤ ‖Complex.exp (Complex.I * (θ : ℂ)) + 1‖ ^ 2 := by
  have hθ' : θ ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    rwa [show -(Real.pi / 2) = -Real.pi / 2 by ring]
  have hcos_nn : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc hθ'
  have hnorm : ‖Complex.exp (Complex.I * (θ : ℂ)) + 1‖ ^ 2 = 2 + 2 * Real.cos θ := by
    have h : Complex.exp (Complex.I * (θ : ℂ)) + 1 =
        ((Real.cos θ + 1 : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
      rw [mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]; push_cast; ring
    rw [h, Complex.sq_norm, Complex.normSq_add_mul_I]
    linarith [Real.sin_sq_add_cos_sq θ]
  linarith

private lemma opNorm_two_le_sum_norm_entries (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ‖M‖ ≤ ‖M 0 0‖ + ‖M 0 1‖ + ‖M 1 0‖ + ‖M 1 1‖ := by
  have h_row : ∀ (a b : ℂ) (x : EuclideanSpace ℂ (Fin 2)),
      ‖a * x 0 + b * x 1‖ ≤ (‖a‖ + ‖b‖) * ‖x‖ := fun a b x ↦ by
    have hx0 : ‖x 0‖ ≤ ‖x‖ := PiLp.norm_apply_le x 0
    have hx1 : ‖x 1‖ ≤ ‖x‖ := PiLp.norm_apply_le x 1
    calc ‖a * x 0 + b * x 1‖
        ≤ ‖a * x 0‖ + ‖b * x 1‖ := norm_add_le _ _
      _ = ‖a‖ * ‖x 0‖ + ‖b‖ * ‖x 1‖ := by rw [norm_mul, norm_mul]
      _ ≤ ‖a‖ * ‖x‖ + ‖b‖ * ‖x‖ := add_le_add
            (mul_le_mul_of_nonneg_left hx0 (norm_nonneg a))
            (mul_le_mul_of_nonneg_left hx1 (norm_nonneg b))
      _ = (‖a‖ + ‖b‖) * ‖x‖ := by ring
  let C : ℝ := ‖M 0 0‖ + ‖M 0 1‖ + ‖M 1 0‖ + ‖M 1 1‖
  have hC_nn : 0 ≤ C := by positivity
  rw [l2_opNorm_le_iff_of_nonneg M hC_nn]
  intro x
  let yLp : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (M *ᵥ x)
  let xLp : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 x
  have hy0 : ‖yLp 0‖ ≤ (‖M 0 0‖ + ‖M 0 1‖) * ‖xLp‖ := by
    simpa [yLp, mulVec, dotProduct, Fin.sum_univ_two] using h_row (M 0 0) (M 0 1) xLp
  have hy1 : ‖yLp 1‖ ≤ (‖M 1 0‖ + ‖M 1 1‖) * ‖xLp‖ := by
    simpa [yLp, mulVec, dotProduct, Fin.sum_univ_two] using h_row (M 1 0) (M 1 1) xLp
  have hsq : ‖yLp‖ ^ 2 ≤ (C * ‖xLp‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0sq : ‖yLp 0‖ ^ 2 ≤ ((‖M 0 0‖ + ‖M 0 1‖) * ‖xLp‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hy0 2
    have h1sq : ‖yLp 1‖ ^ 2 ≤ ((‖M 1 0‖ + ‖M 1 1‖) * ‖xLp‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hy1 2
    have hcross : (‖M 0 0‖ + ‖M 0 1‖) ^ 2 + (‖M 1 0‖ + ‖M 1 1‖) ^ 2 ≤ C ^ 2 := by
      dsimp only [C]
      nlinarith [norm_nonneg (M 0 0), norm_nonneg (M 0 1), norm_nonneg (M 1 0), norm_nonneg (M 1 1)]
    calc ‖yLp 0‖ ^ 2 + ‖yLp 1‖ ^ 2
        ≤ ((‖M 0 0‖ + ‖M 0 1‖) * ‖xLp‖) ^ 2 + ((‖M 1 0‖ + ‖M 1 1‖) * ‖xLp‖) ^ 2 :=
          add_le_add h0sq h1sq
      _ = ((‖M 0 0‖ + ‖M 0 1‖) ^ 2 + (‖M 1 0‖ + ‖M 1 1‖) ^ 2) * ‖xLp‖ ^ 2 := by ring
      _ ≤ C ^ 2 * ‖xLp‖ ^ 2 := mul_le_mul_of_nonneg_right hcross (sq_nonneg _)
      _ = (C * ‖xLp‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC_nn (norm_nonneg _))).mp hsq

private lemma galerkinProjector_smul_left {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (s : ℝ) (hs : 0 < s) (A : Matrix m m ℂ) (P : Matrix m n ℂ)
    (hAc_unit : IsUnit (amgCoarseMatrix Pᴴ A P).det) :
    galerkinProjector ((s : ℂ) • A) P = galerkinProjector A P := by
  have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hAc : amgCoarseMatrix Pᴴ ((s : ℂ) • A) P = (s : ℂ) • amgCoarseMatrix Pᴴ A P := by
    rw [amgCoarseMatrix_def, amgCoarseMatrix_def, Matrix.mul_smul, Matrix.smul_mul]
  have hAc_inv : ((s : ℂ) • amgCoarseMatrix Pᴴ A P)⁻¹ = (s : ℂ)⁻¹ • (amgCoarseMatrix Pᴴ A P)⁻¹ :=
    Matrix.inv_eq_right_inv (by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hs_ne, one_smul,
        Matrix.mul_nonsing_inv _ hAc_unit])
  rw [galerkinProjector_def, galerkinProjector_def, amgCoarseCorrection_def,
    amgCoarseCorrection_def, hAc, hAc_inv, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hs_ne, one_smul]

/-- Uniform pointwise symbol bound for `vCycleSymbolProjector` (`r = 2`, linear interpolation) on
`lagrangeStiffnessSymbol 2` and `femCoarseStiffnessSymbolTwo` away from `2 * θ ∈ 2πℤ`. -/
theorem exists_vCycleSymbolProjector_bounds_degree_two_linInterp :
    ∃ δ₀ δ₁ : ℝ, 0 < δ₀ ∧ 0 < δ₁ ∧
      (∀ θ : ℝ, (∀ m : ℤ, 2 * θ ≠ (m : ℝ) * (2 * Real.pi)) →
        ‖vCycleSymbolProjector (lagrangeStiffnessSymbol 2) (linInterpSymbol 2) θ‖ ≤ δ₀) ∧
      (∀ θ : ℝ, (∀ m : ℤ, 2 * θ ≠ (m : ℝ) * (2 * Real.pi)) →
        ‖vCycleSymbolProjector femCoarseStiffnessSymbolTwo (linInterpSymbol 2) θ‖ ≤ δ₁) := by
  have hexp_norm1 : ∀ t : ℝ, ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := fun t ↦ by
    rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I t
  have hexp_neg_norm1 : ∀ t : ℝ, ‖Complex.exp (-Complex.I * (t : ℂ))‖ = 1 := fun t ↦ by
    rw [show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-t)
  have hM1_bd : ∀ θ : ℝ,
      let M₁ : Matrix (Fin 2) (Fin 2) ℂ :=
        of ![![0, 0], ![Complex.exp (-Complex.I * (θ : ℂ)) / 2, 1 / 2]]
      ‖M₁‖ ≤ 1 := fun θ ↦ by
    dsimp only
    calc ‖of ![![0, 0], ![Complex.exp (-Complex.I * (θ : ℂ)) / 2, (1 / 2 : ℂ)]]‖
        ≤ ‖(0 : ℂ)‖ + ‖(0 : ℂ)‖ + ‖Complex.exp (-Complex.I * (θ : ℂ)) / 2‖ +
            ‖(1 / 2 : ℂ)‖ := opNorm_two_le_sum_norm_entries _
      _ = 1 := by
          rw [norm_zero, norm_div, hexp_neg_norm1 θ]
          norm_num
  have hM2_bd : ∀ θ : ℝ, θ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) →
      let z := Complex.exp (Complex.I * (θ : ℂ))
      let M₂ : Matrix (Fin 2) (Fin 2) ℂ :=
        (4 * (z + 1) ^ 2)⁻¹ • of ![![z - 1, z * (1 - z)], ![-2, 2 * z]]
      ‖M₂‖ ≤ 1 := fun θ hθ ↦ by
    dsimp only
    set z := Complex.exp (Complex.I * (θ : ℂ))
    have hzp1_ge : 2 ≤ ‖z + 1‖ ^ 2 := norm_exp_I_add_one_ge_sq hθ
    have hinv_le : ‖(4 * (z + 1) ^ 2)⁻¹‖ ≤ 1 / 8 := by
      rw [norm_inv, norm_mul, norm_pow, RCLike.norm_ofNat, one_div]
      exact inv_anti₀ (by norm_num : (0 : ℝ) < 8) (by linarith)
    have hmat_le : ‖of ![![z - 1, z * (1 - z)], ![-2, 2 * z]]‖ ≤ 8 := by
      have hz1 : ‖z - 1‖ ≤ 2 :=
        (norm_sub_le z 1).trans (by rw [hexp_norm1, norm_one]; norm_num)
      have h1z : ‖1 - z‖ ≤ 2 :=
        (norm_sub_le 1 z).trans (by rw [hexp_norm1, norm_one]; norm_num)
      have hz1z : ‖z * (1 - z)‖ ≤ 2 := by
        rw [norm_mul, hexp_norm1, one_mul]; exact h1z
      have h2z : ‖(2 : ℂ) * z‖ = 2 := by rw [norm_mul, hexp_norm1, mul_one]; norm_num
      have hn2 : ‖(-2 : ℂ)‖ = 2 := by norm_num
      calc ‖of ![![z - 1, z * (1 - z)], ![-2, 2 * z]]‖
          ≤ ‖z - 1‖ + ‖z * (1 - z)‖ + ‖(-2 : ℂ)‖ + ‖2 * z‖ :=
            opNorm_two_le_sum_norm_entries _
        _ ≤ 8 := by linarith
    calc ‖(4 * (z + 1) ^ 2)⁻¹ • of ![![z - 1, z * (1 - z)], ![-2, 2 * z]]‖
        = ‖(4 * (z + 1) ^ 2)⁻¹‖ * ‖of ![![z - 1, z * (1 - z)], ![-2, 2 * z]]‖ := norm_smul _ _
      _ ≤ (1 / 8) * 8 := mul_le_mul hinv_le hmat_le (norm_nonneg _) (by positivity)
      _ = 1 := by norm_num
  have hfactor0_1 : ∀ θ : ℝ,
      lagrangeStiffnessSymbol 2 θ * linInterpSymbol 2 θ =
        of ![![0, 0], ![Complex.exp (-Complex.I * (θ : ℂ)) / 2, 1 / 2]] *
          femCoarseStiffnessSymbolTwo (2 * θ) := fun θ ↦ by
    have hzw_ne : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hw_eq : Complex.exp (-Complex.I * (θ : ℂ)) = (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ :=
      exp_neg_I_mul_real_eq_inv θ
    have hexp_sq1 := exp_I_mul_two_eq_sq θ
    have hexp_sq2 := exp_neg_I_mul_two_eq_sq θ
    rw [lagrangeStiffnessSymbol_two, linInterpSymbol_two_eq, femCoarseStiffnessSymbolTwo_def]
    rw [matrix_fin_two_ext_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, Matrix.smul_apply, Fin.isValue, Matrix.cons_val_fin_one]
    · rw [← hexp_sq2, hw_eq]; field_simp [hzw_ne]; ring
    · rw [← hexp_sq1]; ring
    · rw [← hexp_sq2, hw_eq]; field_simp [hzw_ne]; ring
    · rw [← hexp_sq1, hw_eq]; field_simp [hzw_ne]; ring
  have hfactor1_1 : ∀ θ : ℝ,
      femCoarseStiffnessSymbolTwo θ * linInterpSymbol 2 θ =
        of ![![0, 0], ![Complex.exp (-Complex.I * (θ : ℂ)) / 2, 1 / 2]] *
          ((2 : ℂ) • femCoarseStiffnessSymbolTwo (2 * θ)) := fun θ ↦ by
    have hzw_ne : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hw_eq : Complex.exp (-Complex.I * (θ : ℂ)) = (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ :=
      exp_neg_I_mul_real_eq_inv θ
    have hexp_sq1 := exp_I_mul_two_eq_sq θ
    have hexp_sq2 := exp_neg_I_mul_two_eq_sq θ
    rw [femCoarseStiffnessSymbolTwo_def, linInterpSymbol_two_eq, femCoarseStiffnessSymbolTwo_def]
    rw [matrix_fin_two_ext_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, Matrix.smul_apply, Fin.isValue, Matrix.cons_val_fin_one]
    · rw [← hexp_sq2, hw_eq]; field_simp [hzw_ne]; ring
    · rw [← hexp_sq1]; ring
    · rw [← hexp_sq2, hw_eq]; field_simp [hzw_ne]; ring
    · rw [← hexp_sq1, hw_eq]; field_simp [hzw_ne]; ring
  have hfactor_2 : ∀ θ : ℝ, θ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) →
      let z := Complex.exp (Complex.I * (θ : ℂ))
      linInterpSymbol 2 (θ + Real.pi) =
        ((4 * (z + 1) ^ 2)⁻¹ • of ![![z - 1, z * (1 - z)], ![-2, 2 * z]]) *
          femCoarseStiffnessSymbolTwo (2 * θ) := fun θ hθ ↦ by
    have hzw_ne : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hw_eq : Complex.exp (-Complex.I * (θ : ℂ)) = (Complex.exp (Complex.I * (θ : ℂ)))⁻¹ :=
      exp_neg_I_mul_real_eq_inv θ
    have hexp_sq1 := exp_I_mul_two_eq_sq θ
    have hexp_sq2 := exp_neg_I_mul_two_eq_sq θ
    set z := Complex.exp (Complex.I * (θ : ℂ))
    have hzp1_ne : z + 1 ≠ 0 := by
      have hge := norm_exp_I_add_one_ge_sq hθ
      intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at hge; norm_num at hge
    have h4zp1_ne : 4 * (z + 1) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hzp1_ne)
    change linInterpSymbol 2 (θ + Real.pi) =
      ((4 * (z + 1) ^ 2)⁻¹ • of ![![z - 1, z * (1 - z)], ![-2, 2 * z]]) *
        femCoarseStiffnessSymbolTwo (2 * θ)
    rw [Matrix.smul_mul]
    rw [show linInterpSymbol 2 (θ + Real.pi) = (4 * (z + 1) ^ 2)⁻¹ •
        (of ![![z - 1, z * (1 - z)], ![-2, 2 * z]] * femCoarseStiffnessSymbolTwo (2 * θ)) ↔
      (4 * (z + 1) ^ 2) • linInterpSymbol 2 (θ + Real.pi) =
        of ![![z - 1, z * (1 - z)], ![-2, 2 * z]] * femCoarseStiffnessSymbolTwo (2 * θ) from
      ⟨fun h ↦ by rw [h, smul_smul, mul_inv_cancel₀ h4zp1_ne, one_smul],
       fun h ↦ by rw [← h, smul_smul, inv_mul_cancel₀ h4zp1_ne, one_smul]⟩]
    rw [linInterpSymbol_two_add_pi_eq, femCoarseStiffnessSymbolTwo_def]
    rw [matrix_fin_two_ext_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, Fin.isValue,
        Matrix.cons_val_fin_one]
    · rw [← hexp_sq2, hw_eq]; dsimp only [z]; field_simp [hzw_ne]; ring
    · rw [← hexp_sq1]; dsimp only [z]; ring
    · rw [← hexp_sq2, hw_eq]; dsimp only [z]; field_simp [hzw_ne]; ring
    · rw [← hexp_sq1]; dsimp only [z]; ring
  have hbd0 := exists_galerkinProjector_blockCirculant_bounded
    (continuous_lagrangeStiffnessSymbol 2) (periodic_lagrangeStiffnessSymbol 2)
    (isHermitian_lagrangeStiffnessSymbol 2) (continuous_linInterpSymbol 2)
    ((isTrigPolySymbol_linInterpSymbol 2).periodic) 0 (M₁ := 1) (M₂ := 1)
    zero_le_one zero_le_one fun θ hθ havoid ↦ by
      rw [Set.mem_Icc, zero_sub, zero_add] at hθ
      have hθ' : θ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) := ⟨by linarith [hθ.1], hθ.2⟩
      have hcs_eq : coarseSymbol (lagrangeStiffnessSymbol 2) (linInterpSymbol 2) (2 * θ) =
          femCoarseStiffnessSymbolTwo (2 * θ) :=
        coarseSymbol_lagrangeStiffnessSymbol_two_linInterp θ
      have hcs_pd : (femCoarseStiffnessSymbolTwo (2 * θ)).PosDef :=
        ((satisfiesSingleZeroSymbol_iff _ _ _).mp
          satisfiesSingleZeroSymbol_femCoarseStiffnessSymbolTwo).2.2.2.2.2.2 (2 * θ)
          fun m hm ↦ havoid m (by linarith)
      have hdet : IsUnit (femCoarseStiffnessSymbolTwo (2 * θ)).det :=
        (femCoarseStiffnessSymbolTwo (2 * θ)).isUnit_iff_isUnit_det.mp hcs_pd.isUnit
      refine ⟨?_, ?_⟩
      · rw [hcs_eq, hfactor0_1 θ, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
          Matrix.mul_one]
        exact hM1_bd θ
      · rw [hcs_eq, hfactor_2 θ hθ', Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
          Matrix.mul_one]
        exact hM2_bd θ hθ'
  rcases hbd0 with ⟨δ₀, hδ₀_pos, hδ₀_sym, _⟩
  have hbd1 := exists_galerkinProjector_blockCirculant_bounded
    continuous_femCoarseStiffnessSymbolTwo periodic_femCoarseStiffnessSymbolTwo
    isHermitian_femCoarseStiffnessSymbolTwo (continuous_linInterpSymbol 2)
    ((isTrigPolySymbol_linInterpSymbol 2).periodic) 0 (M₁ := 1) (M₂ := 1 / 2)
    zero_le_one (by norm_num) fun θ hθ havoid ↦ by
      rw [Set.mem_Icc, zero_sub, zero_add] at hθ
      have hθ' : θ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) := ⟨by linarith [hθ.1], hθ.2⟩
      have hcs_eq : coarseSymbol femCoarseStiffnessSymbolTwo (linInterpSymbol 2) (2 * θ) =
          (2 : ℂ) • femCoarseStiffnessSymbolTwo (2 * θ) :=
        coarseSymbol_femCoarseStiffnessSymbolTwo_linInterp θ
      have hcs_pd : (femCoarseStiffnessSymbolTwo (2 * θ)).PosDef :=
        ((satisfiesSingleZeroSymbol_iff _ _ _).mp
          satisfiesSingleZeroSymbol_femCoarseStiffnessSymbolTwo).2.2.2.2.2.2 (2 * θ)
          fun m hm ↦ havoid m (by linarith)
      have h2f_pd : ((2 : ℂ) • femCoarseStiffnessSymbolTwo (2 * θ)).PosDef :=
        hcs_pd.smul (RCLike.pos_iff.mpr ⟨by norm_num, by simp⟩)
      have hdet2 : IsUnit ((2 : ℂ) • femCoarseStiffnessSymbolTwo (2 * θ)).det :=
        ((2 : ℂ) • femCoarseStiffnessSymbolTwo (2 * θ)).isUnit_iff_isUnit_det.mp h2f_pd.isUnit
      refine ⟨?_, ?_⟩
      · rw [hcs_eq, hfactor1_1 θ, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet2, Matrix.mul_one]
        exact hM1_bd θ
      · have hfac_s : linInterpSymbol 2 (θ + Real.pi) =
            ((2⁻¹ : ℂ) • ((4 * (Complex.exp (Complex.I * (θ : ℂ)) + 1) ^ 2)⁻¹ •
              of ![![Complex.exp (Complex.I * (θ : ℂ)) - 1,
                    Complex.exp (Complex.I * (θ : ℂ)) * (1 - Complex.exp (Complex.I * (θ : ℂ)))],
                   ![-2, 2 * Complex.exp (Complex.I * (θ : ℂ))]])) *
              ((2 : ℂ) • femCoarseStiffnessSymbolTwo (2 * θ)) := by
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
          exact hfactor_2 θ hθ'
        rw [hcs_eq, hfac_s, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet2, Matrix.mul_one,
          norm_smul, show ‖(2⁻¹ : ℂ)‖ = 1 / 2 by norm_num]
        nlinarith [hM2_bd θ hθ']
  rcases hbd1 with ⟨δ₁, hδ₁_pos, hδ₁_sym, _⟩
  exact ⟨δ₀, δ₁, hδ₀_pos, hδ₁_pos,
    fun θ hθ ↦ hδ₀_sym θ fun m hm ↦ hθ m (by linarith),
    fun θ hθ ↦ hδ₁_sym θ fun m hm ↦ hθ m (by linarith)⟩

private lemma coarseSymbol_shift {d : ℕ} (f p : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ₀ θ : ℝ) :
    coarseSymbol (fun t ↦ f (t - θ₀)) (fun t ↦ p (t - θ₀)) θ =
      coarseSymbol f p (θ - 2 * θ₀) := by
  have h1 : θ / 2 - θ₀ = (θ - 2 * θ₀) / 2 := by ring
  have h2 : θ / 2 + Real.pi - θ₀ = (θ - 2 * θ₀) / 2 + Real.pi := by ring
  rw [coarseSymbol_def, coarseSymbol_def, h1, h2]

private lemma aliasingBlockCol_shift {d : ℕ} (p : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ₀ θ : ℝ) :
    aliasingBlockCol (fun t ↦ p (t - θ₀)) θ = aliasingBlockCol p (θ - θ₀) := by
  ext ⟨b, α⟩ β
  fin_cases b <;> simp [aliasingBlockCol_apply, add_sub_right_comm]

private lemma aliasingBlockDiag_shift {d : ℕ} (f : ℝ → Matrix (Fin d) (Fin d) ℂ) (θ₀ θ : ℝ) :
    aliasingBlockDiag (fun t ↦ f (t - θ₀)) θ = aliasingBlockDiag f (θ - θ₀) := by
  ext ⟨b₁, α₁⟩ ⟨b₂, α₂⟩
  fin_cases b₁ <;> fin_cases b₂ <;> simp [aliasingBlockDiag_apply, add_sub_right_comm]

private lemma vCycleSymbolProjector_shift {d : ℕ} (f p : ℝ → Matrix (Fin d) (Fin d) ℂ)
    (θ₀ θ : ℝ) :
    vCycleSymbolProjector (fun t ↦ f (t - θ₀)) (fun t ↦ p (t - θ₀)) θ =
      vCycleSymbolProjector f p (θ - θ₀) := by
  rw [vCycleSymbolProjector_def, vCycleSymbolProjector_def, aliasingBlockCol_shift,
    aliasingBlockDiag_shift, coarseSymbol_shift, show 2 * θ - 2 * θ₀ = 2 * (θ - θ₀) by ring]

/-- Uniform V-cycle Galerkin projector bounds (`\eqref{eq:bound_1_2_vcycle}`) for **all levels**
using phase-shifted linear interpolation `p θ = linInterpSymbol 2 (θ - θ₀)` on
`lagrangeStiffnessSymbol 2 (θ - θ₀)` (level 0) and `femCoarseStiffnessSymbolTwo (θ - θ₀)`
(all coarse levels `ℓ ≥ 1`) whenever the coarse Fourier grid avoids `2 * θ₀ mod 2π` (Remark 4.1):
explicit closed-form cancellation of the order-2 singularity at `θ = 0` yields uniform
`‖f θ * p θ * coarseSymbol⁻¹‖ ≤ 1` and `‖p (θ + π) * coarseSymbol⁻¹‖ ≤ 1`. -/
theorem exists_galerkinProjector_bounds_degree_two_linInterp :
    ∃ δ₀ δ₁ : ℝ, 0 < δ₀ ∧ 0 < δ₁ ∧
      (∀ (θ₀ : ℝ) (k : ℕ) [NeZero k],
        (∀ (j : Fin k) (m : ℤ),
          fourierGridPoint k j ≠ 2 * θ₀ + (m : ℝ) * (2 * Real.pi)) →
        ‖galerkinProjector
            (blockCirculant (2 * k) (fun θ ↦ lagrangeStiffnessSymbol 2 (θ - θ₀)))
            (circulantProjector k (fun θ ↦ linInterpSymbol 2 (θ - θ₀)))‖ ≤ δ₀) ∧
      (∀ (θ₀ : ℝ) (k : ℕ) [NeZero k] (s : ℝ), 0 < s →
        (∀ (j : Fin k) (m : ℤ),
          fourierGridPoint k j ≠ 2 * θ₀ + (m : ℝ) * (2 * Real.pi)) →
        ‖galerkinProjector
            (blockCirculant (2 * k)
              (fun θ ↦ (s : ℂ) • femCoarseStiffnessSymbolTwo (θ - θ₀)))
            (circulantProjector k (fun θ ↦ linInterpSymbol 2 (θ - θ₀)))‖ ≤ δ₁) := by
  have hf1_grid_pd : ∀ (θ₀ : ℝ) (k : ℕ) [NeZero k] (i : Fin k),
      (∀ (j : Fin k) (m : ℤ),
        fourierGridPoint k j ≠ 2 * θ₀ + (m : ℝ) * (2 * Real.pi)) →
      (femCoarseStiffnessSymbolTwo (fourierGridPoint k i - 2 * θ₀)).PosDef :=
    fun θ₀ k _ i havoid ↦
      ((satisfiesSingleZeroSymbol_iff _ _ _).mp
        satisfiesSingleZeroSymbol_femCoarseStiffnessSymbolTwo).2.2.2.2.2.2
        (fourierGridPoint k i - 2 * θ₀) fun m hm ↦ havoid i m (by linarith)
  rcases exists_vCycleSymbolProjector_bounds_degree_two_linInterp with
    ⟨δ₀, δ₁, hδ₀_pos, hδ₁_pos, hδ₀_sym, hδ₁_sym⟩
  refine ⟨δ₀, δ₁, hδ₀_pos, hδ₁_pos, ?_, ?_⟩
  · intro θ₀ k _ havoid
    have hunit : ∀ i : Fin k,
        IsUnit (coarseSymbol (fun θ ↦ lagrangeStiffnessSymbol 2 (θ - θ₀))
          (fun θ ↦ linInterpSymbol 2 (θ - θ₀)) (fourierGridPoint k i)).det := fun i ↦ by
      rw [coarseSymbol_shift]
      have h2div : 2 * ((fourierGridPoint k i - 2 * θ₀) / 2) =
          fourierGridPoint k i - 2 * θ₀ := by ring
      rw [← h2div, coarseSymbol_lagrangeStiffnessSymbol_two_linInterp, h2div]
      exact (femCoarseStiffnessSymbolTwo (fourierGridPoint k i - 2 * θ₀)).isUnit_iff_isUnit_det.mp
        (hf1_grid_pd θ₀ k i havoid).isUnit
    rw [l2_opNorm_galerkinProjector_circulant_eq_max_grid k _ _ hunit, Finset.sup'_le_iff]
    intro i _
    rw [vCycleSymbolProjector_shift]
    refine hδ₀_sym _ fun m hm ↦ ?_
    have h2eq : 2 * fourierGridPoint (2 * k) ⟨i.val, by omega⟩ = fourierGridPoint k i := by
      rw [← fourierGridPoint_div_two i]; ring
    exact havoid i m (by linarith)
  · intro θ₀ k _ s hs havoid
    have hAc_unit : IsUnit (amgCoarseMatrix
        (circulantProjector k (fun θ ↦ linInterpSymbol 2 (θ - θ₀)))ᴴ
        (blockCirculant (2 * k) (fun θ ↦ femCoarseStiffnessSymbolTwo (θ - θ₀)))
        (circulantProjector k (fun θ ↦ linInterpSymbol 2 (θ - θ₀)))).det := by
      rw [amgCoarseMatrix_def, conjTranspose_circulantProjector_mul_blockCirculant]
      refine ((blockCirculant k _).isUnit_iff_isUnit_det).mp
        ((posDef_blockCirculant_iff k _).mpr fun i ↦ ?_).isUnit
      rw [coarseSymbol_shift]
      have h2div : 2 * ((fourierGridPoint k i - 2 * θ₀) / 2) =
          fourierGridPoint k i - 2 * θ₀ := by ring
      rw [← h2div, coarseSymbol_femCoarseStiffnessSymbolTwo_linInterp, h2div]
      exact (hf1_grid_pd θ₀ k i havoid).smul (RCLike.pos_iff.mpr ⟨by norm_num, by simp⟩)
    have hBC : blockCirculant (2 * k)
          (fun θ ↦ (s : ℂ) • femCoarseStiffnessSymbolTwo (θ - θ₀)) =
        (s : ℂ) • blockCirculant (2 * k) (fun θ ↦ femCoarseStiffnessSymbolTwo (θ - θ₀)) := by
      have : NeZero (2 * k) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne k)⟩
      simpa [Pi.smul_def] using
        blockCirculant_smul (2 * k) (s : ℂ) (fun θ ↦ femCoarseStiffnessSymbolTwo (θ - θ₀))
    rw [hBC, galerkinProjector_smul_left s hs _ _ hAc_unit]
    have hunit : ∀ i : Fin k,
        IsUnit (coarseSymbol (fun θ ↦ femCoarseStiffnessSymbolTwo (θ - θ₀))
          (fun θ ↦ linInterpSymbol 2 (θ - θ₀)) (fourierGridPoint k i)).det := fun i ↦ by
      rw [coarseSymbol_shift]
      have h2div : 2 * ((fourierGridPoint k i - 2 * θ₀) / 2) =
          fourierGridPoint k i - 2 * θ₀ := by ring
      rw [← h2div, coarseSymbol_femCoarseStiffnessSymbolTwo_linInterp, h2div]
      exact ((2 : ℂ) •
        femCoarseStiffnessSymbolTwo (fourierGridPoint k i - 2 * θ₀)).isUnit_iff_isUnit_det.mp
        ((hf1_grid_pd θ₀ k i havoid).smul (RCLike.pos_iff.mpr ⟨by norm_num, by simp⟩)).isUnit
    rw [l2_opNorm_galerkinProjector_circulant_eq_max_grid k _ _ hunit, Finset.sup'_le_iff]
    intro i _
    rw [vCycleSymbolProjector_shift]
    refine hδ₁_sym _ fun m hm ↦ ?_
    have h2eq : 2 * fourierGridPoint (2 * k) ⟨i.val, by omega⟩ = fourierGridPoint k i := by
      rw [← fourierGridPoint_div_two i]; ring
    exact havoid i m (by linarith)

/-- Uniform pointwise symbol bound for `vCycleSymbolProjector` (`r = 2`, geometric projector) on
`lagrangeStiffnessSymbol 2` away from `2 * θ ∈ 2πℤ`. -/
theorem exists_vCycleSymbolProjector_bound_degree_two_geom :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ θ : ℝ, (∀ m : ℤ, 2 * θ ≠ (m : ℝ) * (2 * Real.pi)) →
        ‖vCycleSymbolProjector (lagrangeStiffnessSymbol 2) (geomProjectorSymbol 2) θ‖ ≤ δ := by
  have hexp_norm1 : ∀ t : ℝ, ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := fun t ↦ by
    rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I t
  have hexp_neg_norm1 : ∀ t : ℝ, ‖Complex.exp (-Complex.I * (t : ℂ))‖ = 1 := fun t ↦ by
    rw [show -Complex.I * (t : ℂ) = ((-t : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I (-t)
  have hMG1_bd : ∀ θ : ℝ,
      let w := Complex.exp (-Complex.I * (θ : ℂ))
      let MG₁ : Matrix (Fin 2) (Fin 2) ℂ :=
        of ![![(1 + w) / 2, 0], ![-(1 - w) ^ 2 / 8, 1]]
      ‖MG₁‖ ≤ 3 := fun θ ↦ by
    dsimp only
    set w := Complex.exp (-Complex.I * (θ : ℂ))
    have h1w : ‖1 + w‖ ≤ 2 := (norm_add_le 1 w).trans (by rw [norm_one, hexp_neg_norm1]; norm_num)
    have h1mw : ‖1 - w‖ ≤ 2 := (norm_sub_le 1 w).trans (by rw [norm_one, hexp_neg_norm1]; norm_num)
    calc ‖of ![![(1 + w) / 2, 0], ![-(1 - w) ^ 2 / 8, 1]]‖
        ≤ ‖(1 + w) / 2‖ + ‖(0 : ℂ)‖ + ‖-(1 - w) ^ 2 / 8‖ + ‖(1 : ℂ)‖ :=
          opNorm_two_le_sum_norm_entries _
      _ ≤ 1 + 0 + 1 / 2 + 1 := by
          have ht1 : ‖(1 + w) / 2‖ ≤ 1 := by
            rw [norm_div, RCLike.norm_ofNat]; linarith
          have ht2 : ‖-(1 - w) ^ 2 / 8‖ ≤ 1 / 2 := by
            rw [norm_div, norm_neg, norm_pow, RCLike.norm_ofNat]
            have hsq : ‖1 - w‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (1 - w), h1mw]
            linarith
          have hn0 : ‖(0 : ℂ)‖ = 0 := norm_zero
          have hn1 : ‖(1 : ℂ)‖ = 1 := norm_one
          linarith
      _ ≤ 3 := by norm_num
  have hMG2_bd : ∀ θ : ℝ, θ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) →
      let z := Complex.exp (Complex.I * (θ : ℂ))
      let w := Complex.exp (-Complex.I * (θ : ℂ))
      let MG₂ : Matrix (Fin 2) (Fin 2) ℂ :=
        ((z + 1) ^ 2)⁻¹ •
          of ![![(z - 1) * (z ^ 2 + 18 * z + 1) * w / 32, -z * (z - 1) / 2],
               ![(z ^ 2 - 6 * z + 1) * w / 8, z]]
      ‖MG₂‖ ≤ 4 := fun θ hθ ↦ by
    dsimp only
    set z := Complex.exp (Complex.I * (θ : ℂ))
    set w := Complex.exp (-Complex.I * (θ : ℂ))
    have hzp1_ge : 2 ≤ ‖z + 1‖ ^ 2 := norm_exp_I_add_one_ge_sq hθ
    have hinv_le : ‖((z + 1) ^ 2)⁻¹‖ ≤ 1 / 2 := by
      rw [norm_inv, norm_pow, one_div]
      exact inv_anti₀ (by norm_num : (0 : ℝ) < 2) hzp1_ge
    have hz1 : ‖z‖ = 1 := hexp_norm1 θ
    have hw1 : ‖w‖ = 1 := hexp_neg_norm1 θ
    have hzm1 : ‖z - 1‖ ≤ 2 := (norm_sub_le z 1).trans (by rw [hz1, norm_one]; norm_num)
    have ht1 : ‖(z - 1) * (z ^ 2 + 18 * z + 1) * w / 32‖ ≤ 5 / 4 := by
      have hpoly : ‖z ^ 2 + 18 * z + 1‖ ≤ 20 := by
        have htri : ‖z ^ 2 + 18 * z‖ ≤ ‖z ^ 2‖ + ‖18 * z‖ := norm_add_le _ _
        calc ‖z ^ 2 + 18 * z + 1‖
            ≤ ‖z ^ 2 + 18 * z‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ ≤ (‖z ^ 2‖ + ‖18 * z‖) + ‖(1 : ℂ)‖ := by linarith
          _ = 20 := by
              rw [norm_pow, norm_mul, hz1, one_pow, mul_one, RCLike.norm_ofNat, norm_one]
              norm_num
      rw [norm_div, norm_mul, norm_mul, hw1, mul_one, RCLike.norm_ofNat]
      have hmul : ‖z - 1‖ * ‖z ^ 2 + 18 * z + 1‖ ≤ 2 * 20 :=
        mul_le_mul hzm1 hpoly (norm_nonneg _) (by norm_num)
      linarith
    have ht2 : ‖-z * (z - 1) / 2‖ ≤ 1 := by
      rw [norm_div, norm_mul, norm_neg, hz1, one_mul, RCLike.norm_ofNat]
      linarith
    have ht3 : ‖(z ^ 2 - 6 * z + 1) * w / 8‖ ≤ 1 := by
      have hpoly : ‖z ^ 2 - 6 * z + 1‖ ≤ 8 := by
        have htri : ‖z ^ 2 - 6 * z‖ ≤ ‖z ^ 2‖ + ‖6 * z‖ := norm_sub_le _ _
        calc ‖z ^ 2 - 6 * z + 1‖
            ≤ ‖z ^ 2 - 6 * z‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ ≤ (‖z ^ 2‖ + ‖6 * z‖) + ‖(1 : ℂ)‖ := by linarith
          _ = 8 := by
              rw [norm_pow, norm_mul, hz1, one_pow, mul_one, RCLike.norm_ofNat, norm_one]
              norm_num
      rw [norm_div, norm_mul, hw1, mul_one, RCLike.norm_ofNat]
      linarith
    have hmat_le :
        ‖of ![![(z - 1) * (z ^ 2 + 18 * z + 1) * w / 32, -z * (z - 1) / 2],
             ![(z ^ 2 - 6 * z + 1) * w / 8, z]]‖ ≤ 8 := by
      calc ‖of ![![(z - 1) * (z ^ 2 + 18 * z + 1) * w / 32, -z * (z - 1) / 2],
               ![(z ^ 2 - 6 * z + 1) * w / 8, z]]‖
          ≤ ‖(z - 1) * (z ^ 2 + 18 * z + 1) * w / 32‖ + ‖-z * (z - 1) / 2‖ +
              ‖(z ^ 2 - 6 * z + 1) * w / 8‖ + ‖z‖ := opNorm_two_le_sum_norm_entries _
        _ ≤ 5 / 4 + 1 + 1 + 1 := by linarith
        _ ≤ 8 := by norm_num
    calc ‖((z + 1) ^ 2)⁻¹ •
          of ![![(z - 1) * (z ^ 2 + 18 * z + 1) * w / 32, -z * (z - 1) / 2],
               ![(z ^ 2 - 6 * z + 1) * w / 8, z]]‖
        = ‖((z + 1) ^ 2)⁻¹‖ *
            ‖of ![![(z - 1) * (z ^ 2 + 18 * z + 1) * w / 32, -z * (z - 1) / 2],
                 ![(z ^ 2 - 6 * z + 1) * w / 8, z]]‖ := norm_smul _ _
      _ ≤ (1 / 2) * 8 := mul_le_mul hinv_le hmat_le (norm_nonneg _) (by positivity)
      _ = 4 := by norm_num
  have hfactor1 : ∀ θ : ℝ,
      lagrangeStiffnessSymbol 2 θ * geomProjectorSymbol 2 θ =
        of ![![(1 + Complex.exp (-Complex.I * (θ : ℂ))) / 2, 0],
             ![-(1 - Complex.exp (-Complex.I * (θ : ℂ))) ^ 2 / 8, 1]] *
          ((2⁻¹ : ℂ) • lagrangeStiffnessSymbol 2 (2 * θ)) := fun θ ↦ by
    have hzw_ne : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hexp2_eq : Complex.exp (2 * Complex.I * (θ : ℂ)) =
        Complex.exp (Complex.I * (θ : ℂ)) ^ 2 := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    rw [lagrangeStiffnessSymbol_two θ, geomProjectorSymbol_two θ,
      lagrangeStiffnessSymbol_two (2 * θ), ← exp_I_mul_two_eq_sq θ,
      ← exp_neg_I_mul_two_eq_sq θ]
    rw [matrix_fin_two_ext_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (simp only [Matrix.mul_apply, Fin.sum_univ_two, of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, Matrix.smul_apply, hexp2_eq, Fin.isValue,
        Matrix.cons_val_fin_one, exp_neg_I_mul_real_eq_inv]
       field_simp [hzw_ne]; ring)
  have hfactor2 : ∀ θ : ℝ, θ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) →
      let z := Complex.exp (Complex.I * (θ : ℂ))
      let w := Complex.exp (-Complex.I * (θ : ℂ))
      geomProjectorSymbol 2 (θ + Real.pi) =
        (((z + 1) ^ 2)⁻¹ •
          of ![![(z - 1) * (z ^ 2 + 18 * z + 1) * w / 32, -z * (z - 1) / 2],
               ![(z ^ 2 - 6 * z + 1) * w / 8, z]]) *
          ((2⁻¹ : ℂ) • lagrangeStiffnessSymbol 2 (2 * θ)) := fun θ hθ ↦ by
    have hzw_ne : Complex.exp (Complex.I * (θ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
    have hexp2_pi : Complex.exp (2 * Complex.I * ((θ + Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (θ : ℂ)) ^ 2 := by
      rw [show 2 * Complex.I * ((θ + Real.pi : ℝ) : ℂ) =
          2 * Complex.I * (θ : ℂ) + (2 * ↑Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, ← Complex.exp_nat_mul]
      congr 1; ring
    set z := Complex.exp (Complex.I * (θ : ℂ))
    set w := Complex.exp (-Complex.I * (θ : ℂ))
    have hzp1_ne : z + 1 ≠ 0 := by
      have hge := norm_exp_I_add_one_ge_sq hθ
      intro h0; rw [h0, norm_zero, zero_pow two_ne_zero] at hge; norm_num at hge
    have hzp1_sq_ne : (z + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hzp1_ne
    change geomProjectorSymbol 2 (θ + Real.pi) =
      (((z + 1) ^ 2)⁻¹ •
        of ![![(z - 1) * (z ^ 2 + 18 * z + 1) * w / 32, -z * (z - 1) / 2],
             ![(z ^ 2 - 6 * z + 1) * w / 8, z]]) *
        ((2⁻¹ : ℂ) • lagrangeStiffnessSymbol 2 (2 * θ))
    rw [Matrix.smul_mul]
    rw [show geomProjectorSymbol 2 (θ + Real.pi) = ((z + 1) ^ 2)⁻¹ •
        (of ![![(z - 1) * (z ^ 2 + 18 * z + 1) * w / 32, -z * (z - 1) / 2],
             ![(z ^ 2 - 6 * z + 1) * w / 8, z]] *
          ((2⁻¹ : ℂ) • lagrangeStiffnessSymbol 2 (2 * θ))) ↔
      (z + 1) ^ 2 • geomProjectorSymbol 2 (θ + Real.pi) =
        of ![![(z - 1) * (z ^ 2 + 18 * z + 1) * w / 32, -z * (z - 1) / 2],
             ![(z ^ 2 - 6 * z + 1) * w / 8, z]] *
          ((2⁻¹ : ℂ) • lagrangeStiffnessSymbol 2 (2 * θ)) from
      ⟨fun h ↦ by rw [h, smul_smul, mul_inv_cancel₀ hzp1_sq_ne, one_smul],
       fun h ↦ by rw [← h, smul_smul, inv_mul_cancel₀ hzp1_sq_ne, one_smul]⟩]
    rw [geomProjectorSymbol_two, lagrangeStiffnessSymbol_two,
      ← exp_I_mul_two_eq_sq θ, ← exp_neg_I_mul_two_eq_sq θ]
    rw [matrix_fin_two_ext_iff]; refine ⟨?_, ?_, ?_, ?_⟩ <;>
      (dsimp only [z, w]
       simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, of_apply,
         Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, exp_I_add_pi_real,
         hexp2_pi, Fin.isValue, Matrix.cons_val_fin_one, exp_neg_I_mul_real_eq_inv]
       field_simp [hzw_ne]; ring)
  have hbd := exists_galerkinProjector_blockCirculant_bounded
    (continuous_lagrangeStiffnessSymbol 2) (periodic_lagrangeStiffnessSymbol 2)
    (isHermitian_lagrangeStiffnessSymbol 2) (continuous_geomProjectorSymbol 2)
    (periodic_geomProjectorSymbol 2) 0 (M₁ := 3) (M₂ := 4) (by norm_num) (by norm_num)
    fun θ hθ havoid ↦ by
      rw [Set.mem_Icc, zero_sub, zero_add] at hθ
      have hθ' : θ ∈ Set.Icc (-Real.pi / 2) (Real.pi / 2) := ⟨by linarith [hθ.1], hθ.2⟩
      have hcs_eq : coarseSymbol (lagrangeStiffnessSymbol 2) (geomProjectorSymbol 2) (2 * θ) =
          (2⁻¹ : ℂ) • lagrangeStiffnessSymbol 2 (2 * θ) :=
        coarseSymbol_lagrangeStiffnessSymbol_two_geom θ
      have hf_pd : (lagrangeStiffnessSymbol 2 (2 * θ)).PosDef :=
        ((satisfiesSingleZeroSymbol_iff _ _ _).mp
          (satisfiesSingleZeroSymbol_lagrangeStiffnessSymbol 2)).2.2.2.2.2.2 (2 * θ)
          fun m hm ↦ havoid m (by linarith)
      have hcs_pd : ((2⁻¹ : ℂ) • lagrangeStiffnessSymbol 2 (2 * θ)).PosDef :=
        hf_pd.smul (RCLike.pos_iff.mpr ⟨by norm_num, by simp⟩)
      have hdet : IsUnit ((2⁻¹ : ℂ) • lagrangeStiffnessSymbol 2 (2 * θ)).det :=
        ((2⁻¹ : ℂ) • lagrangeStiffnessSymbol 2 (2 * θ)).isUnit_iff_isUnit_det.mp hcs_pd.isUnit
      refine ⟨?_, ?_⟩
      · rw [hcs_eq, hfactor1 θ, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
        exact hMG1_bd θ
      · rw [hcs_eq, hfactor2 θ hθ', Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
        exact hMG2_bd θ hθ'
  rcases hbd with ⟨δ, hδ_pos, hδ_sym, _⟩
  exact ⟨δ, hδ_pos, fun θ hθ ↦ hδ_sym θ fun m hm ↦ hθ m (by linarith)⟩

/-- Uniform V-cycle Galerkin projector bound (`\eqref{eq:bound_1_2_vcycle}`) using the phase-shifted
geometric projector `p θ = geomProjectorSymbol 2 (θ - θ₀)` on
`lagrangeStiffnessSymbol 2 (θ - θ₀)` (since
$\widehat{\mathbf{f}_{\mathbb{Q}_2}, \mathbf{p}_{G_2}}(2\theta) = \frac{1}{2}
\mathbf{f}_{\mathbb{Q}_2}(2\theta)$ is scale-invariant across all levels `ℓ ≥ 0`): whenever the
coarse Fourier grid avoids `2 * θ₀ mod 2π` (Remark 4.1),
`‖galerkinProjector (blockCirculant (2 * k) (fun θ ↦ s • lagrangeStiffnessSymbol 2 (θ - θ₀)))
  (circulantProjector k (fun θ ↦ geomProjectorSymbol 2 (θ - θ₀)))‖ ≤ δ` independently of
`θ₀`, `k`, and `s > 0`. -/
theorem exists_galerkinProjector_bounds_degree_two_geom :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (θ₀ : ℝ) (k : ℕ) [NeZero k] (s : ℝ), 0 < s →
        (∀ (j : Fin k) (m : ℤ),
          fourierGridPoint k j ≠ 2 * θ₀ + (m : ℝ) * (2 * Real.pi)) →
        ‖galerkinProjector
            (blockCirculant (2 * k)
              (fun θ ↦ (s : ℂ) • lagrangeStiffnessSymbol 2 (θ - θ₀)))
            (circulantProjector k (fun θ ↦ geomProjectorSymbol 2 (θ - θ₀)))‖ ≤ δ := by
  have hf_grid_pd : ∀ (θ₀ : ℝ) (k : ℕ) [NeZero k] (i : Fin k),
      (∀ (j : Fin k) (m : ℤ),
        fourierGridPoint k j ≠ 2 * θ₀ + (m : ℝ) * (2 * Real.pi)) →
      (lagrangeStiffnessSymbol 2 (fourierGridPoint k i - 2 * θ₀)).PosDef :=
    fun θ₀ k _ i havoid ↦
      ((satisfiesSingleZeroSymbol_iff _ _ _).mp
        (satisfiesSingleZeroSymbol_lagrangeStiffnessSymbol 2)).2.2.2.2.2.2
        (fourierGridPoint k i - 2 * θ₀) fun m hm ↦ havoid i m (by linarith)
  rcases exists_vCycleSymbolProjector_bound_degree_two_geom with ⟨δ, hδ_pos, hδ_sym⟩
  refine ⟨δ, hδ_pos, fun θ₀ k _ s hs havoid ↦ ?_⟩
  have hAc_unit : IsUnit (amgCoarseMatrix
      (circulantProjector k (fun θ ↦ geomProjectorSymbol 2 (θ - θ₀)))ᴴ
      (blockCirculant (2 * k) (fun θ ↦ lagrangeStiffnessSymbol 2 (θ - θ₀)))
      (circulantProjector k (fun θ ↦ geomProjectorSymbol 2 (θ - θ₀)))).det := by
    rw [amgCoarseMatrix_def, conjTranspose_circulantProjector_mul_blockCirculant]
    refine ((blockCirculant k _).isUnit_iff_isUnit_det).mp
      ((posDef_blockCirculant_iff k _).mpr fun i ↦ ?_).isUnit
    rw [coarseSymbol_shift]
    have h2div : 2 * ((fourierGridPoint k i - 2 * θ₀) / 2) =
        fourierGridPoint k i - 2 * θ₀ := by ring
    rw [← h2div, coarseSymbol_lagrangeStiffnessSymbol_two_geom, h2div]
    exact (hf_grid_pd θ₀ k i havoid).smul (RCLike.pos_iff.mpr ⟨by norm_num, by simp⟩)
  have hBC : blockCirculant (2 * k)
        (fun θ ↦ (s : ℂ) • lagrangeStiffnessSymbol 2 (θ - θ₀)) =
      (s : ℂ) • blockCirculant (2 * k) (fun θ ↦ lagrangeStiffnessSymbol 2 (θ - θ₀)) := by
    have : NeZero (2 * k) := ⟨Nat.mul_ne_zero two_ne_zero (NeZero.ne k)⟩
    simpa [Pi.smul_def] using
      blockCirculant_smul (2 * k) (s : ℂ) (fun θ ↦ lagrangeStiffnessSymbol 2 (θ - θ₀))
  rw [hBC, galerkinProjector_smul_left s hs _ _ hAc_unit]
  have hunit : ∀ i : Fin k,
      IsUnit (coarseSymbol (fun θ ↦ lagrangeStiffnessSymbol 2 (θ - θ₀))
        (fun θ ↦ geomProjectorSymbol 2 (θ - θ₀)) (fourierGridPoint k i)).det := fun i ↦ by
    rw [coarseSymbol_shift]
    have h2div : 2 * ((fourierGridPoint k i - 2 * θ₀) / 2) =
        fourierGridPoint k i - 2 * θ₀ := by ring
    rw [← h2div, coarseSymbol_lagrangeStiffnessSymbol_two_geom, h2div]
    exact ((2⁻¹ : ℂ) •
      lagrangeStiffnessSymbol 2 (fourierGridPoint k i - 2 * θ₀)).isUnit_iff_isUnit_det.mp
      ((hf_grid_pd θ₀ k i havoid).smul (RCLike.pos_iff.mpr ⟨by norm_num, by simp⟩)).isUnit
  rw [l2_opNorm_galerkinProjector_circulant_eq_max_grid k _ _ hunit, Finset.sup'_le_iff]
  intro i _
  rw [vCycleSymbolProjector_shift]
  refine hδ_sym _ fun m hm ↦ ?_
  have h2eq : 2 * fourierGridPoint (2 * k) ⟨i.val, by omega⟩ = fourierGridPoint k i := by
    rw [← fourierGridPoint_div_two i]; ring
  exact havoid i m (by linarith)

/-- Unconditional concrete instantiation of `exists_galerkinProjector_bounds_degree_two_linInterp`
and `exists_galerkinProjector_bounds_degree_two_geom` at phase shift `θ₀ = Real.pi / 3`: for every
grid size `k ≥ 1` with `¬ 3 ∣ k` (e.g. `k = 1, 2, 4, 5, ...`, including all powers of `2`) and
every scale `s > 0`, the coarse Fourier grid avoids `2 * (Real.pi / 3) + 2πℤ`, yielding
unconditional uniform Galerkin projector bounds for both `linInterpSymbol 2` (level `0` and coarse
levels `ℓ ≥ 1`) and `geomProjectorSymbol 2`. -/
theorem exists_galerkinProjector_bounds_degree_two_pi_div_three :
    ∃ δ₀ δ₁ δ₂ : ℝ, 0 < δ₀ ∧ 0 < δ₁ ∧ 0 < δ₂ ∧
      ∀ (k : ℕ) [NeZero k], ¬ 3 ∣ k →
        ‖galerkinProjector
            (blockCirculant (2 * k) (fun θ ↦ lagrangeStiffnessSymbol 2 (θ - Real.pi / 3)))
            (circulantProjector k (fun θ ↦ linInterpSymbol 2 (θ - Real.pi / 3)))‖ ≤ δ₀ ∧
        ∀ (s : ℝ), 0 < s →
          ‖galerkinProjector
              (blockCirculant (2 * k)
                (fun θ ↦ (s : ℂ) • femCoarseStiffnessSymbolTwo (θ - Real.pi / 3)))
              (circulantProjector k (fun θ ↦ linInterpSymbol 2 (θ - Real.pi / 3)))‖ ≤ δ₁ ∧
          ‖galerkinProjector
              (blockCirculant (2 * k)
                (fun θ ↦ (s : ℂ) • lagrangeStiffnessSymbol 2 (θ - Real.pi / 3)))
              (circulantProjector k (fun θ ↦ geomProjectorSymbol 2 (θ - Real.pi / 3)))‖ ≤ δ₂ := by
  rcases exists_galerkinProjector_bounds_degree_two_linInterp with
    ⟨δ₀, δ₁, hδ₀_pos, hδ₁_pos, hbd₀, hbd₁⟩
  rcases exists_galerkinProjector_bounds_degree_two_geom with ⟨δ₂, hδ₂_pos, hbd₂⟩
  refine ⟨δ₀, δ₁, δ₂, hδ₀_pos, hδ₁_pos, hδ₂_pos, fun k _ hk3 ↦ ?_⟩
  have havoid : ∀ (j : Fin k) (m : ℤ),
      fourierGridPoint k j ≠ 2 * (Real.pi / 3) + (m : ℝ) * (2 * Real.pi) := by
    intro j m hm
    rw [fourierGridPoint_def] at hm
    have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne k)
    have hmul : 2 * Real.pi * ((j.val : ℝ) / (k : ℝ)) =
        2 * Real.pi * ((1 + 3 * (m : ℝ)) / 3) := by
      have hr : 2 * Real.pi * (j.val : ℝ) / (k : ℝ) = 2 * Real.pi * ((j.val : ℝ) / (k : ℝ)) := by
        ring
      linarith
    have hfrac : (j.val : ℝ) / (k : ℝ) = (1 + 3 * (m : ℝ)) / 3 :=
      mul_left_cancel₀ h2pi_ne hmul
    have hcross : 3 * (j.val : ℝ) = (k : ℝ) * (1 + 3 * (m : ℝ)) := by
      have h1 : (j.val : ℝ) = (1 + 3 * (m : ℝ)) / 3 * (k : ℝ) :=
        (div_eq_iff hk_ne).mp hfrac
      linarith
    have hint_cast : ((3 * (j.val : ℤ) : ℤ) : ℝ) = (((k : ℤ) * (1 + 3 * m) : ℤ) : ℝ) := by
      push_cast
      exact hcross
    have hint : (3 : ℤ) * (j.val : ℤ) = (k : ℤ) * (1 + 3 * m) := Int.cast_injective hint_cast
    have hdvd_int : (3 : ℤ) ∣ (k : ℤ) :=
      ⟨(j.val : ℤ) - (k : ℤ) * m, by linarith⟩
    exact hk3 (Int.ofNat_dvd.mp hdvd_int)
  exact ⟨hbd₀ (Real.pi / 3) k havoid, fun s hs ↦
    ⟨hbd₁ (Real.pi / 3) k s hs havoid, hbd₂ (Real.pi / 3) k s hs havoid⟩⟩

end GalerkinBoundsDegreeTwo

end Papers.arxiv_2101_06434
