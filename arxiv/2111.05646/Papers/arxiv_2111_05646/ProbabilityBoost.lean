module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: João H. Romeiro, Frederico Brito, "Quantum
   amplitude damping for solving homogeneous linear differential equations: A noninterferometric
   algorithm", arXiv:2111.05646, https://arxiv.org/abs/2111.05646, DOI:
   https://doi.org/10.1103/PhysRevA.107.012431. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05646.GeneralizedHermitian

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Setting a Time-Independent Lower Bound on the Success Probability `p_S`

Formalizes Section 4 (`APC`, Eq. 8, lines 268–306) of Romeiro and Brito (`arXiv:2111.05646`):

* `augmentedMatrix_isHermitian`, `augmentedMatrix_posDef`, `spectralOpNorm_augmentedMatrix`:
  the `2N × 2N` block-diagonal matrix `Ã = diag(‖A‖₂ I_N, A)` is Hermitian (and positive definite
  whenever `A` is) and preserves the operator 2-norm `‖Ã‖₂ = ‖A‖₂`.
* `exactSolution_augmentedMatrix`: decoupled ODE flow `exp(t Ã) (y₀, x₀) = (exp(‖A‖₂ t) y₀,
  exp(t A) x₀)` solving Eq. 8.
* `normFactor_augmentedMatrix_ge`, `normFactor_augmentedMatrix_ge_half`: exact identity and
  `t`-independent lower bound `γ̃(t) ≥ ‖y₀‖² / (‖x₀‖² + ‖y₀‖²)`, yielding `γ̃(t) ≥ 1/2` whenever
  `‖y₀‖ ≥ ‖x₀‖`.
* `exactSuccessProb_augmented_posDef_ge`, `exactSuccessProb_augmented_posDef_ge_half`,
  `exactSuccessProb_augmented_gen_ge`, `exactSuccessProb_augmented_gen_ge_half`: the same
  `t`-independent lower bound `≥ ‖y₀‖² / (‖x₀‖² + ‖y₀‖²) ≥ 1/2` holds unconditionally for the
  *exact* unapproximated QPE + `sim`-AD + inverse-QPE circuit in both the positive-definite and
  generalized Hermitian formulations, for every `t ≥ 0` and every phase-register size `l`.
* `augmented_sum_eq_of_zero_sum`: zero-mean auxiliary vector `y₀` leaves the global sum of `x(t)`
  unperturbed (line 303).
-/

public section

namespace Papers.arxiv_2111_05646

open scoped ComplexOrder Kronecker Matrix
open Matrix NormedSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Norm squared of `augmentedVec y₀ x₀` equals `‖y₀‖² + ‖x₀‖²`. -/
theorem norm_sq_augmentedVec (y₀ x₀ : EuclideanSpace ℂ ι) :
    ‖augmentedVec y₀ x₀‖ ^ 2 = ‖y₀‖ ^ 2 + ‖x₀‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Fintype.sum_bool,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, add_comm]
  simp

/-- Action of `augmentedMatrix A` on `augmentedVec y x`. -/
theorem augmentedMatrix_toEuclideanCLM_apply (A : Matrix ι ι ℂ) (y x : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (augmentedMatrix A) (augmentedVec y x) =
      augmentedVec ((spectralOpNorm A : ℂ) • y) (Matrix.toEuclideanCLM (𝕜 := ℂ) A x) := by
  apply PiLp.ext
  rintro ⟨b, i⟩
  rw [Matrix.ofLp_toEuclideanCLM]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool]
  cases b
  · simp [augmentedMatrix_false_true, augmentedMatrix_false_false]
  · simp [augmentedMatrix_true_true, augmentedMatrix_true_false, Matrix.mulVec, dotProduct]

/-- `augmentedMatrix A` is Hermitian whenever `A` is Hermitian (Section 4). -/
theorem augmentedMatrix_isHermitian {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    (augmentedMatrix A).IsHermitian := by
  ext ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
  cases b₁ <;> cases b₂
  · by_cases hi : i₁ = i₂
    · subst hi; simp [Matrix.conjTranspose_apply]
    · simp [Matrix.conjTranspose_apply, hi, Ne.symm hi]
  · simp [Matrix.conjTranspose_apply]
  · simp [Matrix.conjTranspose_apply]
  · have h := congrFun (congrFun hA.eq i₁) i₂
    simpa [Matrix.conjTranspose_apply] using h

/-- `augmentedMatrix A` is positive definite whenever `A` is positive definite (Section 4). -/
theorem augmentedMatrix_posDef {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    (augmentedMatrix A).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hA_dot := Matrix.posDef_iff_dotProduct_mulVec.mp hA
  refine ⟨augmentedMatrix_isHermitian hA.1, ?_⟩
  intro z hz
  let y : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i ↦ z (false, i)
  let x : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i ↦ z (true, i)
  have hne_or : y ≠ 0 ∨ x ≠ 0 := by
    by_contra h
    push Not at h
    apply hz
    funext ⟨b, i⟩
    cases b
    · exact congrArg (fun v : EuclideanSpace ℂ ι ↦ v.ofLp i) h.1
    · exact congrArg (fun v : EuclideanSpace ℂ ι ↦ v.ofLp i) h.2
  have hne_ι : Nonempty ι := by
    rcases hne_or with hy | hx
    · by_contra h
      have : IsEmpty ι := not_nonempty_iff.mp h
      exact hy (Subsingleton.elim _ _)
    · by_contra h
      have : IsEmpty ι := not_nonempty_iff.mp h
      exact hx (Subsingleton.elim _ _)
  have hAne : A ≠ 0 := by
    intro h0
    obtain ⟨i₀⟩ := hne_ι
    have hpos := hA.eigenvalues_pos i₀
    have hzero : hA.1.eigenvalues = 0 := hA.1.eigenvalues_eq_zero_iff.mpr h0
    rw [hzero] at hpos
    exact lt_irrefl 0 hpos
  have hAnorm_pos : 0 < spectralOpNorm A := spectralOpNorm_pos_of_ne_zero hAne
  have hdot : star z ⬝ᵥ (augmentedMatrix A *ᵥ z) =
      (spectralOpNorm A : ℂ) * (star y.ofLp ⬝ᵥ y.ofLp) + star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fintype.sum_bool, Pi.star_apply]
    have hfalse : ∑ i : ι, star (z (false, i)) *
        (∑ j : ι, augmentedMatrix A (false, i) (true, j) * z (true, j) +
          ∑ j : ι, augmentedMatrix A (false, i) (false, j) * z (false, j)) =
        (spectralOpNorm A : ℂ) * ∑ i : ι, star (y.ofLp i) * y.ofLp i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [augmentedMatrix_false_true, zero_mul, Finset.sum_const_zero, zero_add,
        augmentedMatrix_false_false, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, y]
      ring
    have htrue : ∑ i : ι, star (z (true, i)) *
        (∑ j : ι, augmentedMatrix A (true, i) (true, j) * z (true, j) +
          ∑ j : ι, augmentedMatrix A (true, i) (false, j) * z (false, j)) =
        ∑ i : ι, star (x.ofLp i) * ∑ j : ι, A i j * x.ofLp j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [x]
    rw [hfalse, htrue, add_comm]
  rw [hdot]
  have hnorm_y : star y.ofLp ⬝ᵥ y.ofLp = ((‖y‖ ^ 2 : ℝ) : ℂ) := by
    rw [dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K,
      RCLike.ofReal_eq_complex_ofReal]
    norm_cast
  have hy_nonneg : (0 : ℂ) ≤ (spectralOpNorm A : ℂ) * (star y.ofLp ⬝ᵥ y.ofLp) := by
    rw [hnorm_y, ← Complex.ofReal_mul]
    exact Complex.zero_le_real.mpr (mul_nonneg hAnorm_pos.le (sq_nonneg _))
  have hx_nonneg : (0 : ℂ) ≤ star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) := by
    by_cases hx0 : x = 0
    · simp [hx0]
    · exact (hA_dot.2 (by simpa using hx0)).le
  rcases hne_or with hy | hx
  · have hy_pos : (0 : ℂ) < (spectralOpNorm A : ℂ) * (star y.ofLp ⬝ᵥ y.ofLp) := by
      rw [hnorm_y, ← Complex.ofReal_mul]
      exact Complex.zero_lt_real.mpr (mul_pos hAnorm_pos (pow_pos (norm_pos_iff.mpr hy) 2))
    exact add_pos_of_pos_of_nonneg hy_pos hx_nonneg
  · have hx_pos : (0 : ℂ) < star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp) :=
      hA_dot.2 (by simpa using hx)
    exact add_pos_of_nonneg_of_pos hy_nonneg hx_pos

/-- **Operator norm preservation (Section 4):** `‖Ã‖₂ = ‖A‖₂`. -/
theorem spectralOpNorm_augmentedMatrix (A : Matrix ι ι ℂ) :
    spectralOpNorm (augmentedMatrix A) = spectralOpNorm A := by
  apply le_antisymm
  · rw [spectralOpNorm_eq_norm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (spectralOpNorm_nonneg A) fun z ↦ ?_
    let y : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i ↦ z.ofLp (false, i)
    let x : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i ↦ z.ofLp (true, i)
    have hz_eq : z = augmentedVec y x := by
      apply PiLp.ext
      rintro ⟨b, i⟩
      cases b <;> simp [y, x]
    rw [hz_eq, augmentedMatrix_toEuclideanCLM_apply]
    have hsq : ‖augmentedVec ((spectralOpNorm A : ℂ) • y)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) A x)‖ ^ 2 ≤
        (spectralOpNorm A * ‖augmentedVec y x‖) ^ 2 := by
      rw [norm_sq_augmentedVec, mul_pow, norm_sq_augmentedVec, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (spectralOpNorm_nonneg A), mul_pow]
      have hAx : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A x‖ ^ 2 ≤ (spectralOpNorm A * ‖x‖) ^ 2 := by
        nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) A x),
          norm_toEuclideanCLM_le A x, mul_nonneg (spectralOpNorm_nonneg A) (norm_nonneg x)]
      rw [mul_pow] at hAx
      nlinarith
    nlinarith [norm_nonneg (augmentedVec ((spectralOpNorm A : ℂ) • y)
      (Matrix.toEuclideanCLM (𝕜 := ℂ) A x)),
      mul_nonneg (spectralOpNorm_nonneg A) (norm_nonneg (augmentedVec y x))]
  · rw [spectralOpNorm_eq_norm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (spectralOpNorm_nonneg (augmentedMatrix A))
      fun x ↦ ?_
    have hnorm_in : ‖augmentedVec (0 : EuclideanSpace ℂ ι) x‖ = ‖x‖ := by
      have h := norm_sq_augmentedVec (0 : EuclideanSpace ℂ ι) x
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h
      nlinarith [norm_nonneg (augmentedVec (0 : EuclideanSpace ℂ ι) x), norm_nonneg x]
    have hnorm_out : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (augmentedMatrix A)
        (augmentedVec (0 : EuclideanSpace ℂ ι) x)‖ =
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A x‖ := by
      rw [augmentedMatrix_toEuclideanCLM_apply, smul_zero]
      have h := norm_sq_augmentedVec (0 : EuclideanSpace ℂ ι) (Matrix.toEuclideanCLM (𝕜 := ℂ) A x)
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h
      nlinarith [norm_nonneg (augmentedVec (0 : EuclideanSpace ℂ ι)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) A x)), norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) A x)]
    calc ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A x‖
        = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (augmentedMatrix A)
            (augmentedVec (0 : EuclideanSpace ℂ ι) x)‖ := hnorm_out.symm
      _ ≤ spectralOpNorm (augmentedMatrix A) * ‖augmentedVec (0 : EuclideanSpace ℂ ι) x‖ :=
          norm_toEuclideanCLM_le _ _
      _ = spectralOpNorm (augmentedMatrix A) * ‖x‖ := by rw [hnorm_in]

/-- Block-diagonal exponential of `z • augmentedMatrix A` for any complex scalar `z`. -/
theorem exp_smul_augmentedMatrix (A : Matrix ι ι ℂ) (z : ℂ) :
    exp (z • augmentedMatrix A) =
      Matrix.of fun p q : Bool × ι ↦
        match p.1, q.1 with
        | false, false => if p.2 = q.2 then Complex.exp (z * (spectralOpNorm A : ℂ)) else 0
        | true, true => exp (z • A) p.2 q.2
        | _, _ => 0 := by
  let blk : Bool → Matrix ι ι ℂ := fun b ↦
    if b then z • A else (z * (spectralOpNorm A : ℂ)) • (1 : Matrix ι ι ℂ)
  let σ : (Bool × ι) ≃ (ι × Bool) := Equiv.prodComm Bool ι
  have hmat : z • augmentedMatrix A = (Matrix.blockDiagonal blk).submatrix σ σ := by
    ext ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
    cases b₁ <;> cases b₂ <;>
      simp [σ, blk, Matrix.blockDiagonal_apply, Matrix.one_apply]
  have hsub : ∀ M : Matrix (ι × Bool) (ι × Bool) ℂ,
      exp (M.submatrix σ σ) = (exp M).submatrix σ σ := by
    intro M
    let φ : Matrix (ι × Bool) (ι × Bool) ℂ →ₐ[ℂ] Matrix (Bool × ι) (Bool × ι) ℂ :=
      { toFun := fun X ↦ X.submatrix σ σ
        map_one' := by
          ext p q
          by_cases h : p = q
          · subst h; simp
          · have hne : σ p ≠ σ q := fun h' ↦ h (σ.injective h')
            simp [h, hne]
        map_mul' := fun X Y ↦ by
          ext p q
          simp only [Matrix.submatrix_apply, Matrix.mul_apply]
          exact (Equiv.sum_comp σ fun x ↦ X (σ p) x * Y x (σ q)).symm
        map_zero' := by ext p q; simp
        map_add' := fun X Y ↦ by ext p q; simp
        commutes' := fun c ↦ by
          ext p q
          by_cases h : p = q
          · subst h; simp [Algebra.algebraMap_eq_smul_one]
          · have hne : σ p ≠ σ q := fun h' ↦ h (σ.injective h')
            simp [Algebra.algebraMap_eq_smul_one, h, hne] }
    have hcont : Continuous φ := by
      open scoped Matrix.Norms.L2Operator in
      exact continuous_pi fun p ↦ continuous_pi fun q ↦
        (continuous_apply (σ q)).comp (continuous_apply (σ p))
    open scoped Matrix.Norms.L2Operator in
    exact (map_exp_of_mem_ball (𝕂 := ℂ) φ hcont M
      ((expSeries_radius_eq_top ℂ (Matrix (ι × Bool) (ι × Bool) ℂ)).symm ▸
        edist_lt_top _ _)).symm
  have hpi : ∀ b : Bool, (exp blk) b = exp (blk b) := by
    intro b
    let ev : (Bool → Matrix ι ι ℂ) →ₐ[ℂ] Matrix ι ι ℂ :=
      Pi.evalAlgHom ℂ (fun _ : Bool ↦ Matrix ι ι ℂ) b
    have hcont : Continuous ev := by
      open scoped Matrix.Norms.L2Operator in
      exact continuous_apply b
    open scoped Matrix.Norms.L2Operator in
    exact map_exp_of_mem_ball (𝕂 := ℂ) ev hcont blk
      ((expSeries_radius_eq_top ℂ (Bool → Matrix ι ι ℂ)).symm ▸ edist_lt_top _ _)
  rw [hmat, hsub, Matrix.exp_blockDiagonal]
  ext ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
  cases b₁ <;> cases b₂
  · simp only [Matrix.submatrix_apply, Matrix.blockDiagonal_apply, σ, Equiv.prodComm_apply,
      Prod.swap_prod_mk, Matrix.of_apply, ↓reduceIte]
    have hfalse : exp (blk false) =
        Matrix.diagonal (fun _ : ι ↦ Complex.exp (z * (spectralOpNorm A : ℂ))) := by
      have hd : blk false = Matrix.diagonal (fun _ : ι ↦ z * (spectralOpNorm A : ℂ)) := by
        ext a b; by_cases hab : a = b <;> simp [blk, hab]
      rw [hd, Matrix.exp_diagonal]
      ext a b; by_cases hab : a = b <;> simp [hab, Complex.exp_eq_exp_ℂ]
    rw [hpi false, hfalse, Matrix.diagonal_apply]
  · simp [σ, Matrix.blockDiagonal_apply]
  · simp [σ, Matrix.blockDiagonal_apply]
  · simp only [Matrix.submatrix_apply, Matrix.blockDiagonal_apply, σ, Equiv.prodComm_apply,
      Prod.swap_prod_mk, Matrix.of_apply, ↓reduceIte]
    rw [hpi true]
    rfl

/-- **Section 4 Eq. 8 (`eq:problem`):** the augmented ODE solution decouples into
`(exp(‖A‖₂ t) y₀, exp(t A) x₀)`. -/
theorem exactSolution_augmentedMatrix (A : Matrix ι ι ℂ) (y₀ x₀ : EuclideanSpace ℂ ι) (t : ℝ) :
    exactSolution (augmentedMatrix A) (augmentedVec y₀ x₀) t =
      augmentedVec ((Real.exp (spectralOpNorm A * t) : ℂ) • y₀) (exactSolution A x₀ t) := by
  apply PiLp.ext
  rintro ⟨b, i⟩
  rw [exactSolution_eq, Matrix.ofLp_toEuclideanCLM, exp_smul_augmentedMatrix]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool]
  cases b
  · simp only [Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add, ite_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, augmentedVec_ofLp_false, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul]
    rw [← Complex.ofReal_mul, mul_comm t, Complex.ofReal_exp]
  · simp [exactSolution_eq, Matrix.mulVec, dotProduct]

/-- Basis-independent norm formula for `normFactor`:
`normFactor hA x₀ t = ‖exactSolution A x₀ t‖² / (‖x₀‖² * exp(2 ‖A‖₂ t))`. -/
theorem normFactor_eq_norm_sq_exactSolution_div {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {x₀ : EuclideanSpace ℂ ι} (hx₀ : x₀ ≠ 0) (t : ℝ) :
    normFactor hA x₀ t =
      ‖exactSolution A x₀ t‖ ^ 2 / (‖x₀‖ ^ 2 * Real.exp (2 * spectralOpNorm A * t)) := by
  have hrec := exactSolution_eq_scale_targetState hA hx₀ t
  have hnorm : ‖exactSolution A x₀ t‖ =
      Real.sqrt (normFactor hA x₀ t) * ‖x₀‖ * Real.exp (spectralOpNorm A * t) := by
    rw [hrec, norm_smul, norm_targetState hA hx₀ t, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hsq : ‖exactSolution A x₀ t‖ ^ 2 =
      normFactor hA x₀ t * (‖x₀‖ ^ 2 * Real.exp (2 * spectralOpNorm A * t)) := by
    rw [hnorm, mul_pow, mul_pow, Real.sq_sqrt (normFactor_pos hA hx₀ t).le, ← Real.exp_nat_mul]
    have h2 : (2 : ℕ) * (spectralOpNorm A * t) = 2 * spectralOpNorm A * t := by push_cast; ring
    rw [h2]
    ring
  have hden_ne : ‖x₀‖ ^ 2 * Real.exp (2 * spectralOpNorm A * t) ≠ 0 := by
    exact mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx₀)) (Real.exp_pos _).ne'
  rw [hsq, mul_div_cancel_right₀ _ hden_ne]

/-- **Section 4 (line 301):** exact formula for the normalization factor `γ̃(t)` of the augmented
`2N × 2N` system when `x₀ ≠ 0`. -/
theorem normFactor_augmentedMatrix {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (y₀ : EuclideanSpace ℂ ι) {x₀ : EuclideanSpace ℂ ι} (hx₀ : x₀ ≠ 0) (t : ℝ) :
    normFactor (augmentedMatrix_isHermitian hA) (augmentedVec y₀ x₀) t =
      (‖y₀‖ ^ 2 + ‖x₀‖ ^ 2 * normFactor hA x₀ t) / (‖y₀‖ ^ 2 + ‖x₀‖ ^ 2) := by
  have hne : augmentedVec y₀ x₀ ≠ 0 := by
    intro h0
    apply hx₀
    apply PiLp.ext
    intro i
    simpa using congrArg (fun v : EuclideanSpace ℂ (Bool × ι) ↦ v.ofLp (true, i)) h0
  rw [normFactor_eq_norm_sq_exactSolution_div (augmentedMatrix_isHermitian hA) hne t,
    spectralOpNorm_augmentedMatrix, exactSolution_augmentedMatrix, norm_sq_augmentedVec,
    norm_sq_augmentedVec, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
  have h2 : (2 : ℕ) * (spectralOpNorm A * t) = 2 * spectralOpNorm A * t := by push_cast; ring
  rw [h2]
  have hx_sol : ‖exactSolution A x₀ t‖ ^ 2 =
      normFactor hA x₀ t * (‖x₀‖ ^ 2 * Real.exp (2 * spectralOpNorm A * t)) := by
    rw [normFactor_eq_norm_sq_exactSolution_div hA hx₀ t]
    have hden_ne : ‖x₀‖ ^ 2 * Real.exp (2 * spectralOpNorm A * t) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx₀)) (Real.exp_pos _).ne'
    exact (div_mul_cancel₀ _ hden_ne).symm
  rw [hx_sol]
  have hexp_ne : Real.exp (2 * spectralOpNorm A * t) ≠ 0 := (Real.exp_pos _).ne'
  have hsum_ne : ‖y₀‖ ^ 2 + ‖x₀‖ ^ 2 ≠ 0 := by
    have : 0 < ‖x₀‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx₀) 2
    linarith [sq_nonneg ‖y₀‖]
  field_simp [hexp_ne, hsum_ne]

/-- **Section 4 (line 301):** `t`-independent lower bound `γ̃(t) ≥ ‖y₀‖² / (‖x₀‖² + ‖y₀‖²)` for
all `t : ℝ`. -/
theorem normFactor_augmentedMatrix_ge {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (y₀ : EuclideanSpace ℂ ι) {x₀ : EuclideanSpace ℂ ι} (hx₀ : x₀ ≠ 0) (t : ℝ) :
    ‖y₀‖ ^ 2 / (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) ≤
      normFactor (augmentedMatrix_isHermitian hA) (augmentedVec y₀ x₀) t := by
  rw [normFactor_augmentedMatrix hA y₀ hx₀ t, add_comm (‖x₀‖ ^ 2) (‖y₀‖ ^ 2)]
  have hden_pos : 0 < ‖y₀‖ ^ 2 + ‖x₀‖ ^ 2 := by
    have : 0 < ‖x₀‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx₀) 2
    linarith [sq_nonneg ‖y₀‖]
  rw [div_le_div_iff_of_pos_right hden_pos]
  have hnonneg : 0 ≤ ‖x₀‖ ^ 2 * normFactor hA x₀ t :=
    mul_nonneg (sq_nonneg _) (normFactor_pos hA hx₀ t).le
  linarith

omit [DecidableEq ι] in
/-- Elementary ratio bound: when `x₀ ≠ 0` and `‖x₀‖ ≤ ‖y₀‖`, `1/2 ≤ ‖y₀‖² / (‖x₀‖² + ‖y₀‖²)`. -/
private theorem half_le_norm_sq_ratio {y₀ x₀ : EuclideanSpace ℂ ι} (hx₀ : x₀ ≠ 0)
    (hyx : ‖x₀‖ ≤ ‖y₀‖) :
    (1 / 2 : ℝ) ≤ ‖y₀‖ ^ 2 / (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) := by
  have hden_pos : 0 < ‖x₀‖ ^ 2 + ‖y₀‖ ^ 2 := by
    have : 0 < ‖x₀‖ ^ 2 := pow_pos (norm_pos_iff.mpr hx₀) 2
    linarith [sq_nonneg ‖y₀‖]
  have hsq : ‖x₀‖ ^ 2 ≤ ‖y₀‖ ^ 2 := by nlinarith [norm_nonneg x₀, norm_nonneg y₀]
  rw [div_le_div_iff₀ (by norm_num) hden_pos]
  linarith

/-- **Section 4 (line 303):** choosing `‖y₀‖ ≥ ‖x₀‖` guarantees `γ̃(t) ≥ 1/2` uniformly for all
`t : ℝ`. -/
theorem normFactor_augmentedMatrix_ge_half {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {y₀ x₀ : EuclideanSpace ℂ ι} (hx₀ : x₀ ≠ 0) (hyx : ‖x₀‖ ≤ ‖y₀‖) (t : ℝ) :
    (1 / 2 : ℝ) ≤ normFactor (augmentedMatrix_isHermitian hA) (augmentedVec y₀ x₀) t :=
  le_trans (half_le_norm_sq_ratio hx₀ hyx) (normFactor_augmentedMatrix_ge hA y₀ hx₀ t)

/-- Block-decoupled action of `posDefUnitary (augmentedMatrix A)` on `augmentedVec y 0` and
`augmentedVec 0 x`. -/
private theorem posDefUnitary_augmentedMatrix_apply (A : Matrix ι ι ℂ) (hAne : A ≠ 0)
    (y x : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (posDefUnitary (augmentedMatrix A)) (augmentedVec y x) =
      augmentedVec y (Matrix.toEuclideanCLM (𝕜 := ℂ) (posDefUnitary A) x) := by
  have hAnorm_ne : (spectralOpNorm A : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (spectralOpNorm_pos_of_ne_zero hAne).ne'
  apply PiLp.ext
  rintro ⟨b, i⟩
  rw [posDefUnitary_eq, normalizedMatrix_eq, spectralOpNorm_augmentedMatrix, smul_smul,
    Matrix.ofLp_toEuclideanCLM, exp_smul_augmentedMatrix]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool]
  cases b
  · simp only [Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add, ite_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, augmentedVec_ofLp_false]
    have harg : (-2 * (Real.pi : ℂ) * Complex.I) * (spectralOpNorm A : ℂ)⁻¹ *
        (spectralOpNorm A : ℂ) = -(2 * (Real.pi : ℂ) * Complex.I) := by
      field_simp [hAnorm_ne]
    rw [harg, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, one_mul]
  · simp [posDefUnitary_eq, normalizedMatrix_eq, smul_smul, Matrix.mulVec, dotProduct]

/-- Block-decoupled action of `genUnitary (augmentedMatrix A) L` on `augmentedVec y x`. -/
private theorem genUnitary_augmentedMatrix_apply (A : Matrix ι ι ℂ) (hAne : A ≠ 0)
    {L : ℕ} (hL : 1 ≤ L) (y x : EuclideanSpace ℂ ι) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (genUnitary (augmentedMatrix A) L) (augmentedVec y x) =
      augmentedVec y (Matrix.toEuclideanCLM (𝕜 := ℂ) (genUnitary A L) x) := by
  have hAnorm_ne : (spectralOpNorm A : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (spectralOpNorm_pos_of_ne_zero hAne).ne'
  have hLc : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set α : ℂ := (-2 * (Real.pi : ℂ) * Complex.I) *
    (((((L : ℝ) - 1) / (2 * (L : ℝ)) : ℝ) : ℂ) * (spectralOpNorm A : ℂ)⁻¹)
  set β : ℂ := (-2 * (Real.pi : ℂ) * Complex.I) *
    ((((L : ℝ) + 1) / (2 * (L : ℝ)) : ℝ) : ℂ)
  have hgen_split : ∀ (M : Matrix ι ι ℂ) (hM : spectralOpNorm M = spectralOpNorm A),
      genUnitary M L = Complex.exp β • exp (α • M) := by
    intro M hM
    rw [genUnitary_eq, genHamiltonian_eq, normalizedMatrix_eq, hM, smul_add, smul_smul, smul_smul,
      smul_smul]
    have hrew :
        (-2 * (Real.pi : ℂ) * Complex.I *
            ((((L : ℝ) - 1) / (2 * (L : ℝ)) : ℝ) : ℂ) * (spectralOpNorm A : ℂ)⁻¹) • M +
          ((-2 * (Real.pi : ℂ) * Complex.I) *
            ((((L : ℝ) + 1) / (2 * (L : ℝ)) : ℝ) : ℂ)) • (1 : Matrix ι ι ℂ) =
        α • M + β • (1 : Matrix ι ι ℂ) := by
      simp [α, β, mul_assoc]
    have hcomm : Commute (α • M) (β • (1 : Matrix ι ι ℂ)) := by
      change (α • M) * (β • (1 : Matrix ι ι ℂ)) = (β • (1 : Matrix ι ι ℂ)) * (α • M)
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.one_mul, smul_comm]
    have hexp1 : exp (β • (1 : Matrix ι ι ℂ)) = Complex.exp β • (1 : Matrix ι ι ℂ) := by
      have hd : β • (1 : Matrix ι ι ℂ) = Matrix.diagonal (fun _ : ι ↦ β) := by
        ext a b; by_cases hab : a = b <;> simp [hab]
      rw [hd, Matrix.exp_diagonal]
      ext a b; by_cases hab : a = b <;> simp [hab, Complex.exp_eq_exp_ℂ]
    rw [hrew, Matrix.exp_add_of_commute _ _ hcomm, hexp1, Matrix.mul_smul, mul_one]
  -- Apply the same splitting to `augmentedMatrix A` on `Bool × ι`
  have hgen_aug : genUnitary (augmentedMatrix A) L =
      Complex.exp β • exp (α • augmentedMatrix A) := by
    rw [genUnitary_eq, genHamiltonian_eq, normalizedMatrix_eq, spectralOpNorm_augmentedMatrix,
      smul_add, smul_smul, smul_smul, smul_smul]
    have hrew :
        (-2 * (Real.pi : ℂ) * Complex.I *
            ((((L : ℝ) - 1) / (2 * (L : ℝ)) : ℝ) : ℂ) * (spectralOpNorm A : ℂ)⁻¹) •
              augmentedMatrix A +
          ((-2 * (Real.pi : ℂ) * Complex.I) *
            ((((L : ℝ) + 1) / (2 * (L : ℝ)) : ℝ) : ℂ)) • (1 : Matrix (Bool × ι) (Bool × ι) ℂ) =
        α • augmentedMatrix A + β • (1 : Matrix (Bool × ι) (Bool × ι) ℂ) := by
      simp [α, β, mul_assoc]
    have hcomm : Commute (α • augmentedMatrix A) (β • (1 : Matrix (Bool × ι) (Bool × ι) ℂ)) := by
      change (α • augmentedMatrix A) * (β • (1 : Matrix (Bool × ι) (Bool × ι) ℂ)) =
        (β • (1 : Matrix (Bool × ι) (Bool × ι) ℂ)) * (α • augmentedMatrix A)
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.one_mul, smul_comm]
    have hexp1 : exp (β • (1 : Matrix (Bool × ι) (Bool × ι) ℂ)) =
        Complex.exp β • (1 : Matrix (Bool × ι) (Bool × ι) ℂ) := by
      have hd : β • (1 : Matrix (Bool × ι) (Bool × ι) ℂ) =
          Matrix.diagonal (fun _ : Bool × ι ↦ β) := by
        ext a b; by_cases hab : a = b <;> simp [hab]
      rw [hd, Matrix.exp_diagonal]
      ext a b; by_cases hab : a = b <;> simp [hab, Complex.exp_eq_exp_ℂ]
    rw [hrew, Matrix.exp_add_of_commute _ _ hcomm, hexp1, Matrix.mul_smul, mul_one]
  apply PiLp.ext
  rintro ⟨b, i⟩
  rw [hgen_aug, hgen_split A rfl, map_smul, map_smul, smul_apply, smul_apply, WithLp.ofLp_smul,
    Pi.smul_apply, Matrix.ofLp_toEuclideanCLM, exp_smul_augmentedMatrix]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, smul_eq_mul]
  cases b
  · simp only [Matrix.of_apply, zero_mul, Finset.sum_const_zero, zero_add, ite_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, augmentedVec_ofLp_false]
    rw [← mul_assoc, ← Complex.exp_add]
    have harg : β + α * (spectralOpNorm A : ℂ) = -(2 * (Real.pi : ℂ) * Complex.I) := by
      simp only [α, β]
      push_cast
      field_simp [hAnorm_ne, hLc]
      ring
    rw [harg, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, one_mul]
  · simp [Matrix.mulVec, dotProduct]

/-- General exact-circuit probability lower bound for any block-diagonal unitary `Ũ` that acts as
identity on the `false` block and as a Hermitian-diagonalized unitary `U` on the `true` block,
paired with any diagonal damping operator `G = diagonal g` satisfying `g 0 = 1`. -/
private theorem exactSuccessProb_augmented_ge_of_block {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (U : Matrix.unitaryGroup ι ℂ) (φ : ι → ℝ)
    (hU_eig : ∀ i : ι, Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix ι ι ℂ) (hA.eigenvectorBasis i) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (φ i : ℂ)) • hA.eigenvectorBasis i)
    (U_aug : Matrix.unitaryGroup (Bool × ι) ℂ)
    (hblock : ∀ y x : EuclideanSpace ℂ ι,
      Matrix.toEuclideanCLM (𝕜 := ℂ) (U_aug : Matrix _ _ ℂ) (augmentedVec y x) =
        augmentedVec y (Matrix.toEuclideanCLM (𝕜 := ℂ) (U : Matrix ι ι ℂ) x))
    {l : ℕ} (g : ZMod (2 ^ l) → ℂ) (hg0 : g 0 = 1)
    (y₀ x₀ : EuclideanSpace ℂ ι) :
    ‖y₀‖ ^ 2 / (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) ≤
      ‖dampedPhaseWork U_aug (Matrix.diagonal g) (normalizedState (augmentedVec y₀ x₀))‖ ^ 2 := by
  set w := augmentedVec y₀ x₀
  set w_y := augmentedVec y₀ (0 : EuclideanSpace ℂ ι)
  set w_x := augmentedVec (0 : EuclideanSpace ℂ ι) x₀
  have hw_split : w = w_y + w_x := by
    apply PiLp.ext
    rintro ⟨b, i⟩
    cases b <;> simp [w, w_y, w_x]
  have hU_wy : Matrix.toEuclideanCLM (𝕜 := ℂ) (U_aug : Matrix _ _ ℂ) w_y =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((0 : ℝ) : ℂ)) • w_y := by
    simpa [w_y] using hblock y₀ 0
  have hqpe_wy : Matrix.toEuclideanCLM (𝕜 := ℂ) (qpeUnitary U_aug l).1
      (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l))) w_y) =
      Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l))) w_y := by
    rw [qpeUnitary_apply_eigenstate U_aug l hU_wy,
      qpePhaseState_exact (d := (0 : ZMod (2 ^ l))) ⟨0, by simp⟩]
  have hdamp_wy : dampedPhaseWork U_aug (Matrix.diagonal g) w_y =
      Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l))) w_y := by
    rw [dampedPhaseWork_eq, hqpe_wy, diagonal_kronecker_one_prodState]
    congr 1
    apply PiLp.ext
    intro j
    simp only [Cslib.Quantum.ket_apply]
    by_cases hj : j = 0
    · subst hj; simp [hg0]
    · simp [hj]
  -- Expand `w_x` in the `hA.eigenvectorBasis` embedded on the `true` block.
  have hwx_eq : w_x = ∑ i : ι, eigenCoeff hA x₀ i •
      augmentedVec (0 : EuclideanSpace ℂ ι) (hA.eigenvectorBasis i) := by
    have hx₀ : x₀ = ∑ i : ι, eigenCoeff hA x₀ i • hA.eigenvectorBasis i := by
      simpa [eigenCoeff_eq_repr] using (hA.eigenvectorBasis.sum_repr x₀).symm
    apply PiLp.ext
    rintro ⟨b, a⟩
    cases b
    · simp [w_x, WithLp.ofLp_sum, WithLp.ofLp_smul]
    · conv_lhs => rw [show w_x.ofLp (true, a) = x₀.ofLp a by simp [w_x], hx₀]
      simp [WithLp.ofLp_sum, WithLp.ofLp_smul]
  have hU_aug_eig : ∀ i : ι,
      Matrix.toEuclideanCLM (𝕜 := ℂ) (U_aug : Matrix _ _ ℂ)
          (augmentedVec (0 : EuclideanSpace ℂ ι) (hA.eigenvectorBasis i)) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (φ i : ℂ)) •
          augmentedVec (0 : EuclideanSpace ℂ ι) (hA.eigenvectorBasis i) := by
    intro i
    rw [hblock 0 (hA.eigenvectorBasis i), hU_eig i]
    apply PiLp.ext
    rintro ⟨b, a⟩
    cases b <;> simp
  have hdamp_wx : dampedPhaseWork U_aug (Matrix.diagonal g) w_x =
      ∑ i : ι, eigenCoeff hA x₀ i •
        Cslib.Quantum.prodState
          (WithLp.toLp 2 fun j : ZMod (2 ^ l) ↦ g j * qpeAmp (2 ^ l) (φ i) j)
          (augmentedVec (0 : EuclideanSpace ℂ ι) (hA.eigenvectorBasis i)) := by
    rw [dampedPhaseWork_eq, hwx_eq, prodState_sum_right, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, map_smul, qpeUnitary_apply_eigenstate U_aug l (hU_aug_eig i),
      diagonal_kronecker_one_prodState]
    simp only [qpePhaseState_ofLp]
  have hwx_false : ∀ (j : ZMod (2 ^ l)) (i : ι),
      (dampedPhaseWork U_aug (Matrix.diagonal g) w_x).ofLp (j, (false, i)) = 0 := by
    intro j i
    rw [hdamp_wx, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [Cslib.Quantum.prodState_apply]
  -- Now bound `‖dampedPhaseWork U_aug (diagonal g) (normalizedState w)‖²` from below by the
  -- `(0, false, i)` coordinates alone.
  have hdamp_lin : dampedPhaseWork U_aug (Matrix.diagonal g) (normalizedState w) =
      ((‖w‖ : ℂ)⁻¹) • (dampedPhaseWork U_aug (Matrix.diagonal g) w_y +
        dampedPhaseWork U_aug (Matrix.diagonal g) w_x) := by
    rw [dampedPhaseWork_eq, dampedPhaseWork_eq, dampedPhaseWork_eq, normalizedState_eq]
    have hprod_smul : Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l)))
        (((‖w‖ : ℂ)⁻¹) • w) =
        ((‖w‖ : ℂ)⁻¹) • (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l))) w_y +
          Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l))) w_x) := by
      rw [hw_split]
      apply PiLp.ext
      rintro ⟨j, p⟩
      by_cases hj : j = 0 <;> simp [Cslib.Quantum.prodState_apply, hj, mul_add]
    rw [hprod_smul, map_smul, map_add, map_smul, map_add]
  have hnorm_sum_ge : ‖y₀‖ ^ 2 ≤
      ‖dampedPhaseWork U_aug (Matrix.diagonal g) w_y +
        dampedPhaseWork U_aug (Matrix.diagonal g) w_x‖ ^ 2 := by
    set S : EuclideanSpace ℂ (ZMod (2 ^ l) × (Bool × ι)) :=
      dampedPhaseWork U_aug (Matrix.diagonal g) w_y +
        dampedPhaseWork U_aug (Matrix.diagonal g) w_x
    have h1 : ‖y₀‖ ^ 2 = ∑ i : ι, ‖S.ofLp ((0 : ZMod (2 ^ l)), (false, i))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [S, WithLp.ofLp_add, Pi.add_apply, hwx_false 0 i, add_zero, hdamp_wy,
        Cslib.Quantum.prodState_apply, Cslib.Quantum.ket_apply, ↓reduceIte, one_mul, w_y,
        augmentedVec_ofLp_false]
    have h2 : ∑ i : ι, ‖S.ofLp ((0 : ZMod (2 ^ l)), (false, i))‖ ^ 2 ≤
        ∑ p : Bool × ι, ‖S.ofLp ((0 : ZMod (2 ^ l)), p)‖ ^ 2 := by
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
        sq_nonneg ‖S.ofLp ((0 : ZMod (2 ^ l)), (true, i))‖]
    have h3 : ∑ p : Bool × ι, ‖S.ofLp ((0 : ZMod (2 ^ l)), p)‖ ^ 2 ≤
        ∑ j : ZMod (2 ^ l), ∑ p : Bool × ι, ‖S.ofLp (j, p)‖ ^ 2 :=
      Finset.single_le_sum (f := fun j : ZMod (2 ^ l) ↦ ∑ p : Bool × ι, ‖S.ofLp (j, p)‖ ^ 2)
        (fun j _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : ZMod (2 ^ l)))
    have h4 : ∑ j : ZMod (2 ^ l), ∑ p : Bool × ι, ‖S.ofLp (j, p)‖ ^ 2 = ‖S‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    linarith
  rw [hdamp_lin, norm_smul, mul_pow, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg w), inv_pow, norm_sq_augmentedVec,
    add_comm (‖x₀‖ ^ 2) (‖y₀‖ ^ 2), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hnorm_sum_ge (by positivity)

/-- **Section 4 exact full-circuit lower bound (positive-definite formulation):**
for the *unapproximated* QPE + `sim`-AD + inverse-QPE circuit on `(Ã, (y₀, x₀))`, the exact
success probability satisfies `p_S ≥ ‖y₀‖² / (‖x₀‖² + ‖y₀‖²)` uniformly for all `t ≥ 0` and all
phase-register sizes `l`. -/
theorem exactSuccessProb_augmented_posDef_ge {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hAne : A ≠ 0)
    (y₀ x₀ : EuclideanSpace ℂ ι) {t : ℝ} (ht : 0 ≤ t) (l : ℕ) :
    let U : Matrix.unitaryGroup (Bool × ι) ℂ :=
      ⟨posDefUnitary (augmentedMatrix A),
        posDefUnitary_mem_unitaryGroup (augmentedMatrix_isHermitian hA)⟩
    let θ : Fin l → ℝ := fun k ↦ adAngle (spectralOpNorm (augmentedMatrix A)) t l k.val
    let init : EuclideanSpace ℂ ((Fin l → Bool) × (ZMod (2 ^ l) × (Bool × ι))) :=
      Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin l ↦ false))
        (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l)))
          (normalizedState (augmentedVec y₀ x₀)))
    ‖y₀‖ ^ 2 / (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) ≤
      ‖Cslib.Quantum.condState (fun _ : Fin l ↦ false)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (fullCircuitUnitary U θ).1 init)‖ ^ 2 := by
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  set U_A : Matrix.unitaryGroup ι ℂ := ⟨posDefUnitary A, posDefUnitary_mem_unitaryGroup hA⟩
  set U : Matrix.unitaryGroup (Bool × ι) ℂ :=
    ⟨posDefUnitary (augmentedMatrix A),
      posDefUnitary_mem_unitaryGroup (augmentedMatrix_isHermitian hA)⟩
  set θ : Fin l → ℝ := fun k ↦ adAngle (spectralOpNorm (augmentedMatrix A)) t l k.val
  have hG : ∀ x y : Fin l → Bool,
      tensorKrausE0 θ x y =
        dampingOp (spectralOpNorm (augmentedMatrix A)) t l
          (bitsEquivZMod l x) (bitsEquivZMod l y) :=
    fun x y ↦ tensorKrausE0_eq_dampingOp (spectralOpNorm_nonneg _) ht l x y
  dsimp only
  rw [fullCircuitUnitary_successProb_eq U θ (dampingOp (spectralOpNorm (augmentedMatrix A)) t l) hG,
    dampingOp_eq_diagonal]
  exact exactSuccessProb_augmented_ge_of_block hA U_A (posDefPhase hA)
    (posDefUnitary_toEuclideanCLM_eigenvectorBasis hA) U
    (posDefUnitary_augmentedMatrix_apply A hAne) _ (by simp) y₀ x₀

/-- **Section 4 exact full-circuit `1/2` lower bound (positive-definite formulation, line 303):**
if `‖y₀‖ ≥ ‖x₀‖` and `x₀ ≠ 0`, then `p_S ≥ 1/2` for the unapproximated circuit for all `t ≥ 0`
and all `l : ℕ`. -/
theorem exactSuccessProb_augmented_posDef_ge_half {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hAne : A ≠ 0) {y₀ x₀ : EuclideanSpace ℂ ι} (hx₀ : x₀ ≠ 0) (hyx : ‖x₀‖ ≤ ‖y₀‖)
    {t : ℝ} (ht : 0 ≤ t) (l : ℕ) :
    let U : Matrix.unitaryGroup (Bool × ι) ℂ :=
      ⟨posDefUnitary (augmentedMatrix A),
        posDefUnitary_mem_unitaryGroup (augmentedMatrix_isHermitian hA)⟩
    let θ : Fin l → ℝ := fun k ↦ adAngle (spectralOpNorm (augmentedMatrix A)) t l k.val
    let init : EuclideanSpace ℂ ((Fin l → Bool) × (ZMod (2 ^ l) × (Bool × ι))) :=
      Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin l ↦ false))
        (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l)))
          (normalizedState (augmentedVec y₀ x₀)))
    (1 / 2 : ℝ) ≤
      ‖Cslib.Quantum.condState (fun _ : Fin l ↦ false)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (fullCircuitUnitary U θ).1 init)‖ ^ 2 :=
  le_trans (half_le_norm_sq_ratio hx₀ hyx) (exactSuccessProb_augmented_posDef_ge hA hAne y₀ x₀ ht l)

/-- **Section 4 + Appendix B exact full-circuit lower bound (generalized Hermitian formulation):**
for any nonzero Hermitian matrix `A`, `l ≥ 1`, and `t ≥ 0`, the exact success probability of the
generalized circuit on `(Ã, (y₀, x₀))` satisfies `p_S ≥ ‖y₀‖² / (‖x₀‖² + ‖y₀‖²)` (hence `≥ 1/2`
whenever `‖y₀‖ ≥ ‖x₀‖`). -/
theorem exactSuccessProb_augmented_gen_ge {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hAne : A ≠ 0)
    (y₀ x₀ : EuclideanSpace ℂ ι) {t : ℝ} (ht : 0 ≤ t)
    {l : ℕ} (hl : 1 ≤ l) :
    let U : Matrix.unitaryGroup (Bool × ι) ℂ :=
      ⟨genUnitary (augmentedMatrix A) (2 ^ l),
        genUnitary_mem_unitaryGroup (augmentedMatrix_isHermitian hA) (2 ^ l)⟩
    let θ : Fin l → ℝ := fun k ↦ genADAngle (spectralOpNorm (augmentedMatrix A)) t l k.val
    let init : EuclideanSpace ℂ ((Fin l → Bool) × (ZMod (2 ^ l) × (Bool × ι))) :=
      Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin l ↦ false))
        (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l)))
          (normalizedState (augmentedVec y₀ x₀)))
    ‖y₀‖ ^ 2 / (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) ≤
      ‖Cslib.Quantum.condState (fun _ : Fin l ↦ false)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (fullCircuitUnitary U θ).1 init)‖ ^ 2 := by
  have : NeZero (2 ^ l) := ⟨by positivity⟩
  set U_A : Matrix.unitaryGroup ι ℂ :=
    ⟨genUnitary A (2 ^ l), genUnitary_mem_unitaryGroup hA (2 ^ l)⟩
  set U : Matrix.unitaryGroup (Bool × ι) ℂ :=
    ⟨genUnitary (augmentedMatrix A) (2 ^ l),
      genUnitary_mem_unitaryGroup (augmentedMatrix_isHermitian hA) (2 ^ l)⟩
  set θ : Fin l → ℝ := fun k ↦ genADAngle (spectralOpNorm (augmentedMatrix A)) t l k.val
  have hG : ∀ x y : Fin l → Bool,
      tensorKrausE0 θ x y =
        genDampingOp (spectralOpNorm (augmentedMatrix A)) t l
          (bitsEquivZMod l x) (bitsEquivZMod l y) :=
    fun x y ↦ tensorKrausE0_eq_genDampingOp (spectralOpNorm_nonneg _) ht hl x y
  dsimp only
  rw [fullCircuitUnitary_successProb_eq U θ
      (genDampingOp (spectralOpNorm (augmentedMatrix A)) t l) hG,
    genDampingOp_eq_diagonal]
  exact exactSuccessProb_augmented_ge_of_block hA U_A (genPhase hA (2 ^ l))
    (genUnitary_toEuclideanCLM_eigenvectorBasis hA Nat.one_le_two_pow) U
    (genUnitary_augmentedMatrix_apply A hAne Nat.one_le_two_pow) _ (by simp) y₀ x₀

/-- **Section 4 + Appendix B exact full-circuit `1/2` lower bound (generalized Hermitian):**
if `‖y₀‖ ≥ ‖x₀‖` and `x₀ ≠ 0`, then `p_S ≥ 1/2` for the unapproximated generalized circuit for all
`t ≥ 0` and all `l ≥ 1`. -/
theorem exactSuccessProb_augmented_gen_ge_half {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (hAne : A ≠ 0) {y₀ x₀ : EuclideanSpace ℂ ι} (hx₀ : x₀ ≠ 0) (hyx : ‖x₀‖ ≤ ‖y₀‖)
    {t : ℝ} (ht : 0 ≤ t) {l : ℕ} (hl : 1 ≤ l) :
    let U : Matrix.unitaryGroup (Bool × ι) ℂ :=
      ⟨genUnitary (augmentedMatrix A) (2 ^ l),
        genUnitary_mem_unitaryGroup (augmentedMatrix_isHermitian hA) (2 ^ l)⟩
    let θ : Fin l → ℝ := fun k ↦ genADAngle (spectralOpNorm (augmentedMatrix A)) t l k.val
    let init : EuclideanSpace ℂ ((Fin l → Bool) × (ZMod (2 ^ l) × (Bool × ι))) :=
      Cslib.Quantum.prodState (Cslib.Quantum.ket (fun _ : Fin l ↦ false))
        (Cslib.Quantum.prodState (Cslib.Quantum.ket (0 : ZMod (2 ^ l)))
          (normalizedState (augmentedVec y₀ x₀)))
    (1 / 2 : ℝ) ≤
      ‖Cslib.Quantum.condState (fun _ : Fin l ↦ false)
        (Matrix.toEuclideanCLM (𝕜 := ℂ) (fullCircuitUnitary U θ).1 init)‖ ^ 2 :=
  le_trans (half_le_norm_sq_ratio hx₀ hyx) (exactSuccessProb_augmented_gen_ge hA hAne y₀ x₀ ht hl)

/-- **Section 4 observable preservation (line 303):** if the auxiliary initial vector `y₀` has zero
sum (`∑_i (y₀)_i = 0`), then the sum of entries of the augmented solution equals the sum of entries
of `x(t)` for every `t : ℝ`. -/
theorem augmented_sum_eq_of_zero_sum (A : Matrix ι ι ℂ) {y₀ : EuclideanSpace ℂ ι}
    (hy₀ : ∑ i : ι, y₀.ofLp i = 0) (x₀ : EuclideanSpace ℂ ι) (t : ℝ) :
    ∑ p : Bool × ι, (exactSolution (augmentedMatrix A) (augmentedVec y₀ x₀) t).ofLp p =
      ∑ i : ι, (exactSolution A x₀ t).ofLp i := by
  rw [exactSolution_augmentedMatrix, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [augmentedVec_ofLp_true, augmentedVec_ofLp_false, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, ← Finset.mul_sum, hy₀, mul_zero, add_zero]

end Papers.arxiv_2111_05646

end
