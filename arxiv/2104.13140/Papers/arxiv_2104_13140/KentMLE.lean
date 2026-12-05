module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanti V. Mardia, Stuart Barber, Philippa M.
   Burdett, John T. Kent, Thomas Hamelryck, "Mixture models for spherical data with applications
   to protein bioinformatics", arXiv:2104.13140, https://arxiv.org/abs/2104.13140. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_13140.EulerRotations
public import Papers.arxiv_2104_13140.KentNormalizingConstant

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Kent Log-Likelihood, Sufficient Statistics, Moment Orientation, and Score Derivatives

Formalization of the Kent log-likelihood function (Eq. (8)), reduction to the sample
mean vector `x̄` and sample second moment matrix `S`, existence and optimality of Kent's
moment-based orientation matrix `Γ̂`, and analytic partial derivatives of the log-likelihood with
respect to `(κ, β, φ, η, ω)` from Mardia, Barber, Burdett, Kent, and Hamelryck (*Mixture models
for spherical data with applications to protein bioinformatics*, `arXiv:2104.13140`, §2.3).

## Main declarations

* `Papers.arxiv_2104_13140.sampleMean`, `Papers.arxiv_2104_13140.sampleSecondMoment`:
  sample mean vector `x̄` and symmetric positive semidefinite second moment matrix `S` with unit
  trace on unit-sphere samples (`trace_sampleSecondMoment_eq_one`, `norm_sampleMean_le_one`).
* `Papers.arxiv_2104_13140.kentLogLik`, `Papers.arxiv_2104_13140.kentLogLik_eq_sufficient`:
  the `n`-sample Kent log-likelihood `ℓ(Ψ; x)` and its exact sufficient-statistic identity in
  terms of `x̄` and `S` (Eq. (8)).
* `Papers.arxiv_2104_13140.IsKentMomentOrientation`,
  `Papers.arxiv_2104_13140.exists_isKentMomentOrientation`,
  `Papers.arxiv_2104_13140.kentLogLik_le_of_isKentMomentOrientation_isotropic`,
  `Papers.arxiv_2104_13140.quadForm_diff_le_of_isKentMomentOrientation`: Kent's (1982)
  moment-based orientation estimator `Γ̂ ∈ SO(3)` aligning `γ_{(3)}` with `x̄` and diagonalizing
  the tangential `2 × 2` block of `S`.
* `Papers.arxiv_2104_13140.hasDerivAt_kentLogLik_kappa`,
  `Papers.arxiv_2104_13140.hasDerivAt_kentLogLik_beta`,
  `Papers.arxiv_2104_13140.hasDerivAt_kentLogLik_phi`,
  `Papers.arxiv_2104_13140.hasDerivAt_kentLogLik_eta`,
  `Papers.arxiv_2104_13140.hasDerivAt_kentLogLik_omega`: exact analytic score derivatives of
  `ℓ(κ, β, φ, η, ω; x)` with respect to concentration and Euler orientation parameters.

## Source correspondence

* `d23-for-arxiv.tex`, §2.3 (Eq. (8), lines 373–445): `sampleMean`, `sampleSecondMoment`,
  `kentLogLik`, `kentLogLik_eq_sufficient`, `IsKentMomentOrientation`,
  `exists_isKentMomentOrientation`, `hasDerivAt_kentLogLik_kappa`, `hasDerivAt_kentLogLik_beta`,
  `hasDerivAt_kentLogLik_phi`, `hasDerivAt_kentLogLik_eta`, `hasDerivAt_kentLogLik_omega`.
-/

@[expose] public section

open Matrix
open scoped BigOperators InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2104_13140

/-! ### 1. Sample Mean Vector and Sample Second Moment Matrix (`§2.3`) -/

/-- Sample mean vector `x̄ = (1 / n) ∑_{j=1}^n x_j` in `ℝ³`. -/
noncomputable def sampleMean {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  ((n : ℝ)⁻¹) • ∑ j : Fin n, x j

/-- Definitional unfolding of `sampleMean`. -/
theorem sampleMean_def {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    sampleMean x = ((n : ℝ)⁻¹) • ∑ j : Fin n, x j := rfl

/-- Sample second moment matrix `S = (1 / n) ∑_{j=1}^n x_j x_j^T`. -/
noncomputable def sampleSecondMoment {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  ((n : ℝ)⁻¹) • ∑ j : Fin n, Matrix.vecMulVec (x j).ofLp (x j).ofLp

/-- Definitional unfolding of `sampleSecondMoment`. -/
theorem sampleSecondMoment_def {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    sampleSecondMoment x = ((n : ℝ)⁻¹) • ∑ j : Fin n, Matrix.vecMulVec (x j).ofLp (x j).ofLp :=
  rfl

/-- `sampleSecondMoment x` is a symmetric `3 × 3` matrix. -/
@[simp, grind =]
theorem transpose_sampleSecondMoment {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    (sampleSecondMoment x)ᵀ = sampleSecondMoment x := by
  ext i k
  simp only [sampleSecondMoment_def, Matrix.transpose_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.vecMulVec_apply, mul_comm]

/-- Quadratic form `vᵀ S v = (1 / n) ∑_{j=1}^n (vᵀ x_j)²`. -/
theorem dotProduct_mulVec_sampleSecondMoment {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (v : Fin 3 → ℝ) :
    v ⬝ᵥ (sampleSecondMoment x *ᵥ v) =
      (n : ℝ)⁻¹ * ∑ j : Fin n, (v ⬝ᵥ (x j).ofLp) ^ 2 := by
  simp only [sampleSecondMoment_def, Matrix.smul_mulVec, Matrix.sum_mulVec,
    dotProduct_smul, dotProduct_sum, smul_eq_mul]
  refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Fin.sum_univ_three]
  ring

/-- `sampleSecondMoment x` is positive semidefinite: `0 ≤ vᵀ S v` for all `v : Fin 3 → ℝ`. -/
theorem dotProduct_mulVec_sampleSecondMoment_nonneg {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (v : Fin 3 → ℝ) :
    0 ≤ v ⬝ᵥ (sampleSecondMoment x *ᵥ v) := by
  rw [dotProduct_mulVec_sampleSecondMoment]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)

/-- For `n ≥ 1` unit vectors on `S²`, `trace(S) = 1`. -/
theorem trace_sampleSecondMoment_eq_one {n : ℕ} [NeZero n]
    {x : Fin n → EuclideanSpace ℝ (Fin 3)} (hx : ∀ j, ‖x j‖ = 1) :
    (sampleSecondMoment x).trace = 1 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [sampleSecondMoment_def, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  have hterm : ∀ j : Fin n, (Matrix.vecMulVec (x j).ofLp (x j).ofLp).trace = 1 := fun j ↦ by
    rw [Matrix.trace_vecMulVec]
    have hsq : ⟪x j, x j⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx j, one_pow]
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at hsq
    exact hsq
  simp [hterm, inv_mul_cancel₀ hn]

/-- For unit vectors on `S²`, the sample mean has Euclidean norm at most `1`. -/
theorem norm_sampleMean_le_one {n : ℕ} {x : Fin n → EuclideanSpace ℝ (Fin 3)}
    (hx : ∀ j, ‖x j‖ = 1) :
    ‖sampleMean x‖ ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sampleMean_def]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [sampleMean_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
  calc (n : ℝ)⁻¹ * ‖∑ j : Fin n, x j‖
      ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, ‖x j‖ := by gcongr; exact norm_sum_le _ _
    _ = (n : ℝ)⁻¹ * (n : ℝ) := by simp [hx]
    _ = 1 := inv_mul_cancel₀ hn_pos.ne'

/-! ### 2. Kent Log-Likelihood and Sufficient-Statistic Reduction (Eq. (8)) -/

/-- Exact `n`-sample log-likelihood `ℓ(κ, β, Γ; x)` of the Kent distribution (Eq. (8)). -/
noncomputable def kentLogLik {n : ℕ} (κ β : ℝ) (Γ : Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ j : Fin n, (κ * (Γ.col 2 ⬝ᵥ (x j).ofLp) +
    β * ((Γ.col 0 ⬝ᵥ (x j).ofLp) ^ 2 - (Γ.col 1 ⬝ᵥ (x j).ofLp) ^ 2) -
    Real.log (kentNormConst κ β))

/-- Definitional unfolding of `kentLogLik`. -/
theorem kentLogLik_def {n : ℕ} (κ β : ℝ) (Γ : Matrix (Fin 3) (Fin 3) ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    kentLogLik κ β Γ x =
      ∑ j : Fin n, (κ * (Γ.col 2 ⬝ᵥ (x j).ofLp) +
        β * ((Γ.col 0 ⬝ᵥ (x j).ofLp) ^ 2 - (Γ.col 1 ⬝ᵥ (x j).ofLp) ^ 2) -
        Real.log (kentNormConst κ β)) := rfl

/-- **Sufficient-statistic reduction (Eq. (8))**: for `n ≥ 1`, `ℓ(κ, β, Γ; x)` depends
on the data exclusively through `(x̄, S)`:
`ℓ = n κ γ_{(3)}ᵀ x̄ + n β (γ_{(1)}ᵀ S γ_{(1)} - γ_{(2)}ᵀ S γ_{(2)}) - n log c(κ, β)`. -/
theorem kentLogLik_eq_sufficient {n : ℕ} [NeZero n] (κ β : ℝ)
    (Γ : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    kentLogLik κ β Γ x =
      (n : ℝ) * κ * (Γ.col 2 ⬝ᵥ (sampleMean x).ofLp) +
        (n : ℝ) * β * ((Γ.col 0 ⬝ᵥ (sampleSecondMoment x *ᵥ Γ.col 0)) -
          (Γ.col 1 ⬝ᵥ (sampleSecondMoment x *ᵥ Γ.col 1))) -
        (n : ℝ) * Real.log (kentNormConst κ β) := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  rw [kentLogLik_def, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_sub_distrib, dotProduct_mulVec_sampleSecondMoment,
    dotProduct_mulVec_sampleSecondMoment]
  have hmean : Γ.col 2 ⬝ᵥ (sampleMean x).ofLp = (n : ℝ)⁻¹ * ∑ j : Fin n, Γ.col 2 ⬝ᵥ (x j).ofLp := by
    rw [sampleMean_def, WithLp.ofLp_smul, dotProduct_smul, smul_eq_mul]
    have hsum : (∑ j : Fin n, x j).ofLp = ∑ j : Fin n, (x j).ofLp := by
      ext i; simp
    rw [hsum, dotProduct_sum]
  rw [hmean]
  field_simp [hn]

/-! ### 3. Kent's (1982) Moment-Based Orientation Estimator (`§2.3`, item (a)) -/

/-- Kent's (1982) moment-based orientation condition (`§2.3`, item (a)): `Γ ∈ SO(3)` aligns its
third column with the sample mean (`Γᵀ x̄ = [0, 0, ‖x̄‖]ᵀ`), zeros the `(0, 1)` entry of
`Γᵀ S Γ`, and orders the diagonal entries `(Γᵀ S Γ)_{11} ≤ (Γᵀ S Γ)_{00}`. -/
def IsKentMomentOrientation {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 3))
    (Γ : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  Γ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
    Γᵀ *ᵥ (sampleMean x).ofLp = ![0, 0, ‖sampleMean x‖] ∧
    (Γᵀ * sampleSecondMoment x * Γ) 0 1 = 0 ∧
    (Γᵀ * sampleSecondMoment x * Γ) 1 1 ≤ (Γᵀ * sampleSecondMoment x * Γ) 0 0

private lemma exists_unit_ortho_to_unit {w : Fin 3 → ℝ} (hw : w ⬝ᵥ w = 1) :
    ∃ u : Fin 3 → ℝ, u ⬝ᵥ u = 1 ∧ w ⬝ᵥ u = 0 := by
  have hsum : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hw
  by_cases h0 : w 0 ^ 2 + w 1 ^ 2 = 0
  · refine ⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three], ?_⟩
    have hw0 : w 0 = 0 := by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]
    simp [dotProduct, Fin.sum_univ_three, hw0]
  · set r : ℝ := Real.sqrt (w 0 ^ 2 + w 1 ^ 2)
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm h0))
    have hr_sq : r ^ 2 = w 0 ^ 2 + w 1 ^ 2 := Real.sq_sqrt (by positivity)
    refine ⟨![-w 1 / r, w 0 / r, 0], ?_, ?_⟩
    · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_zero, add_zero]
      field_simp [hr_pos.ne']
      linarith [hr_sq]
    · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, mul_zero, add_zero]
      field_simp [hr_pos.ne']
      ring

private lemma ofFrame_mul_rotZ_mem_SO3 {u v : Fin 3 → ℝ}
    (huv : TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame u v ∈
      Matrix.specialOrthogonalGroup (Fin 3) ℝ) (θ : ℝ) :
    TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame u v * rotZ θ ∈
      Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  Submonoid.mul_mem _ huv (rotZ_mem_specialOrthogonalGroup θ)

private lemma rot2d_offDiag (S : Matrix (Fin 3) (Fin 3) ℝ) (u₀ u₁ : Fin 3 → ℝ)
    (hb : u₁ ⬝ᵥ (S *ᵥ u₀) = u₀ ⬝ᵥ (S *ᵥ u₁)) (θ : ℝ) :
    (Real.cos θ • u₀ + Real.sin θ • u₁) ⬝ᵥ (S *ᵥ ((-Real.sin θ) • u₀ + Real.cos θ • u₁)) =
      (u₀ ⬝ᵥ (S *ᵥ u₁)) * Real.cos (2 * θ) +
        ((u₁ ⬝ᵥ (S *ᵥ u₁) - u₀ ⬝ᵥ (S *ᵥ u₀)) / 2) * Real.sin (2 * θ) := by
  simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_three, Real.cos_two_mul', Real.sin_two_mul] at hb ⊢
  linear_combination (-Real.sin θ ^ 2) * hb

private lemma rot2d_quadForm (S : Matrix (Fin 3) (Fin 3) ℝ) (u₀ u₁ : Fin 3 → ℝ)
    (hb : u₁ ⬝ᵥ (S *ᵥ u₀) = u₀ ⬝ᵥ (S *ᵥ u₁)) (θ : ℝ) :
    ((Real.cos θ • u₀ + Real.sin θ • u₁) ⬝ᵥ (S *ᵥ (Real.cos θ • u₀ + Real.sin θ • u₁)) -
      ((-Real.sin θ) • u₀ + Real.cos θ • u₁) ⬝ᵥ
        (S *ᵥ ((-Real.sin θ) • u₀ + Real.cos θ • u₁))) =
      (u₀ ⬝ᵥ (S *ᵥ u₀) - u₁ ⬝ᵥ (S *ᵥ u₁)) * Real.cos (2 * θ) +
        (2 * (u₀ ⬝ᵥ (S *ᵥ u₁))) * Real.sin (2 * θ) := by
  simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_three, Real.cos_two_mul', Real.sin_two_mul] at hb ⊢
  linear_combination (2 * Real.sin θ * Real.cos θ) * hb

/-- **Existence of Kent's moment-based orientation estimator**: for every sample `x` on `S²`,
there exists an orientation matrix `Γ̂ ∈ SO(3)` satisfying `IsKentMomentOrientation x Γ̂`. -/
theorem exists_isKentMomentOrientation {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    ∃ Γ : Matrix (Fin 3) (Fin 3) ℝ, IsKentMomentOrientation x Γ := by
  let m : EuclideanSpace ℝ (Fin 3) := sampleMean x
  have he₂ : ∃ e₂ : Fin 3 → ℝ, e₂ ⬝ᵥ e₂ = 1 ∧ e₂ ⬝ᵥ m.ofLp = ‖m‖ ∧
      ∀ v : Fin 3 → ℝ, e₂ ⬝ᵥ v = 0 → v ⬝ᵥ m.ofLp = 0 := by
    by_cases hm : m = 0
    · refine ⟨![0, 0, 1], by simp [dotProduct, Fin.sum_univ_three], ?_, fun v _ ↦ by simp [hm]⟩
      simp [hm, dotProduct]
    · have hmn : ‖m‖ ≠ 0 := norm_ne_zero_iff.mpr hm
      refine ⟨‖m‖⁻¹ • m.ofLp, ?_, ?_, fun v hv ↦ ?_⟩
      · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        have hdot : m.ofLp ⬝ᵥ m.ofLp = ‖m‖ ^ 2 := by
          have h := real_inner_self_eq_norm_sq m
          rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
        rw [hdot]; field_simp [hmn]
      · rw [smul_dotProduct, smul_eq_mul]
        have hdot : m.ofLp ⬝ᵥ m.ofLp = ‖m‖ ^ 2 := by
          have h := real_inner_self_eq_norm_sq m
          rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
        rw [hdot]; field_simp [hmn]
      · rw [smul_dotProduct, smul_eq_mul, mul_eq_zero, inv_eq_zero] at hv
        have hd0 : m.ofLp ⬝ᵥ v = 0 := hv.resolve_left hmn
        rwa [dotProduct_comm]
  obtain ⟨e₂, he₂_unit, he₂_m, he₂_perp⟩ := he₂
  obtain ⟨u₀, hu₀_unit, he₂u₀⟩ := exists_unit_ortho_to_unit he₂_unit
  let u₁ : Fin 3 → ℝ := e₂ ⨯₃ u₀
  have hu₁_unit : u₁ ⬝ᵥ u₁ = 1 := by
    dsimp only [u₁]
    rw [cross_dot_cross, he₂_unit, hu₀_unit, dotProduct_comm u₀ e₂, he₂u₀]; ring
  have hu₀u₁ : u₀ ⬝ᵥ u₁ = 0 := dot_cross_self e₂ u₀
  have hu₁e₂ : u₁ ⬝ᵥ e₂ = 0 := by
    dsimp only [u₁]; rw [dotProduct_comm]; exact dot_self_cross e₂ u₀
  let Γ₀ : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame u₀ u₁
  have hΓ₀_SO : Γ₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mem_iff.mpr ⟨hu₀_unit, hu₁_unit, hu₀u₁⟩
  have hΓ₀_col2 : Γ₀.col 2 = e₂ := by
    rw [TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_two]
    ext i
    fin_cases i
    · simp [u₁, crossProduct, dotProduct, Fin.sum_univ_three] at hu₀_unit he₂u₀ ⊢
      linear_combination e₂ 0 * hu₀_unit - u₀ 0 * he₂u₀
    · simp [u₁, crossProduct, dotProduct, Fin.sum_univ_three] at hu₀_unit he₂u₀ ⊢
      linear_combination e₂ 1 * hu₀_unit - u₀ 1 * he₂u₀
    · simp [u₁, crossProduct, dotProduct, Fin.sum_univ_three] at hu₀_unit he₂u₀ ⊢
      linear_combination e₂ 2 * hu₀_unit - u₀ 2 * he₂u₀
  let S := sampleSecondMoment x
  let a : ℝ := u₀ ⬝ᵥ (S *ᵥ u₀)
  let b : ℝ := u₀ ⬝ᵥ (S *ᵥ u₁)
  let c : ℝ := u₁ ⬝ᵥ (S *ᵥ u₁)
  have hb_sym : u₁ ⬝ᵥ (S *ᵥ u₀) = b := by
    calc u₁ ⬝ᵥ (S *ᵥ u₀) = (u₁ ᵥ* S) ⬝ᵥ u₀ := Matrix.dotProduct_mulVec u₁ S u₀
      _ = (Sᵀ *ᵥ u₁) ⬝ᵥ u₀ := by rw [Matrix.mulVec_transpose]
      _ = (S *ᵥ u₁) ⬝ᵥ u₀ := by rw [transpose_sampleSecondMoment]
      _ = b := dotProduct_comm _ _
  let z : ℂ := ((a - c : ℝ) : ℂ) + ((2 * b : ℝ) : ℂ) * Complex.I
  let θ : ℝ := Complex.arg z / 2
  have h2θ : 2 * θ = Complex.arg z := by ring
  let Γ : Matrix (Fin 3) (Fin 3) ℝ := Γ₀ * rotZ θ
  have hΓ_SO : Γ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := ofFrame_mul_rotZ_mem_SO3 hΓ₀_SO θ
  have hcol0 : Γ.col 0 = Real.cos θ • u₀ + Real.sin θ • u₁ := by
    ext i
    simp only [Γ, Matrix.col_apply, Matrix.mul_apply, Fin.sum_univ_three, rotZ_apply_zero_zero,
      rotZ_apply_one_zero, rotZ_apply_two_zero, mul_zero, add_zero, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    have hc0 : Γ₀ i 0 = u₀ i :=
      congrFun (TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_zero u₀ u₁) i
    have hc1 : Γ₀ i 1 = u₁ i :=
      congrFun (TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_one u₀ u₁) i
    rw [hc0, hc1]; ring
  have hcol1 : Γ.col 1 = (-Real.sin θ) • u₀ + Real.cos θ • u₁ := by
    ext i
    simp only [Γ, Matrix.col_apply, Matrix.mul_apply, Fin.sum_univ_three, rotZ_apply_zero_one,
      rotZ_apply_one_one, rotZ_apply_two_one, mul_zero, add_zero, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    have hc0 : Γ₀ i 0 = u₀ i :=
      congrFun (TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_zero u₀ u₁) i
    have hc1 : Γ₀ i 1 = u₁ i :=
      congrFun (TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_one u₀ u₁) i
    rw [hc0, hc1]; ring
  have hcol2 : Γ.col 2 = e₂ := by
    ext i
    simp only [Γ, Matrix.col_apply, Matrix.mul_apply, Fin.sum_univ_three, rotZ_apply_zero_two,
      rotZ_apply_one_two, rotZ_apply_two_two, mul_zero, zero_add, mul_one]
    exact congrFun hΓ₀_col2 i
  refine ⟨Γ, hΓ_SO, ?_, ?_, ?_⟩
  · ext i
    have hmul : (Γᵀ *ᵥ m.ofLp) i = Γ.col i ⬝ᵥ m.ofLp := by
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.col_apply]
    rw [hmul]
    fin_cases i
    · change Γ.col 0 ⬝ᵥ m.ofLp = ![0, 0, ‖sampleMean x‖] 0
      rw [hcol0, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        he₂_perp u₀ he₂u₀, he₂_perp u₁ (by rwa [dotProduct_comm])]; simp
    · change Γ.col 1 ⬝ᵥ m.ofLp = ![0, 0, ‖sampleMean x‖] 1
      rw [hcol1, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        he₂_perp u₀ he₂u₀, he₂_perp u₁ (by rwa [dotProduct_comm])]; simp
    · change Γ.col 2 ⬝ᵥ m.ofLp = ![0, 0, ‖sampleMean x‖] 2
      rw [hcol2]; exact he₂_m
  · have hentry : (Γᵀ * S * Γ) 0 1 = Γ.col 0 ⬝ᵥ (S *ᵥ Γ.col 1) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        Matrix.col_apply, Fin.sum_univ_three]
      ring
    rw [hentry, hcol0, hcol1, rot2d_offDiag S u₀ u₁ hb_sym θ, h2θ]
    change b * Real.cos (Complex.arg z) + ((c - a) / 2) * Real.sin (Complex.arg z) = 0
    have hcos : ‖z‖ * Real.cos (Complex.arg z) = a - c := by
      simp [z]
    have hsin : ‖z‖ * Real.sin (Complex.arg z) = 2 * b := by
      simp [z]
    by_cases hzn : ‖z‖ = 0
    · have ha_eq : a = c := by rw [hzn, zero_mul] at hcos; linarith
      have hb_eq : b = 0 := by rw [hzn, zero_mul] at hsin; linarith
      simp [ha_eq, hb_eq]
    · apply mul_left_cancel₀ hzn
      rw [mul_zero, mul_add]
      have h1 : ‖z‖ * (b * Real.cos (Complex.arg z)) = b * (‖z‖ * Real.cos (Complex.arg z)) :=
        by ring
      have h2 : ‖z‖ * ((c - a) / 2 * Real.sin (Complex.arg z)) =
          (c - a) / 2 * (‖z‖ * Real.sin (Complex.arg z)) := by ring
      rw [h1, h2, hcos, hsin]; ring
  · rw [sub_nonneg.symm]
    have h00 : (Γᵀ * S * Γ) 0 0 = Γ.col 0 ⬝ᵥ (S *ᵥ Γ.col 0) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        Matrix.col_apply, Fin.sum_univ_three]
      ring
    have h11 : (Γᵀ * S * Γ) 1 1 = Γ.col 1 ⬝ᵥ (S *ᵥ Γ.col 1) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
        Matrix.col_apply, Fin.sum_univ_three]
      ring
    rw [h00, h11, hcol0, hcol1, rot2d_quadForm S u₀ u₁ hb_sym θ, h2θ]
    change 0 ≤ (a - c) * Real.cos (Complex.arg z) + (2 * b) * Real.sin (Complex.arg z)
    have hcos : ‖z‖ * Real.cos (Complex.arg z) = a - c := by
      simp [z]
    have hsin : ‖z‖ * Real.sin (Complex.arg z) = 2 * b := by
      simp [z]
    by_cases hzn : ‖z‖ = 0
    · have ha_eq : a = c := by rw [hzn, zero_mul] at hcos; linarith
      have hb_eq : b = 0 := by rw [hzn, zero_mul] at hsin; linarith
      simp [ha_eq, hb_eq]
    · have hzn_pos : 0 < ‖z‖ := lt_of_le_of_ne (norm_nonneg z) (Ne.symm hzn)
      have hmul : ‖z‖ * ((a - c) * Real.cos (Complex.arg z) + (2 * b) * Real.sin (Complex.arg z)) =
          (a - c) ^ 2 + (2 * b) ^ 2 := by
        calc ‖z‖ * ((a - c) * Real.cos (Complex.arg z) + (2 * b) * Real.sin (Complex.arg z))
            = (a - c) * (‖z‖ * Real.cos (Complex.arg z)) +
                (2 * b) * (‖z‖ * Real.sin (Complex.arg z)) := by ring
          _ = (a - c) ^ 2 + (2 * b) ^ 2 := by rw [hcos, hsin]; ring
      have hpos_prod : 0 ≤ ‖z‖ *
          ((a - c) * Real.cos (Complex.arg z) + (2 * b) * Real.sin (Complex.arg z)) := by
        rw [hmul]; positivity
      exact nonneg_of_mul_nonneg_right hpos_prod hzn_pos

/-- For `β = 0` and `0 ≤ κ`, Kent's moment orientation `Γ̂` globally maximizes
`Γ ↦ kentLogLik κ 0 Γ x` over all `Γ ∈ SO(3)`. -/
theorem kentLogLik_le_of_isKentMomentOrientation_isotropic {n : ℕ} [NeZero n]
    {x : Fin n → EuclideanSpace ℝ (Fin 3)} {Γhat Γ : Matrix (Fin 3) (Fin 3) ℝ}
    (hhat : IsKentMomentOrientation x Γhat)
    (hΓ : Γ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) {κ : ℝ} (hκ : 0 ≤ κ) :
    kentLogLik κ 0 Γ x ≤ kentLogLik κ 0 Γhat x := by
  rw [kentLogLik_eq_sufficient, kentLogLik_eq_sufficient]
  simp only [mul_zero, zero_mul, add_zero]
  have hhat2 : Γhat.col 2 ⬝ᵥ (sampleMean x).ofLp = ‖sampleMean x‖ := by
    have h2 := congrFun hhat.2.1 2
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.col_apply] using h2
  have hcol_norm : ‖WithLp.toLp 2 (Γ.col 2)‖ = 1 := by
    have horth := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp hΓ).1
    have h22 : Γ.col 2 ⬝ᵥ Γ.col 2 = 1 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.col_apply] using
        congrFun₂ horth 2 2
    have hsq : ‖WithLp.toLp 2 (Γ.col 2)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]; simpa using h22
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  have hcs : Γ.col 2 ⬝ᵥ (sampleMean x).ofLp ≤ ‖sampleMean x‖ := by
    have hle := real_inner_le_norm (WithLp.toLp 2 (Γ.col 2)) (sampleMean x)
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hcol_norm, one_mul] at hle
    rwa [dotProduct_comm] at hle
  rw [hhat2]
  have hn : (0 : ℝ) ≤ (n : ℝ) * κ := mul_nonneg (Nat.cast_nonneg n) hκ
  linarith [mul_le_mul_of_nonneg_left hcs hn]

/-- Among all orientation matrices `Γ' ∈ SO(3)` sharing the same polar axis `Γ'.col 2 = Γ̂.col 2`,
Kent's moment orientation `Γ̂` maximizes the quadratic anisotropy term
`γ_{(1)}ᵀ S γ_{(1)} - γ_{(2)}ᵀ S γ_{(2)}` (`§2.3`). -/
theorem quadForm_diff_le_of_isKentMomentOrientation {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin 3)} {Γhat Γ' : Matrix (Fin 3) (Fin 3) ℝ}
    (hhat : IsKentMomentOrientation x Γhat)
    (hΓ' : Γ' ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (haxis : Γ'.col 2 = Γhat.col 2) :
    (Γ'.col 0 ⬝ᵥ (sampleSecondMoment x *ᵥ Γ'.col 0) -
        Γ'.col 1 ⬝ᵥ (sampleSecondMoment x *ᵥ Γ'.col 1)) ≤
      (Γhat.col 0 ⬝ᵥ (sampleSecondMoment x *ᵥ Γhat.col 0) -
        Γhat.col 1 ⬝ᵥ (sampleSecondMoment x *ᵥ Γhat.col 1)) := by
  have hhat_orth := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp hhat.1).1
  let Q : Matrix (Fin 3) (Fin 3) ℝ := Γhatᵀ * Γ'
  have hQ_SO : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
    refine Submonoid.mul_mem _ ?_ hΓ'
    have hΓhat_orth : Γhat ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
      (Matrix.mem_specialOrthogonalGroup_iff.mp hhat.1).1
    have hΓhatT_orth : Γhatᵀ ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
      (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr
        (by simpa using (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp hΓhat_orth)
    exact Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨hΓhatT_orth,
        by rw [Matrix.det_transpose]; exact (Matrix.mem_specialOrthogonalGroup_iff.mp hhat.1).2⟩
  have hQ_col2 : Q.col 2 = ![0, 0, 1] := by
    ext i
    have hci : (Γhatᵀ * Γ').col 2 i = (Γhatᵀ * Γhat).col 2 i := by
      simp only [Matrix.col_apply, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show Γ' k 2 = Γ'.col 2 k from rfl, haxis]; rfl
    fin_cases i <;> simpa [Q, Matrix.col_apply, hhat_orth, Matrix.one_apply] using hci
  obtain ⟨θ, hθ⟩ := exists_rotZ_eq_of_col_two hQ_SO hQ_col2
  have hΓ'_eq : Γ' = Γhat * rotZ θ := by
    have h1 : Γhat * (Γhatᵀ * Γ') = Γ' := by
      rw [← Matrix.mul_assoc,
        (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp
          (Matrix.mem_specialOrthogonalGroup_iff.mp hhat.1).1,
        Matrix.one_mul]
    rw [← h1]; change Γhat * Q = Γhat * rotZ θ; rw [← hθ]
  let S := sampleSecondMoment x
  let a : ℝ := Γhat.col 0 ⬝ᵥ (S *ᵥ Γhat.col 0)
  let c : ℝ := Γhat.col 1 ⬝ᵥ (S *ᵥ Γhat.col 1)
  have hb0 : Γhat.col 0 ⬝ᵥ (S *ᵥ Γhat.col 1) = 0 := by
    have h01 := hhat.2.2.1
    simp only [S, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      Matrix.col_apply, Fin.sum_univ_three] at h01 ⊢
    linear_combination h01
  have hb1 : Γhat.col 1 ⬝ᵥ (S *ᵥ Γhat.col 0) = 0 := by
    calc Γhat.col 1 ⬝ᵥ (S *ᵥ Γhat.col 0)
        = (Γhat.col 1 ᵥ* S) ⬝ᵥ Γhat.col 0 := Matrix.dotProduct_mulVec _ S _
      _ = (Sᵀ *ᵥ Γhat.col 1) ⬝ᵥ Γhat.col 0 := by rw [Matrix.mulVec_transpose]
      _ = (S *ᵥ Γhat.col 1) ⬝ᵥ Γhat.col 0 := by rw [transpose_sampleSecondMoment]
      _ = Γhat.col 0 ⬝ᵥ (S *ᵥ Γhat.col 1) := dotProduct_comm _ _
      _ = 0 := hb0
  have hac : c ≤ a := by
    have hle := hhat.2.2.2
    simp only [a, c, S, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      Matrix.col_apply, Fin.sum_univ_three] at hle ⊢
    linarith
  have hcol0 : Γ'.col 0 = Real.cos θ • Γhat.col 0 + Real.sin θ • Γhat.col 1 := by
    ext i
    simp only [hΓ'_eq, Matrix.col_apply, Matrix.mul_apply, Fin.sum_univ_three, rotZ_apply_zero_zero,
      rotZ_apply_one_zero, rotZ_apply_two_zero, mul_zero, add_zero, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  have hcol1 : Γ'.col 1 = (-Real.sin θ) • Γhat.col 0 + Real.cos θ • Γhat.col 1 := by
    ext i
    simp only [hΓ'_eq, Matrix.col_apply, Matrix.mul_apply, Fin.sum_univ_three, rotZ_apply_zero_one,
      rotZ_apply_one_one, rotZ_apply_two_one, mul_zero, add_zero, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul]
    ring
  have hdiff : Γ'.col 0 ⬝ᵥ (S *ᵥ Γ'.col 0) - Γ'.col 1 ⬝ᵥ (S *ᵥ Γ'.col 1) =
      (a - c) * Real.cos (2 * θ) := by
    rw [hcol0, hcol1, rot2d_quadForm S (Γhat.col 0) (Γhat.col 1) (hb1.trans hb0.symm) θ, hb0]
    change (a - c) * Real.cos (2 * θ) + 2 * 0 * Real.sin (2 * θ) = (a - c) * Real.cos (2 * θ)
    ring
  rw [hdiff]
  exact mul_le_of_le_one_right (sub_nonneg.mpr hac) (Real.cos_le_one _)

/-! ### 4. Analytic Score Derivatives of the Kent Log-Likelihood (`§2.3`) -/

/-- Partial derivative `∂ℓ / ∂κ = n γ_{(3)}ᵀ x̄ - n ∂log c(κ, β) / ∂κ` (`§2.3`). -/
theorem hasDerivAt_kentLogLik_kappa {n : ℕ} [NeZero n] (κ β : ℝ)
    (Γ : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun κ' ↦ kentLogLik κ' β Γ x)
      ((n : ℝ) * (Γ.col 2 ⬝ᵥ (sampleMean x).ofLp) -
        (n : ℝ) * ((∑' j : ℕ, 2 * Real.pi *
          (Real.Gamma ((j : ℝ) + 1 / 2) / Real.Gamma ((j : ℝ) + 1)) * β ^ (2 * j) *
          ((κ / 2) *
            (Complex.regularizedHGFun 0 {((2 * (j : ℝ) + 5 / 2 : ℝ) : ℂ)}
              ((κ / 2) ^ 2 : ℝ)).re)) / kentNormConst κ β)) κ := by
  have hfn : (fun κ' ↦ kentLogLik κ' β Γ x) = fun κ' ↦
      (n : ℝ) * κ' * (Γ.col 2 ⬝ᵥ (sampleMean x).ofLp) +
        (n : ℝ) * β * ((Γ.col 0 ⬝ᵥ (sampleSecondMoment x *ᵥ Γ.col 0)) -
          (Γ.col 1 ⬝ᵥ (sampleSecondMoment x *ᵥ Γ.col 1))) -
        (n : ℝ) * Real.log (kentNormConst κ' β) :=
    funext fun κ' ↦ kentLogLik_eq_sufficient κ' β Γ x
  rw [hfn]
  have h1 : HasDerivAt (fun κ' : ℝ ↦ (n : ℝ) * κ' * (Γ.col 2 ⬝ᵥ (sampleMean x).ofLp))
      ((n : ℝ) * (Γ.col 2 ⬝ᵥ (sampleMean x).ofLp)) κ := by
    simpa using ((hasDerivAt_id' κ).const_mul (n : ℝ)).mul_const
      (Γ.col 2 ⬝ᵥ (sampleMean x).ofLp)
  have h2 := (hasDerivAt_log_kentNormConst_kappa κ β).const_mul (n : ℝ)
  exact (h1.add_const _).sub h2

/-- Partial derivative `∂ℓ / ∂β = n (γ_{(1)}ᵀ S γ_{(1)} - γ_{(2)}ᵀ S γ_{(2)}) - n ∂log c / ∂β`
(`§2.3`). -/
theorem hasDerivAt_kentLogLik_beta {n : ℕ} [NeZero n] (κ β : ℝ)
    (Γ : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun β' ↦ kentLogLik κ β' Γ x)
      ((n : ℝ) * ((Γ.col 0 ⬝ᵥ (sampleSecondMoment x *ᵥ Γ.col 0)) -
          (Γ.col 1 ⬝ᵥ (sampleSecondMoment x *ᵥ Γ.col 1))) -
        (n : ℝ) * ((∑' j : ℕ, 2 * Real.pi *
          (Real.Gamma ((j : ℝ) + 1 / 2) / Real.Gamma ((j : ℝ) + 1)) *
          ((2 * (j : ℝ)) * β ^ (2 * j - 1)) *
          (Complex.regularizedHGFun 0 {((2 * (j : ℝ) + 3 / 2 : ℝ) : ℂ)}
            ((κ / 2) ^ 2 : ℝ)).re) / kentNormConst κ β)) β := by
  have hfn : (fun β' ↦ kentLogLik κ β' Γ x) = fun β' ↦
      (n : ℝ) * κ * (Γ.col 2 ⬝ᵥ (sampleMean x).ofLp) +
        (n : ℝ) * β' * ((Γ.col 0 ⬝ᵥ (sampleSecondMoment x *ᵥ Γ.col 0)) -
          (Γ.col 1 ⬝ᵥ (sampleSecondMoment x *ᵥ Γ.col 1))) -
        (n : ℝ) * Real.log (kentNormConst κ β') :=
    funext fun β' ↦ kentLogLik_eq_sufficient κ β' Γ x
  rw [hfn]
  have h1 : HasDerivAt (fun β' : ℝ ↦ (n : ℝ) * β' *
      ((Γ.col 0 ⬝ᵥ (sampleSecondMoment x *ᵥ Γ.col 0)) -
        (Γ.col 1 ⬝ᵥ (sampleSecondMoment x *ᵥ Γ.col 1))))
      ((n : ℝ) * ((Γ.col 0 ⬝ᵥ (sampleSecondMoment x *ᵥ Γ.col 0)) -
        (Γ.col 1 ⬝ᵥ (sampleSecondMoment x *ᵥ Γ.col 1)))) β := by
    simpa using ((hasDerivAt_id' β).const_mul (n : ℝ)).mul_const _
  have h2 := (hasDerivAt_log_kentNormConst_beta κ β).const_mul (n : ℝ)
  exact ((h1.const_add _).sub h2)

private lemma hasDerivAt_dotProduct_const_entry {f : ℝ → Fin 3 → ℝ} {f' : Fin 3 → ℝ} {t : ℝ}
    (hf : ∀ i : Fin 3, HasDerivAt (fun s ↦ f s i) (f' i) t) (v : Fin 3 → ℝ) :
    HasDerivAt (fun s ↦ f s ⬝ᵥ v) (f' ⬝ᵥ v) t := by
  simp only [dotProduct, Fin.sum_univ_three]
  exact (((hf 0).mul_const (v 0)).add ((hf 1).mul_const (v 1))).add ((hf 2).mul_const (v 2))

private lemma hasDerivAt_quadForm_symm_entry {f : ℝ → Fin 3 → ℝ} {f' : Fin 3 → ℝ} {t : ℝ}
    (hf : ∀ i : Fin 3, HasDerivAt (fun s ↦ f s i) (f' i) t)
    (S : Matrix (Fin 3) (Fin 3) ℝ) (hS : Sᵀ = S) :
    HasDerivAt (fun s ↦ f s ⬝ᵥ (S *ᵥ f s)) (2 * (f' ⬝ᵥ (S *ᵥ f t))) t := by
  have hSf : ∀ i : Fin 3, HasDerivAt (fun s ↦ (S *ᵥ f s) i) ((S *ᵥ f') i) t := fun i ↦ by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    exact (((hf 0).const_mul (S i 0)).add ((hf 1).const_mul (S i 1))).add
      ((hf 2).const_mul (S i 2))
  have hprod : HasDerivAt (fun s ↦ ∑ i : Fin 3, f s i * (S *ᵥ f s) i)
      (∑ i : Fin 3, (f' i * (S *ᵥ f t) i + f t i * (S *ᵥ f') i)) t :=
    HasDerivAt.fun_sum fun i _ ↦ (hf i).mul (hSf i)
  have hsym : f t ⬝ᵥ (S *ᵥ f') = f' ⬝ᵥ (S *ᵥ f t) := by
    calc f t ⬝ᵥ (S *ᵥ f') = (f t ᵥ* S) ⬝ᵥ f' := Matrix.dotProduct_mulVec (f t) S f'
      _ = (Sᵀ *ᵥ f t) ⬝ᵥ f' := by rw [Matrix.mulVec_transpose]
      _ = (S *ᵥ f t) ⬝ᵥ f' := by rw [hS]
      _ = f' ⬝ᵥ (S *ᵥ f t) := dotProduct_comm _ _
  refine hprod.congr_deriv ?_
  have hsplit : (∑ i : Fin 3, (f' i * (S *ᵥ f t) i + f t i * (S *ᵥ f') i)) =
      (f' ⬝ᵥ (S *ᵥ f t)) + (f t ⬝ᵥ (S *ᵥ f')) := by
    simp [dotProduct, Finset.sum_add_distrib]
  rw [hsplit, hsym]; ring

private lemma hasDerivAt_kentLogLik_euler_dir {n : ℕ} [NeZero n] (κ β : ℝ)
    {Γ : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {Γ' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hentry : ∀ i j : Fin 3, HasDerivAt (fun s ↦ Γ s i j) (Γ' i j) t)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun s ↦ kentLogLik κ β (Γ s) x)
      ((n : ℝ) * κ * (Γ'.col 2 ⬝ᵥ (sampleMean x).ofLp) +
        (n : ℝ) * β * (2 * (Γ'.col 0 ⬝ᵥ (sampleSecondMoment x *ᵥ (Γ t).col 0)) -
          2 * (Γ'.col 1 ⬝ᵥ (sampleSecondMoment x *ᵥ (Γ t).col 1)))) t := by
  have hfn : (fun s ↦ kentLogLik κ β (Γ s) x) = fun s ↦
      (n : ℝ) * κ * ((Γ s).col 2 ⬝ᵥ (sampleMean x).ofLp) +
        (n : ℝ) * β * (((Γ s).col 0 ⬝ᵥ (sampleSecondMoment x *ᵥ (Γ s).col 0)) -
          ((Γ s).col 1 ⬝ᵥ (sampleSecondMoment x *ᵥ (Γ s).col 1))) -
        (n : ℝ) * Real.log (kentNormConst κ β) :=
    funext fun s ↦ kentLogLik_eq_sufficient κ β (Γ s) x
  rw [hfn]
  have hd2 := (hasDerivAt_dotProduct_const_entry (fun i ↦ hentry i 2) (sampleMean x).ofLp).const_mul
    ((n : ℝ) * κ)
  have hd0 := hasDerivAt_quadForm_symm_entry (fun i ↦ hentry i 0) (sampleSecondMoment x)
    (transpose_sampleSecondMoment x)
  have hd1 := hasDerivAt_quadForm_symm_entry (fun i ↦ hentry i 1) (sampleSecondMoment x)
    (transpose_sampleSecondMoment x)
  exact (hd2.add ((hd0.sub hd1).const_mul ((n : ℝ) * β))).sub_const _

/-- Partial derivative `∂ℓ / ∂φ` with respect to the first Euler angle `φ` (`§2.3`). -/
theorem hasDerivAt_kentLogLik_phi {n : ℕ} [NeZero n] (κ β φ η ω : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun φ' ↦ kentLogLik κ β (eulerMatrix φ' η ω) x)
      ((n : ℝ) * κ * ((rotZDeriv φ * rotY η * rotZ ω).col 2 ⬝ᵥ (sampleMean x).ofLp) +
        (n : ℝ) * β *
          (2 * ((rotZDeriv φ * rotY η * rotZ ω).col 0 ⬝ᵥ
              (sampleSecondMoment x *ᵥ (eulerMatrix φ η ω).col 0)) -
            2 * ((rotZDeriv φ * rotY η * rotZ ω).col 1 ⬝ᵥ
              (sampleSecondMoment x *ᵥ (eulerMatrix φ η ω).col 1)))) φ :=
  hasDerivAt_kentLogLik_euler_dir κ β (hasDerivAt_eulerMatrix_apply_phi φ η ω) x

/-- Partial derivative `∂ℓ / ∂η` with respect to the second Euler angle `η` (`§2.3`). -/
theorem hasDerivAt_kentLogLik_eta {n : ℕ} [NeZero n] (κ β φ η ω : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun η' ↦ kentLogLik κ β (eulerMatrix φ η' ω) x)
      ((n : ℝ) * κ * ((rotZ φ * rotYDeriv η * rotZ ω).col 2 ⬝ᵥ (sampleMean x).ofLp) +
        (n : ℝ) * β *
          (2 * ((rotZ φ * rotYDeriv η * rotZ ω).col 0 ⬝ᵥ
              (sampleSecondMoment x *ᵥ (eulerMatrix φ η ω).col 0)) -
            2 * ((rotZ φ * rotYDeriv η * rotZ ω).col 1 ⬝ᵥ
              (sampleSecondMoment x *ᵥ (eulerMatrix φ η ω).col 1)))) η :=
  hasDerivAt_kentLogLik_euler_dir κ β (hasDerivAt_eulerMatrix_apply_eta φ η ω) x

/-- Partial derivative `∂ℓ / ∂ω` with respect to the third Euler angle `ω` (`§2.3`). -/
theorem hasDerivAt_kentLogLik_omega {n : ℕ} [NeZero n] (κ β φ η ω : ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun ω' ↦ kentLogLik κ β (eulerMatrix φ η ω') x)
      ((n : ℝ) * κ * ((rotZ φ * rotY η * rotZDeriv ω).col 2 ⬝ᵥ (sampleMean x).ofLp) +
        (n : ℝ) * β *
          (2 * ((rotZ φ * rotY η * rotZDeriv ω).col 0 ⬝ᵥ
              (sampleSecondMoment x *ᵥ (eulerMatrix φ η ω).col 0)) -
            2 * ((rotZ φ * rotY η * rotZDeriv ω).col 1 ⬝ᵥ
              (sampleSecondMoment x *ᵥ (eulerMatrix φ η ω).col 1)))) ω :=
  hasDerivAt_kentLogLik_euler_dir κ β (hasDerivAt_eulerMatrix_apply_omega φ η ω) x

end Papers.arxiv_2104_13140
