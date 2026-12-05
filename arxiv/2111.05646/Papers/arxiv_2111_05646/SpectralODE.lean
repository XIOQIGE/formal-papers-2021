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

public import CslibFrontier.Foundations.Analysis.ODE.LinearFlow
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2111_05646.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Decomposition and Exact ODE Framework

Formalizes Sections 2 and 3.1 (Eqs. 1–2) of Romeiro and Brito (`arXiv:2111.05646`):
* Operator 2-norm `‖A‖₂ = max_i |a_i|` for Hermitian matrices (and `max_i a_i` when positive
  definite), plus the entrywise bound `‖A i j‖ ≤ ‖A‖₂`.
* Existence and uniqueness of `x(t) = exp(t A) x₀` solving `dx/dt = A x`, `x(0) = x₀`, reusing
  `CslibFrontier.Foundations.Analysis.ODE.LinearFlow`.
* Action of `exp(z • A)` on the orthonormal eigenbasis of a Hermitian matrix and spectral
  decomposition `x(t) = ∑_i exp(a_i t) c̃_i v_i`.
* Properties of `γ(t)` (`γ(0) = 1`, `0 < γ(t) ≤ 1`), normalization of `|x(t)⟩`, exact
  reconstruction `x(t) = √γ(t) ‖x₀‖ exp(‖A‖₂ t) |x(t)⟩`, observable scaling, and `t`-independent
  lower bound vs. asymptotic decay of `γ(t)` (Section 3.1, Appendix B).
-/

public section

namespace Papers.arxiv_2111_05646

open scoped ComplexOrder Matrix
open Filter Matrix NormedSpace Topology

section HermitianNormAndSpectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every unitary matrix has operator 2-norm at most `1`. -/
private theorem spectralOpNorm_unitary_le_one (U : Matrix.unitaryGroup ι ℂ) :
    spectralOpNorm (U : Matrix ι ι ℂ) ≤ 1 := by
  rw [spectralOpNorm_eq_l2OpNorm]
  open scoped Matrix.Norms.L2Operator in
  have hsq : ‖(U : Matrix ι ι ℂ)‖ * ‖(U : Matrix ι ι ℂ)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self,
      show (U : Matrix ι ι ℂ)ᴴ = star (U : Matrix ι ι ℂ) from rfl,
      Unitary.coe_star_mul_self, ← Matrix.l2_opNorm_toEuclideanCLM, map_one]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  nlinarith [norm_nonneg (U : Matrix ι ι ℂ)]

/-- Unitary conjugation preserves the Euclidean operator 2-norm. -/
theorem spectralOpNorm_conjStarAlgAut (U : Matrix.unitaryGroup ι ℂ) (M : Matrix ι ι ℂ) :
    spectralOpNorm (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U M) = spectralOpNorm M := by
  have hle : ∀ (V : Matrix.unitaryGroup ι ℂ) (N : Matrix ι ι ℂ),
      spectralOpNorm (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) V N) ≤ spectralOpNorm N := by
    intro V N
    have hV : spectralOpNorm (V : Matrix ι ι ℂ) ≤ 1 := spectralOpNorm_unitary_le_one V
    have hVs : spectralOpNorm ((star V : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) ≤ 1 :=
      spectralOpNorm_unitary_le_one (star V)
    simp only [spectralOpNorm_eq_l2OpNorm, Unitary.coe_star] at hV hVs ⊢
    rw [Unitary.conjStarAlgAut_apply]
    open scoped Matrix.Norms.L2Operator in
    calc ‖(V : Matrix ι ι ℂ) * N * star (V : Matrix ι ι ℂ)‖
        ≤ ‖(V : Matrix ι ι ℂ) * N‖ * ‖star (V : Matrix ι ι ℂ)‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖(V : Matrix ι ι ℂ)‖ * ‖N‖) * ‖star (V : Matrix ι ι ℂ)‖ := by
          gcongr; exact Matrix.l2_opNorm_mul _ _
      _ ≤ (1 * ‖N‖) * 1 := by gcongr
      _ = ‖N‖ := by ring
  refine le_antisymm (hle U M) ?_
  have hrev := hle (star U) (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U M)
  have hcancel : Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) (star U)
      (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) U M) = M := by
    rw [← Unitary.conjStarAlgAut_mul_apply,
      show star U * U = 1 from Subtype.ext (Unitary.coe_star_mul_self U), map_one]
    rfl
  rwa [hcancel] at hrev

/-- For a Hermitian matrix `A`, `‖A‖₂` equals the sup-norm `‖hA.eigenvalues‖` of its eigenvalues. -/
theorem spectralOpNorm_eq_piNorm_eigenvalues {A : Matrix ι ι ℂ} (hA : A.IsHermitian) :
    spectralOpNorm A = ‖hA.eigenvalues‖ := by
  have hspec := hA.spectral_theorem
  calc spectralOpNorm A
      = spectralOpNorm (Unitary.conjStarAlgAut ℂ (Matrix ι ι ℂ) hA.eigenvectorUnitary
          (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues))) := by
        rw [← hspec]
    _ = spectralOpNorm (Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) :=
        spectralOpNorm_conjStarAlgAut hA.eigenvectorUnitary _
    _ = ‖RCLike.ofReal (K := ℂ) ∘ hA.eigenvalues‖ := by
        rw [spectralOpNorm_eq_l2OpNorm]
        open scoped Matrix.Norms.L2Operator in
        exact Matrix.l2_opNorm_diagonal (RCLike.ofReal ∘ hA.eigenvalues)
    _ = ‖hA.eigenvalues‖ := by
        simp only [Pi.norm_def, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
          Complex.nnNorm_real]

/-- Every eigenvalue of a Hermitian matrix satisfies `|a_i| ≤ ‖A‖₂`. -/
theorem abs_eigenvalue_le_spectralOpNorm {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i : ι) :
    |hA.eigenvalues i| ≤ spectralOpNorm A := by
  rw [spectralOpNorm_eq_piNorm_eigenvalues hA]
  exact norm_le_pi_norm hA.eigenvalues i

/-- Every eigenvalue of a Hermitian matrix satisfies `a_i ≤ ‖A‖₂`. -/
theorem eigenvalue_le_spectralOpNorm {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i : ι) :
    hA.eigenvalues i ≤ spectralOpNorm A :=
  le_trans (le_abs_self _) (abs_eigenvalue_le_spectralOpNorm hA i)

/-- Every eigenvalue of a Hermitian matrix satisfies `-‖A‖₂ ≤ a_i`. -/
theorem neg_spectralOpNorm_le_eigenvalue {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i : ι) :
    -spectralOpNorm A ≤ hA.eigenvalues i :=
  (abs_le.mp (abs_eigenvalue_le_spectralOpNorm hA i)).1

/-- For a Hermitian matrix on a nonempty index type, `‖A‖₂ = max_i |a_i|`. -/
theorem spectralOpNorm_eq_sup_abs_eigenvalues [Nonempty ι] {A : Matrix ι ι ℂ}
    (hA : A.IsHermitian) :
    spectralOpNorm A = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |hA.eigenvalues i|) := by
  rw [spectralOpNorm_eq_piNorm_eigenvalues hA]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg]
    · intro i
      exact Finset.le_sup' (f := fun j ↦ |hA.eigenvalues j|) (Finset.mem_univ i)
    · obtain ⟨i₀⟩ := ‹Nonempty ι›
      exact le_trans (abs_nonneg _)
        (Finset.le_sup' (f := fun j ↦ |hA.eigenvalues j|) (Finset.mem_univ i₀))
  · exact Finset.sup'_le _ _ fun i _ ↦ norm_le_pi_norm hA.eigenvalues i

/-- For a Hermitian positive-definite matrix on a nonempty index type, `‖A‖₂ = max_i a_i`
(Section 3.1). -/
theorem spectralOpNorm_posDef_eq_sup_eigenvalues [Nonempty ι] {A : Matrix ι ι ℂ} (hA : A.PosDef) :
    spectralOpNorm A = Finset.univ.sup' Finset.univ_nonempty hA.1.eigenvalues := by
  rw [spectralOpNorm_eq_sup_abs_eigenvalues hA.1]
  refine Finset.sup'_congr Finset.univ_nonempty rfl fun i _ ↦ ?_
  exact abs_of_pos (hA.eigenvalues_pos i)

/-- A Hermitian positive-definite matrix on a nonempty index type attains `‖A‖₂` as an eigenvalue
(Section 3.1). -/
theorem exists_eigenvalue_eq_spectralOpNorm_of_posDef [Nonempty ι] {A : Matrix ι ι ℂ}
    (hA : A.PosDef) :
    ∃ i : ι, hA.1.eigenvalues i = spectralOpNorm A := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty hA.1.eigenvalues
  exact ⟨i, by rw [spectralOpNorm_posDef_eq_sup_eigenvalues hA, hi]⟩

/-- Every matrix entry satisfies `‖A i j‖ ≤ ‖A‖₂` (hence `‖A‖_max ≤ ‖A‖₂`, Section 5.1). -/
theorem entry_norm_le_spectralOpNorm (A : Matrix ι ι ℂ) (i j : ι) :
    ‖A i j‖ ≤ spectralOpNorm A := by
  let ej : EuclideanSpace ℂ ι := WithLp.toLp 2 (Pi.single j (1 : ℂ))
  have hej : ‖ej‖ = 1 := by
    simp [ej]
  have hcoord : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) A ej).ofLp i‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A ej‖ :=
    PiLp.norm_apply_le _ i
  have hentry : (Matrix.toEuclideanCLM (𝕜 := ℂ) A ej).ofLp i = A i j := by
    simp [ej]
  calc ‖A i j‖
      = ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) A ej).ofLp i‖ := by rw [hentry]
    _ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A ej‖ := hcoord
    _ ≤ spectralOpNorm A * ‖ej‖ := norm_toEuclideanCLM_le A ej
    _ = spectralOpNorm A := by rw [hej, mul_one]

end HermitianNormAndSpectrum

section ComplexLinearODE

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Auxiliary lemma: `exp (t • A.restrictScalars ℝ)` agrees with `toEuclideanCLM (exp (t • A))`. -/
theorem exactSolution_eq_clm_exp (A : Matrix ι ι ℂ) (x₀ : EuclideanSpace ℂ ι) (t : ℝ) :
    exactSolution A x₀ t =
      exp (t • (Matrix.toEuclideanCLM (𝕜 := ℂ) A).restrictScalars ℝ) x₀ := by
  rw [exactSolution_eq, Matrix.toEuclideanCLM_exp, map_smul]
  let φ : (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) →ₐ[ℝ]
      (EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι) :=
    { toFun := ContinuousLinearMap.restrictScalars ℝ
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun r ↦ by ext x; simp [Algebra.algebraMap_eq_smul_one, Complex.real_smul] }
  have hcont : Continuous φ := by
    refine Isometry.continuous (isometry_iff_dist_eq.mpr fun f g ↦ ?_)
    change dist (f.restrictScalars ℝ) (g.restrictScalars ℝ) = dist f g
    rw [dist_eq_norm, dist_eq_norm,
      show f.restrictScalars ℝ - g.restrictScalars ℝ = (f - g).restrictScalars ℝ by ext x; rfl]
    exact ContinuousLinearMap.norm_restrictScalars (f - g)
  have hexp : φ (exp ((t : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ) A)) =
      exp (φ ((t : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ) A)) :=
    map_exp_of_mem_ball (𝕂 := ℝ) φ hcont _
      ((expSeries_radius_eq_top ℝ (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι)).symm ▸
        edist_lt_top _ _)
  have hsmul : φ ((t : ℂ) • Matrix.toEuclideanCLM (𝕜 := ℂ) A) =
      t • (Matrix.toEuclideanCLM (𝕜 := ℂ) A).restrictScalars ℝ := by
    ext x i
    change ((t : ℂ) * (A *ᵥ x.ofLp) i) = (t • (A *ᵥ x.ofLp) i)
    rw [Complex.real_smul]
  rw [← hsmul, ← hexp]
  rfl

/-- **Existence (Section 2–3.1, Eq. 1).** The matrix exponential flow `x(t) = exp(t A) x₀` solves
`dx/dt = A x` on every time set `s`. -/
theorem exactSolution_isTrajectoryOn (A : Matrix ι ι ℂ) (x₀ : EuclideanSpace ℂ ι) (s : Set ℝ) :
    ((Matrix.toEuclideanCLM (𝕜 := ℂ) A).restrictScalars ℝ).IsTrajectoryOn
      (exactSolution A x₀) s := by
  have hfun : exactSolution A x₀ =
      fun t ↦ exp (t • (Matrix.toEuclideanCLM (𝕜 := ℂ) A).restrictScalars ℝ) x₀ := by
    funext t
    exact exactSolution_eq_clm_exp A x₀ t
  rw [hfun]
  exact ContinuousLinearMap.isTrajectoryOn_exp_smul_apply _ x₀ s

/-- **Uniqueness on `[0, ∞)` (Section 2–3.1, Eq. 1).** Any solution of `dx/dt = A x` on `[0, ∞)`
with `x(0) = x₀` agrees with `exactSolution A x₀` on `[0, ∞)`. -/
theorem eqOn_exactSolution_Ici (A : Matrix ι ι ℂ) {x : ℝ → EuclideanSpace ℂ ι}
    (hx : ((Matrix.toEuclideanCLM (𝕜 := ℂ) A).restrictScalars ℝ).IsTrajectoryOn x (Set.Ici 0)) :
    Set.EqOn x (exactSolution A (x 0)) (Set.Ici 0) := by
  intro t ht
  rw [exactSolution_eq_clm_exp]
  exact hx.eqOn_exp_smul_apply_Ici ht

/-- Action of `exp(z • A)` on an eigenvector `v_i` of a Hermitian matrix `A` equals
`exp(z * a_i) • v_i` for any complex scalar `z`. -/
theorem exp_smul_toEuclideanCLM_eigenvectorBasis {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (z : ℂ) (i : ι) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (exp (z • A)) (hA.eigenvectorBasis i) =
      Complex.exp (z * (hA.eigenvalues i : ℂ)) • hA.eigenvectorBasis i := by
  let U : (Matrix ι ι ℂ)ˣ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)
    |> fun M ↦ (Unitary.toUnits hA.eigenvectorUnitary).map
      (MonoidHom.id (Matrix ι ι ℂ))
  have hU_val : (U : Matrix ι ι ℂ) = (hA.eigenvectorUnitary : Matrix ι ι ℂ) := rfl
  have hU_inv : (↑U⁻¹ : Matrix ι ι ℂ) = star (hA.eigenvectorUnitary : Matrix ι ι ℂ) := rfl
  have hspec : z • A = (U : Matrix ι ι ℂ) *
      Matrix.diagonal (fun j ↦ z * (hA.eigenvalues j : ℂ)) * (↑U⁻¹ : Matrix ι ι ℂ) := by
    have hs := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    calc z • A
        = z • ((U : Matrix ι ι ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) *
            (↑U⁻¹ : Matrix ι ι ℂ)) := by rw [hU_val, hU_inv, ← hs]
      _ = (U : Matrix ι ι ℂ) * (z • Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues)) *
            (↑U⁻¹ : Matrix ι ι ℂ) := by
          simp
      _ = (U : Matrix ι ι ℂ) * Matrix.diagonal (fun j ↦ z * (hA.eigenvalues j : ℂ)) *
            (↑U⁻¹ : Matrix ι ι ℂ) := by
          congr 2
          ext a b
          by_cases hab : a = b <;> simp [hab]
  have hexp : exp (z • A) = (U : Matrix ι ι ℂ) *
      Matrix.diagonal (fun j ↦ Complex.exp (z * (hA.eigenvalues j : ℂ))) *
        (↑U⁻¹ : Matrix ι ι ℂ) := by
    rw [hspec, Matrix.exp_units_conj, Matrix.exp_diagonal]
    congr 2
    ext a b
    by_cases hab : a = b <;> simp [hab, Complex.exp_eq_exp_ℂ]
  apply PiLp.ext
  intro r
  rw [Matrix.ofLp_toEuclideanCLM, hexp, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have h1 : (↑U⁻¹ : Matrix ι ι ℂ) *ᵥ (hA.eigenvectorBasis i).ofLp = Pi.single i (1 : ℂ) := by
    rw [hU_inv]
    exact hA.star_eigenvectorUnitary_mulVec i
  rw [h1, Matrix.diagonal_mulVec_single, mul_one, Matrix.mulVec_single, hU_val]
  simp [mul_comm]

/-- Spectral decomposition of the analytical solution:
`x(t) = ∑_i exp(a_i t) c̃_i v_i` (Section 3.1). -/
theorem exactSolution_eq_sum_eigenbasis {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (x₀ : EuclideanSpace ℂ ι) (t : ℝ) :
    exactSolution A x₀ t =
      ∑ i : ι, ((Real.exp (hA.eigenvalues i * t) : ℝ) : ℂ) •
        (eigenCoeff hA x₀ i • hA.eigenvectorBasis i) := by
  have hx₀ : x₀ = ∑ i : ι, eigenCoeff hA x₀ i • hA.eigenvectorBasis i := by
    simpa [eigenCoeff_eq_repr] using (hA.eigenvectorBasis.sum_repr x₀).symm
  rw [exactSolution_eq]
  conv_lhs => rw [hx₀]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, exp_smul_toEuclideanCLM_eigenvectorBasis hA (t : ℂ) i, smul_comm]
  congr 1
  rw [← Complex.ofReal_mul, mul_comm t, Complex.ofReal_exp]

end ComplexLinearODE

section NormalizedTargetState

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Parseval identity for `eigenCoeff`: `∑_i ‖c̃_i‖² = ‖x₀‖²`. -/
theorem sum_norm_sq_eigenCoeff {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (x₀ : EuclideanSpace ℂ ι) :
    ∑ i : ι, ‖eigenCoeff hA x₀ i‖ ^ 2 = ‖x₀‖ ^ 2 := by
  have hnorm : ‖hA.eigenvectorBasis.repr x₀‖ = ‖x₀‖ :=
    hA.eigenvectorBasis.repr.norm_map x₀
  rw [← hnorm, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [eigenCoeff_eq_repr]

omit [DecidableEq ι] in
/-- Normalization of `|x₀⟩`: for `x₀ ≠ 0`, `‖|x₀⟩‖ = 1` (Section 3.1, Eq. 2). -/
theorem norm_normalizedState {x₀ : EuclideanSpace ℂ ι} (hx₀ : x₀ ≠ 0) :
    ‖normalizedState x₀‖ = 1 := by
  rw [normalizedState_eq, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg x₀)]
  exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx₀)

/-- Parseval identity for normalized coefficients `c_i`: `∑_i |c_i|² = 1` when `x₀ ≠ 0`. -/
theorem sum_norm_sq_normalizedCoeff {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {x₀ : EuclideanSpace ℂ ι} (hx₀ : x₀ ≠ 0) :
    ∑ i : ι, ‖normalizedCoeff hA x₀ i‖ ^ 2 = 1 := by
  have hnx : ‖x₀‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hx₀)
  calc ∑ i : ι, ‖normalizedCoeff hA x₀ i‖ ^ 2
      = ∑ i : ι, ‖eigenCoeff hA x₀ i‖ ^ 2 / ‖x₀‖ ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [normalizedCoeff_eq_div, norm_div, div_pow, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg x₀)]
    _ = (∑ i : ι, ‖eigenCoeff hA x₀ i‖ ^ 2) / ‖x₀‖ ^ 2 := (Finset.sum_div ..).symm
    _ = ‖x₀‖ ^ 2 / ‖x₀‖ ^ 2 := by rw [sum_norm_sq_eigenCoeff hA x₀]
    _ = 1 := div_self hnx

/-- Initial value `γ(0) = 1` for `x₀ ≠ 0` (Section 3.1). -/
theorem normFactor_zero {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {x₀ : EuclideanSpace ℂ ι} (hx₀ : x₀ ≠ 0) :
    normFactor hA x₀ 0 = 1 := by
  rw [normFactor_eq]
  simpa using sum_norm_sq_normalizedCoeff hA hx₀

/-- Strict positivity `γ(t) > 0` for all `t : ℝ` whenever `x₀ ≠ 0`. -/
theorem normFactor_pos {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {x₀ : EuclideanSpace ℂ ι} (hx₀ : x₀ ≠ 0) (t : ℝ) :
    0 < normFactor hA x₀ t := by
  rw [normFactor_eq]
  have hsum := sum_norm_sq_normalizedCoeff hA hx₀
  have hex : ∃ i : ι, ‖normalizedCoeff hA x₀ i‖ ^ 2 ≠ 0 := by
    by_contra hall
    push Not at hall
    have hzero : ∑ i : ι, ‖normalizedCoeff hA x₀ i‖ ^ 2 = 0 :=
      Finset.sum_eq_zero fun i _ ↦ hall i
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  have hpos_i₀ : 0 < ‖normalizedCoeff hA x₀ i₀‖ ^ 2 *
      Real.exp (-2 * (spectralOpNorm A - hA.eigenvalues i₀) * t) := by
    have hsq : 0 < ‖normalizedCoeff hA x₀ i₀‖ ^ 2 :=
      lt_of_le_of_ne (sq_nonneg _) (Ne.symm hi₀)
    exact mul_pos hsq (Real.exp_pos _)
  exact lt_of_lt_of_le hpos_i₀ <|
    Finset.single_le_sum (f := fun i ↦ ‖normalizedCoeff hA x₀ i‖ ^ 2 *
      Real.exp (-2 * (spectralOpNorm A - hA.eigenvalues i) * t))
      (fun i _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (Finset.mem_univ i₀)

/-- Upper bound `γ(t) ≤ 1` for all `t ≥ 0` whenever `x₀ ≠ 0` (Section 3.1). -/
theorem normFactor_le_one {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {x₀ : EuclideanSpace ℂ ι} (hx₀ : x₀ ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    normFactor hA x₀ t ≤ 1 := by
  rw [normFactor_eq, ← sum_norm_sq_normalizedCoeff hA hx₀]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hdiff : 0 ≤ spectralOpNorm A - hA.eigenvalues i :=
    sub_nonneg.mpr (eigenvalue_le_spectralOpNorm hA i)
  have hexp : Real.exp (-2 * (spectralOpNorm A - hA.eigenvalues i) * t) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith
  calc ‖normalizedCoeff hA x₀ i‖ ^ 2 *
        Real.exp (-2 * (spectralOpNorm A - hA.eigenvalues i) * t)
      ≤ ‖normalizedCoeff hA x₀ i‖ ^ 2 * 1 := by gcongr
    _ = ‖normalizedCoeff hA x₀ i‖ ^ 2 := mul_one _

/-- Norm squared of the unnormalized damped target state equals `γ(t)`. -/
theorem norm_sq_unnormalized_targetState {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (x₀ : EuclideanSpace ℂ ι) (t : ℝ) :
    ‖∑ i : ι, ((Real.exp (-(spectralOpNorm A - hA.eigenvalues i) * t) : ℝ) : ℂ) •
        (normalizedCoeff hA x₀ i • hA.eigenvectorBasis i)‖ ^ 2 = normFactor hA x₀ t := by
  let coeff : ι → ℂ := fun i ↦
    ((Real.exp (-(spectralOpNorm A - hA.eigenvalues i) * t) : ℝ) : ℂ) * normalizedCoeff hA x₀ i
  let w : EuclideanSpace ℂ ι := ∑ i : ι, coeff i • hA.eigenvectorBasis i
  have hw : (∑ i : ι, ((Real.exp (-(spectralOpNorm A - hA.eigenvalues i) * t) : ℝ) : ℂ) •
      (normalizedCoeff hA x₀ i • hA.eigenvectorBasis i)) = w := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul]
  have hrepr : ∀ j : ι, hA.eigenvectorBasis.repr w j = coeff j := by
    intro j
    simp [w, map_sum, map_smul, OrthonormalBasis.repr_self, Pi.single_apply]
  have hnorm : ‖w‖ ^ 2 = ∑ i : ι, ‖coeff i‖ ^ 2 := by
    rw [← hA.eigenvectorBasis.repr.norm_map w, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hrepr i]
  rw [hw, hnorm, normFactor_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [coeff]
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    ← Real.exp_nat_mul]
  ring_nf

/-- Normalization of the target state: `‖|x(t)⟩‖ = 1` for `x₀ ≠ 0` (Section 3.1, Eq. 2). -/
theorem norm_targetState {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {x₀ : EuclideanSpace ℂ ι} (hx₀ : x₀ ≠ 0) (t : ℝ) :
    ‖targetState hA x₀ t‖ = 1 := by
  have hγ : 0 < normFactor hA x₀ t := normFactor_pos hA hx₀ t
  rw [targetState_eq, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hnorm : ‖∑ i : ι, ((Real.exp (-(spectralOpNorm A - hA.eigenvalues i) * t) : ℝ) : ℂ) •
      (normalizedCoeff hA x₀ i • hA.eigenvectorBasis i)‖ = Real.sqrt (normFactor hA x₀ t) := by
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_unnormalized_targetState]
  rw [hnorm]
  exact inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hγ)

/-- **Exact state-to-solution reconstruction (Section 3.1, Section 3.2.4):**
`x(t) = √γ(t) ‖x₀‖ exp(‖A‖₂ t) |x(t)⟩`. -/
theorem exactSolution_eq_scale_targetState {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {x₀ : EuclideanSpace ℂ ι} (hx₀ : x₀ ≠ 0) (t : ℝ) :
    exactSolution A x₀ t =
      ((Real.sqrt (normFactor hA x₀ t) * ‖x₀‖ * Real.exp (spectralOpNorm A * t) : ℝ) : ℂ) •
        targetState hA x₀ t := by
  have hγ : Real.sqrt (normFactor hA x₀ t) ≠ 0 :=
    Real.sqrt_ne_zero'.mpr (normFactor_pos hA hx₀ t)
  have hnx : (‖x₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hx₀)
  rw [exactSolution_eq_sum_eigenbasis hA x₀ t, targetState_eq, smul_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [normalizedCoeff_eq_div, smul_smul, smul_smul, smul_smul]
  congr 1
  have hcancel :
      (((Real.sqrt (normFactor hA x₀ t) * ‖x₀‖ * Real.exp (spectralOpNorm A * t) : ℝ) : ℂ) *
        (Real.sqrt (normFactor hA x₀ t) : ℂ)⁻¹) =
      (‖x₀‖ : ℂ) * (Real.exp (spectralOpNorm A * t) : ℂ) := by
    push_cast
    have hγc : (Real.sqrt (normFactor hA x₀ t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ
    field_simp [hγc]
  rw [hcancel]
  have hexp : Real.exp (spectralOpNorm A * t) *
      Real.exp (-(spectralOpNorm A - hA.eigenvalues i) * t) =
      Real.exp (hA.eigenvalues i * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc (Real.exp (hA.eigenvalues i * t) : ℂ) * eigenCoeff hA x₀ i
      = (Real.exp (spectralOpNorm A * t) : ℂ) *
          (Real.exp (-(spectralOpNorm A - hA.eigenvalues i) * t) : ℂ) *
          eigenCoeff hA x₀ i := by
        rw [← Complex.ofReal_mul, hexp]
    _ = (‖x₀‖ : ℂ) * (Real.exp (spectralOpNorm A * t) : ℂ) *
          (Real.exp (-(spectralOpNorm A - hA.eigenvalues i) * t) : ℂ) *
            (eigenCoeff hA x₀ i / (‖x₀‖ : ℂ)) := by
        field_simp [hnx]

/-- Observable expectation scaling (Section 3.1): linking `⟨x(t)|M|x(t)⟩` on the normalized quantum
state to the unnormalized HLDE solution `x(t)`. -/
theorem observable_expectation_scaling {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    {x₀ : EuclideanSpace ℂ ι} (hx₀ : x₀ ≠ 0) (t : ℝ)
    (M : EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι) :
    inner ℂ (exactSolution A x₀ t) (M (exactSolution A x₀ t)) =
      ((normFactor hA x₀ t * ‖x₀‖ ^ 2 * Real.exp (2 * spectralOpNorm A * t) : ℝ) : ℂ) *
        inner ℂ (targetState hA x₀ t) (M (targetState hA x₀ t)) := by
  set s : ℝ := Real.sqrt (normFactor hA x₀ t) * ‖x₀‖ * Real.exp (spectralOpNorm A * t)
  have hrec := exactSolution_eq_scale_targetState hA hx₀ t
  rw [hrec, map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc]
  congr 1
  rw [← Complex.ofReal_mul]
  congr 1
  have hγ : 0 ≤ normFactor hA x₀ t := (normFactor_pos hA hx₀ t).le
  have hexp : Real.exp (spectralOpNorm A * t) * Real.exp (spectralOpNorm A * t) =
      Real.exp (2 * spectralOpNorm A * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc s * s
      = (Real.sqrt (normFactor hA x₀ t) * Real.sqrt (normFactor hA x₀ t)) *
          (‖x₀‖ * ‖x₀‖) *
          (Real.exp (spectralOpNorm A * t) * Real.exp (spectralOpNorm A * t)) := by
        simp only [s]; ring
    _ = normFactor hA x₀ t * ‖x₀‖ ^ 2 * Real.exp (2 * spectralOpNorm A * t) := by
        rw [Real.mul_self_sqrt hγ, sq, hexp]

/-- `t`-independent lower bound on `γ(t)` from the weight of `|x₀⟩` on the `‖A‖₂`-eigenspace
(Section 3.1, Section 4). -/
theorem normFactor_ge_top_eigenspace_weight {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (x₀ : EuclideanSpace ℂ ι) (t : ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i = spectralOpNorm A),
        ‖normalizedCoeff hA x₀ i‖ ^ 2 ≤ normFactor hA x₀ t := by
  rw [normFactor_eq]
  calc ∑ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i = spectralOpNorm A),
          ‖normalizedCoeff hA x₀ i‖ ^ 2
      = ∑ i ∈ Finset.univ.filter (fun i ↦ hA.eigenvalues i = spectralOpNorm A),
          ‖normalizedCoeff hA x₀ i‖ ^ 2 *
            Real.exp (-2 * (spectralOpNorm A - hA.eigenvalues i) * t) := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have heq : hA.eigenvalues i = spectralOpNorm A := (Finset.mem_filter.mp hi).2
        simp [heq]
    _ ≤ ∑ i : ι, ‖normalizedCoeff hA x₀ i‖ ^ 2 *
          Real.exp (-2 * (spectralOpNorm A - hA.eigenvalues i) * t) := by
        refine Finset.sum_le_univ_sum_of_nonneg fun i ↦ ?_
        exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

/-- Asymptotic vanishing of `γ(t)` as `t → ∞` whenever every eigenvalue of `A` is strictly smaller
than `‖A‖₂` (Appendix B, Section 4). -/
theorem tendsto_normFactor_zero_of_eigenvalues_lt {A : Matrix ι ι ℂ} (hA : A.IsHermitian)
    (x₀ : EuclideanSpace ℂ ι)
    (hlt : ∀ i : ι, hA.eigenvalues i < spectralOpNorm A) :
    Tendsto (normFactor hA x₀) atTop (𝓝 0) := by
  have hterm : ∀ i : ι,
      Tendsto (fun t : ℝ ↦ ‖normalizedCoeff hA x₀ i‖ ^ 2 *
        Real.exp (-2 * (spectralOpNorm A - hA.eigenvalues i) * t)) atTop (𝓝 0) := by
    intro i
    have hgap : 0 < 2 * (spectralOpNorm A - hA.eigenvalues i) := by
      linarith [hlt i]
    have hmul : Tendsto (fun t : ℝ ↦ -(2 * (spectralOpNorm A - hA.eigenvalues i)) * t)
        atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    have hexp : Tendsto (fun t : ℝ ↦
        Real.exp (-2 * (spectralOpNorm A - hA.eigenvalues i) * t)) atTop (𝓝 0) := by
      have h' := Real.tendsto_exp_atBot.comp hmul
      refine h'.congr fun t ↦ ?_
      simp only [Function.comp_apply]
      congr 1
      ring
    simpa using hexp.const_mul (‖normalizedCoeff hA x₀ i‖ ^ 2)
  have hsum : ∀ s : Finset ι,
      Tendsto (fun t : ℝ ↦ ∑ i ∈ s, ‖normalizedCoeff hA x₀ i‖ ^ 2 *
        Real.exp (-2 * (spectralOpNorm A - hA.eigenvalues i) * t)) atTop (𝓝 0) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have hadd := (hterm a).add ih
      simp only [add_zero] at hadd
      refine hadd.congr fun t ↦ ?_
      rw [Finset.sum_insert ha]
  refine (hsum Finset.univ).congr fun t ↦ ?_
  exact (normFactor_eq hA x₀ t).symm

end NormalizedTargetState

end Papers.arxiv_2111_05646

end
