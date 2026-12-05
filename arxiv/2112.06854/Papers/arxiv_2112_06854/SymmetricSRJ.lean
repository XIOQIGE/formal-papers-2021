module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Shafaet Islam, Qiqi Wang,
   "Scheduled Relaxation Jacobi schemes for non-elliptic partial differential equations",
   arXiv:2112.06854v1, https://arxiv.org/abs/2112.06854. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.ManteuffelEllipse

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Symmetric Scheduled Relaxation Jacobi Schemes (`sec2-derivation.tex`)

Formalization of Section 2 (*Derivation of SRJ schemes for symmetric linear systems*) of
Mohammad Shafaet Islam and Qiqi Wang, *"Scheduled Relaxation Jacobi schemes for non-elliptic
partial differential equations"* (`arXiv:2112.06854v1`).

## Main declarations

- `Papers.«arxiv-2112.06854».jacobiMatrix_eq_neg_inv_mul_add`,
  `Papers.«arxiv-2112.06854».srjJacobiStep_eq_srjStep_one`,
  `Papers.«arxiv-2112.06854».forall_tendsto_jacobi_iff_spectralRadius_lt_one`,
  `Papers.«arxiv-2112.06854».srjWeightedError_eq`,
  `Papers.«arxiv-2112.06854».forall_tendsto_weightedJacobi_iff_spectralRadius_lt_one`,
  `Papers.«arxiv-2112.06854».overrelaxation_diverges_at_neg_one`,
  `Papers.«arxiv-2112.06854».srjCycleError_eq`,
  `Papers.«arxiv-2112.06854».srjEigenmode_evolution`,
  `Papers.«arxiv-2112.06854».spectralRadius_srjIterMatrix_eq_sSup`:
  Equations `(1)`–`(15)` (`eqn:jacobi` through `eqn:srj-convergence`), including $B_J = -D^{-1}(L +
  U)$, unweighted and relaxed Jacobi updates, single-step and $M$-step cycle error recurrences,
  overrelaxation ($\omega > 1$) divergence at eigenvalue $-1$, exact multi-cycle eigenmode
  amplification $B_{\mathrm{SRJ}}^k (\sum_j a_j v_j) = \sum_j a_j G_M(\lambda_j)^k v_j$, and
  spectral-radius maximization $\rho(B_{\mathrm{SRJ}}) = \sup |G_M(\lambda_J)|$.
- `Papers.«arxiv-2112.06854».srjLambdaStar`, `Papers.«arxiv-2112.06854».srjLambdaMax`,
  `Papers.«arxiv-2112.06854».srjForwardAffine`, `Papers.«arxiv-2112.06854».srjInverseAffine`,
  `Papers.«arxiv-2112.06854».srjSymChebyshevPoly`,
  `Papers.«arxiv-2112.06854».abs_eval_srjSymChebyshevPoly_le_third`,
  `Papers.«arxiv-2112.06854».abs_eval_srjSymChebyshevPoly_lt_one`,
  `Papers.«arxiv-2112.06854».tendsto_srjLambdaStar_one`,
  `Papers.«arxiv-2112.06854».tendsto_srjLambdaMax_one`:
  Equations `(16)`–`(18)` (`eqn:transformation`), affine transformations $f_M$ and $g_M = f_M^{-1}$
  between $[-1, \lambda_{\max}(M)]$ and $[-1, 1]$, uniform $|G_M(\lambda)| \le 1/3$ bound on
  $[-1, \lambda_{\max}(M)]$, strict $|G_M(\lambda)| < 1$ bound on $(-1, 1)$, and asymptotic limits
  $\lambda^*(M) \to 1$ and $\lambda_{\max}(M) \to 1$ as $M \to \infty$.
- `Papers.«arxiv-2112.06854».srjSymTable1M1`, `Papers.«arxiv-2112.06854».srjSymTable1M2`,
  `Papers.«arxiv-2112.06854».srjSymTable1M3`, `Papers.«arxiv-2112.06854».srjSymTable1M5`,
  `Papers.«arxiv-2112.06854».srjSymTable2Schemes`,
  `Papers.«arxiv-2112.06854».norm_eval_srjSymChebyshevPoly_one_lt_one`,
  `Papers.«arxiv-2112.06854».srjSymPoly_exceeds_one_on_unitDisk_M2`,
  `Papers.«arxiv-2112.06854».exists_mem_ball_one_lt_norm_srjSymChebyshevPoly`:
  Tables 1 and 2 (`tab:amplification-polynomials-table`, `tab:srj-schemes`) and complex unit-disk
  analysis (`fig:M1_complex`–`fig:M7_complex`, `fig:amplification_comparison`) proving that for
  every $M \ge 2$ the symmetric amplification polynomial strictly exceeds $1$ inside the open unit
  disk $\{z \in \mathbb{C} \mid \|z\| < 1\}$, whereas for $M = 1$ it remains strictly bounded by
  $1$ throughout the open unit disk.

## Source correspondence

- `sec2-derivation.tex` (`\label{sec:background-on-srj-schemes}`):
  - `\label{eqn:jacobi}`, `\label{eqn:spectral-radius}`, `\label{eqn:relaxed-jacobi}`,
    `\label{eqn:error-update}`: `jacobiMatrix_eq_neg_inv_mul_add`, `srjJacobiStep_eq_srjStep_one`,
    `forall_tendsto_jacobi_iff_spectralRadius_lt_one`, `srjWeightedError_eq`,
    `forall_tendsto_weightedJacobi_iff_spectralRadius_lt_one`,
    `overrelaxation_diverges_at_neg_one`.
  - `\label{eqn:error-analysis-1}`–`\label{eqn:error-analysis-end}`, `\label{eqn:eigen-srj-1}`,
    `\label{eqn:eigen-srj-2}`, `\label{eqn:amplification-M-scheme}`,
    `\label{eqn:srj-convergence}`: `srjCycleError_eq`, `srjFactor_mulVec_eigenvector`,
    `srjIterMatrix_mulVec_eigenvector`, `srjEigenmode_evolution`,
    `spectralRadius_srjIterMatrix_eq_sSup`.
  - `\label{eqn:transformation}` (lines 77–91): `srjLambdaStar`, `srjLambdaMax`,
    `srjForwardAffine`, `srjInverseAffine`, `srjForwardAffine_comp_inverse`,
    `srjSymChebyshevPoly`, `abs_eval_srjSymChebyshevPoly_le_third`,
    `abs_eval_srjSymChebyshevPoly_lt_one`, `tendsto_srjLambdaStar_one`, `tendsto_srjLambdaMax_one`.
  - `\label{tab:amplification-polynomials-table}`, `\label{tab:srj-schemes}`,
    `\label{fig:amplification_comparison}`: `srjSymTable1M1`, `srjSymTable1M2`, `srjSymTable1M3`,
    `srjSymTable1M5`, `srjSymTable2Schemes`, `norm_eval_srjSymChebyshevPoly_one_lt_one`,
    `srjSymPoly_exceeds_one_on_unitDisk_M2`, `exists_mem_ball_one_lt_norm_srjSymChebyshevPoly`.

-/

public section

namespace Papers.arxiv_2112_06854

open Filter Matrix Polynomial
open scoped Topology Matrix.Norms.L2Operator

/-! ### 1. Jacobi, Weighted Jacobi, and Multi-Step SRJ Derivation (Eqs. 1–15) -/

section JacobiAndSRJDerivation

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Equation `(1)` (`eqn:jacobi`): for any additive decomposition $A = D + L + U$ where
$D = A.\text{diagPart}$, the Jacobi iteration matrix equals $B_J = -D^{-1}(L + U)$. -/
theorem jacobiMatrix_eq_neg_inv_mul_add {K : Type*} [Field K] {A L U : Matrix I I K}
    (hsplit : A = A.diagPart + L + U) :
    A.jacobiMatrix = -A.diagPart⁻¹ * (L + U) := by
  let D := A.diagPart
  have hsplit' : A = D + L + U := hsplit
  have hsub : D - A = -(L + U) := by rw [hsplit']; abel
  rw [jacobiMatrix_def, hsub, mul_neg, neg_mul]

/-- Equations `(1)` & `(3)` (`eqn:jacobi`, `eqn:relaxed-jacobi`): unweighted Jacobi iteration is
the $\omega = 1$ specialization of the relaxed Jacobi step `Matrix.srjStep`. -/
theorem srjJacobiStep_eq_srjStep_one {K : Type*} [Field K] (A : Matrix I I K) (b x : I → K) :
    A.jacobiMatrix *ᵥ x + A.diagPart⁻¹ *ᵥ b = A.srjStep 1 b x := by
  rw [srjStep_def, sub_self, zero_smul, zero_add, one_smul, one_smul]

/-- Equation `(2)` (`eqn:spectral-radius`): standard complex Jacobi iteration converges for all
right-hand sides `b` and initial guesses `x₀` if and only if `spectralRadius ℂ A.jacobiMatrix < 1`.
-/
theorem forall_tendsto_jacobi_iff_spectralRadius_lt_one {A : Matrix I I ℂ}
    (hA : IsUnit A) (hdiag : ∀ i : I, A i i ≠ 0) :
    (∀ b x₀ : I → ℂ,
        Tendsto (fun k : ℕ ↦ (A.srjStep 1 b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b))) ↔
      spectralRadius ℂ A.jacobiMatrix < 1 := by
  have h1 := forall_tendsto_srjCycle_iterate_iff_spectralRadius_lt_one hA hdiag [1]
  have hcyc : ∀ b : I → ℂ, A.srjCycle [1] b = A.srjStep 1 b :=
    fun b ↦ funext (srjCycle_singleton A 1 b)
  simp_rw [hcyc] at h1
  simpa only [srjIterMatrix_singleton, srjFactorMatrix_one] using h1

/-- Equation `(4)` (`eqn:error-update`): single-step error propagation
$e^{(n+1)} = ((1 - \omega) I + \omega B_J) e^{(n)}$ around $x^* = A^{-1} b$. -/
theorem srjWeightedError_eq {K : Type*} [Field K] {A : Matrix I I K} (hA : IsUnit A)
    (hdiag : ∀ i : I, A i i ≠ 0) (ω : K) (b x : I → K) :
    A.srjStep ω b x - A⁻¹ *ᵥ b = ((1 - ω) • (1 : Matrix I I K) + ω • A.jacobiMatrix) *ᵥ
      (x - A⁻¹ *ᵥ b) := by
  rw [srjStep_sub_inv_mulVec hA hdiag, srjFactorMatrix_def]

/-- Section 2 (line 22): weighted Jacobi iteration with fixed relaxation factor $\omega$ converges
for all `b` and `x₀` if and only if $\rho((1 - \omega) I + \omega B_J) < 1$. -/
theorem forall_tendsto_weightedJacobi_iff_spectralRadius_lt_one {A : Matrix I I ℂ}
    (hA : IsUnit A) (hdiag : ∀ i : I, A i i ≠ 0) (ω : ℂ) :
    (∀ b x₀ : I → ℂ,
        Tendsto (fun k : ℕ ↦ (A.srjStep ω b)^[k] x₀) atTop (nhds (A⁻¹ *ᵥ b))) ↔
      spectralRadius ℂ (srjFactorMatrix A.jacobiMatrix ω) < 1 := by
  have h1 := forall_tendsto_srjCycle_iterate_iff_spectralRadius_lt_one hA hdiag [ω]
  have hcyc : ∀ b : I → ℂ, A.srjCycle [ω] b = A.srjStep ω b :=
    fun b ↦ funext (srjCycle_singleton A ω b)
  simp_rw [hcyc] at h1
  simpa only [srjIterMatrix_singleton] using h1

/-- Section 2 (line 22): pure overrelaxation ($\omega > 1$) amplifies eigenvalue $-1$ by magnitude
$|(1 - \omega) + \omega(-1)| = 2\omega - 1 > 1$, so whenever $-1 \in \mathrm{spectrum}\ \mathbb{C}\
B$ the weighted Jacobi iteration matrix $B_\omega$ has spectral radius strictly exceeding $1$. -/
theorem overrelaxation_diverges_at_neg_one [Nonempty I] {B : Matrix I I ℂ}
    (hneg : (-1 : ℂ) ∈ spectrum ℂ B) {ω : ℝ} (hω : 1 < ω) :
    1 < |(1 - ω) + ω * (-1)| ∧ 1 < spectralRadius ℂ (srjFactorMatrix B (ω : ℂ)) := by
  have habs : 1 < |(1 - ω) + ω * (-1)| := by
    rw [show (1 - ω) + ω * (-1) = -(2 * ω - 1) by ring, abs_neg, abs_of_pos (by linarith)]
    linarith
  refine ⟨habs, ?_⟩
  rw [← srjIterMatrix_singleton, spectralRadius, quasispectrum_eq_spectrum_union_zero, iSup_union]
  have hmem : ((srjAmplificationPoly [(ω : ℂ)]).eval (-1)) ∈
      spectrum ℂ (srjIterMatrix B [(ω : ℂ)]) := by
    rw [spectrum_srjIterMatrix]; exact ⟨-1, hneg, rfl⟩
  have hle : (‖(srjAmplificationPoly [(ω : ℂ)]).eval (-1)‖₊ : ENNReal) ≤
      (⨆ a ∈ spectrum ℂ (srjIterMatrix B [(ω : ℂ)]), (‖a‖₊ : ENNReal)) ⊔
        ⨆ a ∈ ({0} : Set ℂ), (‖a‖₊ : ENNReal) :=
    le_sup_of_le_left (le_iSup₂_of_le _ hmem le_rfl)
  have heval : ‖(srjAmplificationPoly [(ω : ℂ)]).eval (-1)‖₊ = ‖(1 - ω) + ω * (-1)‖₊ := by
    apply NNReal.eq
    simp only [coe_nnNorm, srjAmplificationPoly_eval, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one]
    rw [show (1 - (ω : ℂ)) + (ω : ℂ) * (-1) = (((1 - ω) + ω * (-1) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real]
  rw [heval] at hle
  exact (show (1 : ENNReal) < (‖(1 - ω) + ω * (-1)‖₊ : ENNReal) by exact_mod_cast habs).trans_le hle

/-- Equation `(5)`: one $M$-step SRJ cycle evolves the error by the ordered product
$B_{\mathrm{SRJ}} = \prod_{i=1}^M ((1 - \omega_i) I + \omega_i B_J)$. -/
theorem srjCycleError_eq {K : Type*} [Field K] {A : Matrix I I K} (hA : IsUnit A)
    (hdiag : ∀ i : I, A i i ≠ 0) (ω : List K) (b x : I → K) :
    A.srjCycle ω b x - A⁻¹ *ᵥ b =
      (ω.map fun w ↦ (1 - w) • (1 : Matrix I I K) + w • A.jacobiMatrix).prod *ᵥ (x - A⁻¹ *ᵥ b) := by
  rw [srjCycle_sub_inv_mulVec hA hdiag, srjIterMatrix_def]
  congr 3
  funext w
  exact srjFactorMatrix_def A.jacobiMatrix w

/-- Single-factor eigenvector action: if $B v = \lambda v$, then
$((1 - \omega) I + \omega B) v = ((1 - \omega) + \omega \lambda) v$. -/
theorem srjFactor_mulVec_eigenvector {R : Type*} [CommRing R] (B : Matrix I I R) (ω μ : R)
    {v : I → R} (hv : B *ᵥ v = μ • v) :
    srjFactorMatrix B ω *ᵥ v = ((1 - ω) + ω * μ) • v := by
  rw [srjFactorMatrix_def, add_mulVec, smul_mulVec, one_mulVec, smul_mulVec, hv, smul_smul,
    add_smul]

/-- Equations `(11)`–`(14)` (`eqn:eigen-srj-1`, `eqn:eigen-srj-2`, `eqn:amplification-M-scheme`):
if $B_J v = \lambda_J v$, then $B_{\mathrm{SRJ}} v = G_M(\lambda_J) v$. -/
theorem srjIterMatrix_mulVec_eigenvector {R : Type*} [CommRing R] (B : Matrix I I R) (ω : List R)
    {μ : R} {v : I → R} (hv : B *ᵥ v = μ • v) :
    srjIterMatrix B ω *ᵥ v = (srjAmplificationPoly ω).eval μ • v := by
  induction ω with
  | nil => simp
  | cons w ws ih =>
    rw [srjIterMatrix_cons, ← mulVec_mulVec, ih, mulVec_smul, srjFactor_mulVec_eigenvector B w μ hv,
      smul_smul, srjAmplificationPoly_cons, eval_mul, eval_add, eval_C, eval_mul, eval_C, eval_X,
      mul_comm ((1 - w) + w * μ)]

private lemma srjIterMatrix_pow_mulVec_eigenvector {R : Type*} [CommRing R] (B : Matrix I I R)
    (ω : List R) {μ : R} {v : I → R} (hv : B *ᵥ v = μ • v) (k : ℕ) :
    srjIterMatrix B ω ^ k *ᵥ v = ((srjAmplificationPoly ω).eval μ) ^ k • v := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, srjIterMatrix_mulVec_eigenvector B ω hv,
      smul_smul, pow_succ]

/-- Equations `(6)`–`(10)` (`eqn:error-analysis-1`–`eqn:error-analysis-end`): if the initial error
decomposes into Jacobi eigenvectors $e^{(0)} = \sum_{j \in s} a_j v_j$ with
$B_J v_j = \lambda_j v_j$, after $k$ SRJ cycles the error equals
$\sum_{j \in s} a_j G_M(\lambda_j)^k v_j$. -/
theorem srjEigenmode_evolution {K : Type*} [Field K] {A : Matrix I I K} (hA : IsUnit A)
    (hdiag : ∀ i : I, A i i ≠ 0) (ω : List K) (b x₀ : I → K) {J : Type*} (s : Finset J)
    (a : J → K) (μ : J → K) (v : J → I → K) (heig : ∀ j ∈ s, A.jacobiMatrix *ᵥ v j = μ j • v j)
    (he0 : x₀ - A⁻¹ *ᵥ b = ∑ j ∈ s, a j • v j) (k : ℕ) :
    (A.srjCycle ω b)^[k] x₀ - A⁻¹ *ᵥ b =
      ∑ j ∈ s, (a j * ((srjAmplificationPoly ω).eval (μ j)) ^ k) • v j := by
  rw [srjCycle_iterate_sub_inv_mulVec hA hdiag, he0]
  have hlin : ∀ t : Finset J, (∀ j ∈ t, A.jacobiMatrix *ᵥ v j = μ j • v j) →
      (srjIterMatrix A.jacobiMatrix ω) ^ k *ᵥ (∑ j ∈ t, a j • v j) =
        ∑ j ∈ t, (a j * ((srjAmplificationPoly ω).eval (μ j)) ^ k) • v j := by
    intro t ht
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | @insert j₀ t' hj₀ ih =>
      rw [Finset.sum_insert hj₀, mulVec_add, mulVec_smul,
        ih (fun j hj ↦ ht j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hj₀,
        srjIterMatrix_pow_mulVec_eigenvector _ _ (ht j₀ (Finset.mem_insert_self j₀ t')) k,
        smul_smul]
  exact hlin s heig

/-- Equation `(15)` (`eqn:srj-convergence`): on any nonempty finite index set `I`, the spectral
radius of `srjIterMatrix B ω` equals the supremum of `‖(srjAmplificationPoly ω).eval z‖₊` over
all eigenvalues `z ∈ spectrum ℂ B`. -/
theorem spectralRadius_srjIterMatrix_eq_sSup [Nonempty I] (B : Matrix I I ℂ) (ω : List ℂ) :
    spectralRadius ℂ (srjIterMatrix B ω) =
      ⨆ z ∈ spectrum ℂ B, (‖(srjAmplificationPoly ω).eval z‖₊ : ENNReal) := by
  rw [spectralRadius, quasispectrum_eq_spectrum_union_zero, iSup_union, spectrum_srjIterMatrix,
    iSup_image]
  simp

end JacobiAndSRJDerivation

/-! ### 2. Symmetric Chebyshev Affine Transformation (Eqs. 16–18) -/

section SymmetricAffineTransformation

/-- Section 2 (line 80): Chebyshev scale parameter $\lambda^*(M) = \cosh(\mathrm{arcosh}(3) / M)$
satisfying $T_M(\lambda^*(M)) = 3$ for $M \ge 1$. -/
noncomputable def srjLambdaStar (M : ℕ) : ℝ :=
  Real.cosh (Real.arcosh 3 / (M : ℝ))

theorem srjLambdaStar_def (M : ℕ) :
    srjLambdaStar M = Real.cosh (Real.arcosh 3 / (M : ℝ)) := by rfl

@[simp, grind =]
theorem srjLambdaStar_one : srjLambdaStar 1 = 3 := by
  rw [srjLambdaStar_def, Nat.cast_one, div_one, Real.cosh_arcosh (by norm_num)]

theorem one_le_srjLambdaStar (M : ℕ) : 1 ≤ srjLambdaStar M := by
  rw [srjLambdaStar_def]
  exact Real.one_le_cosh _

theorem one_lt_srjLambdaStar {M : ℕ} (hM : 1 ≤ M) : 1 < srjLambdaStar M := by
  rw [srjLambdaStar_def, ← Real.cosh_zero]
  have harc : 0 < Real.arcosh 3 := Real.arcosh_pos (by norm_num)
  have hdiv : 0 < Real.arcosh 3 / (M : ℝ) := div_pos harc (Nat.cast_pos.mpr hM)
  exact Real.cosh_strictMonoOn le_rfl hdiv.le hdiv

theorem srjLambdaStar_strictAntiOn : StrictAntiOn srjLambdaStar {M : ℕ | 1 ≤ M} := by
  intro m hm n hn hmn
  rw [srjLambdaStar_def, srjLambdaStar_def]
  have harc : 0 < Real.arcosh 3 := Real.arcosh_pos (by norm_num)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hdiv : Real.arcosh 3 / (n : ℝ) < Real.arcosh 3 / (m : ℝ) :=
    div_lt_div_of_pos_left harc hm_pos (Nat.cast_lt.mpr hmn)
  exact Real.cosh_strictMonoOn (div_nonneg harc.le hn_pos.le) (div_nonneg harc.le hm_pos.le) hdiv

/-- Exact Chebyshev normalization $T_M(\lambda^*(M)) = 3$ for every $M \ge 1$. -/
@[simp, grind =]
theorem eval_T_srjLambdaStar {M : ℕ} (hM : 1 ≤ M) :
    (Chebyshev.T ℝ M).eval (srjLambdaStar M) = 3 := by
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [srjLambdaStar_def, Chebyshev.T_real_cosh, Int.cast_natCast, mul_div_cancel₀ _ hM_ne,
    Real.cosh_arcosh (by norm_num)]

/-- Equation `(18)` (`eqn:transformation`): upper bound $\lambda_{\max}(M) = (3 - \lambda^*(M)) /
(1 + \lambda^*(M))$ of the $\pm 1/3$ attenuation interval $[-1, \lambda_{\max}(M)]$. -/
noncomputable def srjLambdaMax (M : ℕ) : ℝ :=
  (3 - srjLambdaStar M) / (1 + srjLambdaStar M)

theorem srjLambdaMax_def (M : ℕ) :
    srjLambdaMax M = (3 - srjLambdaStar M) / (1 + srjLambdaStar M) := by rfl

@[simp, grind =]
theorem srjLambdaMax_one : srjLambdaMax 1 = 0 := by
  rw [srjLambdaMax_def, srjLambdaStar_one]; norm_num

theorem neg_one_lt_srjLambdaMax {M : ℕ} (hM : 1 ≤ M) : -1 < srjLambdaMax M := by
  have hls_le : srjLambdaStar M ≤ 3 := by
    rcases (Nat.eq_or_lt_of_le hM) with rfl | hgt
    · rw [srjLambdaStar_one]
    · exact (srjLambdaStar_strictAntiOn (by decide : 1 ≤ 1) hM hgt).le.trans_eq srjLambdaStar_one
  have hden : 0 < 1 + srjLambdaStar M := by linarith [one_lt_srjLambdaStar hM]
  rw [srjLambdaMax_def, lt_div_iff₀ hden]
  linarith

theorem srjLambdaMax_lt_one {M : ℕ} (hM : 1 ≤ M) : srjLambdaMax M < 1 := by
  have hgt : 1 < srjLambdaStar M := one_lt_srjLambdaStar hM
  have hden : 0 < 1 + srjLambdaStar M := by linarith
  rw [srjLambdaMax_def, div_lt_one hden]
  linarith

theorem srjLambdaMax_strictMonoOn : StrictMonoOn srjLambdaMax {M : ℕ | 1 ≤ M} := by
  intro m hm n hn hmn
  have hlt := srjLambdaStar_strictAntiOn hm hn hmn
  have hm_pos : 0 < 1 + srjLambdaStar m := by linarith [one_lt_srjLambdaStar hm]
  have hn_pos : 0 < 1 + srjLambdaStar n := by linarith [one_lt_srjLambdaStar hn]
  rw [srjLambdaMax_def, srjLambdaMax_def, div_lt_div_iff₀ hm_pos hn_pos]
  nlinarith

/-- Equation `(16)` (`eqn:transformation`): forward affine transformation
$f_M(\lambda) = \frac{(\lambda^*(M) + 1)\lambda + (\lambda^*(M) - 1)}{2}$. -/
noncomputable def srjForwardAffine (M : ℕ) (x : ℝ) : ℝ :=
  ((srjLambdaStar M + 1) * x + (srjLambdaStar M - 1)) / 2

theorem srjForwardAffine_def (M : ℕ) (x : ℝ) :
    srjForwardAffine M x = ((srjLambdaStar M + 1) * x + (srjLambdaStar M - 1)) / 2 := by rfl

/-- Equation `(17)` (`eqn:transformation`): inverse affine transformation
$g_M(y) = \frac{2 y}{1 + \lambda^*(M)} + \frac{1 - \lambda^*(M)}{1 + \lambda^*(M)}$. -/
noncomputable def srjInverseAffine (M : ℕ) (y : ℝ) : ℝ :=
  2 * y / (1 + srjLambdaStar M) + (1 - srjLambdaStar M) / (1 + srjLambdaStar M)

theorem srjInverseAffine_def (M : ℕ) (y : ℝ) :
    srjInverseAffine M y =
      2 * y / (1 + srjLambdaStar M) + (1 - srjLambdaStar M) / (1 + srjLambdaStar M) := by rfl

/-- Exact mutual inverse property $f_M(g_M(y)) = y$ and $g_M(f_M(x)) = x$ for all $M$. -/
theorem srjForwardAffine_comp_inverse (M : ℕ) (x y : ℝ) :
    srjForwardAffine M (srjInverseAffine M y) = y ∧
      srjInverseAffine M (srjForwardAffine M x) = x := by
  have hden : 1 + srjLambdaStar M ≠ 0 := by linarith [one_le_srjLambdaStar M]
  rw [srjForwardAffine_def, srjInverseAffine_def, srjForwardAffine_def, srjInverseAffine_def]
  constructor <;> (field_simp [hden]; ring)

@[simp, grind =]
theorem srjInverseAffine_eval_one (M : ℕ) : srjInverseAffine M 1 = srjLambdaMax M := by
  have hden : 1 + srjLambdaStar M ≠ 0 := by linarith [one_le_srjLambdaStar M]
  rw [srjInverseAffine_def, srjLambdaMax_def]; field_simp [hden]; ring

@[simp, grind =]
theorem srjInverseAffine_eval_neg_one (M : ℕ) : srjInverseAffine M (-1) = -1 := by
  have hden : 1 + srjLambdaStar M ≠ 0 := by linarith [one_le_srjLambdaStar M]
  rw [srjInverseAffine_def]; field_simp [hden]; ring

@[simp, grind =]
theorem srjForwardAffine_eval_one (M : ℕ) : srjForwardAffine M 1 = srjLambdaStar M := by
  rw [srjForwardAffine_def]; ring

/-- Equation `(16)` (`eqn:transformation`): symmetric Chebyshev SRJ amplification polynomial
$G_M(\lambda) = T_M(f_M(\lambda)) / 3$, expressed as the $b = 0$ specialization of
`Polynomial.manteuffelEllipsePoly` on $[-1, \lambda_{\max}(M)]$. -/
noncomputable def srjSymChebyshevPoly (M : ℕ) : Polynomial ℝ :=
  manteuffelEllipsePoly M ((srjLambdaMax M - 1) / 2) ((srjLambdaMax M + 1) / 2) 0

theorem srjSymChebyshevPoly_def (M : ℕ) :
    srjSymChebyshevPoly M =
      manteuffelEllipsePoly M ((srjLambdaMax M - 1) / 2) ((srjLambdaMax M + 1) / 2) 0 := by rfl

/-- Exact polynomial identity $G_M(X) = \frac{1}{3} T_M(\frac{\lambda^* + 1}{2} X +
\frac{\lambda^* - 1}{2})$ for $M \ge 1$ (`eqn:transformation`). -/
theorem srjSymChebyshevPoly_eq_div_three {M : ℕ} (hM : 1 ≤ M) :
    srjSymChebyshevPoly M =
      C (1 / 3 : ℝ) *
        (Chebyshev.T ℝ M).comp
          (C ((srjLambdaStar M + 1) / 2) * X + C ((srjLambdaStar M - 1) / 2)) := by
  have ha_pos : 0 < (srjLambdaMax M + 1) / 2 := by linarith [neg_one_lt_srjLambdaMax hM]
  have hden : 1 + srjLambdaStar M ≠ 0 := by linarith [one_lt_srjLambdaStar hM]
  have ha_eq : (srjLambdaMax M + 1) / 2 = 2 / (1 + srjLambdaStar M) := by
    rw [srjLambdaMax_def]; field_simp [hden]; ring
  have hxc_eq : (srjLambdaMax M - 1) / 2 = (1 - srjLambdaStar M) / (1 + srjLambdaStar M) := by
    rw [srjLambdaMax_def]; field_simp [hden]; ring
  have hf : manteuffelFocalDist ((srjLambdaMax M + 1) / 2) 0 = 2 / (1 + srjLambdaStar M) := by
    rw [manteuffelFocalDist_zero_right ha_pos.le, ha_eq]
  have harg1 : (1 - (srjLambdaMax M - 1) / 2) /
      manteuffelFocalDist ((srjLambdaMax M + 1) / 2) 0 = srjLambdaStar M := by
    rw [hf, hxc_eq]; field_simp [hden]; ring
  have hlin : C (manteuffelFocalDist ((srjLambdaMax M + 1) / 2) 0)⁻¹ *
      (X - C ((srjLambdaMax M - 1) / 2)) =
      C ((srjLambdaStar M + 1) / 2) * X + C ((srjLambdaStar M - 1) / 2) := by
    rw [hf, hxc_eq]
    ext k
    rcases k with _ | _ | k
    · simp; field_simp [hden]; ring
    · simp; field_simp [hden]; ring
    · simp [coeff_X]
  rw [srjSymChebyshevPoly_def, manteuffelEllipsePoly_def, harg1, eval_T_srjLambdaStar hM, hlin]
  simp [one_div]

/-- Pointwise evaluation $G_M(\lambda) = T_M(f_M(\lambda)) / 3$ for $M \ge 1$. -/
theorem srjSymChebyshevPoly_eval {M : ℕ} (hM : 1 ≤ M) (x : ℝ) :
    (srjSymChebyshevPoly M).eval x = (Chebyshev.T ℝ M).eval (srjForwardAffine M x) / 3 := by
  rw [srjSymChebyshevPoly_eq_div_three hM, eval_mul, eval_C, eval_comp, eval_add, eval_mul, eval_C,
    eval_X, eval_C, srjForwardAffine_def]
  ring_nf

/-- Uniform $1/3$ bound on $[-1, \lambda_{\max}(M)]$ (`fig:amplification_polynomials`): for every
$M \ge 1$ and $x \in [-1, \lambda_{\max}(M)]$, $|G_M(x)| \le 1 / 3$. -/
theorem abs_eval_srjSymChebyshevPoly_le_third {M : ℕ} (hM : 1 ≤ M) {x : ℝ}
    (hx1 : -1 ≤ x) (hx2 : x ≤ srjLambdaMax M) :
    |(srjSymChebyshevPoly M).eval x| ≤ 1 / 3 := by
  have ha : 0 < (srjLambdaMax M + 1) / 2 := by linarith [neg_one_lt_srjLambdaMax hM]
  have hx1_lt : (srjLambdaMax M - 1) / 2 + (srjLambdaMax M + 1) / 2 < 1 := by
    linarith [srjLambdaMax_lt_one hM]
  have hz : (x : ℂ) ∈ Complex.shiftedClosedEllipse ((srjLambdaMax M - 1) / 2)
      ((srjLambdaMax M + 1) / 2) 0 := by
    rw [Complex.mem_shiftedClosedEllipse_zero_minor ha.le]
    refine ⟨Complex.ofReal_im x, ?_⟩
    rw [Complex.ofReal_re, abs_le]
    constructor <;> linarith
  have hle := norm_eval_manteuffelEllipsePoly_le hM le_rfl ha hx1_lt hz
  have hmap : ((srjSymChebyshevPoly M).map Complex.ofRealHom).eval (x : ℂ) =
      (((srjSymChebyshevPoly M).eval x : ℝ) : ℂ) := by
    rw [← Complex.ofRealHom_eq_coe, Polynomial.eval_map_apply, Complex.ofRealHom_eq_coe]
  rw [ ← srjSymChebyshevPoly_def, hmap, Complex.norm_real, Real.norm_eq_abs,
    manteuffelFocalDist_zero_right ha.le, div_self ha.ne'] at hle
  have hden : 1 + srjLambdaStar M ≠ 0 := by linarith [one_lt_srjLambdaStar hM]
  have harg : (1 - (srjLambdaMax M - 1) / 2) / ((srjLambdaMax M + 1) / 2) = srjLambdaStar M := by
    rw [srjLambdaMax_def]; field_simp [hden]; ring
  rw [harg, eval_T_srjLambdaStar hM] at hle
  simpa using hle

/-- Strict attenuation $|G_M(x)| < 1$ across the entire open Jacobi convergence interval $(-1, 1)$
for every $M \ge 1$. -/
theorem abs_eval_srjSymChebyshevPoly_lt_one {M : ℕ} (hM : 1 ≤ M) {x : ℝ}
    (hx1 : -1 < x) (hx2 : x < 1) :
    |(srjSymChebyshevPoly M).eval x| < 1 := by
  have ha : 0 < (srjLambdaMax M + 1) / 2 := by linarith [neg_one_lt_srjLambdaMax hM]
  have hx1_lt : (srjLambdaMax M - 1) / 2 + (srjLambdaMax M + 1) / 2 < 1 := by
    linarith [srjLambdaMax_lt_one hM]
  rw [srjSymChebyshevPoly_def]
  exact abs_eval_manteuffelEllipsePoly_lt_one_of_mem_Ico hM le_rfl ha hx1_lt (by linarith) hx2

/-- Section 2 asymptotic limit (lines 90–91): as $M \to \infty$, $\lambda^*(M) \to 1$. -/
theorem tendsto_srjLambdaStar_one : Tendsto srjLambdaStar atTop (nhds 1) := by
  have hdiv : Tendsto (fun M : ℕ ↦ Real.arcosh 3 / (M : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hcosh := (Real.continuous_cosh.tendsto 0).comp hdiv
  rw [Real.cosh_zero] at hcosh
  exact hcosh.congr fun M ↦ (srjLambdaStar_def M).symm

/-- Section 2 asymptotic limit (lines 90–91): as $M \to \infty$, $\lambda_{\max}(M) \to 1$. -/
theorem tendsto_srjLambdaMax_one : Tendsto srjLambdaMax atTop (nhds 1) := by
  have hnum : Tendsto (fun M : ℕ ↦ 3 - srjLambdaStar M) atTop (nhds (3 - 1)) :=
    tendsto_const_nhds.sub tendsto_srjLambdaStar_one
  have hden : Tendsto (fun M : ℕ ↦ 1 + srjLambdaStar M) atTop (nhds (1 + 1)) :=
    tendsto_const_nhds.add tendsto_srjLambdaStar_one
  have hquot := hnum.div hden (by norm_num)
  have h1 : ((3 : ℝ) - 1) / (1 + 1) = 1 := by norm_num
  rw [h1] at hquot
  exact hquot.congr fun M ↦ (srjLambdaMax_def M).symm

end SymmetricAffineTransformation

/-! ### 3. Tables 1–2 and Complex Unit-Disk Analysis (`fig:M1_complex`–`fig:M7_complex`) -/

section Section2TablesAndComplexDisk

/-- Table 1 (`tab:amplification-polynomials-table`, $M = 1$): exact polynomial identity
$G_1(\lambda) = \frac{2}{3}\lambda + \frac{1}{3}$ and $\lambda_{\max}(1) = 0$. -/
theorem srjSymTable1M1 :
    srjSymChebyshevPoly 1 = C (2 / 3 : ℝ) * X + C (1 / 3 : ℝ) ∧ srjLambdaMax 1 = 0 := by
  refine ⟨?_, srjLambdaMax_one⟩
  rw [srjSymChebyshevPoly_eq_div_three (by decide), srjLambdaStar_one]
  have hT1 : Chebyshev.T ℝ ((1 : ℕ) : ℤ) = X := Chebyshev.T_one ℝ
  rw [hT1, X_comp]
  ext k
  rcases k with _ | _ | k <;> simp <;> ring

/-- Table 1 (`tab:amplification-polynomials-table`, $M = 2$): exact $\lambda^*(2) = \sqrt{2}$,
affine coefficients $1.2071$ and $0.2071$, and $\lambda_{\max}(2) \approx 0.6569$. -/
theorem srjSymTable1M2 :
    srjLambdaStar 2 = Real.sqrt 2 ∧
      |(srjLambdaStar 2 + 1) / 2 - 1.2071| < 5 / 100000 ∧
      |(srjLambdaStar 2 - 1) / 2 - 0.2071| < 5 / 100000 ∧
      |srjLambdaMax 2 - 0.6569| < 5 / 100000 := by
  have hT2 : Chebyshev.T ℝ ((2 : ℕ) : ℤ) = Chebyshev.T ℝ 2 := rfl
  have h2 : srjLambdaStar 2 = Real.sqrt 2 := by
    have hT := eval_T_srjLambdaStar (M := 2) (by decide)
    rw [hT2, Chebyshev.T_two] at hT
    have hsq : srjLambdaStar 2 ^ 2 = 2 := by
      simp only [eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X, eval_one] at hT; linarith
    have hpos : 0 < srjLambdaStar 2 := lt_trans zero_lt_one (one_lt_srjLambdaStar (by decide))
    rw [← Real.sqrt_sq hpos.le, hsq]
  have hlo : (1414213 / 1000000 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1414213 / 1000000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hhi : Real.sqrt 2 < 1414214 / 1000000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1414214 / 1000000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨h2, ?_, ?_, ?_⟩
  · rw [h2, abs_lt]; constructor <;> linarith
  · rw [h2, abs_lt]; constructor <;> linarith
  · rw [srjLambdaMax_def, h2, abs_lt]
    have hd : (0 : ℝ) < 1 + Real.sqrt 2 := by linarith
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hd]; linarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hd]; linarith

private lemma strictMonoOn_eval_T {M : ℕ} (hM : 1 ≤ M) :
    StrictMonoOn (fun x : ℝ ↦ (Chebyshev.T ℝ M).eval x) (Set.Ici 1) := by
  intro x hx y hy hxy
  let α := Real.arcosh x
  let β := Real.arcosh y
  have hα_lt : α < β :=
    (Real.arcosh_lt_arcosh (zero_lt_one.trans_le hx) (zero_lt_one.trans_le hy)).mpr hxy
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  calc
    (Chebyshev.T ℝ M).eval x
      = Real.cosh ((M : ℝ) * α) := by
          rw [← Real.cosh_arcosh hx, Chebyshev.T_real_cosh, Int.cast_natCast]
    _ < Real.cosh ((M : ℝ) * β) :=
          Real.cosh_strictMonoOn (mul_nonneg hM_pos.le (Real.arcosh_nonneg hx))
            (mul_nonneg hM_pos.le (Real.arcosh_nonneg hy)) (mul_lt_mul_of_pos_left hα_lt hM_pos)
    _ = (Chebyshev.T ℝ M).eval y := by
          rw [← Real.cosh_arcosh hy, Chebyshev.T_real_cosh, Int.cast_natCast]

/-- Table 1 (`tab:amplification-polynomials-table`, $M = 3$): 4-decimal verification of
$(\lambda^*(3) + 1)/2 \approx 1.0888$, $(\lambda^*(3) - 1)/2 \approx 0.0888$, and
$\lambda_{\max}(3) \approx 0.8368$. -/
theorem srjSymTable1M3 :
    |(srjLambdaStar 3 + 1) / 2 - 1.0888| < 5 / 100000 ∧
      |(srjLambdaStar 3 - 1) / 2 - 0.0888| < 5 / 100000 ∧
      |srjLambdaMax 3 - 0.8368| < 5 / 100000 := by
  have hT3_eq (x : ℝ) : (Chebyshev.T ℝ ((3 : ℕ) : ℤ)).eval x = 4 * x ^ 3 - 3 * x := by
    have h3 : Chebyshev.T ℝ 3 = 2 * X * Chebyshev.T ℝ 2 - Chebyshev.T ℝ 1 :=
      Chebyshev.T_add_two ℝ 1
    change (Chebyshev.T ℝ 3).eval x = _
    rw [h3, Chebyshev.T_two, Chebyshev.T_one]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X, eval_one]; ring
  have hmono := strictMonoOn_eval_T (M := 3) (by decide)
  have hls_mem : srjLambdaStar 3 ∈ Set.Ici 1 := one_le_srjLambdaStar 3
  have hT_ls := eval_T_srjLambdaStar (M := 3) (by decide)
  have hlo : (1.17765 : ℝ) < srjLambdaStar 3 := by
    by_contra! hle
    have hlt := hmono.le_iff_le hls_mem (by norm_num : (1 : ℝ) ≤ 1.17765) |>.mpr hle
    rw [hT_ls, hT3_eq] at hlt; norm_num at hlt
  have hhi : srjLambdaStar 3 < 1.17766 := by
    by_contra! hge
    have hle := hmono.le_iff_le (by norm_num : (1 : ℝ) ≤ 1.17766) hls_mem |>.mpr hge
    rw [hT_ls, hT3_eq] at hle; norm_num at hle
  refine ⟨by rw [abs_lt]; constructor <;> linarith, by rw [abs_lt]; constructor <;> linarith, ?_⟩
  rw [srjLambdaMax_def, abs_lt]
  have hd : 0 < 1 + srjLambdaStar 3 := by linarith
  exact ⟨by rw [lt_sub_iff_add_lt, lt_div_iff₀ hd]; linarith,
    by rw [sub_lt_iff_lt_add, div_lt_iff₀ hd]; linarith⟩

/-- Table 1 (`tab:amplification-polynomials-table`, $M = 5$): 4-decimal verification of
$(\lambda^*(5) + 1)/2 \approx 1.0314$, $(\lambda^*(5) - 1)/2 \approx 0.0314$, and
$\lambda_{\max}(5) \approx 0.9391$. -/
theorem srjSymTable1M5 :
    |(srjLambdaStar 5 + 1) / 2 - 1.0314| < 5 / 100000 ∧
      |(srjLambdaStar 5 - 1) / 2 - 0.0314| < 5 / 100000 ∧
      |srjLambdaMax 5 - 0.9391| < 5 / 100000 := by
  have hT5_eq (x : ℝ) :
      (Chebyshev.T ℝ ((5 : ℕ) : ℤ)).eval x = 16 * x ^ 5 - 20 * x ^ 3 + 5 * x := by
    have h3 : Chebyshev.T ℝ 3 = 2 * X * Chebyshev.T ℝ 2 - Chebyshev.T ℝ 1 :=
      Chebyshev.T_add_two ℝ 1
    have h4 : Chebyshev.T ℝ 4 = 2 * X * Chebyshev.T ℝ 3 - Chebyshev.T ℝ 2 :=
      Chebyshev.T_add_two ℝ 2
    have h5 : Chebyshev.T ℝ 5 = 2 * X * Chebyshev.T ℝ 4 - Chebyshev.T ℝ 3 :=
      Chebyshev.T_add_two ℝ 3
    change (Chebyshev.T ℝ 5).eval x = _
    rw [h5, h4, h3, Chebyshev.T_two, Chebyshev.T_one]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X, eval_one]; ring
  have hmono := strictMonoOn_eval_T (M := 5) (by decide)
  have hls_mem : srjLambdaStar 5 ∈ Set.Ici 1 := one_le_srjLambdaStar 5
  have hT_ls := eval_T_srjLambdaStar (M := 5) (by decide)
  have hlo : (1.06279 : ℝ) < srjLambdaStar 5 := by
    by_contra! hle
    have hlt := hmono.le_iff_le hls_mem (by norm_num : (1 : ℝ) ≤ 1.06279) |>.mpr hle
    rw [hT_ls, hT5_eq] at hlt; norm_num at hlt
  have hhi : srjLambdaStar 5 < 1.06280 := by
    by_contra! hge
    have hle := hmono.le_iff_le (by norm_num : (1 : ℝ) ≤ 1.06280) hls_mem |>.mpr hge
    rw [hT_ls, hT5_eq] at hle; norm_num at hle
  refine ⟨by rw [abs_lt]; constructor <;> linarith, by rw [abs_lt]; constructor <;> linarith, ?_⟩
  rw [srjLambdaMax_def, abs_lt]
  have hd : 0 < 1 + srjLambdaStar 5 := by linarith
  exact ⟨by rw [lt_sub_iff_add_lt, lt_div_iff₀ hd]; linarith,
    by rw [sub_lt_iff_lt_add, div_lt_iff₀ hd]; linarith⟩

/-- Table 2 (`tab:srj-schemes`) relaxation schedules for $M \in \{1, 2, 3, 5, 7\}$. -/
def srjSymTable2Schemes (M : ℕ) : List ℝ :=
  match M with
  | 1 => [0.66666667]
  | 2 => [1.70710678, 0.56903559]
  | 3 => [3.49402108, 0.53277784, 0.92457411]
  | 5 => [9.23070105, 0.51215173, 0.97045899, 0.62486988, 2.1713295]
  | 7 => [17.84007924, 0.50624677, 0.9845549, 1.69891732, 0.56014439, 4.06304526, 0.69311375]
  | _ => []

@[simp]
theorem srjSymTable2Schemes_seven :
    srjSymTable2Schemes 7 =
      [17.84007924, 0.50624677, 0.9845549, 1.69891732, 0.56014439, 4.06304526, 0.69311375] := by
  rfl

theorem srjSymTable2Schemes_lengths :
    (srjSymTable2Schemes 1).length = 1 ∧
      (srjSymTable2Schemes 2).length = 2 ∧
      (srjSymTable2Schemes 3).length = 3 ∧
      (srjSymTable2Schemes 5).length = 5 ∧
      (srjSymTable2Schemes 7).length = 7 := by
  decide

/-- **Errata witness (`sec2-derivation.tex`, Figure 2(a) `fig:M1_complex` vs caption
`fig:amplification_comparison`)**: for $M = 1$, both the exact symmetric amplification polynomial
$G_1(z) = \frac{2}{3} z + \frac{1}{3}$ and the 8-digit Table 2 weight $\omega_1 = 0.66666667$ are
*strictly bounded by $1$* throughout the entire open complex unit disk $\{z \in \mathbb{C} \mid
\|z\| < 1\}$. -/
theorem norm_eval_srjSymChebyshevPoly_one_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    ‖((srjSymChebyshevPoly 1).map Complex.ofRealHom).eval z‖ < 1 ∧
      ‖(srjAmplificationPoly ((srjSymTable2Schemes 1).map Complex.ofReal)).eval z‖ < 1 := by
  constructor
  · rw [srjSymTable1M1.1]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
      eval_add, eval_mul, eval_C, eval_X, Complex.ofRealHom_eq_coe]
    calc
      ‖((2 / 3 : ℝ) : ℂ) * z + ((1 / 3 : ℝ) : ℂ)‖
        ≤ ‖((2 / 3 : ℝ) : ℂ) * z‖ + ‖((1 / 3 : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = (2 / 3 : ℝ) * ‖z‖ + 1 / 3 := by
            rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
              Real.norm_of_nonneg (by norm_num)]
      _ < (2 / 3 : ℝ) * 1 + 1 / 3 := by linarith
      _ = 1 := by norm_num
  · dsimp [srjSymTable2Schemes]
    simp only [List.map_cons, List.map_nil, srjAmplificationPoly_eval, List.prod_cons,
      List.prod_nil, mul_one]
    have hrewrite : (1 - ((0.66666667 : ℝ) : ℂ)) + ((0.66666667 : ℝ) : ℂ) * z =
        ((0.33333333 : ℝ) : ℂ) + ((0.66666667 : ℝ) : ℂ) * z := by
      push_cast; norm_num
    rw [hrewrite]
    calc
      ‖((0.33333333 : ℝ) : ℂ) + ((0.66666667 : ℝ) : ℂ) * z‖
        ≤ ‖((0.33333333 : ℝ) : ℂ)‖ + ‖((0.66666667 : ℝ) : ℂ) * z‖ := norm_add_le _ _
      _ = 0.33333333 + 0.66666667 * ‖z‖ := by
            rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by norm_num),
              Real.norm_of_nonneg (by norm_num)]
      _ < 0.33333333 + 0.66666667 * 1 := by linarith
      _ = 1 := by norm_num

/-- Explicit $M = 2$ unit-disk instability witness (`fig:M2_complex`): at
$z = \frac{9}{10}\mathrm{i}$ ($\|z\| = 9/10 < 1$), both $G_2(z)$ and the Table 2 $M = 2$ scheme
exceed $1$ in magnitude. -/
theorem srjSymPoly_exceeds_one_on_unitDisk_M2 :
    let z : ℂ := ((9 / 10 : ℝ) : ℂ) * Complex.I
    ‖z‖ < 1 ∧
      1 < ‖((srjSymChebyshevPoly 2).map Complex.ofRealHom).eval z‖ ∧
      1 < ‖(srjAmplificationPoly ((srjSymTable2Schemes 2).map Complex.ofReal)).eval z‖ := by
  dsimp only
  set z : ℂ := ((9 / 10 : ℝ) : ℂ) * Complex.I
  have hz : ‖z‖ < 1 := by
    simp only [z, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 10)]
    norm_num
  refine ⟨hz, ?_, ?_⟩
  · have h2 : srjLambdaStar 2 = Real.sqrt 2 := srjSymTable1M2.1
    rw [srjSymChebyshevPoly_eq_div_three (by decide), h2]
    have hT2 : Chebyshev.T ℝ ((2 : ℕ) : ℤ) = Chebyshev.T ℝ 2 := rfl
    rw [hT2, Chebyshev.T_two]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_add,
      Polynomial.map_C, Polynomial.map_ofNat, Polynomial.map_X, Polynomial.map_one,
      Polynomial.map_comp, eval_mul, eval_comp, eval_sub, eval_pow, eval_add, eval_C, eval_X,
      eval_one, eval_ofNat, Complex.ofRealHom_eq_coe]
    let α : ℝ := (Real.sqrt 2 + 1) / 2
    let β : ℝ := (Real.sqrt 2 - 1) / 2
    have hval : ((1 / 3 : ℝ) : ℂ) * (2 * (((α : ℂ) * z + (β : ℂ)) ^ 2) - 1) =
        (((2 * (β ^ 2 - (9 / 10) ^ 2 * α ^ 2) - 1) / 3 : ℝ) : ℂ) +
          (((4 * (9 / 10) * α * β / 3 : ℝ) : ℂ)) * Complex.I := by
      dsimp [z]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    change 1 < ‖((1 / 3 : ℝ) : ℂ) * (2 * (((α : ℂ) * z + (β : ℂ)) ^ 2) - 1)‖
    rw [hval]
    have hre_le := Complex.abs_re_le_norm
      ((((2 * (β ^ 2 - (9 / 10) ^ 2 * α ^ 2) - 1) / 3 : ℝ) : ℂ) +
        (((4 * (9 / 10) * α * β / 3 : ℝ) : ℂ)) * Complex.I)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at hre_le
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hsimple : β ^ 2 - (9 / 10 : ℝ) ^ 2 * α ^ 2 = (57 - 362 * Real.sqrt 2) / 400 := by
      dsimp [α, β]; ring_nf; rw [hsq2]; ring
    have hs_gt : (14 / 10 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14 / 10)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hgt1 : 1 < |(2 * (β ^ 2 - (9 / 10 : ℝ) ^ 2 * α ^ 2) - 1) / 3| := by
      rw [hsimple, lt_abs]; right; linarith
    exact hgt1.trans_le hre_le
  · dsimp [srjSymTable2Schemes]
    simp only [List.map_cons, List.map_nil, srjAmplificationPoly_eval, List.prod_cons,
      List.prod_nil, mul_one]
    have hprod : ((1 - ((1.70710678 : ℝ) : ℂ)) + ((1.70710678 : ℝ) : ℂ) * z) *
        ((1 - ((0.56903559 : ℝ) : ℂ)) + ((0.56903559 : ℝ) : ℂ) * z) =
        ((((1 - 1.70710678) * (1 - 0.56903559) -
          1.70710678 * 0.56903559 * (9 / 10) ^ 2 : ℝ) : ℂ)) +
        ((((1 - 1.70710678) * 0.56903559 * (9 / 10) +
          (1 - 0.56903559) * 1.70710678 * (9 / 10) : ℝ) : ℂ)) * Complex.I := by
      dsimp [z]; push_cast; ring_nf; rw [Complex.I_sq]; ring
    rw [hprod]
    have hre_le := Complex.abs_re_le_norm
      (((((1 - 1.70710678) * (1 - 0.56903559) -
        1.70710678 * 0.56903559 * (9 / 10) ^ 2 : ℝ) : ℂ)) +
      ((((1 - 1.70710678) * 0.56903559 * (9 / 10) +
        (1 - 0.56903559) * 1.70710678 * (9 / 10) : ℝ) : ℂ)) * Complex.I)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at hre_le
    have hgt : (1 : ℝ) < |(1 - 1.70710678) * (1 - 0.56903559) -
        1.70710678 * 0.56903559 * (9 / 10) ^ 2| := by norm_num
    exact hgt.trans_le hre_le

private lemma leadingCoeff_chebyshev_T_nat {M : ℕ} (hM : 1 ≤ M) :
    (Chebyshev.T ℝ M).leadingCoeff = 2 ^ (M - 1) := by
  have hcoeff : ∀ k : ℕ, (Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).coeff (k + 1) = 2 ^ k := by
    intro k
    induction k with
    | zero => change (Chebyshev.T ℝ 1).coeff 1 = 1; rw [Chebyshev.T_one, coeff_X_one]
    | succ m ih =>
      let p := Chebyshev.T ℝ ((m + 1 : ℕ) : ℤ)
      have hrec : Chebyshev.T ℝ ((m + 2 : ℕ) : ℤ) = (p + p) * X - Chebyshev.T ℝ (m : ℤ) := by
        have h := Chebyshev.T_add_two ℝ (m : ℤ)
        dsimp [p]; linear_combination h
      have hzero : (Chebyshev.T ℝ (m : ℤ)).coeff (m + 2) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [Chebyshev.natDegree_T, Int.natAbs_natCast]; omega)
      change (Chebyshev.T ℝ ((m + 2 : ℕ) : ℤ)).coeff (m + 2) = 2 ^ (m + 1)
      rw [hrec, coeff_sub, hzero, sub_zero, coeff_mul_X, coeff_add, ih, pow_succ']
      ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  rw [Polynomial.leadingCoeff, Chebyshev.natDegree_T, Int.natAbs_natCast, Nat.succ_sub_one]
  exact hcoeff k

private lemma alternating_sum_roots_of_unity {M k : ℕ} (hM : 1 ≤ M) (hk : k < M) :
    ∑ j ∈ Finset.range (2 * M),
      (-1 : ℂ) ^ j * (Complex.exp (↑Real.pi * Complex.I * (j : ℂ) / (M : ℂ))) ^ k = 0 := by
  let ξ : ℂ := -Complex.exp (↑Real.pi * Complex.I * (k : ℂ) / (M : ℂ))
  have hterm : ∀ j : ℕ,
      (-1 : ℂ) ^ j * (Complex.exp (↑Real.pi * Complex.I * (j : ℂ) / (M : ℂ))) ^ k = ξ ^ j := by
    intro j
    rw [show ξ ^ j = (-1 : ℂ) ^ j *
        (Complex.exp (↑Real.pi * Complex.I * (k : ℂ) / (M : ℂ))) ^ j from neg_pow _ j,
      ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 2; ring
  simp_rw [hterm]
  have hξ_ne_one : ξ ≠ 1 := by
    intro h1
    have heq : Complex.exp (↑Real.pi * Complex.I * (k : ℂ) / (M : ℂ)) = -1 := by
      dsimp [ξ] at h1; linear_combination -h1
    have hre := congr_arg Complex.re heq
    let θ : ℝ := Real.pi * (k : ℝ) / (M : ℝ)
    have hexp_re : (Complex.exp (↑Real.pi * Complex.I * (k : ℂ) / (M : ℂ))).re = Real.cos θ := by
      rw [show ↑Real.pi * Complex.I * (k : ℂ) / (M : ℂ) = (θ : ℂ) * Complex.I by
        dsimp [θ]; push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos θ,
        ← Complex.ofReal_sin θ]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
    rw [hexp_re, Complex.neg_re, Complex.one_re] at hre
    have hang_nn : 0 ≤ θ :=
      div_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg k)) (Nat.cast_nonneg M)
    have hang_lt : θ < Real.pi := by
      dsimp [θ]; rw [div_lt_iff₀ (Nat.cast_pos.mpr hM)]
      exact mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hk) Real.pi_pos
    have hcos_gt : -1 < Real.cos θ := by
      rw [← Real.cos_pi]
      exact Real.strictAntiOn_cos ⟨hang_nn, hang_lt.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hang_lt
    linarith
  rw [geom_sum_eq hξ_ne_one]
  have hpow : ξ ^ (2 * M) = 1 := by
    rw [show ξ ^ (2 * M) = (-1 : ℂ) ^ (2 * M) *
        (Complex.exp (↑Real.pi * Complex.I * (k : ℂ) / (M : ℂ))) ^ (2 * M) from
          neg_pow _ (2 * M),
      pow_mul (-1 : ℂ) 2 M, neg_one_sq, one_pow, one_mul, ← Complex.exp_nat_mul]
    have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : ((2 * M : ℕ) : ℂ) * (↑Real.pi * Complex.I * (k : ℂ) / (M : ℂ)) =
        (k : ℂ) * (2 * ↑Real.pi * Complex.I) := by push_cast; field_simp [hM_ne]
    rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
  rw [hpow, sub_self, zero_div]

/-- **General complex unit-disk instability for all $M \ge 2$ (`sec2-derivation.tex`,
`fig:amplification_comparison`)**: for every $M \ge 2$, there exists a complex eigenvalue $z$
strictly inside the open unit disk ($\|z\| < 1$) at which $\|G_M(z)\| > 1$. -/
theorem exists_mem_ball_one_lt_norm_srjSymChebyshevPoly {M : ℕ} (hM : 2 ≤ M) :
    ∃ z : ℂ, ‖z‖ < 1 ∧ 1 < ‖((srjSymChebyshevPoly M).map Complex.ofRealHom).eval z‖ := by
  rcases eq_or_lt_of_le hM with rfl | hM3
  · exact ⟨((9 / 10 : ℝ) : ℂ) * Complex.I, srjSymPoly_exceeds_one_on_unitDisk_M2.1,
      srjSymPoly_exceeds_one_on_unitDisk_M2.2.1⟩
  · have hM1 : 1 ≤ M := by omega
    let P : Polynomial ℂ := (srjSymChebyshevPoly M).map Complex.ofRealHom
    let α : ℝ := (srjLambdaStar M + 1) / 2
    have hα_gt1 : 1 < α := by dsimp [α]; linarith [one_lt_srjLambdaStar hM1]
    have hlin_deg : (C α * X + C ((srjLambdaStar M - 1) / 2)).natDegree = 1 := by
      rw [natDegree_add_C, natDegree_C_mul (by linarith), natDegree_X]
    have hlin_lc : (C α * X + C ((srjLambdaStar M - 1) / 2)).leadingCoeff = α := by
      rw [Polynomial.leadingCoeff, hlin_deg]; simp
    have hdeg_real : (srjSymChebyshevPoly M).natDegree = M := by
      rw [srjSymChebyshevPoly_eq_div_three hM1, natDegree_C_mul (by norm_num), natDegree_comp,
        Chebyshev.natDegree_T, Int.natAbs_natCast, hlin_deg, mul_one]
    have hcoeff_real : (srjSymChebyshevPoly M).coeff M = (1 / 3 : ℝ) * 2 ^ (M - 1) * α ^ M := by
      have hlc : (srjSymChebyshevPoly M).leadingCoeff = (1 / 3 : ℝ) * 2 ^ (M - 1) * α ^ M := by
        rw [srjSymChebyshevPoly_eq_div_three hM1, leadingCoeff_mul, leadingCoeff_C,
          leadingCoeff_comp (by rw [hlin_deg]; exact one_ne_zero),
          leadingCoeff_chebyshev_T_nat hM1, Chebyshev.natDegree_T, Int.natAbs_natCast,
          hlin_lc, mul_assoc]
      rwa [Polynomial.leadingCoeff, hdeg_real] at hlc
    have hP_deg : P.natDegree ≤ M := natDegree_map_le.trans hdeg_real.le
    let r : ℝ := 1 - 1 / (5 * (M : ℝ))
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM1
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    have hdiv_lt1 : 1 / (5 * (M : ℝ)) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hr_lt1 : r < 1 := by
      dsimp [r]
      have hpos : 0 < 1 / (5 * (M : ℝ)) := by positivity
      linarith
    have hr_pow : (4 / 5 : ℝ) ≤ r ^ M := by
      have ha_ge : (-2 : ℝ) ≤ -(1 / (5 * (M : ℝ))) := by linarith
      have hbern := one_add_mul_le_pow ha_ge M
      have hsimp : 1 + (M : ℝ) * (-(1 / (5 * (M : ℝ)))) = 4 / 5 := by
        field_simp [hM_pos.ne']; ring
      rw [hsimp] at hbern
      simpa [r, sub_eq_add_neg] using hbern
    let ζ : ℕ → ℂ := fun j ↦ (r : ℂ) * Complex.exp (↑Real.pi * Complex.I * (j : ℂ) / (M : ℂ))
    have hζ_norm : ∀ j : ℕ, ‖ζ j‖ = r := fun j ↦ by
      dsimp [ζ]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
        show ↑Real.pi * Complex.I * (j : ℂ) / (M : ℂ) =
          ((Real.pi * (j : ℝ) / (M : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hsum_eq : ∑ j ∈ Finset.range (2 * M), (-1 : ℂ) ^ j * P.eval (ζ j) =
        ((2 * M : ℕ) : ℂ) * P.coeff M * (r : ℂ) ^ M := by
      have heval : ∀ z : ℂ, P.eval z = ∑ k ∈ Finset.range (M + 1), P.coeff k * z ^ k := fun z ↦
        eval_eq_sum_range' (Nat.lt_succ_of_le hP_deg) z
      simp_rw [heval, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hterm : ∀ k ∈ Finset.range (M + 1),
          ∑ j ∈ Finset.range (2 * M), (-1 : ℂ) ^ j * (P.coeff k * (ζ j) ^ k) =
            if k = M then ((2 * M : ℕ) : ℂ) * P.coeff M * (r : ℂ) ^ M else 0 := by
        intro k hk
        have hk_le : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hpull : ∑ j ∈ Finset.range (2 * M), (-1 : ℂ) ^ j * (P.coeff k * (ζ j) ^ k) =
            P.coeff k * (r : ℂ) ^ k * ∑ j ∈ Finset.range (2 * M),
              (-1 : ℂ) ^ j * (Complex.exp (↑Real.pi * Complex.I * (j : ℂ) / (M : ℂ))) ^ k := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [ζ]; rw [mul_pow]; ring
        rw [hpull]
        rcases eq_or_lt_of_le hk_le with hk_eq | hk_lt
        · subst k
          simp only [↓reduceIte]
          have h1 : ∀ j ∈ Finset.range (2 * M),
              (-1 : ℂ) ^ j * (Complex.exp (↑Real.pi * Complex.I * (j : ℂ) / (M : ℂ))) ^ M = 1 := by
            intro j _
            rw [← Complex.exp_nat_mul]
            have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have harg : (M : ℂ) * (↑Real.pi * Complex.I * (j : ℂ) / (M : ℂ)) =
                (j : ℂ) * (↑Real.pi * Complex.I) := by field_simp [hM_ne]
            rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I, ← mul_pow]
            norm_num
          rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
          ring
        · simp only [hk_lt.ne, ↓reduceIte]
          rw [alternating_sum_roots_of_unity hM1 hk_lt, mul_zero]
      rw [Finset.sum_congr rfl hterm]
      simp
    have hcoeff_gt : (4 / 3 : ℝ) < (srjSymChebyshevPoly M).coeff M := by
      rw [hcoeff_real]
      have hpow2 : (4 : ℝ) ≤ 2 ^ (M - 1) :=
        calc (4 : ℝ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (M - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      have hpow_α : 1 < α ^ M := one_lt_pow₀ hα_gt1 (by omega)
      nlinarith
    have hrhs_gt : (2 * (M : ℝ)) * (16 / 15) < ‖((2 * M : ℕ) : ℂ) * P.coeff M * (r : ℂ) ^ M‖ := by
      have hP_coeff : P.coeff M = (((srjSymChebyshevPoly M).coeff M : ℝ) : ℂ) := by
        dsimp [P]; rw [coeff_map, Complex.ofRealHom_eq_coe]
      rw [hP_coeff, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le, Nat.cast_mul, Nat.cast_ofNat, mul_assoc (2 * (M : ℝ))]
      have hprod_gt : (16 / 15 : ℝ) < (srjSymChebyshevPoly M).coeff M * r ^ M := by nlinarith
      exact mul_lt_mul_of_pos_left hprod_gt (by positivity)
    by_contra! hall
    have hsum_le : ‖∑ j ∈ Finset.range (2 * M), (-1 : ℂ) ^ j * P.eval (ζ j)‖ ≤ 2 * (M : ℝ) :=
      calc
        ‖∑ j ∈ Finset.range (2 * M), (-1 : ℂ) ^ j * P.eval (ζ j)‖
          ≤ ∑ j ∈ Finset.range (2 * M), ‖(-1 : ℂ) ^ j * P.eval (ζ j)‖ := norm_sum_le _ _
        _ = ∑ j ∈ Finset.range (2 * M), ‖P.eval (ζ j)‖ :=
              Finset.sum_congr rfl fun j _ ↦ by
                rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
        _ ≤ ∑ _j ∈ Finset.range (2 * M), (1 : ℝ) :=
              Finset.sum_le_sum fun j _ ↦ hall (ζ j) (by rw [hζ_norm]; exact hr_lt1)
        _ = 2 * (M : ℝ) := by simp [Nat.cast_mul]
    rw [hsum_eq] at hsum_le
    linarith

end Section2TablesAndComplexDisk

end Papers.arxiv_2112_06854

end
