module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagi Buchatsky and Eran Treister, "Full
   waveform inversion using extended and simultaneous sources", arXiv:2102.06014 (v2),
   https://arxiv.org/abs/2102.06014. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_06014.LowRankExtended

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# IRLS Smoothing, Operator Adjoints, and Normal Equations for Low-Rank `Z₁` Subproblems

Formalizes the Iteratively Reweighted Least Squares (IRLS) smoothing of the complex entrywise
$\ell_1$ penalty, its exact smooth gradient and $\varepsilon \to 0^+$ Fréchet derivative limit,
matrix-free forward/adjoint linear operators, and the SPD normal equations for the `Z₁` LASSO
subproblem in Sagi Buchatsky and Eran Treister, *Full waveform inversion using extended and
simultaneous sources* (`arXiv:2102.06014v2`, ``,
``–`` and lines 357–371):

1. **IRLS diagonal weight matrix and smooth surrogate (``)**: `irlsWeightMat`,
   Hermitian symmetry, `PosDef` (`0 < ε`), invertibility and explicit diagonal inverse
   `inv_irlsWeightMat`, `irlsSmoothNorm`, and the $\varepsilon \to 0^+$ value limit
   `tendsto_irlsSmoothNorm_self` (which equals `(1 / 2) * complexEntryL1Norm`).
2. **Smooth IRLS gradient vs. entrywise $\ell_1$ derivative limit**: `irlsSmoothNormDeriv`,
   `irlsSmoothNormCLM`, `hasFDerivAt_irlsSmoothNorm`, `complexEntryL1NormDeriv`,
   `complexEntryL1NormCLM`, `hasFDerivAt_complexEntryL1Norm` (on matrices with all entries nonzero),
   pointwise convergence `tendsto_irlsSmoothNormDeriv`, and operator-norm convergence
   `tendsto_irlsSmoothNormCLM` / `tendsto_fderiv_irlsSmoothNorm_eq_fderiv_complexEntryL1Norm` in
   `Matrix N nEs ℂ →L[ℝ] ℝ`, plus full-objective gradient approximation
   `tendsto_fderiv_irlsObj_eq_fderiv_problemZ1Obj`.
3. **Matrix-free operators and IRLS normal equations (``, ``)**:
   `z1EvalOp` (`Z₁ ↦ (j ↦ T j * Z₁ * Z₂)`), `z1AdjointEvalOp` (`R ↦ ∑ j, (T j)ᴴ * R j * Z₂ᴴ`),
   Frobenius adjointness `z1EvalOp_frobenius_adjoint`, vectorized Kronecker bridges `z1EvalOp_vec`
   and `z1AdjointEvalOp_vec`, quadratic IRLS objective `irlsObj`, normal matrix `irlsNormalMat`,
   matrix-free operator action `irlsNormalMat_mulVec_vec`, right-hand side `irlsRhs`, closed-form
   unique global minimizer `irlsOpt`, left preconditioning `precondIrlsNormalMat_eq`, and
   $O(\varepsilon)$ LASSO majorization bound `problemZ1Obj_irlsOpt_le_add_eps`.
4. **Bridge to `LowRankExtended` and concrete witnesses**: FWI specializations, `Fin 2` positive
   witness `irls_fin_two_witness`, `1 × 1` half-value vs. exact-gradient witness
   `irlsSmoothNorm_value_half_witness_fin_one`, and degenerate-parameter negative witnesses
   `irlsNormalMat_zero_beta_not_posDef_fin_two` and `irlsWeightMat_zero_not_posDef_fin_two`.

## Main declarations

- IRLS weights & surrogate: `Papers.arxiv_2102_06014.irlsWeightMat`,
  `Papers.arxiv_2102_06014.irlsWeightMat_isHermitian`,
  `Papers.arxiv_2102_06014.irlsWeightMat_posDef`,
  `Papers.arxiv_2102_06014.isUnit_irlsWeightMat`,
  `Papers.arxiv_2102_06014.inv_irlsWeightMat`,
  `Papers.arxiv_2102_06014.irlsSmoothNorm`,
  `Papers.arxiv_2102_06014.irlsSmoothNorm_eq_sum`,
  `Papers.arxiv_2102_06014.tendsto_irlsSmoothNorm_self`.
- Gradients & $\varepsilon \to 0^+$ limits: `Papers.arxiv_2102_06014.irlsSmoothNormDeriv`,
  `Papers.arxiv_2102_06014.irlsSmoothNormCLM`,
  `Papers.arxiv_2102_06014.hasFDerivAt_irlsSmoothNorm`,
  `Papers.arxiv_2102_06014.complexEntryL1NormDeriv`,
  `Papers.arxiv_2102_06014.complexEntryL1NormCLM`,
  `Papers.arxiv_2102_06014.hasFDerivAt_complexEntryL1Norm`,
  `Papers.arxiv_2102_06014.tendsto_irlsSmoothNormDeriv`,
  `Papers.arxiv_2102_06014.tendsto_irlsSmoothNormCLM`,
  `Papers.arxiv_2102_06014.tendsto_fderiv_irlsSmoothNorm_eq_fderiv_complexEntryL1Norm`.
- Operators & normal equations: `Papers.arxiv_2102_06014.z1EvalOp`,
  `Papers.arxiv_2102_06014.z1AdjointEvalOp`,
  `Papers.arxiv_2102_06014.z1EvalOp_frobenius_adjoint`,
  `Papers.arxiv_2102_06014.z1EvalOp_vec`, `Papers.arxiv_2102_06014.z1AdjointEvalOp_vec`,
  `Papers.arxiv_2102_06014.irlsObj`, `Papers.arxiv_2102_06014.irlsNormalMat`,
  `Papers.arxiv_2102_06014.irlsNormalMat_posDef`,
  `Papers.arxiv_2102_06014.isUnit_irlsNormalMat`,
  `Papers.arxiv_2102_06014.irlsNormalMat_mulVec_vec`, `Papers.arxiv_2102_06014.irlsRhs`,
  `Papers.arxiv_2102_06014.irlsOpt`,
  `Papers.arxiv_2102_06014.isGlobalMin_irlsObj_iff_eq_irlsOpt`,
  `Papers.arxiv_2102_06014.precondIrlsNormalMat_eq`,
  `Papers.arxiv_2102_06014.tendsto_fderiv_irlsObj_eq_fderiv_problemZ1Obj`,
  `Papers.arxiv_2102_06014.problemZ1Obj_irlsOpt_le_add_eps`.
- FWI bridge & witnesses: `Papers.arxiv_2102_06014.isGlobalMin_irlsObj_fwi_iff`,
  `Papers.arxiv_2102_06014.alm_cycle_le_of_irlsOpt`,
  `Papers.arxiv_2102_06014.irls_fin_two_witness`,
  `Papers.arxiv_2102_06014.irlsSmoothNorm_value_half_witness_fin_one`,
  `Papers.arxiv_2102_06014.irlsNormalMat_zero_beta_not_posDef_fin_two`,
  `Papers.arxiv_2102_06014.irlsWeightMat_zero_not_posDef_fin_two`.

## Source correspondence (`main.tex`)

- `` (358–361): `irlsWeightMat`, `irlsSmoothNorm`, `tendsto_irlsSmoothNorm_self`,
  `irlsSmoothNormDeriv`, `hasFDerivAt_irlsSmoothNorm`, `hasFDerivAt_complexEntryL1Norm`,
  `tendsto_irlsSmoothNormDeriv`, `tendsto_fderiv_irlsSmoothNorm_eq_fderiv_complexEntryL1Norm`,
  `irlsObj`, `irlsNormalMat`, `irlsOpt`, `isGlobalMin_irlsObj_iff_eq_irlsOpt`,
  `tendsto_fderiv_irlsObj_eq_fderiv_problemZ1Obj`.
- `` (362–364): `z1EvalOp`, `z1AdjointEvalOp`,
  `z1EvalOp_frobenius_adjoint`, `z1EvalOp_re_frobenius_adjoint`.
- Lines 365–369: `z1EvalOp_vec`, `z1AdjointEvalOp_vec`, `irlsNormalMat_mulVec_vec`,
  `irlsRhs_eq_sum_kronecker`, `precondIrlsNormalMat_eq`.

## Formalization notes

- Reuses the complex transpose/conjugate-transpose repairs from `LowRankExtended.lean` for
  `` (`Z₂ᵀ ⊗ₖ T` and `1 ⊗ₖ SigmaInv`) and line 367 (`(Z₂ᵀ ⊗ₖ T)ᴴ *ᵥ
  R.vec = (Tᴴ * R * Z₂ᴴ).vec`).
- Notice `` writes `‖vec(Z₁)‖₁ → (1 / 2) ‖vec(Z₁)‖_W²`: its *gradient* matches
  the smooth-locus gradient of `‖vec(Z₁)‖₁` as `ε → 0⁺`, whereas its *value* converges to
  `(1 / 2) ‖vec(Z₁)‖₁` (witnessed on `1 × 1` in `irlsSmoothNorm_value_half_witness_fin_one`).
-/

public section

namespace Papers.arxiv_2102_06014

noncomputable section

open Filter Set Topology
open scoped ComplexConjugate ComplexOrder Kronecker Matrix

private lemma re_ofReal_mul_complex (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma tendsto_finset_sum_local {α ι A : Type*} [AddCommMonoid A] [TopologicalSpace A]
    [ContinuousAdd A] {l : Filter α} (s : Finset ι) {f : ι → α → A} {a : ι → A}
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (𝓝 (a i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert x s hx ih =>
    simp only [Finset.sum_insert hx]
    exact (hf x (Finset.mem_insert_self x s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. IRLS Diagonal Weight Matrix and Smooth Surrogate (``) -/

section IRLSWeights

variable {N nEs : Type*}

/-- IRLS diagonal weight matrix `W = diag((|vec(W₀)| + ε)⁻¹)` matching `Matrix.vec`
indexing `(k, i) ↦ W₀ i k` (``). -/
def irlsWeightMat [DecidableEq N] [DecidableEq nEs] (ε : ℝ) (W₀ : Matrix N nEs ℂ) :
    Matrix (nEs × N) (nEs × N) ℂ :=
  Matrix.diagonal fun p : nEs × N ↦ (((‖W₀ p.2 p.1‖ + ε)⁻¹ : ℝ) : ℂ)

theorem irlsWeightMat_def [DecidableEq N] [DecidableEq nEs] (ε : ℝ) (W₀ : Matrix N nEs ℂ) :
    irlsWeightMat ε W₀ =
      Matrix.diagonal fun p : nEs × N ↦ (((‖W₀ p.2 p.1‖ + ε)⁻¹ : ℝ) : ℂ) := by rfl

@[simp, grind =]
theorem irlsWeightMat_apply [DecidableEq N] [DecidableEq nEs] (ε : ℝ) (W₀ : Matrix N nEs ℂ)
    (p q : nEs × N) :
    irlsWeightMat ε W₀ p q = if p = q then (((‖W₀ p.2 p.1‖ + ε)⁻¹ : ℝ) : ℂ) else 0 := by
  simp [irlsWeightMat_def, Matrix.diagonal_apply]

/-- Hermitian symmetry of `irlsWeightMat` for every real shift `ε` and matrix `W₀`. -/
theorem irlsWeightMat_isHermitian [DecidableEq N] [DecidableEq nEs] (ε : ℝ)
    (W₀ : Matrix N nEs ℂ) : (irlsWeightMat ε W₀).IsHermitian := by
  rw [irlsWeightMat_def]
  exact Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun p ↦ by simp)

/-- Positive semidefiniteness of `irlsWeightMat` whenever `0 ≤ ε`. -/
theorem irlsWeightMat_posSemidef [DecidableEq N] [DecidableEq nEs] {ε : ℝ} (hε : 0 ≤ ε)
    (W₀ : Matrix N nEs ℂ) : (irlsWeightMat ε W₀).PosSemidef := by
  rw [irlsWeightMat_def, Matrix.posSemidef_diagonal_iff]
  intro p
  exact Complex.zero_le_real.mpr (inv_nonneg.mpr (add_nonneg (norm_nonneg _) hε))

/-- Exact characterization of positive definiteness of `irlsWeightMat`. -/
theorem irlsWeightMat_posDef_iff [DecidableEq N] [DecidableEq nEs] (ε : ℝ)
    (W₀ : Matrix N nEs ℂ) :
    (irlsWeightMat ε W₀).PosDef ↔ ∀ i k, 0 < ‖W₀ i k‖ + ε := by
  rw [irlsWeightMat_def, Matrix.posDef_diagonal_iff]
  simp only [Complex.zero_lt_real, inv_pos, Prod.forall]
  exact ⟨fun h i k ↦ h k i, fun h k i ↦ h i k⟩

/-- Positive definiteness of `irlsWeightMat` whenever `0 < ε`. -/
theorem irlsWeightMat_posDef [DecidableEq N] [DecidableEq nEs] {ε : ℝ} (hε : 0 < ε)
    (W₀ : Matrix N nEs ℂ) : (irlsWeightMat ε W₀).PosDef :=
  (irlsWeightMat_posDef_iff ε W₀).mpr fun _ _ ↦ add_pos_of_nonneg_of_pos (norm_nonneg _) hε

/-- Exact invertibility characterization of `irlsWeightMat` on finite index types. -/
theorem isUnit_irlsWeightMat_iff [Fintype N] [Fintype nEs] [DecidableEq N] [DecidableEq nEs]
    (ε : ℝ) (W₀ : Matrix N nEs ℂ) :
    IsUnit (irlsWeightMat ε W₀) ↔ ∀ i k, ‖W₀ i k‖ + ε ≠ 0 := by
  rw [irlsWeightMat_def, Matrix.isUnit_diagonal, Pi.isUnit_iff]
  simp only [isUnit_iff_ne_zero, ne_eq, Complex.ofReal_eq_zero, inv_eq_zero, Prod.forall]
  exact ⟨fun h i k ↦ h k i, fun h k i ↦ h i k⟩

/-- Invertibility of `irlsWeightMat` whenever `0 < ε`. -/
theorem isUnit_irlsWeightMat [Fintype N] [Fintype nEs] [DecidableEq N] [DecidableEq nEs]
    {ε : ℝ} (hε : 0 < ε) (W₀ : Matrix N nEs ℂ) : IsUnit (irlsWeightMat ε W₀) :=
  (irlsWeightMat_posDef hε W₀).isUnit

/-- Explicit inverse of `irlsWeightMat` whenever every denominator `‖W₀ i k‖ + ε` is nonzero. -/
theorem inv_irlsWeightMat [Fintype N] [Fintype nEs] [DecidableEq N] [DecidableEq nEs]
    (ε : ℝ) (W₀ : Matrix N nEs ℂ) (hε : ∀ i k, ‖W₀ i k‖ + ε ≠ 0) :
    (irlsWeightMat ε W₀)⁻¹ = Matrix.diagonal fun p : nEs × N ↦ ((‖W₀ p.2 p.1‖ + ε : ℝ) : ℂ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [irlsWeightMat_def, Matrix.diagonal_mul_diagonal]
  ext p q
  by_cases hpq : p = q
  · subst hpq
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.ofReal_mul]
    rw [inv_mul_cancel₀ (hε p.2 p.1), Complex.ofReal_one]
  · simp [hpq]

/-- Smooth IRLS quadratic surrogate `(1 / 2) * weightedVecNormSq (irlsWeightMat ε W₀) Z₁.vec`
replacing `‖Z₁‖₁` (``). -/
def irlsSmoothNorm [Fintype N] [Fintype nEs] [DecidableEq N] [DecidableEq nEs]
    (ε : ℝ) (W₀ Z₁ : Matrix N nEs ℂ) : ℝ :=
  (1 / 2 : ℝ) * weightedVecNormSq (irlsWeightMat ε W₀) Z₁.vec

theorem irlsSmoothNorm_def [Fintype N] [Fintype nEs] [DecidableEq N] [DecidableEq nEs]
    (ε : ℝ) (W₀ Z₁ : Matrix N nEs ℂ) :
    irlsSmoothNorm ε W₀ Z₁ = (1 / 2 : ℝ) * weightedVecNormSq (irlsWeightMat ε W₀) Z₁.vec := by rfl

/-- Explicit double-sum formula `irlsSmoothNorm ε W₀ Z₁ = (1 / 2) * ∑ i, ∑ k, ‖Z₁ i k‖² /
(‖W₀ i k‖ + ε)`. -/
theorem irlsSmoothNorm_eq_sum [Fintype N] [Fintype nEs] [DecidableEq N] [DecidableEq nEs]
    (ε : ℝ) (W₀ Z₁ : Matrix N nEs ℂ) :
    irlsSmoothNorm ε W₀ Z₁ =
      (1 / 2 : ℝ) * ∑ i : N, ∑ k : nEs, ‖Z₁ i k‖ ^ 2 / (‖W₀ i k‖ + ε) := by
  rw [irlsSmoothNorm_def, weightedVecNormSq_def, irlsWeightMat_def]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Complex.re_sum, Matrix.vec]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hmul : star (Z₁ i k) * ((((‖W₀ i k‖ + ε)⁻¹ : ℝ) : ℂ) * Z₁ i k) =
      (((‖W₀ i k‖ + ε)⁻¹ : ℝ) : ℂ) * (star (Z₁ i k) * Z₁ i k) := by ring
  rw [hmul, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, re_ofReal_mul_complex,
    Complex.ofReal_re, mul_comm, div_eq_mul_inv]

/-- Nonnegativity of `irlsSmoothNorm` whenever `0 ≤ ε`. -/
theorem irlsSmoothNorm_nonneg [Fintype N] [Fintype nEs] [DecidableEq N] [DecidableEq nEs]
    {ε : ℝ} (hε : 0 ≤ ε) (W₀ Z₁ : Matrix N nEs ℂ) : 0 ≤ irlsSmoothNorm ε W₀ Z₁ :=
  mul_nonneg (by norm_num) (weightedVecNormSq_nonneg (irlsWeightMat_posSemidef hε W₀) _)

@[simp, grind =]
theorem irlsSmoothNorm_zero [Fintype N] [Fintype nEs] [DecidableEq N] [DecidableEq nEs]
    (ε : ℝ) (W₀ : Matrix N nEs ℂ) : irlsSmoothNorm ε W₀ 0 = 0 := by
  simp [irlsSmoothNorm_def]

/-- Half-value limit of `irlsSmoothNorm ε Z₁ Z₁` as `ε → 0⁺`: for every `Z₁` (even with zero
entries), `irlsSmoothNorm ε Z₁ Z₁ → (1 / 2) * complexEntryL1Norm Z₁`. -/
theorem tendsto_irlsSmoothNorm_self [Fintype N] [Fintype nEs] [DecidableEq N] [DecidableEq nEs]
    (Z₁ : Matrix N nEs ℂ) :
    Filter.Tendsto (fun ε ↦ irlsSmoothNorm ε Z₁ Z₁) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) * complexEntryL1Norm Z₁)) := by
  simp_rw [irlsSmoothNorm_eq_sum]
  rw [complexEntryL1Norm_eq_sum]
  refine tendsto_const_nhds.mul
    (tendsto_finset_sum_local _ fun i _ ↦ tendsto_finset_sum_local _ fun k _ ↦ ?_)
  by_cases hzik : Z₁ i k = 0
  · simp [hzik]
  · have hnorm_ne : ‖Z₁ i k‖ ≠ 0 := norm_ne_zero_iff.mpr hzik
    have hid : Filter.Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hdiv : Filter.Tendsto (fun ε : ℝ ↦ ‖Z₁ i k‖ ^ 2 / (‖Z₁ i k‖ + ε)) (𝓝[>] 0)
        (𝓝 (‖Z₁ i k‖ ^ 2 / (‖Z₁ i k‖ + 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add hid) (by simpa using hnorm_ne)
    simpa [add_zero, sq, mul_div_cancel_right₀ _ hnorm_ne] using hdiv

end IRLSWeights

/-! ### 2. Smooth IRLS Gradient vs. Entrywise `\ell_1` Derivative Limit -/

section SmoothVsL1Derivative

variable {N nEs : Type*}

/-- Directional derivative of `Z₁ ↦ irlsSmoothNorm ε W₀ Z₁` in direction `H`:
`∑ i, ∑ k, (star (Z₁ i k) * H i k).re / (‖W₀ i k‖ + ε)`. -/
def irlsSmoothNormDeriv [Fintype N] [Fintype nEs]
    (ε : ℝ) (W₀ Z₁ H : Matrix N nEs ℂ) : ℝ :=
  ∑ i : N, ∑ k : nEs, (star (Z₁ i k) * H i k).re / (‖W₀ i k‖ + ε)

theorem irlsSmoothNormDeriv_def [Fintype N] [Fintype nEs]
    (ε : ℝ) (W₀ Z₁ H : Matrix N nEs ℂ) :
    irlsSmoothNormDeriv ε W₀ Z₁ H =
      ∑ i : N, ∑ k : nEs, (star (Z₁ i k) * H i k).re / (‖W₀ i k‖ + ε) := by rfl

/-- Vectorized inner-product form `irlsSmoothNormDeriv ε W₀ Z₁ H =
Re (star (irlsWeightMat ε W₀ *ᵥ Z₁.vec) ⬝ᵥ H.vec)`. -/
theorem irlsSmoothNormDeriv_eq_vec_dot [Fintype N] [Fintype nEs] [DecidableEq N] [DecidableEq nEs]
    (ε : ℝ) (W₀ Z₁ H : Matrix N nEs ℂ) :
    irlsSmoothNormDeriv ε W₀ Z₁ H =
      Complex.re (star (irlsWeightMat ε W₀ *ᵥ Z₁.vec) ⬝ᵥ H.vec) := by
  rw [irlsSmoothNormDeriv_def, irlsWeightMat_def]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, Matrix.vec, Complex.re_sum]
  conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
  rw [mul_assoc, re_ofReal_mul_complex, div_eq_mul_inv, mul_comm]

/-- Continuous `ℝ`-linear functional `H ↦ irlsSmoothNormDeriv ε W₀ Z₁ H` on `Matrix N nEs ℂ`. -/
def irlsSmoothNormCLM [Fintype N] [Fintype nEs] (ε : ℝ) (W₀ Z₁ : Matrix N nEs ℂ) :
    Matrix N nEs ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := irlsSmoothNormDeriv ε W₀ Z₁
      map_add' := fun H₁ H₂ ↦ by
        simp only [irlsSmoothNormDeriv_def, Matrix.add_apply, mul_add, Complex.add_re, add_div,
          Finset.sum_add_distrib]
      map_smul' := fun c H ↦ by
        simp only [irlsSmoothNormDeriv_def, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
          mul_left_comm (star (Z₁ _ _)) (c : ℂ), re_ofReal_mul_complex, mul_div_assoc,
          ← Finset.mul_sum, RingHom.id_apply] }

theorem irlsSmoothNormCLM_def [Fintype N] [Fintype nEs] (ε : ℝ) (W₀ Z₁ : Matrix N nEs ℂ) :
    irlsSmoothNormCLM ε W₀ Z₁ =
      LinearMap.toContinuousLinearMap
        { toFun := irlsSmoothNormDeriv ε W₀ Z₁
          map_add' := fun H₁ H₂ ↦ by
            simp only [irlsSmoothNormDeriv_def, Matrix.add_apply, mul_add, Complex.add_re,
              add_div, Finset.sum_add_distrib]
          map_smul' := fun c H ↦ by
            simp only [irlsSmoothNormDeriv_def, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
              mul_left_comm (star (Z₁ _ _)) (c : ℂ), re_ofReal_mul_complex, mul_div_assoc,
              ← Finset.mul_sum, RingHom.id_apply] } := by rfl

@[simp, grind =]
theorem irlsSmoothNormCLM_apply [Fintype N] [Fintype nEs] (ε : ℝ) (W₀ Z₁ H : Matrix N nEs ℂ) :
    irlsSmoothNormCLM ε W₀ Z₁ H = irlsSmoothNormDeriv ε W₀ Z₁ H := by rfl

private def entryProjCLM [Fintype N] [Fintype nEs] (i : N) (k : nEs) :
    Matrix N nEs ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Z ↦ Z i k
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun c _ ↦ by simp [Complex.real_smul] }

private lemma entryProjCLM_apply [Fintype N] [Fintype nEs] (i : N) (k : nEs)
    (Z : Matrix N nEs ℂ) : entryProjCLM i k Z = Z i k := rfl

/-- Exact Fréchet derivative of `Z ↦ irlsSmoothNorm ε W₀ Z` on `Matrix N nEs ℂ` whenever
`∀ i k, ‖W₀ i k‖ + ε ≠ 0`. -/
theorem hasFDerivAt_irlsSmoothNorm [Fintype N] [Fintype nEs] [DecidableEq N] [DecidableEq nEs]
    (ε : ℝ) (W₀ Z₁ : Matrix N nEs ℂ) (hε : ∀ i k, ‖W₀ i k‖ + ε ≠ 0) :
    HasFDerivAt (irlsSmoothNorm ε W₀) (irlsSmoothNormCLM ε W₀ Z₁) Z₁ := by
  open scoped Matrix.Norms.Elementwise in
  · have hfun : irlsSmoothNorm ε W₀ =
        fun Z : Matrix N nEs ℂ ↦ (1 / 2 : ℝ) * ∑ i : N, ∑ k : nEs,
          ‖entryProjCLM i k Z‖ ^ 2 / (‖W₀ i k‖ + ε) := by
      ext Z; rw [irlsSmoothNorm_eq_sum]; rfl
    rw [hfun]
    have hterm : ∀ i : N, ∀ k : nEs,
        HasFDerivAt (fun Z : Matrix N nEs ℂ ↦ ‖entryProjCLM i k Z‖ ^ 2 / (‖W₀ i k‖ + ε))
          ((2 / (‖W₀ i k‖ + ε)) • ((innerSL ℝ (Z₁ i k)).comp (entryProjCLM i k))) Z₁ := by
      intro i k
      have hproj : HasFDerivAt (entryProjCLM i k) (entryProjCLM i k) Z₁ :=
        (entryProjCLM i k).hasFDerivAt
      have hsq : HasFDerivAt (fun Z : Matrix N nEs ℂ ↦ ‖entryProjCLM i k Z‖ ^ 2)
          ((2 : ℕ) • ((innerSL ℝ (Z₁ i k)).comp (entryProjCLM i k))) Z₁ :=
        hproj.norm_sq
      have hconst : HasFDerivAt (fun _ : Matrix N nEs ℂ ↦ ‖W₀ i k‖ + ε)
          (0 : Matrix N nEs ℂ →L[ℝ] ℝ) Z₁ :=
        hasFDerivAt_const (‖W₀ i k‖ + ε) Z₁
      have hinv : HasFDerivAt (fun _ : Matrix N nEs ℂ ↦ (‖W₀ i k‖ + ε)⁻¹)
          (0 : Matrix N nEs ℂ →L[ℝ] ℝ) Z₁ := by
        refine ((hasDerivAt_inv (hε i k)).comp_hasFDerivAt Z₁ hconst).congr_fderiv
          (ContinuousLinearMap.ext fun H ↦ ?_)
        change -((‖W₀ i k‖ + ε) ^ 2)⁻¹ * (0 : ℝ) = 0
        ring
      have hmul : HasFDerivAt (fun Z : Matrix N nEs ℂ ↦ ‖entryProjCLM i k Z‖ ^ 2 * (‖W₀ i k‖ + ε)⁻¹)
          (‖entryProjCLM i k Z₁‖ ^ 2 • (0 : Matrix N nEs ℂ →L[ℝ] ℝ) +
            (‖W₀ i k‖ + ε)⁻¹ • ((2 : ℕ) • ((innerSL ℝ (Z₁ i k)).comp (entryProjCLM i k))))
          Z₁ :=
        hsq.mul hinv
      have hmul_div :
          HasFDerivAt (fun Z : Matrix N nEs ℂ ↦ ‖entryProjCLM i k Z‖ ^ 2 / (‖W₀ i k‖ + ε))
            ((2 / (‖W₀ i k‖ + ε)) • ((innerSL ℝ (Z₁ i k)).comp (entryProjCLM i k))) Z₁ := by
        simp_rw [div_eq_mul_inv]
        refine hmul.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
        change ‖entryProjCLM i k Z₁‖ ^ 2 * (0 : ℝ) +
          (‖W₀ i k‖ + ε)⁻¹ * ((2 : ℕ) • innerSL ℝ (Z₁ i k) (H i k)) =
          (2 / (‖W₀ i k‖ + ε)) * innerSL ℝ (Z₁ i k) (H i k)
        simp only [nsmul_eq_mul, Nat.cast_ofNat, mul_zero, zero_add]
        ring
      exact hmul_div
    have hsum : HasFDerivAt
        (fun Z : Matrix N nEs ℂ ↦
          ∑ i : N, ∑ k : nEs, ‖entryProjCLM i k Z‖ ^ 2 / (‖W₀ i k‖ + ε))
        (∑ i : N, ∑ k : nEs,
          (2 / (‖W₀ i k‖ + ε)) • ((innerSL ℝ (Z₁ i k)).comp (entryProjCLM i k)))
        Z₁ :=
      HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun k _ ↦ hterm i k
    refine (hsum.const_mul (1 / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
    change (1 / 2 : ℝ) *
        (∑ i : N, ∑ k : nEs,
          (2 / (‖W₀ i k‖ + ε)) • ((innerSL ℝ (Z₁ i k)).comp (entryProjCLM i k))) H =
      irlsSmoothNormDeriv ε W₀ Z₁ H
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, Complex.inner, entryProjCLM_apply,
      irlsSmoothNormDeriv_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.star_def, mul_comm (H i k) (starRingEnd ℂ (Z₁ i k))]
    ring

/-- Directional derivative of `complexEntryL1Norm` at a matrix `Z₁` with nonzero entries:
`∑ i, ∑ k, (star (Z₁ i k) * H i k).re / ‖Z₁ i k‖`. -/
def complexEntryL1NormDeriv [Fintype N] [Fintype nEs] (Z₁ H : Matrix N nEs ℂ) : ℝ :=
  ∑ i : N, ∑ k : nEs, (star (Z₁ i k) * H i k).re / ‖Z₁ i k‖

theorem complexEntryL1NormDeriv_def [Fintype N] [Fintype nEs] (Z₁ H : Matrix N nEs ℂ) :
    complexEntryL1NormDeriv Z₁ H =
      ∑ i : N, ∑ k : nEs, (star (Z₁ i k) * H i k).re / ‖Z₁ i k‖ := by rfl

/-- Continuous `ℝ`-linear functional `H ↦ complexEntryL1NormDeriv Z₁ H` on `Matrix N nEs ℂ`. -/
def complexEntryL1NormCLM [Fintype N] [Fintype nEs] (Z₁ : Matrix N nEs ℂ) :
    Matrix N nEs ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := complexEntryL1NormDeriv Z₁
      map_add' := fun H₁ H₂ ↦ by
        simp only [complexEntryL1NormDeriv_def, Matrix.add_apply, mul_add, Complex.add_re, add_div,
          Finset.sum_add_distrib]
      map_smul' := fun c H ↦ by
        simp only [complexEntryL1NormDeriv_def, Matrix.smul_apply, smul_eq_mul, Complex.real_smul,
          mul_left_comm (star (Z₁ _ _)) (c : ℂ), re_ofReal_mul_complex, mul_div_assoc,
          ← Finset.mul_sum, RingHom.id_apply] }

theorem complexEntryL1NormCLM_def [Fintype N] [Fintype nEs] (Z₁ : Matrix N nEs ℂ) :
    complexEntryL1NormCLM Z₁ =
      LinearMap.toContinuousLinearMap
        { toFun := complexEntryL1NormDeriv Z₁
          map_add' := fun H₁ H₂ ↦ by
            simp only [complexEntryL1NormDeriv_def, Matrix.add_apply, mul_add, Complex.add_re,
              add_div, Finset.sum_add_distrib]
          map_smul' := fun c H ↦ by
            simp only [complexEntryL1NormDeriv_def, Matrix.smul_apply, smul_eq_mul,
              Complex.real_smul, mul_left_comm (star (Z₁ _ _)) (c : ℂ), re_ofReal_mul_complex,
              mul_div_assoc, ← Finset.mul_sum, RingHom.id_apply] } := by rfl

@[simp, grind =]
theorem complexEntryL1NormCLM_apply [Fintype N] [Fintype nEs] (Z₁ H : Matrix N nEs ℂ) :
    complexEntryL1NormCLM Z₁ H = complexEntryL1NormDeriv Z₁ H := by rfl

/-- Exact Fréchet derivative of `complexEntryL1Norm` at any matrix `Z₁` with all entries nonzero.
-/
theorem hasFDerivAt_complexEntryL1Norm [Fintype N] [Fintype nEs]
    {Z₁ : Matrix N nEs ℂ} (hZ₁ : ∀ i k, Z₁ i k ≠ 0) :
    HasFDerivAt (complexEntryL1Norm : Matrix N nEs ℂ → ℝ) (complexEntryL1NormCLM Z₁) Z₁ := by
  open scoped Matrix.Norms.Elementwise in
  · have hfun : (complexEntryL1Norm : Matrix N nEs ℂ → ℝ) =
        fun Z ↦ ∑ i : N, ∑ k : nEs, √(‖entryProjCLM i k Z‖ ^ 2) := by
      ext Z; rw [complexEntryL1Norm_eq_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦
        (Real.sqrt_sq (norm_nonneg _)).symm
    rw [hfun]
    have hterm : ∀ i : N, ∀ k : nEs,
        HasFDerivAt (fun Z : Matrix N nEs ℂ ↦ √(‖entryProjCLM i k Z‖ ^ 2))
          (((‖Z₁ i k‖)⁻¹ : ℝ) • ((innerSL ℝ (Z₁ i k)).comp (entryProjCLM i k))) Z₁ := by
      intro i k
      have hproj : HasFDerivAt (entryProjCLM i k) (entryProjCLM i k) Z₁ :=
        (entryProjCLM i k).hasFDerivAt
      have hsq : HasFDerivAt (fun Z : Matrix N nEs ℂ ↦ ‖entryProjCLM i k Z‖ ^ 2)
          ((2 : ℕ) • ((innerSL ℝ (Z₁ i k)).comp (entryProjCLM i k))) Z₁ :=
        hproj.norm_sq
      have hne : ‖entryProjCLM i k Z₁‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hZ₁ i k))
      have hsqrt := hsq.sqrt hne
      refine hsqrt.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
      have hnorm_ne : ‖Z₁ i k‖ ≠ 0 := norm_ne_zero_iff.mpr (hZ₁ i k)
      change (1 / (2 * √(‖Z₁ i k‖ ^ 2))) * ((2 : ℕ) • innerSL ℝ (Z₁ i k) (H i k)) =
        (‖Z₁ i k‖)⁻¹ * innerSL ℝ (Z₁ i k) (H i k)
      rw [Real.sqrt_sq (norm_nonneg _), nsmul_eq_mul, Nat.cast_ofNat]
      field_simp [hnorm_ne]
    have hsum : HasFDerivAt
        (fun Z : Matrix N nEs ℂ ↦ ∑ i : N, ∑ k : nEs, √(‖entryProjCLM i k Z‖ ^ 2))
        (∑ i : N, ∑ k : nEs, ((‖Z₁ i k‖)⁻¹ : ℝ) • ((innerSL ℝ (Z₁ i k)).comp (entryProjCLM i k)))
        Z₁ :=
      HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun k _ ↦ hterm i k
    refine hsum.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply, Complex.inner, entryProjCLM_apply,
      complexEntryL1NormCLM_apply, complexEntryL1NormDeriv_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.star_def, mul_comm (H i k) (starRingEnd ℂ (Z₁ i k)), inv_mul_eq_div]

/-- Pointwise convergence of the IRLS directional derivative `irlsSmoothNormDeriv ε Z₁ Z₁ H` to
`complexEntryL1NormDeriv Z₁ H` as `ε → 0⁺` when all entries of `Z₁` are nonzero. -/
theorem tendsto_irlsSmoothNormDeriv [Fintype N] [Fintype nEs]
    {Z₁ : Matrix N nEs ℂ} (hZ₁ : ∀ i k, Z₁ i k ≠ 0) (H : Matrix N nEs ℂ) :
    Filter.Tendsto (fun ε ↦ irlsSmoothNormDeriv ε Z₁ Z₁ H) (𝓝[>] 0)
      (𝓝 (complexEntryL1NormDeriv Z₁ H)) := by
  simp_rw [irlsSmoothNormDeriv_def, complexEntryL1NormDeriv_def]
  refine tendsto_finset_sum_local _ fun i _ ↦ tendsto_finset_sum_local _ fun k _ ↦ ?_
  have hnorm_ne : ‖Z₁ i k‖ ≠ 0 := norm_ne_zero_iff.mpr (hZ₁ i k)
  have hid : Filter.Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hdiv : Filter.Tendsto (fun ε : ℝ ↦ (star (Z₁ i k) * H i k).re / (‖Z₁ i k‖ + ε)) (𝓝[>] 0)
      (𝓝 ((star (Z₁ i k) * H i k).re / (‖Z₁ i k‖ + 0))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.add hid) (by simpa using hnorm_ne)
  simpa [add_zero] using hdiv

section CLMLimit

open scoped Matrix.Norms.Elementwise

private lemma irlsSmoothNormCLM_sub_norm_le [Fintype N] [Fintype nEs]
    {Z₁ : Matrix N nEs ℂ} (hZ₁ : ∀ i k, Z₁ i k ≠ 0) {ε : ℝ} (hε : 0 ≤ ε)
    (H : Matrix N nEs ℂ) :
    ‖(irlsSmoothNormCLM ε Z₁ Z₁ - complexEntryL1NormCLM Z₁) H‖ ≤
      (ε * ∑ i : N, ∑ k : nEs, (‖Z₁ i k‖)⁻¹) * ‖H‖ := by
  simp only [sub_apply, irlsSmoothNormCLM_apply, complexEntryL1NormCLM_apply,
    irlsSmoothNormDeriv_def, complexEntryL1NormDeriv_def, Real.norm_eq_abs,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hnorm_pos : 0 < ‖Z₁ i k‖ := norm_pos_iff.mpr (hZ₁ i k)
  have hden_pos : 0 < ‖Z₁ i k‖ + ε := add_pos_of_pos_of_nonneg hnorm_pos hε
  have hdiff : (star (Z₁ i k) * H i k).re / (‖Z₁ i k‖ + ε) -
      (star (Z₁ i k) * H i k).re / ‖Z₁ i k‖ =
      (star (Z₁ i k) * H i k).re * (-(ε / ((‖Z₁ i k‖ + ε) * ‖Z₁ i k‖))) := by
    field_simp [hnorm_pos.ne', hden_pos.ne']; ring
  rw [hdiff, abs_mul, abs_neg, abs_of_nonneg (div_nonneg hε (mul_pos hden_pos hnorm_pos).le)]
  have hre : |(star (Z₁ i k) * H i k).re| ≤ ‖Z₁ i k‖ * ‖H i k‖ := by
    calc |(star (Z₁ i k) * H i k).re| ≤ ‖star (Z₁ i k) * H i k‖ := Complex.abs_re_le_norm _
      _ = ‖Z₁ i k‖ * ‖H i k‖ := by rw [norm_mul, norm_star]
  calc |(star (Z₁ i k) * H i k).re| * (ε / ((‖Z₁ i k‖ + ε) * ‖Z₁ i k‖))
      ≤ (‖Z₁ i k‖ * ‖H i k‖) * (ε / ((‖Z₁ i k‖ + ε) * ‖Z₁ i k‖)) :=
        mul_le_mul_of_nonneg_right hre (div_nonneg hε (mul_pos hden_pos hnorm_pos).le)
    _ = (ε / (‖Z₁ i k‖ + ε)) * ‖H i k‖ := by field_simp [hnorm_pos.ne', hden_pos.ne']
    _ ≤ (ε / ‖Z₁ i k‖) * ‖H‖ := by
        refine mul_le_mul (div_le_div_of_nonneg_left hε hnorm_pos (le_add_of_nonneg_right hε))
          (Matrix.norm_apply_le_norm H) (norm_nonneg _) (div_nonneg hε hnorm_pos.le)
    _ = ε * (‖Z₁ i k‖)⁻¹ * ‖H‖ := by rw [div_eq_mul_inv]

/-- Operator-norm convergence of `irlsSmoothNormCLM ε Z₁ Z₁` to `complexEntryL1NormCLM Z₁` in
`Matrix N nEs ℂ →L[ℝ] ℝ` as `ε → 0⁺` when all entries of `Z₁` are nonzero (``). -/
theorem tendsto_irlsSmoothNormCLM [Fintype N] [Fintype nEs]
    {Z₁ : Matrix N nEs ℂ} (hZ₁ : ∀ i k, Z₁ i k ≠ 0) :
    Filter.Tendsto (fun ε ↦ irlsSmoothNormCLM ε Z₁ Z₁) (𝓝[>] 0)
      (𝓝 (complexEntryL1NormCLM Z₁)) := by
  let instNACG : NormedAddCommGroup (Matrix N nEs ℂ →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  let C : ℝ := ∑ i : N, ∑ k : nEs, (‖Z₁ i k‖)⁻¹
  have hC_nn : 0 ≤ C :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ inv_nonneg.mpr (norm_nonneg _)
  have hupper : Filter.Tendsto (fun ε : ℝ ↦ ε * C) (𝓝[>] 0) (𝓝 0) := by
    have hid : Filter.Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using hid.mul_const C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (le_of_lt hε) hC_nn)
    (fun H ↦ irlsSmoothNormCLM_sub_norm_le hZ₁ (le_of_lt hε) H)

/-- Exact Fréchet-derivative convergence of the smooth IRLS surrogate to the entrywise `ℓ₁`
norm in `Matrix N nEs ℂ →L[ℝ] ℝ` as `ε → 0⁺` (``). -/
theorem tendsto_fderiv_irlsSmoothNorm_eq_fderiv_complexEntryL1Norm [Fintype N] [Fintype nEs]
    [DecidableEq N] [DecidableEq nEs] {Z₁ : Matrix N nEs ℂ} (hZ₁ : ∀ i k, Z₁ i k ≠ 0) :
    Filter.Tendsto (fun ε ↦ fderiv ℝ (irlsSmoothNorm ε Z₁) Z₁) (𝓝[>] 0)
      (𝓝 (fderiv ℝ (complexEntryL1Norm : Matrix N nEs ℂ → ℝ) Z₁)) := by
  rw [(hasFDerivAt_complexEntryL1Norm hZ₁).fderiv]
  refine (tendsto_irlsSmoothNormCLM hZ₁).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hne : ∀ i k, ‖Z₁ i k‖ + ε ≠ 0 :=
    fun i k ↦ (add_pos_of_nonneg_of_pos (norm_nonneg _) hε).ne'
  exact ((hasFDerivAt_irlsSmoothNorm ε Z₁ Z₁ hne).fderiv).symm

end CLMLimit

end SmoothVsL1Derivative

/-! ### 3. Matrix-Free Operators, Adjoints, and IRLS Normal Equations -/

section OperatorsAndNormalEquations

variable {N M S F nEs : Type*}

/-- Matrix-free forward operator `\mathcal{OP}(Z₁) = (j ↦ T j * Z₁ * Z₂)` (``).
-/
def z1EvalOp [Fintype N] [Fintype nEs] (T : F → Matrix M N ℂ) (Z₂ : Matrix nEs S ℂ)
    (Z₁ : Matrix N nEs ℂ) : F → Matrix M S ℂ :=
  fun j ↦ T j * Z₁ * Z₂

theorem z1EvalOp_def [Fintype N] [Fintype nEs] (T : F → Matrix M N ℂ) (Z₂ : Matrix nEs S ℂ)
    (Z₁ : Matrix N nEs ℂ) : z1EvalOp T Z₂ Z₁ = fun j ↦ T j * Z₁ * Z₂ := by rfl

@[grind =]
theorem z1EvalOp_apply [Fintype N] [Fintype nEs] (T : F → Matrix M N ℂ) (Z₂ : Matrix nEs S ℂ)
    (Z₁ : Matrix N nEs ℂ) (j : F) : z1EvalOp T Z₂ Z₁ j = T j * Z₁ * Z₂ := by rfl

@[simp]
theorem z1EvalOp_zero [Fintype N] [Fintype nEs] (T : F → Matrix M N ℂ) (Z₂ : Matrix nEs S ℂ) :
    z1EvalOp T Z₂ 0 = 0 := by ext j i s; simp [z1EvalOp_apply]

theorem z1EvalOp_add [Fintype N] [Fintype nEs] (T : F → Matrix M N ℂ) (Z₂ : Matrix nEs S ℂ)
    (A B : Matrix N nEs ℂ) :
    z1EvalOp T Z₂ (A + B) = z1EvalOp T Z₂ A + z1EvalOp T Z₂ B := by
  ext j i s; simp [z1EvalOp_apply, Matrix.mul_add, Matrix.add_mul]

theorem z1EvalOp_sub [Fintype N] [Fintype nEs] (T : F → Matrix M N ℂ) (Z₂ : Matrix nEs S ℂ)
    (A B : Matrix N nEs ℂ) :
    z1EvalOp T Z₂ (A - B) = z1EvalOp T Z₂ A - z1EvalOp T Z₂ B := by
  ext j i s; simp [z1EvalOp_apply, Matrix.mul_sub, Matrix.sub_mul]

theorem z1EvalOp_smul {R : Type*} [Monoid R] [DistribMulAction R ℂ] [SMulCommClass R ℂ ℂ]
    [IsScalarTower R ℂ ℂ] [Fintype N] [Fintype nEs] (T : F → Matrix M N ℂ)
    (Z₂ : Matrix nEs S ℂ) (c : R) (A : Matrix N nEs ℂ) :
    z1EvalOp T Z₂ (c • A) = c • z1EvalOp T Z₂ A := by
  ext j i s; simp [z1EvalOp_apply, Matrix.mul_smul, Matrix.smul_mul]

/-- Matrix-free adjoint operator `\mathcal{OP}^*(R) = ∑ j, (T j)ᴴ * R j * Z₂ᴴ`
(``). -/
def z1AdjointEvalOp [Fintype F] [Fintype M] [Fintype S] (T : F → Matrix M N ℂ)
    (Z₂ : Matrix nEs S ℂ) (R : F → Matrix M S ℂ) : Matrix N nEs ℂ :=
  ∑ j : F, (T j)ᴴ * R j * Z₂ᴴ

theorem z1AdjointEvalOp_def [Fintype F] [Fintype M] [Fintype S] (T : F → Matrix M N ℂ)
    (Z₂ : Matrix nEs S ℂ) (R : F → Matrix M S ℂ) :
    z1AdjointEvalOp T Z₂ R = ∑ j : F, (T j)ᴴ * R j * Z₂ᴴ := by rfl

@[simp, grind =]
theorem z1AdjointEvalOp_apply [Fintype F] [Fintype M] [Fintype S] (T : F → Matrix M N ℂ)
    (Z₂ : Matrix nEs S ℂ) (R : F → Matrix M S ℂ) (i : N) (k : nEs) :
    z1AdjointEvalOp T Z₂ R i k = ∑ j : F, ((T j)ᴴ * R j * Z₂ᴴ) i k := by
  simp [z1AdjointEvalOp_def, Matrix.sum_apply]

@[simp]
theorem z1AdjointEvalOp_zero [Fintype F] [Fintype M] [Fintype S] (T : F → Matrix M N ℂ)
    (Z₂ : Matrix nEs S ℂ) : z1AdjointEvalOp T Z₂ 0 = 0 := by simp [z1AdjointEvalOp_def]

theorem z1AdjointEvalOp_add [Fintype F] [Fintype M] [Fintype S] (T : F → Matrix M N ℂ)
    (Z₂ : Matrix nEs S ℂ) (R₁ R₂ : F → Matrix M S ℂ) :
    z1AdjointEvalOp T Z₂ (R₁ + R₂) = z1AdjointEvalOp T Z₂ R₁ + z1AdjointEvalOp T Z₂ R₂ := by
  simp [z1AdjointEvalOp_def, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

theorem z1AdjointEvalOp_sub [Fintype F] [Fintype M] [Fintype S] (T : F → Matrix M N ℂ)
    (Z₂ : Matrix nEs S ℂ) (R₁ R₂ : F → Matrix M S ℂ) :
    z1AdjointEvalOp T Z₂ (R₁ - R₂) = z1AdjointEvalOp T Z₂ R₁ - z1AdjointEvalOp T Z₂ R₂ := by
  simp [z1AdjointEvalOp_def, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

theorem z1AdjointEvalOp_smul {R : Type*} [Monoid R] [DistribMulAction R ℂ] [SMulCommClass R ℂ ℂ]
    [IsScalarTower R ℂ ℂ] [Fintype F] [Fintype M] [Fintype S] (T : F → Matrix M N ℂ)
    (Z₂ : Matrix nEs S ℂ) (c : R) (R' : F → Matrix M S ℂ) :
    z1AdjointEvalOp T Z₂ (c • R') = c • z1AdjointEvalOp T Z₂ R' := by
  simp [z1AdjointEvalOp_def, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- Multi-frequency complex Frobenius adjointness of `z1EvalOp` and `z1AdjointEvalOp`
(``). -/
theorem z1EvalOp_frobenius_adjoint [Fintype N] [Fintype M] [Fintype S] [Fintype F] [Fintype nEs]
    (T : F → Matrix M N ℂ) (Z₂ : Matrix nEs S ℂ) (Z₁ : Matrix N nEs ℂ) (R : F → Matrix M S ℂ) :
    ∑ j : F, star (R j).vec ⬝ᵥ (z1EvalOp T Z₂ Z₁ j).vec =
      star (z1AdjointEvalOp T Z₂ R).vec ⬝ᵥ Z₁.vec := by
  calc ∑ j : F, star (R j).vec ⬝ᵥ (z1EvalOp T Z₂ Z₁ j).vec
      = ∑ j : F, star ((T j)ᴴ * R j * Z₂ᴴ).vec ⬝ᵥ Z₁.vec :=
          Finset.sum_congr rfl fun j _ ↦ by
            rw [z1EvalOp_apply, ← vec_z1Op, (frobeniusInner_z1Op_eq_z1Adjoint (T j) Z₁ Z₂ (R j)).2]
    _ = star (∑ j : F, ((T j)ᴴ * R j * Z₂ᴴ)).vec ⬝ᵥ Z₁.vec := by
          rw [Matrix.vec_sum, star_sum, sum_dotProduct]

/-- Real-part Frobenius adjointness of `z1EvalOp` and `z1AdjointEvalOp`. -/
theorem z1EvalOp_re_frobenius_adjoint [Fintype N] [Fintype M] [Fintype S] [Fintype F]
    [Fintype nEs] (T : F → Matrix M N ℂ) (Z₂ : Matrix nEs S ℂ) (Z₁ : Matrix N nEs ℂ)
    (R : F → Matrix M S ℂ) :
    ∑ j : F, Complex.re (star (R j).vec ⬝ᵥ (z1EvalOp T Z₂ Z₁ j).vec) =
      Complex.re (star (z1AdjointEvalOp T Z₂ R).vec ⬝ᵥ Z₁.vec) := by
  rw [← Complex.re_sum, z1EvalOp_frobenius_adjoint]

/-- Vectorized Kronecker action of `z1EvalOp` (``). -/
theorem z1EvalOp_vec [Fintype N] [Fintype nEs] (T : F → Matrix M N ℂ) (Z₂ : Matrix nEs S ℂ)
    (Z₁ : Matrix N nEs ℂ) (j : F) :
    (z1EvalOp T Z₂ Z₁ j).vec = (Z₂ᵀ ⊗ₖ T j) *ᵥ Z₁.vec :=
  (vec_z1Op (T j) Z₁ Z₂).symm

/-- Vectorized Kronecker action of `z1AdjointEvalOp` (repaired line 367). -/
theorem z1AdjointEvalOp_vec [Fintype F] [Fintype M] [Fintype S] (T : F → Matrix M N ℂ)
    (Z₂ : Matrix nEs S ℂ) (R : F → Matrix M S ℂ) :
    (z1AdjointEvalOp T Z₂ R).vec = ∑ j : F, (Z₂ᵀ ⊗ₖ T j)ᴴ *ᵥ (R j).vec := by
  rw [z1AdjointEvalOp_def, Matrix.vec_sum]
  exact Finset.sum_congr rfl fun j _ ↦ (z1AdjointOp_vec (T j) (R j) Z₂).symm

/-- Quadratic IRLS surrogate objective for the `Z₁` subproblem (``):
`∑ j, ‖T j * Z₁ * Z₂ - R j‖²_{SigmaInv j} + β₁ * irlsSmoothNorm ε W₀ Z₁`. -/
def irlsObj [Fintype N] [Fintype M] [Fintype S] [Fintype F] [Fintype nEs]
    [DecidableEq N] [DecidableEq nEs] (ε : ℝ) (W₀ : Matrix N nEs ℂ) (T : F → Matrix M N ℂ)
    (SigmaInv : F → Matrix M M ℂ) (R : F → Matrix M S ℂ) (β₁ : ℝ)
    (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) : ℝ :=
  (∑ j : F, weightedMatNormSq (SigmaInv j) (T j * Z₁ * Z₂ - R j)) + β₁ * irlsSmoothNorm ε W₀ Z₁

theorem irlsObj_def [Fintype N] [Fintype M] [Fintype S] [Fintype F] [Fintype nEs]
    [DecidableEq N] [DecidableEq nEs] (ε : ℝ) (W₀ : Matrix N nEs ℂ) (T : F → Matrix M N ℂ)
    (SigmaInv : F → Matrix M M ℂ) (R : F → Matrix M S ℂ) (β₁ : ℝ)
    (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) :
    irlsObj ε W₀ T SigmaInv R β₁ Z₁ Z₂ =
      (∑ j : F, weightedMatNormSq (SigmaInv j) (T j * Z₁ * Z₂ - R j)) +
        β₁ * irlsSmoothNorm ε W₀ Z₁ := by rfl

/-- Vectorized Kronecker representation of `irlsObj`. -/
theorem irlsObj_eq_vec [Fintype N] [Fintype M] [Fintype S] [Fintype F] [Fintype nEs]
    [DecidableEq N] [DecidableEq nEs] [DecidableEq S] (ε : ℝ) (W₀ : Matrix N nEs ℂ)
    (T : F → Matrix M N ℂ) (SigmaInv : F → Matrix M M ℂ) (R : F → Matrix M S ℂ) (β₁ : ℝ)
    (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) :
    irlsObj ε W₀ T SigmaInv R β₁ Z₁ Z₂ =
      (∑ j : F, weightedVecNormSq ((1 : Matrix S S ℂ) ⊗ₖ SigmaInv j)
        ((Z₂ᵀ ⊗ₖ T j) *ᵥ Z₁.vec - (R j).vec)) +
        (β₁ / 2) * weightedVecNormSq (irlsWeightMat ε W₀) Z₁.vec := by
  rw [irlsObj_def, irlsSmoothNorm_def]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [vec_z1Op, ← Matrix.vec_sub, weightedMatNormSq_eq_weightedVecNormSq_vec]
  · ring

/-- Nonnegativity of `irlsObj` under PSD weights, `0 ≤ ε`, and `0 ≤ β₁`. -/
theorem irlsObj_nonneg [Fintype N] [Fintype M] [Fintype S] [Fintype F] [Fintype nEs]
    [DecidableEq N] [DecidableEq nEs] (ε : ℝ) (hε : 0 ≤ ε) (W₀ : Matrix N nEs ℂ)
    (T : F → Matrix M N ℂ) {SigmaInv : F → Matrix M M ℂ} (hS : ∀ j, (SigmaInv j).PosSemidef)
    (R : F → Matrix M S ℂ) {β₁ : ℝ} (hβ₁ : 0 ≤ β₁) (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) :
    0 ≤ irlsObj ε W₀ T SigmaInv R β₁ Z₁ Z₂ :=
  add_nonneg (Finset.sum_nonneg fun j _ ↦ weightedMatNormSq_nonneg (hS j) _)
    (mul_nonneg hβ₁ (irlsSmoothNorm_nonneg hε W₀ Z₁))

/-- Normal matrix for the IRLS quadratic subproblem (``):
`∑ j, (Z₂ᵀ ⊗ₖ T j)ᴴ * (1 ⊗ₖ SigmaInv j) * (Z₂ᵀ ⊗ₖ T j) + (β₁ / 2) • irlsWeightMat ε W₀`. -/
def irlsNormalMat [Fintype M] [Fintype S] [Fintype F] [DecidableEq N] [DecidableEq nEs]
    [DecidableEq S] (ε : ℝ) (W₀ : Matrix N nEs ℂ) (T : F → Matrix M N ℂ)
    (SigmaInv : F → Matrix M M ℂ) (β₁ : ℝ) (Z₂ : Matrix nEs S ℂ) :
    Matrix (nEs × N) (nEs × N) ℂ :=
  (∑ j : F, (Z₂ᵀ ⊗ₖ T j)ᴴ * ((1 : Matrix S S ℂ) ⊗ₖ SigmaInv j) * (Z₂ᵀ ⊗ₖ T j)) +
    ((β₁ / 2 : ℝ) : ℂ) • irlsWeightMat ε W₀

theorem irlsNormalMat_def [Fintype M] [Fintype S] [Fintype F] [DecidableEq N] [DecidableEq nEs]
    [DecidableEq S] (ε : ℝ) (W₀ : Matrix N nEs ℂ) (T : F → Matrix M N ℂ)
    (SigmaInv : F → Matrix M M ℂ) (β₁ : ℝ) (Z₂ : Matrix nEs S ℂ) :
    irlsNormalMat ε W₀ T SigmaInv β₁ Z₂ =
      (∑ j : F, (Z₂ᵀ ⊗ₖ T j)ᴴ * ((1 : Matrix S S ℂ) ⊗ₖ SigmaInv j) * (Z₂ᵀ ⊗ₖ T j)) +
        ((β₁ / 2 : ℝ) : ℂ) • irlsWeightMat ε W₀ := by rfl

@[simp, grind =]
theorem irlsNormalMat_apply [Fintype M] [Fintype S] [Fintype F] [DecidableEq N] [DecidableEq nEs]
    [DecidableEq S] (ε : ℝ) (W₀ : Matrix N nEs ℂ) (T : F → Matrix M N ℂ)
    (SigmaInv : F → Matrix M M ℂ) (β₁ : ℝ) (Z₂ : Matrix nEs S ℂ) (p q : nEs × N) :
    irlsNormalMat ε W₀ T SigmaInv β₁ Z₂ p q =
      (∑ j : F, ((Z₂ᵀ ⊗ₖ T j)ᴴ * ((1 : Matrix S S ℂ) ⊗ₖ SigmaInv j) * (Z₂ᵀ ⊗ₖ T j)) p q) +
        if p = q then ((β₁ / 2 : ℝ) : ℂ) * (((‖W₀ p.2 p.1‖ + ε)⁻¹ : ℝ) : ℂ) else 0 := by
  by_cases hpq : p = q <;> simp [irlsNormalMat_def, Matrix.sum_apply, hpq]

/-- Hermitian symmetry of `irlsNormalMat` whenever each `SigmaInv j` is Hermitian. -/
theorem irlsNormalMat_isHermitian [Fintype M] [Fintype S] [Fintype F] [DecidableEq N]
    [DecidableEq nEs] [DecidableEq S] (ε : ℝ) (W₀ : Matrix N nEs ℂ) (T : F → Matrix M N ℂ)
    {SigmaInv : F → Matrix M M ℂ} (hS : ∀ j, (SigmaInv j).IsHermitian) (β₁ : ℝ)
    (Z₂ : Matrix nEs S ℂ) : (irlsNormalMat ε W₀ T SigmaInv β₁ Z₂).IsHermitian := by
  rw [irlsNormalMat_def]
  refine Matrix.IsHermitian.add (isSelfAdjoint_sum Finset.univ fun j _ ↦
    Matrix.isHermitian_conjTranspose_mul_mul (Z₂ᵀ ⊗ₖ T j) (isHermitian_one_kronecker (hS j))) ?_
  exact IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) (irlsWeightMat_isHermitian ε W₀)

/-- Positive semidefiniteness of `irlsNormalMat` under PSD `SigmaInv`, `0 ≤ ε`, and `0 ≤ β₁`. -/
theorem irlsNormalMat_posSemidef [Finite N] [Fintype M] [Fintype S] [Fintype F] [Finite nEs]
    [DecidableEq N] [DecidableEq nEs] [DecidableEq S] {ε : ℝ} (hε : 0 ≤ ε)
    (W₀ : Matrix N nEs ℂ) (T : F → Matrix M N ℂ) {SigmaInv : F → Matrix M M ℂ}
    (hS : ∀ j, (SigmaInv j).PosSemidef) {β₁ : ℝ} (hβ₁ : 0 ≤ β₁) (Z₂ : Matrix nEs S ℂ) :
    (irlsNormalMat ε W₀ T SigmaInv β₁ Z₂).PosSemidef := by
  have := Fintype.ofFinite N; have := Fintype.ofFinite nEs
  rw [irlsNormalMat_def]
  have hsum : (∑ j : F, (Z₂ᵀ ⊗ₖ T j)ᴴ * ((1 : Matrix S S ℂ) ⊗ₖ SigmaInv j) *
      (Z₂ᵀ ⊗ₖ T j)).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun j _ ↦
      (posSemidef_one_kronecker (hS j)).conjTranspose_mul_mul_same (Z₂ᵀ ⊗ₖ T j)
  have hreg : (((β₁ / 2 : ℝ) : ℂ) • irlsWeightMat ε W₀).PosSemidef := by
    simpa only [← Complex.coe_smul] using
      (irlsWeightMat_posSemidef hε W₀).smul (div_nonneg hβ₁ (by norm_num))
  exact hsum.add hreg

/-- Positive definiteness of `irlsNormalMat` under PSD `SigmaInv`, `0 < ε`, and `0 < β₁`. -/
theorem irlsNormalMat_posDef [Finite N] [Fintype M] [Fintype S] [Fintype F] [Finite nEs]
    [DecidableEq N] [DecidableEq nEs] [DecidableEq S] {ε : ℝ} (hε : 0 < ε)
    (W₀ : Matrix N nEs ℂ) (T : F → Matrix M N ℂ) {SigmaInv : F → Matrix M M ℂ}
    (hS : ∀ j, (SigmaInv j).PosSemidef) {β₁ : ℝ} (hβ₁ : 0 < β₁) (Z₂ : Matrix nEs S ℂ) :
    (irlsNormalMat ε W₀ T SigmaInv β₁ Z₂).PosDef := by
  have := Fintype.ofFinite N; have := Fintype.ofFinite nEs
  rw [irlsNormalMat_def]
  have hsum : (∑ j : F, (Z₂ᵀ ⊗ₖ T j)ᴴ * ((1 : Matrix S S ℂ) ⊗ₖ SigmaInv j) *
      (Z₂ᵀ ⊗ₖ T j)).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun j _ ↦
      (posSemidef_one_kronecker (hS j)).conjTranspose_mul_mul_same (Z₂ᵀ ⊗ₖ T j)
  have hreg : (((β₁ / 2 : ℝ) : ℂ) • irlsWeightMat ε W₀).PosDef := by
    simpa only [← Complex.coe_smul] using (irlsWeightMat_posDef hε W₀).smul (half_pos hβ₁)
  exact Matrix.PosDef.posSemidef_add hsum hreg

/-- Invertibility of `irlsNormalMat` under PSD `SigmaInv`, `0 < ε`, and `0 < β₁`. -/
theorem isUnit_irlsNormalMat [Fintype N] [Fintype M] [Fintype S] [Fintype F] [Fintype nEs]
    [DecidableEq N] [DecidableEq nEs] [DecidableEq S] {ε : ℝ} (hε : 0 < ε)
    (W₀ : Matrix N nEs ℂ) (T : F → Matrix M N ℂ) {SigmaInv : F → Matrix M M ℂ}
    (hS : ∀ j, (SigmaInv j).PosSemidef) {β₁ : ℝ} (hβ₁ : 0 < β₁) (Z₂ : Matrix nEs S ℂ) :
    IsUnit (irlsNormalMat ε W₀ T SigmaInv β₁ Z₂) :=
  (irlsNormalMat_posDef hε W₀ T hS hβ₁ Z₂).isUnit

/-- Matrix-free CG action of `irlsNormalMat` via `z1EvalOp` and `z1AdjointEvalOp` (L367–L368). -/
theorem irlsNormalMat_mulVec_vec [Fintype N] [Fintype M] [Fintype S] [Fintype F] [Fintype nEs]
    [DecidableEq N] [DecidableEq nEs] [DecidableEq S] (ε : ℝ) (W₀ : Matrix N nEs ℂ)
    (T : F → Matrix M N ℂ) (SigmaInv : F → Matrix M M ℂ) (β₁ : ℝ) (Z₂ : Matrix nEs S ℂ)
    (Z₁ : Matrix N nEs ℂ) :
    irlsNormalMat ε W₀ T SigmaInv β₁ Z₂ *ᵥ Z₁.vec =
      (z1AdjointEvalOp T Z₂ fun j ↦ SigmaInv j * z1EvalOp T Z₂ Z₁ j).vec +
        ((β₁ / 2 : ℝ) : ℂ) • (irlsWeightMat ε W₀ *ᵥ Z₁.vec) := by
  rw [irlsNormalMat_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec,
    z1AdjointEvalOp_vec]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, vec_z1Op, z1EvalOp_apply,
    Matrix.kronecker_mulVec_vec, Matrix.transpose_one, Matrix.mul_one]

/-- Right-hand side `(z1AdjointEvalOp T Z₂ (fun j ↦ SigmaInv j * R j)).vec` of the IRLS normal
equations. -/
def irlsRhs [Fintype M] [Fintype S] [Fintype F] (T : F → Matrix M N ℂ)
    (SigmaInv : F → Matrix M M ℂ) (R : F → Matrix M S ℂ) (Z₂ : Matrix nEs S ℂ) :
    nEs × N → ℂ :=
  (z1AdjointEvalOp T Z₂ fun j ↦ SigmaInv j * R j).vec

theorem irlsRhs_def [Fintype M] [Fintype S] [Fintype F] (T : F → Matrix M N ℂ)
    (SigmaInv : F → Matrix M M ℂ) (R : F → Matrix M S ℂ) (Z₂ : Matrix nEs S ℂ) :
    irlsRhs T SigmaInv R Z₂ = (z1AdjointEvalOp T Z₂ fun j ↦ SigmaInv j * R j).vec := by rfl

/-- Kronecker-vectorized form of `irlsRhs`. -/
theorem irlsRhs_eq_sum_kronecker [Fintype M] [Fintype S] [Fintype F] [DecidableEq S]
    (T : F → Matrix M N ℂ) (SigmaInv : F → Matrix M M ℂ) (R : F → Matrix M S ℂ)
    (Z₂ : Matrix nEs S ℂ) :
    irlsRhs T SigmaInv R Z₂ =
      ∑ j : F, (Z₂ᵀ ⊗ₖ T j)ᴴ *ᵥ (((1 : Matrix S S ℂ) ⊗ₖ SigmaInv j) *ᵥ (R j).vec) := by
  rw [irlsRhs_def, z1AdjointEvalOp_vec]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_one, Matrix.mul_one]

/-- Closed-form unique global minimizer of the IRLS quadratic subproblem `irlsObj`. -/
def irlsOpt [Fintype N] [Fintype M] [Fintype S] [Fintype F] [Fintype nEs]
    [DecidableEq N] [DecidableEq nEs] [DecidableEq S] (ε : ℝ) (W₀ : Matrix N nEs ℂ)
    (T : F → Matrix M N ℂ) (SigmaInv : F → Matrix M M ℂ) (R : F → Matrix M S ℂ)
    (β₁ : ℝ) (Z₂ : Matrix nEs S ℂ) : Matrix N nEs ℂ :=
  Matrix.of fun i k ↦
    ((irlsNormalMat ε W₀ T SigmaInv β₁ Z₂)⁻¹ *ᵥ irlsRhs T SigmaInv R Z₂) (k, i)

theorem irlsOpt_def [Fintype N] [Fintype M] [Fintype S] [Fintype F] [Fintype nEs]
    [DecidableEq N] [DecidableEq nEs] [DecidableEq S] (ε : ℝ) (W₀ : Matrix N nEs ℂ)
    (T : F → Matrix M N ℂ) (SigmaInv : F → Matrix M M ℂ) (R : F → Matrix M S ℂ)
    (β₁ : ℝ) (Z₂ : Matrix nEs S ℂ) :
    irlsOpt ε W₀ T SigmaInv R β₁ Z₂ =
      Matrix.of fun i k ↦
        ((irlsNormalMat ε W₀ T SigmaInv β₁ Z₂)⁻¹ *ᵥ irlsRhs T SigmaInv R Z₂) (k, i) := by rfl

/-- Vectorized identity `(irlsOpt ...).vec = (irlsNormalMat ...)⁻¹ *ᵥ irlsRhs ...`. -/
theorem vec_irlsOpt [Fintype N] [Fintype M] [Fintype S] [Fintype F] [Fintype nEs]
    [DecidableEq N] [DecidableEq nEs] [DecidableEq S] (ε : ℝ) (W₀ : Matrix N nEs ℂ)
    (T : F → Matrix M N ℂ) (SigmaInv : F → Matrix M M ℂ) (R : F → Matrix M S ℂ)
    (β₁ : ℝ) (Z₂ : Matrix nEs S ℂ) :
    (irlsOpt ε W₀ T SigmaInv R β₁ Z₂).vec =
      (irlsNormalMat ε W₀ T SigmaInv β₁ Z₂)⁻¹ *ᵥ irlsRhs T SigmaInv R Z₂ := by rfl

/-- Normal-equation identity `irlsNormalMat *ᵥ (irlsOpt ...).vec = irlsRhs` whenever
`irlsNormalMat` is invertible. -/
theorem irlsNormalMat_mulVec_vec_irlsOpt [Fintype N] [Fintype M] [Fintype S] [Fintype F]
    [Fintype nEs] [DecidableEq N] [DecidableEq nEs] [DecidableEq S] (ε : ℝ)
    (W₀ : Matrix N nEs ℂ) (T : F → Matrix M N ℂ) (SigmaInv : F → Matrix M M ℂ)
    (R : F → Matrix M S ℂ) (β₁ : ℝ) (Z₂ : Matrix nEs S ℂ)
    (hunit : IsUnit (irlsNormalMat ε W₀ T SigmaInv β₁ Z₂)) :
    irlsNormalMat ε W₀ T SigmaInv β₁ Z₂ *ᵥ (irlsOpt ε W₀ T SigmaInv R β₁ Z₂).vec =
      irlsRhs T SigmaInv R Z₂ := by
  rw [vec_irlsOpt, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]

/-- Left preconditioning of `irlsNormalMat` by `W⁻¹ = (irlsWeightMat ε W₀)⁻¹` (L368): reduces the
IRLS penalty block to `(β₁ / 2) • 1`. -/
theorem precondIrlsNormalMat_eq [Fintype N] [Fintype M] [Fintype S] [Fintype F] [Fintype nEs]
    [DecidableEq N] [DecidableEq nEs] [DecidableEq S] (ε : ℝ) (W₀ : Matrix N nEs ℂ)
    (T : F → Matrix M N ℂ) (SigmaInv : F → Matrix M M ℂ) (β₁ : ℝ) (Z₂ : Matrix nEs S ℂ)
    (hunit : IsUnit (irlsWeightMat ε W₀)) :
    (irlsWeightMat ε W₀)⁻¹ * irlsNormalMat ε W₀ T SigmaInv β₁ Z₂ =
      (irlsWeightMat ε W₀)⁻¹ *
          (∑ j : F, (Z₂ᵀ ⊗ₖ T j)ᴴ * ((1 : Matrix S S ℂ) ⊗ₖ SigmaInv j) * (Z₂ᵀ ⊗ₖ T j)) +
        ((β₁ / 2 : ℝ) : ℂ) • 1 := by
  rw [irlsNormalMat_def, Matrix.mul_add, Matrix.mul_smul,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit)]

private lemma weightedVecNormSq_irls_sub_quad_eq [Fintype N] [Fintype M] [Fintype S] [Fintype F]
    [Fintype nEs] (A : F → Matrix (S × M) (nEs × N) ℂ) {W : F → Matrix (S × M) (S × M) ℂ}
    (hW : ∀ j, (W j).IsHermitian) (r : F → (S × M → ℂ))
    {W₀_mat : Matrix (nEs × N) (nEs × N) ℂ} (hW₀ : W₀_mat.IsHermitian) (β₁ : ℝ)
    {M₁ : Matrix (nEs × N) (nEs × N) ℂ}
    (hM₁_eq : M₁ = (∑ j : F, (A j)ᴴ * W j * A j) + ((β₁ / 2 : ℝ) : ℂ) • W₀_mat)
    {vStar : nEs × N → ℂ} (hvStar : M₁ *ᵥ vStar = ∑ j : F, (A j)ᴴ *ᵥ (W j *ᵥ r j))
    (v : nEs × N → ℂ) :
    ((∑ j : F, weightedVecNormSq (W j) (A j *ᵥ v - r j)) +
        (β₁ / 2) * weightedVecNormSq W₀_mat v) -
      ((∑ j : F, weightedVecNormSq (W j) (A j *ᵥ vStar - r j)) +
        (β₁ / 2) * weightedVecNormSq W₀_mat vStar) =
      weightedVecNormSq M₁ (v - vStar) := by
  let Δ := v - vStar
  have hv : v = vStar + Δ := (add_sub_cancel vStar v).symm
  have hM₁Herm : M₁.IsHermitian := by
    rw [hM₁_eq]
    refine Matrix.IsHermitian.add (isSelfAdjoint_sum Finset.univ fun j _ ↦
      Matrix.isHermitian_conjTranspose_mul_mul (A j) (hW j)) ?_
    exact IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) hW₀
  have hre_adj (B : Matrix (S × M) (nEs × N) ℂ) (u : S × M → ℂ) :
      star u ⬝ᵥ (B *ᵥ Δ) = star (Bᴴ *ᵥ u) ⬝ᵥ Δ := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]
  have hterm (j : F) :
      weightedVecNormSq (W j) (A j *ᵥ v - r j) =
        weightedVecNormSq (W j) (A j *ᵥ vStar - r j) +
          2 * Complex.re (star ((A j)ᴴ *ᵥ (W j *ᵥ (A j *ᵥ vStar - r j))) ⬝ᵥ Δ) +
          weightedVecNormSq ((A j)ᴴ * W j * A j) Δ := by
    have hsplit : A j *ᵥ v - r j = (A j *ᵥ vStar - r j) + A j *ᵥ Δ := by
      rw [hv, Matrix.mulVec_add]; abel
    rw [hsplit, weightedVecNormSq_add_eq (hW j)]
    congr 1
    · congr 2
      rw [Matrix.mulVec_mulVec Δ (W j) (A j), hre_adj (W j * A j) (A j *ᵥ vStar - r j),
        Matrix.conjTranspose_mul, (hW j).eq, ← Matrix.mulVec_mulVec]
    · rw [weightedVecNormSq_def, weightedVecNormSq_def, Matrix.star_mulVec,
        ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hreg :
      (β₁ / 2) * weightedVecNormSq W₀_mat v =
        (β₁ / 2) * weightedVecNormSq W₀_mat vStar +
          2 * Complex.re (star ((((β₁ / 2 : ℝ) : ℂ) • W₀_mat) *ᵥ vStar) ⬝ᵥ Δ) +
          weightedVecNormSq (((β₁ / 2 : ℝ) : ℂ) • W₀_mat) Δ := by
    rw [hv, weightedVecNormSq_add_eq hW₀]
    have h1 : (β₁ / 2) * (2 * Complex.re (star vStar ⬝ᵥ (W₀_mat *ᵥ Δ))) =
        2 * Complex.re (star ((((β₁ / 2 : ℝ) : ℂ) • W₀_mat) *ᵥ vStar) ⬝ᵥ Δ) := by
      rw [Matrix.smul_mulVec, star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def,
        Complex.conj_ofReal, re_ofReal_mul_complex, Matrix.star_mulVec, hW₀.eq,
        Matrix.dotProduct_mulVec]
      ring
    have h2 : (β₁ / 2) * weightedVecNormSq W₀_mat Δ =
        weightedVecNormSq (((β₁ / 2 : ℝ) : ℂ) • W₀_mat) Δ := by
      rw [weightedVecNormSq_def, weightedVecNormSq_def, Matrix.smul_mulVec, dotProduct_smul,
        smul_eq_mul, re_ofReal_mul_complex]
    linarith [h1, h2]
  have hsum_lin :
      (∑ j : F, 2 * Complex.re (star ((A j)ᴴ *ᵥ (W j *ᵥ (A j *ᵥ vStar - r j))) ⬝ᵥ Δ)) +
        2 * Complex.re (star ((((β₁ / 2 : ℝ) : ℂ) • W₀_mat) *ᵥ vStar) ⬝ᵥ Δ) = 0 := by
    rw [← Finset.mul_sum, ← Complex.re_sum]
    have hvec :
        (∑ j : F, star ((A j)ᴴ *ᵥ (W j *ᵥ (A j *ᵥ vStar - r j))) ⬝ᵥ Δ) +
          star ((((β₁ / 2 : ℝ) : ℂ) • W₀_mat) *ᵥ vStar) ⬝ᵥ Δ = 0 := by
      have h0 :
          (∑ j : F, (A j)ᴴ *ᵥ (W j *ᵥ (A j *ᵥ vStar - r j))) +
            (((β₁ / 2 : ℝ) : ℂ) • W₀_mat) *ᵥ vStar = 0 := by
        have hsub_j (j : F) :
            (A j)ᴴ *ᵥ (W j *ᵥ (A j *ᵥ vStar - r j)) =
              ((A j)ᴴ * W j * A j) *ᵥ vStar - (A j)ᴴ *ᵥ (W j *ᵥ r j) := by
          simp only [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc]
        simp_rw [hsub_j, Finset.sum_sub_distrib, ← Matrix.sum_mulVec]
        have hsum_m : (∑ j : F, (A j)ᴴ * W j * A j) *ᵥ vStar +
            (((β₁ / 2 : ℝ) : ℂ) • W₀_mat) *ᵥ vStar = M₁ *ᵥ vStar := by
          rw [← Matrix.add_mulVec, ← hM₁_eq]
        rw [add_comm_sub, ← add_sub_assoc, hsum_m, hvStar, sub_self]
      rw [← sum_dotProduct, ← add_dotProduct]
      have hstar :
          (∑ j : F, star ((A j)ᴴ *ᵥ (W j *ᵥ (A j *ᵥ vStar - r j)))) +
            star ((((β₁ / 2 : ℝ) : ℂ) • W₀_mat) *ᵥ vStar) = 0 := by
        rw [← star_sum, ← star_add, h0, star_zero]
      rw [hstar, zero_dotProduct]
    have hre0 :
        Complex.re (∑ j : F, star ((A j)ᴴ *ᵥ (W j *ᵥ (A j *ᵥ vStar - r j))) ⬝ᵥ Δ) +
          Complex.re (star ((((β₁ / 2 : ℝ) : ℂ) • W₀_mat) *ᵥ vStar) ⬝ᵥ Δ) = 0 := by
      rw [← Complex.add_re, hvec, Complex.zero_re]
    linarith [hre0]
  have hsum_quad :
      (∑ j : F, weightedVecNormSq ((A j)ᴴ * W j * A j) Δ) +
        weightedVecNormSq (((β₁ / 2 : ℝ) : ℂ) • W₀_mat) Δ = weightedVecNormSq M₁ Δ := by
    simp only [weightedVecNormSq_def]
    rw [hM₁_eq, Matrix.add_mulVec, dotProduct_add, Complex.add_re,
      Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  simp_rw [hterm, Finset.sum_add_distrib]
  linarith [hreg, hsum_lin, hsum_quad]

/-- Exact quadratic excess identity `irlsObj ... Z₁ - irlsObj ... (irlsOpt ...) =
weightedVecNormSq irlsNormalMat (Z₁.vec - (irlsOpt ...).vec)` whenever `irlsNormalMat` is
invertible. -/
theorem irlsObj_sub_eq_irlsOpt [Fintype N] [Fintype M] [Fintype S] [Fintype F] [Fintype nEs]
    [DecidableEq N] [DecidableEq nEs] [DecidableEq S] (ε : ℝ) (W₀ : Matrix N nEs ℂ)
    (T : F → Matrix M N ℂ) {SigmaInv : F → Matrix M M ℂ} (hS : ∀ j, (SigmaInv j).IsHermitian)
    (R : F → Matrix M S ℂ) (β₁ : ℝ) (Z₂ : Matrix nEs S ℂ)
    (hunit : IsUnit (irlsNormalMat ε W₀ T SigmaInv β₁ Z₂)) (Z₁ : Matrix N nEs ℂ) :
    irlsObj ε W₀ T SigmaInv R β₁ Z₁ Z₂ -
        irlsObj ε W₀ T SigmaInv R β₁ (irlsOpt ε W₀ T SigmaInv R β₁ Z₂) Z₂ =
      weightedVecNormSq (irlsNormalMat ε W₀ T SigmaInv β₁ Z₂)
        (Z₁.vec - (irlsOpt ε W₀ T SigmaInv R β₁ Z₂).vec) := by
  let Z₁Star := irlsOpt ε W₀ T SigmaInv R β₁ Z₂
  rw [irlsObj_eq_vec, irlsObj_eq_vec]
  have hvStar :
      irlsNormalMat ε W₀ T SigmaInv β₁ Z₂ *ᵥ Z₁Star.vec =
        ∑ j : F, (Z₂ᵀ ⊗ₖ T j)ᴴ *ᵥ (((1 : Matrix S S ℂ) ⊗ₖ SigmaInv j) *ᵥ (R j).vec) := by
    rw [← irlsRhs_eq_sum_kronecker]
    exact irlsNormalMat_mulVec_vec_irlsOpt ε W₀ T SigmaInv R β₁ Z₂ hunit
  exact weightedVecNormSq_irls_sub_quad_eq (fun j ↦ Z₂ᵀ ⊗ₖ T j)
    (fun j ↦ isHermitian_one_kronecker (hS j)) (fun j ↦ (R j).vec)
    (irlsWeightMat_isHermitian ε W₀) β₁ (irlsNormalMat_def ε W₀ T SigmaInv β₁ Z₂) hvStar Z₁.vec

/-- Unique global minimizer characterization for the IRLS subproblem (``):
`Z₁` globally minimizes `irlsObj` iff `Z₁ = irlsOpt`. -/
theorem isGlobalMin_irlsObj_iff_eq_irlsOpt [Fintype N] [Fintype M] [Fintype S] [Fintype F]
    [Fintype nEs] [DecidableEq N] [DecidableEq nEs] [DecidableEq S] {ε : ℝ} (hε : 0 < ε)
    (W₀ : Matrix N nEs ℂ) (T : F → Matrix M N ℂ) {SigmaInv : F → Matrix M M ℂ}
    (hS : ∀ j, (SigmaInv j).PosSemidef) (R : F → Matrix M S ℂ) {β₁ : ℝ} (hβ₁ : 0 < β₁)
    (Z₂ : Matrix nEs S ℂ) (Z₁ : Matrix N nEs ℂ) :
    IsMinOn (fun Z ↦ irlsObj ε W₀ T SigmaInv R β₁ Z Z₂) Set.univ Z₁ ↔
      Z₁ = irlsOpt ε W₀ T SigmaInv R β₁ Z₂ := by
  let Z₁Star := irlsOpt ε W₀ T SigmaInv R β₁ Z₂
  have hHerm : ∀ j, (SigmaInv j).IsHermitian := fun j ↦ (hS j).isHermitian
  have hPD := irlsNormalMat_posDef hε W₀ T hS hβ₁ Z₂
  have hunit := isUnit_irlsNormalMat hε W₀ T hS hβ₁ Z₂
  rw [isMinOn_univ_iff]; constructor
  · intro hmin
    have hle := hmin Z₁Star
    have hdiff := irlsObj_sub_eq_irlsOpt ε W₀ T hHerm R β₁ Z₂ hunit Z₁
    have hnn := weightedVecNormSq_nonneg hPD.posSemidef (Z₁.vec - Z₁Star.vec)
    have h0 : weightedVecNormSq (irlsNormalMat ε W₀ T SigmaInv β₁ Z₂) (Z₁.vec - Z₁Star.vec) = 0 :=
      by linarith
    have hv : Z₁.vec = Z₁Star.vec :=
      sub_eq_zero.mp ((weightedVecNormSq_eq_zero_iff hPD (Z₁.vec - Z₁Star.vec)).mp h0)
    exact Matrix.vec_inj.mp hv
  · rintro rfl Z
    have hdiff := irlsObj_sub_eq_irlsOpt ε W₀ T hHerm R β₁ Z₂ hunit Z
    have hnn := weightedVecNormSq_nonneg hPD.posSemidef (Z.vec - Z₁Star.vec)
    linarith

/-- Global optimality inequality `irlsObj ... (irlsOpt ...) ≤ irlsObj ... Z₁`. -/
theorem irlsObj_irlsOpt_le [Fintype N] [Fintype M] [Fintype S] [Fintype F] [Fintype nEs]
    [DecidableEq N] [DecidableEq nEs] [DecidableEq S] {ε : ℝ} (hε : 0 < ε)
    (W₀ : Matrix N nEs ℂ) (T : F → Matrix M N ℂ) {SigmaInv : F → Matrix M M ℂ}
    (hS : ∀ j, (SigmaInv j).PosSemidef) (R : F → Matrix M S ℂ) {β₁ : ℝ} (hβ₁ : 0 < β₁)
    (Z₂ : Matrix nEs S ℂ) (Z₁ : Matrix N nEs ℂ) :
    irlsObj ε W₀ T SigmaInv R β₁ (irlsOpt ε W₀ T SigmaInv R β₁ Z₂) Z₂ ≤
      irlsObj ε W₀ T SigmaInv R β₁ Z₁ Z₂ :=
  (isMinOn_univ_iff.mp ((isGlobalMin_irlsObj_iff_eq_irlsOpt hε W₀ T hS R hβ₁ Z₂
    (irlsOpt ε W₀ T SigmaInv R β₁ Z₂)).mpr rfl)) Z₁

private def weightedMatInnerCLM [Fintype M] [Fintype S] (W : Matrix M M ℂ)
    (A : Matrix M S ℂ) : Matrix M S ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun H ↦ Complex.re ((Aᴴ * W * H).trace)
       map_add' := fun H₁ H₂ ↦ by simp [Matrix.mul_add]
       map_smul' := fun c H ↦ by
         simp [Matrix.mul_smul, Complex.real_smul] } : Matrix M S ℂ →ₗ[ℝ] ℝ)

private def weightedMatBilinCLM [Fintype M] [Fintype S] (W : Matrix M M ℂ) :
    Matrix M S ℂ →L[ℝ] Matrix M S ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := weightedMatInnerCLM W
       map_add' := fun A₁ A₂ ↦ ContinuousLinearMap.ext fun H ↦ by
         simp [weightedMatInnerCLM, Matrix.add_mul]
       map_smul' := fun c A ↦ ContinuousLinearMap.ext fun H ↦ by
         simp [weightedMatInnerCLM, Matrix.smul_mul, Complex.real_smul] } :
      Matrix M S ℂ →ₗ[ℝ] Matrix M S ℂ →L[ℝ] ℝ)

private lemma hasFDerivAt_weightedMatNormSq [Fintype M] [Fintype S] {W : Matrix M M ℂ}
    (hW : W.IsHermitian) (A₀ : Matrix M S ℂ) :
    HasFDerivAt (fun A : Matrix M S ℂ ↦ weightedMatNormSq W A)
      ((2 : ℝ) • weightedMatInnerCLM W A₀) A₀ := by
  open scoped Matrix.Norms.Elementwise in
  have hfun : (fun A : Matrix M S ℂ ↦ weightedMatNormSq W A) =
      fun A ↦ weightedMatBilinCLM (S := S) W A A :=
    funext fun A ↦ weightedMatNormSq_def W A
  rw [hfun]
  refine ((weightedMatBilinCLM (S := S) W).hasFDerivAt_of_bilinear
    (hasFDerivAt_id (𝕜 := ℝ) A₀) (hasFDerivAt_id (𝕜 := ℝ) A₀)).congr_fderiv
    (ContinuousLinearMap.ext fun H ↦ ?_)
  change weightedMatInnerCLM W A₀ H + weightedMatInnerCLM W H A₀ =
    2 * weightedMatInnerCLM W A₀ H
  have hcomm : Complex.re ((Hᴴ * W * A₀).trace) = Complex.re ((A₀ᴴ * W * H).trace) := by
    have hconj : (Hᴴ * W * A₀)ᴴ = A₀ᴴ * W * H := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hW.eq, Matrix.mul_assoc]
    rw [← hconj, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  change Complex.re ((A₀ᴴ * W * H).trace) + Complex.re ((Hᴴ * W * A₀).trace) =
    2 * Complex.re ((A₀ᴴ * W * H).trace)
  rw [hcomm]; ring

private def z1EvalCLM [Fintype N] [Fintype nEs] (T : Matrix M N ℂ) (Z₂ : Matrix nEs S ℂ) :
    Matrix N nEs ℂ →L[ℝ] Matrix M S ℂ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun Z₁ ↦ T * Z₁ * Z₂
       map_add' := fun A B ↦ by simp [Matrix.mul_add, Matrix.add_mul]
       map_smul' := fun c A ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] } :
      Matrix N nEs ℂ →ₗ[ℝ] Matrix M S ℂ)

private lemma hasFDerivAt_z1DataMisfit [Fintype N] [Fintype M] [Fintype S] [Fintype F]
    [Fintype nEs] (T : F → Matrix M N ℂ) {SigmaInv : F → Matrix M M ℂ}
    (hS : ∀ j, (SigmaInv j).IsHermitian) (R : F → Matrix M S ℂ) (Z₁ : Matrix N nEs ℂ)
    (Z₂ : Matrix nEs S ℂ) :
    HasFDerivAt (fun Z : Matrix N nEs ℂ ↦
        ∑ j : F, weightedMatNormSq (SigmaInv j) (T j * Z * Z₂ - R j))
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun H ↦
            2 * Complex.re (star (z1AdjointEvalOp T Z₂
              fun j ↦ SigmaInv j * (T j * Z₁ * Z₂ - R j)).vec ⬝ᵥ H.vec)
           map_add' := fun H₁ H₂ ↦ by
             simp only [Matrix.vec_add, dotProduct_add, Complex.add_re]; ring
           map_smul' := fun c H ↦ by
             simp only [Matrix.vec_smul, Complex.real_smul, dotProduct_smul, smul_eq_mul,
               re_ofReal_mul_complex, RingHom.id_apply]; ring } :
          Matrix N nEs ℂ →ₗ[ℝ] ℝ)) Z₁ := by
  open scoped Matrix.Norms.Elementwise in
  · have hterm : ∀ j : F,
        HasFDerivAt (fun Z : Matrix N nEs ℂ ↦ weightedMatNormSq (SigmaInv j) (T j * Z * Z₂ - R j))
          (((2 : ℝ) • weightedMatInnerCLM (SigmaInv j) (T j * Z₁ * Z₂ - R j)).comp
            (z1EvalCLM (T j) Z₂)) Z₁ := fun j ↦ by
      have hclm : HasFDerivAt (z1EvalCLM (T j) Z₂) (z1EvalCLM (T j) Z₂) Z₁ :=
        (z1EvalCLM (T j) Z₂).hasFDerivAt
      have haff : HasFDerivAt (fun Z : Matrix N nEs ℂ ↦ T j * Z * Z₂ - R j)
          (z1EvalCLM (T j) Z₂) Z₁ :=
        hclm.sub_const (R j)
      exact (hasFDerivAt_weightedMatNormSq (hS j) _).comp Z₁ haff
    have hsum : HasFDerivAt
        (fun Z : Matrix N nEs ℂ ↦ ∑ j : F, weightedMatNormSq (SigmaInv j) (T j * Z * Z₂ - R j))
        (∑ j : F, ((2 : ℝ) • weightedMatInnerCLM (SigmaInv j) (T j * Z₁ * Z₂ - R j)).comp
          (z1EvalCLM (T j) Z₂)) Z₁ :=
      HasFDerivAt.fun_sum fun j _ ↦ hterm j
    refine hsum.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
    simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      smul_apply, smul_eq_mul, LinearMap.coe_toContinuousLinearMap',
      LinearMap.coe_mk, AddHom.coe_mk, weightedMatInnerCLM, z1EvalCLM]
    rw [← Finset.mul_sum]
    congr 1
    have hvec (j : F) :
        Complex.re (((T j * Z₁ * Z₂ - R j)ᴴ * SigmaInv j * (T j * H * Z₂)).trace) =
          Complex.re (star ((SigmaInv j * (T j * Z₁ * Z₂ - R j))).vec ⬝ᵥ
            (z1EvalOp T Z₂ H j).vec) := by
      rw [z1EvalOp_apply, Matrix.star_vec_dotProduct_vec, Matrix.conjTranspose_mul, (hS j).eq,
        Matrix.mul_assoc]
    simp_rw [hvec, z1EvalOp_re_frobenius_adjoint]

/-- Exact Fréchet derivative of `Z ↦ irlsObj ε W₀ T SigmaInv R β₁ Z Z₂` in terms of
`irlsNormalMat` and `irlsRhs`. -/
theorem hasFDerivAt_irlsObj [Fintype N] [Fintype M] [Fintype S] [Fintype F] [Fintype nEs]
    [DecidableEq N] [DecidableEq nEs] [DecidableEq S] (ε : ℝ) (W₀ : Matrix N nEs ℂ)
    (hε : ∀ i k, ‖W₀ i k‖ + ε ≠ 0) (T : F → Matrix M N ℂ) {SigmaInv : F → Matrix M M ℂ}
    (hS : ∀ j, (SigmaInv j).IsHermitian) (R : F → Matrix M S ℂ) (β₁ : ℝ)
    (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) :
    HasFDerivAt (fun Z : Matrix N nEs ℂ ↦ irlsObj ε W₀ T SigmaInv R β₁ Z Z₂)
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun H ↦
            2 * Complex.re (star (irlsNormalMat ε W₀ T SigmaInv β₁ Z₂ *ᵥ Z₁.vec -
              irlsRhs T SigmaInv R Z₂) ⬝ᵥ H.vec)
           map_add' := fun H₁ H₂ ↦ by
             simp only [Matrix.vec_add, dotProduct_add, Complex.add_re]; ring
           map_smul' := fun c H ↦ by
             simp only [Matrix.vec_smul, Complex.real_smul, dotProduct_smul, smul_eq_mul,
               re_ofReal_mul_complex, RingHom.id_apply]; ring } :
          Matrix N nEs ℂ →ₗ[ℝ] ℝ)) Z₁ := by
  open scoped Matrix.Norms.Elementwise in
  · have hdata := hasFDerivAt_z1DataMisfit T hS R Z₁ Z₂
    have hreg := (hasFDerivAt_irlsSmoothNorm ε W₀ Z₁ hε).const_mul β₁
    have htot := hdata.add hreg
    refine htot.congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
    change (2 * Complex.re (star (z1AdjointEvalOp T Z₂
      fun j ↦ SigmaInv j * (T j * Z₁ * Z₂ - R j)).vec ⬝ᵥ H.vec)) +
      β₁ * irlsSmoothNormDeriv ε W₀ Z₁ H =
      2 * Complex.re (star (irlsNormalMat ε W₀ T SigmaInv β₁ Z₂ *ᵥ Z₁.vec -
        irlsRhs T SigmaInv R Z₂) ⬝ᵥ H.vec)
    rw [irlsSmoothNormDeriv_eq_vec_dot]
    have hlin :
        irlsNormalMat ε W₀ T SigmaInv β₁ Z₂ *ᵥ Z₁.vec - irlsRhs T SigmaInv R Z₂ =
          (z1AdjointEvalOp T Z₂ fun j ↦ SigmaInv j * (T j * Z₁ * Z₂ - R j)).vec +
            ((β₁ / 2 : ℝ) : ℂ) • (irlsWeightMat ε W₀ *ᵥ Z₁.vec) := by
      rw [irlsNormalMat_mulVec_vec, irlsRhs_def]
      have hdiff :
          (z1AdjointEvalOp T Z₂ fun j ↦ SigmaInv j * z1EvalOp T Z₂ Z₁ j) -
            (z1AdjointEvalOp T Z₂ fun j ↦ SigmaInv j * R j) =
          z1AdjointEvalOp T Z₂ fun j ↦ SigmaInv j * (T j * Z₁ * Z₂ - R j) := by
        rw [← z1AdjointEvalOp_sub]
        congr 1; ext j i s
        simp [z1EvalOp_apply, Matrix.mul_sub]
      rw [← hdiff, Matrix.vec_sub]
      abel
    rw [hlin, star_add, add_dotProduct, Complex.add_re, star_smul, smul_dotProduct, smul_eq_mul,
      Complex.star_def, Complex.conj_ofReal, re_ofReal_mul_complex]
    ring

/-- The Fréchet derivative of `irlsObj` vanishes at the global minimizer `irlsOpt`. -/
theorem fderiv_irlsObj_irlsOpt [Fintype N] [Fintype M] [Fintype S] [Fintype F] [Fintype nEs]
    [DecidableEq N] [DecidableEq nEs] [DecidableEq S] {ε : ℝ} (hε : 0 < ε)
    (W₀ : Matrix N nEs ℂ) (T : F → Matrix M N ℂ) {SigmaInv : F → Matrix M M ℂ}
    (hS : ∀ j, (SigmaInv j).PosSemidef) (R : F → Matrix M S ℂ) {β₁ : ℝ} (hβ₁ : 0 < β₁)
    (Z₂ : Matrix nEs S ℂ) :
    fderiv ℝ (fun Z : Matrix N nEs ℂ ↦ irlsObj ε W₀ T SigmaInv R β₁ Z Z₂)
      (irlsOpt ε W₀ T SigmaInv R β₁ Z₂) = 0 := by
  have hne : ∀ i k, ‖W₀ i k‖ + ε ≠ 0 :=
    fun i k ↦ (add_pos_of_nonneg_of_pos (norm_nonneg _) hε).ne'
  have hHerm : ∀ j, (SigmaInv j).IsHermitian := fun j ↦ (hS j).isHermitian
  have hunit := isUnit_irlsNormalMat hε W₀ T hS hβ₁ Z₂
  have hfd := hasFDerivAt_irlsObj ε W₀ hne T hHerm R β₁ (irlsOpt ε W₀ T SigmaInv R β₁ Z₂) Z₂
  rw [hfd.fderiv]
  ext H
  simp [irlsNormalMat_mulVec_vec_irlsOpt ε W₀ T SigmaInv R β₁ Z₂ hunit]

/-- Exact Fréchet derivative of `Z ↦ problemZ1Obj T SigmaInv R β₁ Z Z₂` at any matrix `Z₁` with
all entries nonzero (``, ``). -/
theorem hasFDerivAt_problemZ1Obj [Fintype N] [Fintype M] [Fintype S] [Fintype F] [Fintype nEs]
    (T : F → Matrix M N ℂ) {SigmaInv : F → Matrix M M ℂ} (hS : ∀ j, (SigmaInv j).IsHermitian)
    (R : F → Matrix M S ℂ) (β₁ : ℝ) {Z₁ : Matrix N nEs ℂ} (hZ₁ : ∀ i k, Z₁ i k ≠ 0)
    (Z₂ : Matrix nEs S ℂ) :
    HasFDerivAt (fun Z : Matrix N nEs ℂ ↦ problemZ1Obj T SigmaInv R β₁ Z Z₂)
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun H ↦
            2 * Complex.re (star (z1AdjointEvalOp T Z₂
              fun j ↦ SigmaInv j * (T j * Z₁ * Z₂ - R j)).vec ⬝ᵥ H.vec) +
            β₁ * complexEntryL1NormDeriv Z₁ H
           map_add' := fun H₁ H₂ ↦ by
             simp only [Matrix.vec_add, dotProduct_add, Complex.add_re]
             rw [show complexEntryL1NormDeriv Z₁ (H₁ + H₂) =
               complexEntryL1NormDeriv Z₁ H₁ + complexEntryL1NormDeriv Z₁ H₂ from
               map_add (complexEntryL1NormCLM Z₁) H₁ H₂]
             ring
           map_smul' := fun c H ↦ by
             simp only [Matrix.vec_smul, Complex.real_smul, dotProduct_smul, smul_eq_mul,
               re_ofReal_mul_complex, RingHom.id_apply]
             rw [show complexEntryL1NormDeriv Z₁ (c • H) = c * complexEntryL1NormDeriv Z₁ H from
               map_smul (complexEntryL1NormCLM Z₁) c H]
             ring } : Matrix N nEs ℂ →ₗ[ℝ] ℝ)) Z₁ := by
  open scoped Matrix.Norms.Elementwise in
  · have hobj : (fun Z : Matrix N nEs ℂ ↦ problemZ1Obj T SigmaInv R β₁ Z Z₂) =
        (fun Z ↦ ∑ j : F, weightedMatNormSq (SigmaInv j) (T j * Z * Z₂ - R j)) +
          fun Z ↦ β₁ * complexEntryL1Norm Z :=
      funext fun Z ↦ problemZ1Obj_def T SigmaInv R β₁ Z Z₂
    rw [hobj]
    have hdata := hasFDerivAt_z1DataMisfit T hS R Z₁ Z₂
    have hreg := (hasFDerivAt_complexEntryL1Norm hZ₁).const_mul β₁
    refine (hdata.add hreg).congr_fderiv (ContinuousLinearMap.ext fun H ↦ ?_)
    rfl

/-- Full-objective gradient approximation: at any `Z₁` with all entries nonzero, the Fréchet
derivative of `irlsObj ε Z₁` converges in `Matrix N nEs ℂ →L[ℝ] ℝ` to the Fréchet derivative
of `problemZ1Obj` as `ε → 0⁺` (``, line 361). -/
theorem tendsto_fderiv_irlsObj_eq_fderiv_problemZ1Obj [Fintype N] [Fintype M] [Fintype S]
    [Fintype F] [Fintype nEs] [DecidableEq N] [DecidableEq nEs] (T : F → Matrix M N ℂ)
    {SigmaInv : F → Matrix M M ℂ} (hS : ∀ j, (SigmaInv j).IsHermitian) (R : F → Matrix M S ℂ)
    (β₁ : ℝ) {Z₁ : Matrix N nEs ℂ} (hZ₁ : ∀ i k, Z₁ i k ≠ 0) (Z₂ : Matrix nEs S ℂ) :
    Filter.Tendsto
      (fun ε ↦ fderiv ℝ (fun Z : Matrix N nEs ℂ ↦ irlsObj ε Z₁ T SigmaInv R β₁ Z Z₂) Z₁)
      (𝓝[>] 0)
      (𝓝 (fderiv ℝ (fun Z : Matrix N nEs ℂ ↦ problemZ1Obj T SigmaInv R β₁ Z Z₂) Z₁)) := by
  open scoped Matrix.Norms.Elementwise in
  · have hobj_irls (ε : ℝ) :
        (fun Z : Matrix N nEs ℂ ↦ irlsObj ε Z₁ T SigmaInv R β₁ Z Z₂) =
          (fun Z ↦ ∑ j : F, weightedMatNormSq (SigmaInv j) (T j * Z * Z₂ - R j)) +
            fun Z ↦ β₁ * irlsSmoothNorm ε Z₁ Z := rfl
    have hobj_prob :
        (fun Z : Matrix N nEs ℂ ↦ problemZ1Obj T SigmaInv R β₁ Z Z₂) =
          (fun Z ↦ ∑ j : F, weightedMatNormSq (SigmaInv j) (T j * Z * Z₂ - R j)) +
            fun Z ↦ β₁ * complexEntryL1Norm Z :=
      funext fun Z ↦ problemZ1Obj_def T SigmaInv R β₁ Z Z₂
    have hdata := hasFDerivAt_z1DataMisfit T hS R Z₁ Z₂
    have hprob :
        fderiv ℝ (fun Z : Matrix N nEs ℂ ↦ problemZ1Obj T SigmaInv R β₁ Z Z₂) Z₁ =
          fderiv ℝ (fun Z ↦ ∑ j : F, weightedMatNormSq (SigmaInv j) (T j * Z * Z₂ - R j)) Z₁ +
            β₁ • fderiv ℝ (complexEntryL1Norm : Matrix N nEs ℂ → ℝ) Z₁ := by
      rw [hobj_prob]
      exact (hdata.add ((hasFDerivAt_complexEntryL1Norm hZ₁).const_mul β₁)).fderiv.trans (by
        rw [hdata.fderiv, (hasFDerivAt_complexEntryL1Norm hZ₁).fderiv]; rfl)
    rw [hprob]
    have hlim : Filter.Tendsto
        (fun ε ↦
          fderiv ℝ (fun Z ↦ ∑ j : F, weightedMatNormSq (SigmaInv j) (T j * Z * Z₂ - R j)) Z₁ +
            β₁ • fderiv ℝ (irlsSmoothNorm ε Z₁) Z₁)
        (𝓝[>] 0)
        (𝓝 (fderiv ℝ (fun Z ↦ ∑ j : F, weightedMatNormSq (SigmaInv j) (T j * Z * Z₂ - R j)) Z₁ +
          β₁ • fderiv ℝ (complexEntryL1Norm : Matrix N nEs ℂ → ℝ) Z₁)) :=
      tendsto_const_nhds.add
        ((tendsto_fderiv_irlsSmoothNorm_eq_fderiv_complexEntryL1Norm hZ₁).const_smul β₁)
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hne : ∀ i k, ‖Z₁ i k‖ + ε ≠ 0 :=
      fun i k ↦ (add_pos_of_nonneg_of_pos (norm_nonneg _) hε).ne'
    rw [hobj_irls]
    have hreg := hasFDerivAt_irlsSmoothNorm ε Z₁ Z₁ hne
    exact ((hdata.add (hreg.const_mul β₁)).fderiv.trans (by
      rw [hdata.fderiv, hreg.fderiv]; rfl)).symm

/-- Pointwise AM–GM upper bound relating `problemZ1Obj` to `irlsObj`: for `0 ≤ β₁` and `0 < ε`,
`problemZ1Obj ... Z₁ Z₂ ≤ irlsObj ... Z₁ Z₂ + (β₁ / 2) * ∑ i, ∑ k, (‖W₀ i k‖ + ε)`. -/
theorem problemZ1Obj_le_irlsObj_add [Fintype N] [Fintype M] [Fintype S] [Fintype F]
    [Fintype nEs] [DecidableEq N] [DecidableEq nEs] {ε : ℝ} (hε : 0 < ε)
    (W₀ : Matrix N nEs ℂ) (T : F → Matrix M N ℂ) (SigmaInv : F → Matrix M M ℂ)
    (R : F → Matrix M S ℂ) {β₁ : ℝ} (hβ₁ : 0 ≤ β₁) (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) :
    problemZ1Obj T SigmaInv R β₁ Z₁ Z₂ ≤
      irlsObj ε W₀ T SigmaInv R β₁ Z₁ Z₂ +
        (β₁ / 2) * ∑ i : N, ∑ k : nEs, (‖W₀ i k‖ + ε) := by
  rw [problemZ1Obj_def, irlsObj_def, irlsSmoothNorm_eq_sum]
  have hsum_le :
      complexEntryL1Norm Z₁ ≤
        (1 / 2 : ℝ) * (∑ i : N, ∑ k : nEs, ‖Z₁ i k‖ ^ 2 / (‖W₀ i k‖ + ε)) +
          (1 / 2 : ℝ) * (∑ i : N, ∑ k : nEs, (‖W₀ i k‖ + ε)) := by
    rw [complexEntryL1Norm_eq_sum, ← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hr : 0 < ‖W₀ i k‖ + ε := add_pos_of_nonneg_of_pos (norm_nonneg _) hε
    have hsq : 0 ≤ (‖Z₁ i k‖ - (‖W₀ i k‖ + ε)) ^ 2 := sq_nonneg _
    rw [show (1 / 2 : ℝ) * (‖Z₁ i k‖ ^ 2 / (‖W₀ i k‖ + ε) + (‖W₀ i k‖ + ε)) =
      (‖Z₁ i k‖ ^ 2 / (‖W₀ i k‖ + ε) + (‖W₀ i k‖ + ε)) / 2 by ring,
      le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    nlinarith [div_mul_cancel₀ (‖Z₁ i k‖ ^ 2) hr.ne']
  nlinarith

/-- $O(\varepsilon)$ majorization bound for the exact IRLS update `irlsOpt`:
`problemZ1Obj ... (irlsOpt ...) Z₂ ≤ problemZ1Obj ... W₀ Z₂ + (β₁ / 2) * |N| * |nEs| * ε`. -/
theorem problemZ1Obj_irlsOpt_le_add_eps [Fintype N] [Fintype M] [Fintype S] [Fintype F]
    [Fintype nEs] [DecidableEq N] [DecidableEq nEs] [DecidableEq S] {ε : ℝ} (hε : 0 < ε)
    (W₀ : Matrix N nEs ℂ) (T : F → Matrix M N ℂ) {SigmaInv : F → Matrix M M ℂ}
    (hS : ∀ j, (SigmaInv j).PosSemidef) (R : F → Matrix M S ℂ) {β₁ : ℝ} (hβ₁ : 0 < β₁)
    (Z₂ : Matrix nEs S ℂ) :
    problemZ1Obj T SigmaInv R β₁ (irlsOpt ε W₀ T SigmaInv R β₁ Z₂) Z₂ ≤
      problemZ1Obj T SigmaInv R β₁ W₀ Z₂ +
        (β₁ / 2) * ((Fintype.card N : ℝ) * Fintype.card nEs) * ε := by
  have h1 := problemZ1Obj_le_irlsObj_add hε W₀ T SigmaInv R hβ₁.le
    (irlsOpt ε W₀ T SigmaInv R β₁ Z₂) Z₂
  have h2 := irlsObj_irlsOpt_le hε W₀ T hS R hβ₁ Z₂ W₀
  have h3 : irlsObj ε W₀ T SigmaInv R β₁ W₀ Z₂ +
      (β₁ / 2) * (∑ i : N, ∑ k : nEs, (‖W₀ i k‖ + ε)) ≤
      problemZ1Obj T SigmaInv R β₁ W₀ Z₂ +
        (β₁ / 2) * ((Fintype.card N : ℝ) * Fintype.card nEs) * ε := by
    rw [irlsObj_def, problemZ1Obj_def, irlsSmoothNorm_eq_sum]
    have hgap :
        (1 / 2 : ℝ) * (∑ i : N, ∑ k : nEs, ‖W₀ i k‖ ^ 2 / (‖W₀ i k‖ + ε)) +
          (1 / 2 : ℝ) * (∑ i : N, ∑ k : nEs, (‖W₀ i k‖ + ε)) -
          (∑ i : N, ∑ k : nEs, ‖W₀ i k‖) ≤
          (1 / 2 : ℝ) * ((Fintype.card N : ℝ) * Fintype.card nEs) * ε := by
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hcard : (1 / 2 : ℝ) * ((Fintype.card N : ℝ) * Fintype.card nEs) * ε =
          ∑ _i : N, ∑ _k : nEs, (1 / 2 : ℝ) * ε := by
        simp [Finset.sum_const, nsmul_eq_mul]; ring
      rw [hcard]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hr : 0 < ‖W₀ i k‖ + ε := add_pos_of_nonneg_of_pos (norm_nonneg _) hε
      have hid : (1 / 2 : ℝ) * (‖W₀ i k‖ ^ 2 / (‖W₀ i k‖ + ε) + (‖W₀ i k‖ + ε)) - ‖W₀ i k‖ =
          ε ^ 2 / (2 * (‖W₀ i k‖ + ε)) := by
        field_simp [hr.ne']; ring
      rw [hid, div_le_iff₀ (mul_pos (by norm_num) hr)]
      have hnn : 0 ≤ ‖W₀ i k‖ := norm_nonneg _
      nlinarith [sq_nonneg ε]
    rw [complexEntryL1Norm_eq_sum]
    nlinarith
  linarith

end OperatorsAndNormalEquations

/-! ### 4. Bridge to `LowRankExtended` and Concrete Witnesses -/

section BridgeAndWitnesses

variable {N M S F nEs : Type*}

/-- Global optimality characterization for the IRLS `Z₁` subproblem instantiated with the FWI
transfer operator `fwiTransfer` and unextended residual `fwiResidual`. -/
theorem isGlobalMin_irlsObj_fwi_iff [Fintype N] [Fintype M] [Fintype S] [Fintype F]
    [Fintype nEs] [DecidableEq N] [DecidableEq nEs] [DecidableEq S] (L : Matrix N N ℂ)
    (ω : F → ℝ) (P : Matrix N M ℝ) {SigmaInv : F → Matrix M M ℂ}
    (hS : ∀ j, (SigmaInv j).PosSemidef) (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ)
    {ε : ℝ} (hε : 0 < ε) (W₀ : Matrix N nEs ℂ) {β₁ : ℝ} (hβ₁ : 0 < β₁) (m : N → ℝ)
    (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ) :
    IsMinOn (fun Z ↦ irlsObj ε W₀ (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv
        (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m) β₁ Z Z₂) Set.univ Z₁ ↔
      Z₁ = irlsOpt ε W₀ (fun j ↦ fwiTransfer L (ω j) P m) SigmaInv
        (fun j ↦ fwiResidual L (ω j) P Q (dObs j) m) β₁ Z₂ :=
  isGlobalMin_irlsObj_iff_eq_irlsOpt hε W₀ _ hS _ hβ₁ Z₂ Z₁

/-- Combining an `irlsOpt`-based `Z₁'` update (when it does not increase `problemZ1Obj`) with
`alm_cycle_le` from `LowRankExtended` yields a non-increasing full ALM cycle. -/
theorem alm_cycle_le_of_irlsOpt [Fintype N] [Fintype M] [Fintype S] [Fintype F] [Fintype nEs]
    [DecidableEq N] [DecidableEq nEs] [DecidableEq S] (L : Matrix N N ℂ) (ω : F → ℝ)
    (P : Matrix N M ℝ) {SigmaInv : F → Matrix M M ℂ} (hS : ∀ j, (SigmaInv j).PosSemidef)
    (Q : Matrix N S ℂ) (dObs : F → Matrix M S ℂ) (ε : ℝ) (β₁ : ℝ) {β₂ : ℝ} (hβ₂ : 0 < β₂)
    (α : ℝ) (Reg : (N → ℝ) → ℝ) {m m' : N → ℝ} (Z₁ : Matrix N nEs ℂ) (Z₂ : Matrix nEs S ℂ)
    (hZ₁_dec :
      let T := fun j ↦ fwiTransfer L (ω j) P m
      let Res := fun j ↦ fwiResidual L (ω j) P Q (dObs j) m
      let Z₂₁ := z2ExactOpt T SigmaInv Res β₂ Z₁
      let Z₁' := irlsOpt ε Z₁ T SigmaInv Res β₁ Z₂₁
      problemZ1Obj T SigmaInv Res β₁ Z₁' Z₂₁ ≤ problemZ1Obj T SigmaInv Res β₁ Z₁ Z₂₁)
    (hm :
      let T := fun j ↦ fwiTransfer L (ω j) P m
      let Res := fun j ↦ fwiResidual L (ω j) P Q (dObs j) m
      let Z₂₁ := z2ExactOpt T SigmaInv Res β₂ Z₁
      let Z₁' := irlsOpt ε Z₁ T SigmaInv Res β₁ Z₂₁
      let Z₂' := z2ExactOpt T SigmaInv Res β₂ Z₁'
      fwiMisfit L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j) Q.col (Z₁' * Z₂').col
          (fun s j ↦ (dObs j).col s) m' + α * Reg m' ≤
        fwiMisfit L ω (fun _ ↦ P) (fun _ j ↦ SigmaInv j) Q.col (Z₁' * Z₂').col
          (fun s j ↦ (dObs j).col s) m + α * Reg m) :
    let T := fun j ↦ fwiTransfer L (ω j) P m
    let Res := fun j ↦ fwiResidual L (ω j) P Q (dObs j) m
    let Z₂₁ := z2ExactOpt T SigmaInv Res β₂ Z₁
    let Z₁' := irlsOpt ε Z₁ T SigmaInv Res β₁ Z₂₁
    let Z₂' := z2ExactOpt T SigmaInv Res β₂ Z₁'
    phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m' Z₁' Z₂' ≤
      phiLowRankExtSrc L ω P SigmaInv Q dObs β₁ β₂ α Reg m Z₁ Z₂ :=
  alm_cycle_le L ω P hS Q dObs β₁ hβ₂ α Reg Z₂ hZ₁_dec hm

/-- Concrete nontrivial `Fin 2` positive witness (`nEs = Fin 1`, `N = S = M = Fin 2`):
`0 < ε`, `0 < β₁`, `irlsWeightMat_posDef`, `irlsNormalMat_posDef`, global optimality of `irlsOpt`
for `irlsObj`, and exact `z1EvalOp` / `z1AdjointEvalOp` Frobenius adjointness. -/
theorem irls_fin_two_witness :
    let ε : ℝ := 1
    let β₁ : ℝ := 2
    let W₀ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let T : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun _ ↦ Matrix.of fun i j ↦ if i = j then 2 else -1
    let SigmaInv : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let R : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun _ ↦ Matrix.of fun i _ ↦ if i = 0 then (1 : ℂ) else Complex.I
    let Z₂ : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ j ↦ if j = 0 then 1 else 2
    let Z₁ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then Complex.I else 1
    0 < ε ∧ 0 < β₁ ∧ (irlsWeightMat ε W₀).PosDef ∧
      (irlsNormalMat ε W₀ T SigmaInv β₁ Z₂).PosDef ∧
      IsMinOn (fun Z ↦ irlsObj ε W₀ T SigmaInv R β₁ Z Z₂) Set.univ
        (irlsOpt ε W₀ T SigmaInv R β₁ Z₂) ∧
      ∑ j : Fin 1, star (R j).vec ⬝ᵥ (z1EvalOp T Z₂ Z₁ j).vec =
        star (z1AdjointEvalOp T Z₂ R).vec ⬝ᵥ Z₁.vec := by
  intro ε β₁ W₀ T SigmaInv R Z₂ Z₁
  have hε : 0 < ε := by norm_num [ε]
  have hβ₁ : 0 < β₁ := by norm_num [β₁]
  have hS : ∀ j : Fin 1, (SigmaInv j).PosSemidef := fun _ ↦ Matrix.PosSemidef.one
  exact ⟨hε, hβ₁, irlsWeightMat_posDef hε W₀, irlsNormalMat_posDef hε W₀ T hS hβ₁ Z₂,
    (isGlobalMin_irlsObj_iff_eq_irlsOpt hε W₀ T hS R hβ₁ Z₂
      (irlsOpt ε W₀ T SigmaInv R β₁ Z₂)).mpr rfl,
    z1EvalOp_frobenius_adjoint T Z₂ Z₁ R⟩

/-- Contrast witness on `1 × 1` `Z₁ = 1`: `irlsSmoothNorm ε Z₁ Z₁ = 1 / (2 * (1 + ε))` converges
to `1 / 2 ≠ 1 = complexEntryL1Norm Z₁` in *value*, while its directional derivative
`irlsSmoothNormDeriv ε Z₁ Z₁ H` converges to `complexEntryL1NormDeriv Z₁ H` in *gradient*. -/
theorem irlsSmoothNorm_value_half_witness_fin_one :
    let Z₁ : Matrix (Fin 1) (Fin 1) ℂ := 1
    (∀ ε : ℝ, 0 < ε → irlsSmoothNorm ε Z₁ Z₁ = 1 / (2 * (1 + ε))) ∧
      Filter.Tendsto (fun ε ↦ irlsSmoothNorm ε Z₁ Z₁) (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) ∧
      complexEntryL1Norm Z₁ = 1 ∧ (1 / 2 : ℝ) ≠ complexEntryL1Norm Z₁ ∧
      (∀ H : Matrix (Fin 1) (Fin 1) ℂ,
        Filter.Tendsto (fun ε ↦ irlsSmoothNormDeriv ε Z₁ Z₁ H) (𝓝[>] 0)
          (𝓝 (complexEntryL1NormDeriv Z₁ H)) ∧
        complexEntryL1NormDeriv Z₁ H = (H 0 0).re) := by
  intro Z₁
  have hval : ∀ ε : ℝ, 0 < ε → irlsSmoothNorm ε Z₁ Z₁ = 1 / (2 * (1 + ε)) := fun ε _ ↦ by
    rw [irlsSmoothNorm_eq_sum]
    simp [Z₁]
    ring
  have hL1 : complexEntryL1Norm Z₁ = 1 := by simp [complexEntryL1Norm_eq_sum, Z₁]
  have hlim := tendsto_irlsSmoothNorm_self Z₁
  rw [hL1, mul_one] at hlim
  have hne : ∀ i k : Fin 1, Z₁ i k ≠ 0 := fun i k ↦ by
    fin_cases i; fin_cases k; simp [Z₁]
  refine ⟨hval, hlim, hL1, by rw [hL1]; norm_num,
    fun H ↦ ⟨tendsto_irlsSmoothNormDeriv hne H, ?_⟩⟩
  simp [complexEntryL1NormDeriv_def, Z₁]

/-- Negative / non-tautology witness: when `β₁ = 0` and `T = 0`, `irlsNormalMat` vanishes and
is NOT positive definite. -/
theorem irlsNormalMat_zero_beta_not_posDef_fin_two :
    let ε : ℝ := 1
    let W₀ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
    let T : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := 0
    let SigmaInv : Fin 1 → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1
    let Z₂ : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
    irlsNormalMat ε W₀ T SigmaInv 0 Z₂ = 0 ∧
      ¬ (irlsNormalMat ε W₀ T SigmaInv 0 Z₂).PosDef := by
  intro ε W₀ T SigmaInv Z₂
  have hzero : irlsNormalMat ε W₀ T SigmaInv 0 Z₂ = 0 := by
    ext p q; simp [irlsNormalMat_apply, T]
  refine ⟨hzero, fun hpd ↦ ?_⟩
  rw [hzero] at hpd
  have hdiag := hpd.diag_pos (i := ((0 : Fin 1), (0 : Fin 2)))
  simp at hdiag

/-- Negative / non-tautology witness: at `ε = 0` and `W₀ = 0`, `irlsWeightMat` vanishes, is not
invertible, and is not positive definite. -/
theorem irlsWeightMat_zero_not_posDef_fin_two :
    let W₀ : Matrix (Fin 2) (Fin 1) ℂ := 0
    irlsWeightMat 0 W₀ = 0 ∧ ¬ IsUnit (irlsWeightMat 0 W₀) ∧ ¬ (irlsWeightMat 0 W₀).PosDef := by
  intro W₀
  have hzero : irlsWeightMat 0 W₀ = 0 := by ext p q; simp [irlsWeightMat_apply, W₀]
  refine ⟨hzero, by rw [hzero]; simp, fun hpd ↦ ?_⟩
  rw [hzero] at hpd
  have hdiag := hpd.diag_pos (i := ((0 : Fin 1), (0 : Fin 2)))
  simp at hdiag

end BridgeAndWitnesses

end

end Papers.arxiv_2102_06014
