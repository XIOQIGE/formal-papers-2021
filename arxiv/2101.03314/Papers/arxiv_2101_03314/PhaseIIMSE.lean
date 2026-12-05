module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Wei, Ming-Min Zhao, Min-Jian Zhao,
   Yunlong Cai, "Channel Estimation for IRS-aided Multiuser Communications with Reduced Error
   Propagation", arXiv:2101.03314 (v1), https://arxiv.org/abs/2101.03314. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03314.AsymptoticMSE
public import Papers.arxiv_2101_03314.MSEComparison
public import Papers.arxiv_2101_03314.MatrixProbabilityLemmas
public import Papers.arxiv_2101_03314.SystemModel
public import Papers.arxiv_2101_03314.TwoPhaseProtocol

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.StrongLaw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Phase II ($M \ge N$) Block Pseudoinverse, Finite-$M$ MSEs, and Proposition 1

This module formalizes Section IV-B1 and Appendix B of Yi Wei, Ming-Min Zhao, Min-Jian Zhao, and
Yunlong Cai, *"Channel Estimation for IRS-aided Multiuser Communications with Reduced Error
Propagation"* (`arXiv:2101.03314v1`).

For the regime $M \ge N$, we construct the explicit Moore–Penrose block pseudoinverse
`phaseIIBlockMatPinv` of $\hat{\mathbf{V}}^{\mathrm{II}}$, establish the block covariance and
error-coupling identities (`\eqref{D-3}`, `\eqref{D-2}`), prove the exact finite-$M$
direct-channel MSE (`\eqref{E2k}`) and scaling-vector MSE decomposition (`\eqref{D-5}`), derive
Proposition 1 (`\label{Pro2}`, `\eqref{D-7}`) under certainty-equivalence substitution (both on
abstract moments and directly on the Rayleigh/AWGN product probability space), and establish the
almost-sure large-$M$ strong-law limits of both $M (\hat{\mathbf{H}}_1^H \hat{\mathbf{H}}_1)^{-1}$
and $\mathrm{tr}(\mathbf{R}_k(M))$.

## Main declarations

* `Papers.«arxiv-2101.03314».phaseIIBlockMatPinv`,
  `Papers.«arxiv-2101.03314».pinv_phaseIIBlockMat`,
  `Papers.«arxiv-2101.03314».phaseIIBlockMatPinv_mul_conjTranspose`,
  `Papers.«arxiv-2101.03314».phaseIIBlockMatPinv_mul_errorMat`: explicit Moore–Penrose
  pseudoinverse of $\hat{\mathbf{V}}^{\mathrm{II}}$ and block product identities (`\eqref{D-3}`,
  `\eqref{D-2}`).
* `Papers.«arxiv-2101.03314».pinv_conjTranspose_mul_pinv_eq_inv_of_isUnit` and
  `Papers.«arxiv-2101.03314».pinv_conjTranspose_mul_pinv_ne_inv_tall`: square-invertible validity
  and tall-matrix counterexample for `\eqref{Pmuk2a}`.
* `Papers.«arxiv-2101.03314».phaseIIDirectErrorCaseA_expected_norm_sq`,
  `Papers.«arxiv-2101.03314».phaseIIDirectErrorCaseA_expected_norm_sq_awgn`, and
  `Papers.«arxiv-2101.03314».phaseIIScalingErrorCaseA_decomp`: exact direct MSE (`\eqref{E2k}`)
  and scaling-vector MSE decomposition (`\eqref{D-5}`).
* `Papers.«arxiv-2101.03314».proposition1_certainty_equivalence`,
  `Papers.«arxiv-2101.03314».proposition1_certainty_equivalence_rayleigh`,
  `Papers.«arxiv-2101.03314».phaseII_caseA_large_M_tendsto_ae`,
  `Papers.«arxiv-2101.03314».phaseII_caseA_large_M_trace_tendsto_ae`, and
  `Papers.«arxiv-2101.03314».phaseII_caseA_Rk_large_M_tendsto_ae`: Proposition 1 certainty
  equivalence and almost-sure large-$M$ strong-law limits.

## Source correspondence

* Section IV-B1 & Appendix B (`\eqref{D-3}`, `\eqref{D-2}`, `\eqref{E2k}`, `\eqref{D-5}`,
  Proposition `\label{Pro2}`, `\eqref{D-7}`, `\eqref{Pmuk2a}`, lines 914–1113 and 1862–1899):
  `phaseIIBlockMatPinv`, `pinv_phaseIIBlockMat`, `phaseIIBlockMatPinv_mul_conjTranspose`,
  `phaseIIBlockMatPinv_mul_errorMat`, `pinv_conjTranspose_mul_pinv_eq_inv_of_isUnit`,
  `pinv_conjTranspose_mul_pinv_ne_inv_tall`, `phaseIIDirectErrorCaseA_expected_norm_sq`,
  `phaseIIDirectErrorCaseA_expected_norm_sq_awgn`, `phaseIIScalingErrorCaseA_decomp`,
  `proposition1_certainty_equivalence`, `proposition1_certainty_equivalence_rayleigh`,
  `phaseII_caseA_large_M_tendsto_ae`, `phaseII_caseA_large_M_trace_tendsto_ae`,
  `phaseII_caseA_Rk_large_M_tendsto_ae`.

## Formalization notes

1. **Pseudoinverse product identity in Appendix B (`arXiv:2101.03314v1`, Section IV-B1 &
   Appendix B, `\eqref{D-2}` and `\eqref{Pmuk2a}`, lines 1011–1013 and 1882)**: Equation
   `\eqref{Pmuk2a}` rewrites $\Delta\mathbf{H}_1^H (\hat{\mathbf{H}}_1^H)^\dagger
   \hat{\mathbf{H}}_1^\dagger \Delta\mathbf{H}_1$ as
   $(\Delta\mathbf{H}_1^\dagger \hat{\mathbf{H}}_1
   (\Delta\mathbf{H}_1^\dagger \hat{\mathbf{H}}_1)^H)^{-1}$; this identity holds for square
   invertible matrices $M = N$ (`pinv_conjTranspose_mul_pinv_eq_inv_of_isUnit`) but fails in
   general for tall full-column-rank matrices $M > N$ (`pinv_conjTranspose_mul_pinv_ne_inv_tall`,
   witnessed at $M = 2, N = 1$ with $\hat{\mathbf{H}}_1 = [1; 0]$ and
   $\Delta\mathbf{H}_1 = [1; 1]$). Consequently, for fixed $N$ as $M \to \infty$ under i.i.d.
   rows, $\mathrm{tr}(\mathbf{R}_k(M))$ converges almost surely to
   $\big(\frac{\sigma^2}{p(N+1)l_1^{\mathrm{UI}}l^{\mathrm{IB}} + \sigma^2}\big)^2
   \|\boldsymbol{\mu}_k\|^2$ (`phaseII_caseA_Rk_large_M_tendsto_ae`) rather than to
   $\lim_{M \to \infty} \frac{M\sigma^2 \|\boldsymbol{\mu}_k\|^2}{Nl_1^{\mathrm{UI}}l^{\mathrm{IB}}
   p(N+1) + M\sigma^2} = \|\boldsymbol{\mu}_k\|^2$.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix ENNReal

namespace Papers.arxiv_2101_03314

/-! ### Phase II Case M ≥ N: Exact Block Pseudoinverse, MSEs, and Proposition 1 -/

section PhaseIICaseAMSE

private lemma phaseIIBlockMat_apply_inl {M N : ℕ} (H1 : Matrix (Fin M) (Fin N) ℂ)
    (b : Fin 2) (m : Fin M) (n : Fin N) :
    phaseIIBlockMat H1 (b, m) (Sum.inl n) = if b = 0 then H1 m n else -H1 m n := by
  fin_cases b <;> rfl

private lemma phaseIIBlockMat_apply_inr {M N : ℕ} (H1 : Matrix (Fin M) (Fin N) ℂ)
    (b : Fin 2) (m m' : Fin M) :
    phaseIIBlockMat H1 (b, m) (Sum.inr m') = (1 : Matrix (Fin M) (Fin M) ℂ) m m' := by
  fin_cases b <;> rfl

private lemma phaseIIErrorMatCaseA_apply_zero {M N : ℕ} (ΔH1 : Matrix (Fin M) (Fin N) ℂ)
    (m : Fin M) (n : Fin N) :
    phaseIIErrorMatCaseA ΔH1 (0, m) n = ΔH1 m n := rfl

private lemma phaseIIErrorMatCaseA_apply_one {M N : ℕ} (ΔH1 : Matrix (Fin M) (Fin N) ℂ)
    (m : Fin M) (n : Fin N) :
    phaseIIErrorMatCaseA ΔH1 (1, m) n = -ΔH1 m n := rfl

private lemma phaseIIAuxMatrixCaseA_apply {K M : ℕ} (u : Fin (K - 1))
    (bm₁ : Fin 2 × Fin M) (bsm₂ : (Fin 2 × Fin (K - 1)) × Fin M) :
    phaseIIAuxMatrixCaseA K M u bm₁ bsm₂ =
      if bm₁.1 = bsm₂.1.1 then
        star (dftMatrixUnnorm (K - 1) bsm₂.1.2 u) *
          (1 : Matrix (Fin M) (Fin M) ℂ) bm₁.2 bsm₂.2
      else 0 := rfl

/-- Explicit Moore–Penrose block pseudoinverse of $\hat{\mathbf{V}}^{\mathrm{II}} =
[\hat{\mathbf{H}}_1, \mathbf{I}_M; -\hat{\mathbf{H}}_1, \mathbf{I}_M]$:
$(\hat{\mathbf{V}}^{\mathrm{II}})^\dagger = \frac{1}{2}
[\hat{\mathbf{H}}_1^\dagger, -\hat{\mathbf{H}}_1^\dagger; \mathbf{I}_M, \mathbf{I}_M]$. -/
def phaseIIBlockMatPinv {M N : ℕ} (H1_hat : Matrix (Fin M) (Fin N) ℂ) :
    Matrix (Fin N ⊕ Fin M) (Fin 2 × Fin M) ℂ :=
  (2⁻¹ : ℂ) • Matrix.of fun (j : Fin N ⊕ Fin M) (bm : Fin 2 × Fin M) ↦
    match j, bm.1 with
    | Sum.inl n, 0 => H1_hat.pinv n bm.2
    | Sum.inl n, 1 => -H1_hat.pinv n bm.2
    | Sum.inr m', 0 => (1 : Matrix (Fin M) (Fin M) ℂ) m' bm.2
    | Sum.inr m', 1 => (1 : Matrix (Fin M) (Fin M) ℂ) m' bm.2

/-- Definitional unfolding of `phaseIIBlockMatPinv`. -/
theorem phaseIIBlockMatPinv_def {M N : ℕ} (H1_hat : Matrix (Fin M) (Fin N) ℂ) :
    phaseIIBlockMatPinv H1_hat =
      (2⁻¹ : ℂ) • Matrix.of fun (j : Fin N ⊕ Fin M) (bm : Fin 2 × Fin M) ↦
        match j, bm.1 with
        | Sum.inl n, 0 => H1_hat.pinv n bm.2
        | Sum.inl n, 1 => -H1_hat.pinv n bm.2
        | Sum.inr m', 0 => (1 : Matrix (Fin M) (Fin M) ℂ) m' bm.2
        | Sum.inr m', 1 => (1 : Matrix (Fin M) (Fin M) ℂ) m' bm.2 :=
  rfl

/-- Entrywise evaluation of `phaseIIBlockMatPinv`. -/
@[simp, grind =]
theorem phaseIIBlockMatPinv_apply {M N : ℕ} (H1_hat : Matrix (Fin M) (Fin N) ℂ)
    (j : Fin N ⊕ Fin M) (bm : Fin 2 × Fin M) :
    phaseIIBlockMatPinv H1_hat j bm =
      (2⁻¹ : ℂ) * match j, bm.1 with
        | Sum.inl n, 0 => H1_hat.pinv n bm.2
        | Sum.inl n, 1 => -H1_hat.pinv n bm.2
        | Sum.inr m', 0 => (1 : Matrix (Fin M) (Fin M) ℂ) m' bm.2
        | Sum.inr m', 1 => (1 : Matrix (Fin M) (Fin M) ℂ) m' bm.2 :=
  rfl

/-- Exact Moore–Penrose pseudoinverse formula $(\hat{\mathbf{V}}^{\mathrm{II}})^\dagger =
\mathrm{phaseIIBlockMatPinv}(\hat{\mathbf{H}}_1)$ when $\hat{\mathbf{H}}_1$ has injective
`mulVec`. -/
theorem pinv_phaseIIBlockMat {M N : ℕ} {H1_hat : Matrix (Fin M) (Fin N) ℂ}
    (hH1 : Function.Injective H1_hat.mulVec) :
    (phaseIIBlockMat H1_hat).pinv = phaseIIBlockMatPinv H1_hat := by
  have hV_inj := phaseIIBlockMat_mulVec_injective hH1
  have hA_unit : IsUnit (H1_hatᴴ * H1_hat) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective H1_hat).mpr hH1
  rw [Matrix.pinv_eq_of_mulVec_injective hV_inj, phaseIIBlockMat_conjTranspose_mul_self,
    inv_smul_matrix (by norm_num : (2 : ℂ) ≠ 0),
    inv_fromBlocks_zero_offdiag hA_unit isUnit_one, inv_one, Matrix.smul_mul]
  rw [phaseIIBlockMatPinv_def]
  congr 1
  ext j bm
  rcases j with n | m <;> rcases bm with ⟨b, m'⟩
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      Matrix.conjTranspose_apply]
    simp_rw [phaseIIBlockMat_apply_inl]
    have hpinv := congrFun (congrFun (Matrix.pinv_eq_of_mulVec_injective hH1) n) m'
    rw [Matrix.mul_apply] at hpinv
    fin_cases b
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
      simpa using hpinv.symm
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte,
        star_neg, mul_neg, Finset.sum_neg_distrib]
      simpa using hpinv.symm
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
      Matrix.conjTranspose_apply]
    simp_rw [phaseIIBlockMat_apply_inr]
    rw [Finset.sum_eq_single m]
    · fin_cases b <;> simp [Matrix.one_apply, eq_comm]
    · intro k _ hk; simp [Matrix.one_apply, hk.symm]
    · intro hm; exact absurd (Finset.mem_univ m) hm

/-- Block covariance identity:
$(\hat{\mathbf{V}}^{\mathrm{II}})^\dagger ((\hat{\mathbf{V}}^{\mathrm{II}})^\dagger)^H =
\frac{1}{2} \mathrm{diag}((\hat{\mathbf{H}}_1^H \hat{\mathbf{H}}_1)^{-1}, \mathbf{I}_M)$. -/
theorem phaseIIBlockMatPinv_mul_conjTranspose {M N : ℕ}
    {H1_hat : Matrix (Fin M) (Fin N) ℂ} (hH1 : Function.Injective H1_hat.mulVec) :
    phaseIIBlockMatPinv H1_hat * (phaseIIBlockMatPinv H1_hat)ᴴ =
      (2⁻¹ : ℂ) • Matrix.fromBlocks (H1_hatᴴ * H1_hat)⁻¹ 0 0 1 := by
  have hpinv_prod := pinv_mul_pinv_conjTranspose_of_mulVec_injective hH1
  ext j₁ j₂
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
  rcases j₁ with n₁ | m₁ <;> rcases j₂ with n₂ | m₂
  · simp only [phaseIIBlockMatPinv_apply, Fin.isValue, Matrix.conjTranspose_apply, star_mul,
      star_neg, Matrix.smul_apply, Matrix.fromBlocks_apply₁₁, smul_eq_mul]
    rw [← hpinv_prod, Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Matrix.conjTranspose_apply]
    have hstar : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by norm_num
    rw [hstar]
    ring
  · simp [phaseIIBlockMatPinv_apply, Matrix.conjTranspose_apply]
  · simp [phaseIIBlockMatPinv_apply, Matrix.conjTranspose_apply]
  · simp only [phaseIIBlockMatPinv_apply, Fin.isValue, Matrix.conjTranspose_apply, star_mul,
      Matrix.smul_apply, Matrix.fromBlocks_apply₂₂, smul_eq_mul]
    rw [Finset.sum_eq_single m₁]
    · by_cases hm : m₁ = m₂
      · subst hm; simp; ring
      · simp [hm, Ne.symm hm]
    · intro m _ hm
      simp [hm.symm]
    · intro hmem
      exact absurd (Finset.mem_univ m₁) hmem

/-- Error-coupling product identity:
$(\hat{\mathbf{V}}^{\mathrm{II}})^\dagger \Delta\mathbf{S} =
[\hat{\mathbf{H}}_1^\dagger \Delta\mathbf{H}_1; \mathbf{0}_{M \times N}]$. -/
theorem phaseIIBlockMatPinv_mul_errorMat {M N : ℕ}
    (H1_hat ΔH1 : Matrix (Fin M) (Fin N) ℂ) :
    phaseIIBlockMatPinv H1_hat * phaseIIErrorMatCaseA ΔH1 =
      Matrix.of fun (j : Fin N ⊕ Fin M) (n : Fin N) ↦
        match j with
        | Sum.inl n' => (H1_hat.pinv * ΔH1) n' n
        | Sum.inr _ => 0 := by
  ext j n
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
  rcases j with n' | m'
  · simp only [phaseIIBlockMatPinv_apply, Fin.isValue, phaseIIErrorMatCaseA_apply_zero,
      phaseIIErrorMatCaseA_apply_one, Matrix.of_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  · simp only [phaseIIBlockMatPinv_apply, Fin.isValue, phaseIIErrorMatCaseA_apply_zero,
      phaseIIErrorMatCaseA_apply_one, Matrix.of_apply]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    ring

/-- Square-invertible pseudoinverse product identity: when $A$ and $B$ are square invertible
matrices ($M = N$),
$B^H (A^H)^\dagger A^\dagger B = (B^\dagger A (B^\dagger A)^H)^{-1}$. -/
theorem pinv_conjTranspose_mul_pinv_eq_inv_of_isUnit {N : ℕ}
    {A B : Matrix (Fin N) (Fin N) ℂ} (hA : IsUnit A) (hB : IsUnit B) :
    Bᴴ * (Aᴴ).pinv * A.pinv * B = (B.pinv * A * (B.pinv * A)ᴴ)⁻¹ := by
  have pinv_of_unit : ∀ {X : Matrix (Fin N) (Fin N) ℂ}, IsUnit X → X.pinv = X⁻¹ := by
    intro X hX
    have hX_inj : Function.Injective X.mulVec := Matrix.mulVec_injective_iff_isUnit.mpr hX
    have hXH_det : IsUnit (Xᴴ).det := by
      rw [Matrix.det_conjTranspose]
      exact ((Matrix.isUnit_iff_isUnit_det X).mp hX).star
    rw [Matrix.pinv_eq_of_mulVec_injective hX_inj, Matrix.mul_inv_rev,
      Matrix.mul_assoc X⁻¹ Xᴴ⁻¹ Xᴴ, Matrix.nonsing_inv_mul Xᴴ hXH_det, Matrix.mul_one]
  have hA_pinv : A.pinv = A⁻¹ := pinv_of_unit hA
  have hB_pinv : B.pinv = B⁻¹ := pinv_of_unit hB
  have hAH_pinv : (Aᴴ).pinv = (A⁻¹)ᴴ := by
    rw [Matrix.pinv_conjTranspose, hA_pinv]
  have hB_det : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).mp hB
  rw [hA_pinv, hAH_pinv, hB_pinv, Matrix.mul_inv_rev (B⁻¹ * A) ((B⁻¹ * A)ᴴ)]
  have hinv1 : (B⁻¹ * A)⁻¹ = A⁻¹ * B := by
    rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv B hB_det]
  have hinv2 : ((B⁻¹ * A)ᴴ)⁻¹ = Bᴴ * (A⁻¹)ᴴ := by
    rw [← Matrix.conjTranspose_nonsing_inv, hinv1, Matrix.conjTranspose_mul]
  rw [hinv1, hinv2, Matrix.mul_assoc (Bᴴ * (A⁻¹)ᴴ) A⁻¹ B, Matrix.mul_assoc Bᴴ (A⁻¹)ᴴ (A⁻¹ * B)]

/-- Counterexample showing that $B^H (A^H)^\dagger A^\dagger B =
(B^\dagger A (B^\dagger A)^H)^{-1}$ fails in general for tall full-column-rank matrices $M > N$:
at $M = 2, N = 1$ with $A = [1; 0]$ and $B = [1; 1]$, both $A$ and $B$ have injective `mulVec`
and $B^\dagger A$ is invertible, yet
$B^H (A^H)^\dagger A^\dagger B = [1] \neq [4] = (B^\dagger A (B^\dagger A)^H)^{-1}$. -/
theorem pinv_conjTranspose_mul_pinv_ne_inv_tall :
    let A : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]
    let B : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![1]]
    Function.Injective A.mulVec ∧ Function.Injective B.mulVec ∧
      Bᴴ * (Aᴴ).pinv * A.pinv * B ≠ (B.pinv * A * (B.pinv * A)ᴴ)⁻¹ := by
  dsimp only
  let A : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![0]]
  let B : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of ![![1], ![1]]
  have hA_inj : Function.Injective A.mulVec := by
    intro x y hxy
    have h0 := congrFun hxy 0
    simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, one_mul] at h0
    ext i; fin_cases i; exact h0
  have hB_inj : Function.Injective B.mulVec := by
    intro x y hxy
    have h0 := congrFun hxy 0
    simp only [B, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, one_mul] at h0
    ext i; fin_cases i; exact h0
  have hA_gram : Aᴴ * A = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j
    simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hB_gram : Bᴴ * B = (2 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j
    simp [B, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hA_pinv : A.pinv = Aᴴ := by
    rw [Matrix.pinv_eq_of_mulVec_injective hA_inj, hA_gram, inv_one, Matrix.one_mul]
  have hB_pinv : B.pinv = (2⁻¹ : ℂ) • Bᴴ := by
    rw [Matrix.pinv_eq_of_mulVec_injective hB_inj, hB_gram,
      inv_smul_matrix (by norm_num : (2 : ℂ) ≠ 0), inv_one, Matrix.smul_mul, Matrix.one_mul]
  refine ⟨hA_inj, hB_inj, fun hEq ↦ ?_⟩
  have h00 := congrFun (congrFun hEq 0) 0
  have hBA : Bᴴ * A = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hAB : Aᴴ * B = (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hlhs : (Bᴴ * (Aᴴ).pinv * A.pinv * B) 0 0 = 1 := by
    rw [Matrix.pinv_conjTranspose, hA_pinv, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc (Bᴴ * A) Aᴴ B, hBA, Matrix.one_mul, hAB]
    simp
  have hrhs_mat : B.pinv * A * (B.pinv * A)ᴴ =
      ((4⁻¹ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    rw [hB_pinv, Matrix.smul_mul, hBA, smul_mul_assoc, one_mul]
    ext i j; fin_cases i; fin_cases j
    simp
    norm_num
  have hrhs : ((B.pinv * A * (B.pinv * A)ᴴ)⁻¹) 0 0 = 4 := by
    rw [hrhs_mat, inv_smul_matrix (by norm_num : (4⁻¹ : ℂ) ≠ 0), inv_one]
    simp
  rw [hlhs, hrhs] at h00
  norm_num at h00

/-- Phase II Case $M \ge N$ direct-channel estimation error vector
$\Delta\mathbf{h}_{d,k} \triangleq \hat{\mathbf{h}}_{d,k} - \mathbf{h}_{d,k}$ for non-typical
user `u : Fin (K - 1)`. -/
def phaseIIDirectErrorCaseA {K M N : ℕ} (p : ℝ)
    (H1_hat ΔH1 : Matrix (Fin M) (Fin N) ℂ)
    (μ : Fin (K - 1) → Fin N → ℂ) (h_d : Fin (K - 1) → Fin M → ℂ)
    (n_II : ((Fin 2 × Fin (K - 1)) × Fin M) → ℂ) (u : Fin (K - 1)) : Fin M → ℂ :=
  let y_II := (Real.sqrt p : ℂ) •
    (phaseIIMatrixCaseA K (H1_hat + ΔH1) *ᵥ phaseIIUnknownVec μ h_d) + n_II
  fun m ↦ phaseIIEstimatorCaseA K p H1_hat y_II u (Sum.inr m) - h_d u m

/-- Phase II Case $M \ge N$ scaling-factor estimation error vector
$\Delta\boldsymbol{\mu}_k \triangleq \hat{\boldsymbol{\mu}}_k - \boldsymbol{\mu}_k$ for
non-typical user `u : Fin (K - 1)`. -/
def phaseIIScalingErrorCaseA {K M N : ℕ} (p : ℝ)
    (H1_hat ΔH1 : Matrix (Fin M) (Fin N) ℂ)
    (μ : Fin (K - 1) → Fin N → ℂ) (h_d : Fin (K - 1) → Fin M → ℂ)
    (n_II : ((Fin 2 × Fin (K - 1)) × Fin M) → ℂ) (u : Fin (K - 1)) : Fin N → ℂ :=
  let y_II := (Real.sqrt p : ℂ) •
    (phaseIIMatrixCaseA K (H1_hat + ΔH1) *ᵥ phaseIIUnknownVec μ h_d) + n_II
  fun n ↦ phaseIIEstimatorCaseA K p H1_hat y_II u (Sum.inl n) - μ u n

private lemma phaseIIAuxMatrixCaseA_mulVec {K M : ℕ} (u : Fin (K - 1))
    (n_II : ((Fin 2 × Fin (K - 1)) × Fin M) → ℂ) (b : Fin 2) (m : Fin M) :
    (phaseIIAuxMatrixCaseA K M u *ᵥ n_II) (b, m) =
      ∑ s : Fin (K - 1), star (dftMatrixUnnorm (K - 1) s u) * n_II ((b, s), m) := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Fin.sum_univ_two]
  fin_cases b
  · simp only [Fin.zero_eta]
    have h1 : (∑ s : Fin (K - 1), ∑ m' : Fin M,
        phaseIIAuxMatrixCaseA K M u (0, m) ((1, s), m') * n_II ((1, s), m')) = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun m' _ ↦ ?_
      simp [phaseIIAuxMatrixCaseA_apply]
    rw [h1, add_zero]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_eq_single m]
    · simp [phaseIIAuxMatrixCaseA_apply]
    · intro m' _ hm'; simp [phaseIIAuxMatrixCaseA_apply, hm'.symm]
    · intro hm'; exact absurd (Finset.mem_univ m) hm'
  · simp only [Fin.mk_one]
    have h0 : (∑ s : Fin (K - 1), ∑ m' : Fin M,
        phaseIIAuxMatrixCaseA K M u (1, m) ((0, s), m') * n_II ((0, s), m')) = 0 := by
      refine Finset.sum_eq_zero fun s _ ↦ Finset.sum_eq_zero fun m' _ ↦ ?_
      simp [phaseIIAuxMatrixCaseA_apply]
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.sum_eq_single m]
    · simp [phaseIIAuxMatrixCaseA_apply]
    · intro m' _ hm'; simp [phaseIIAuxMatrixCaseA_apply, hm'.symm]
    · intro hm'; exact absurd (Finset.mem_univ m) hm'

private lemma phaseIIDirectErrorCaseA_eq_noise {K M N : ℕ} (hK : 2 ≤ K) {p : ℝ} (hp : 0 < p)
    {H1_hat : Matrix (Fin M) (Fin N) ℂ} (hH1 : Function.Injective H1_hat.mulVec)
    (ΔH1 : Matrix (Fin M) (Fin N) ℂ) (μ : Fin (K - 1) → Fin N → ℂ)
    (h_d : Fin (K - 1) → Fin M → ℂ) (n_II : ((Fin 2 × Fin (K - 1)) × Fin M) → ℂ)
    (u : Fin (K - 1)) (m : Fin M) :
    phaseIIDirectErrorCaseA p H1_hat ΔH1 μ h_d n_II u m =
      (((Real.sqrt p : ℂ) * ((K - 1 : ℕ) : ℂ))⁻¹ * (2⁻¹ : ℂ)) *
        ∑ b : Fin 2, ∑ s : Fin (K - 1),
          star (dftMatrixUnnorm (K - 1) s u) * n_II ((b, s), m) := by
  dsimp only [phaseIIDirectErrorCaseA]
  rw [phaseIIEstimatorCaseA_eq_add_error hK hp hH1 ΔH1 μ h_d n_II u]
  simp only [Pi.add_apply, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
  rw [add_assoc (h_d u m), add_sub_cancel_left, pinv_phaseIIBlockMat hH1,
    Matrix.mulVec_mulVec, phaseIIBlockMatPinv_mul_errorMat]
  have herr0 : ((Matrix.of fun (j : Fin N ⊕ Fin M) (n : Fin N) ↦
      match j with
      | Sum.inl n' => (H1_hat.pinv * ΔH1) n' n
      | Sum.inr _ => 0) *ᵥ μ u) (Sum.inr m) = 0 := by
    simp [Matrix.mulVec, dotProduct]
  rw [herr0, zero_add, mul_assoc]
  congr 1
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  have hrow : ∀ b : Fin 2,
      (∑ m' : Fin M, phaseIIBlockMatPinv H1_hat (Sum.inr m) (b, m') *
        (phaseIIAuxMatrixCaseA K M u *ᵥ n_II) (b, m')) =
      (2⁻¹ : ℂ) * ∑ s : Fin (K - 1), star (dftMatrixUnnorm (K - 1) s u) * n_II ((b, s), m) := by
    intro b
    rw [Finset.sum_eq_single m]
    · rw [phaseIIBlockMatPinv_apply, phaseIIAuxMatrixCaseA_mulVec]
      fin_cases b <;> simp
    · intro m' _ hm'
      rw [phaseIIBlockMatPinv_apply]
      fin_cases b <;> simp [hm'.symm]
    · intro hm'; exact absurd (Finset.mem_univ m) hm'
  rw [hrow 0, hrow 1, ← mul_add, Fin.sum_univ_two]

/-- Exact Phase II ($M \ge N$) direct-channel MSE:
$\mathbb{E}[\|\Delta\mathbf{h}_{d,k}\|^2] = \frac{M\sigma^2}{2p(K-1)} =
\mathrm{mseDirectK\_2P\_caseA}(M, K, p, \sigma^2)$. -/
theorem phaseIIDirectErrorCaseA_expected_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K M N : ℕ} (hK : 2 ≤ K) {p σSq : ℝ} (hp : 0 < p)
    {H1_hat : Matrix (Fin M) (Fin N) ℂ} (hH1 : Function.Injective H1_hat.mulVec)
    (ΔH1 : Matrix (Fin M) (Fin N) ℂ)
    (μ : Fin (K - 1) → Fin N → ℂ) (h_d : Fin (K - 1) → Fin M → ℂ)
    {n_II : Ω → ((Fin 2 × Fin (K - 1)) × Fin M) → ℂ}
    (hn : IsWhiteNoiseVec P n_II σSq) (u : Fin (K - 1)) :
    ∫ ω, ∑ m : Fin M,
      ‖phaseIIDirectErrorCaseA p H1_hat ΔH1 μ h_d (n_II ω) u m‖ ^ 2 ∂P =
      mseDirectK_2P_caseA M K p σSq := by
  let _ : NeZero (K - 1) := ⟨by omega⟩
  let c : ℂ := ((Real.sqrt p : ℂ) * ((K - 1 : ℕ) : ℂ))⁻¹ * (2⁻¹ : ℂ)
  let a : Fin M → ((Fin 2 × Fin (K - 1)) × Fin M) → ℂ :=
    fun m bsm ↦ if bsm.2 = m then c * star (dftMatrixUnnorm (K - 1) bsm.1.2 u) else 0
  have hlin : ∀ ω m, phaseIIDirectErrorCaseA p H1_hat ΔH1 μ h_d (n_II ω) u m =
      ∑ bsm : (Fin 2 × Fin (K - 1)) × Fin M, a m bsm * n_II ω bsm := by
    intro ω m
    rw [phaseIIDirectErrorCaseA_eq_noise hK hp hH1 ΔH1 μ h_d (n_II ω) u m]
    conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_eq_single m]
    · rw [Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [a, ↓reduceIte, c]
      ring
    · intro m' _ hm'
      refine Finset.sum_eq_zero fun bs _ ↦ ?_
      simp [a, hm']
    · intro hm'
      exact absurd (Finset.mem_univ m) hm'
  have hint_prod : ∀ m : Fin M,
      Integrable (fun ω ↦
        (∑ bsm : (Fin 2 × Fin (K - 1)) × Fin M, a m bsm * n_II ω bsm) *
          star (∑ bsm : (Fin 2 × Fin (K - 1)) × Fin M, a m bsm * n_II ω bsm)) P := by
    intro m
    have hexp : ∀ ω,
        (∑ bsm : (Fin 2 × Fin (K - 1)) × Fin M, a m bsm * n_II ω bsm) *
          star (∑ bsm : (Fin 2 × Fin (K - 1)) × Fin M, a m bsm * n_II ω bsm) =
        ∑ bsm₁, ∑ bsm₂, (a m bsm₁ * star (a m bsm₂)) * (n_II ω bsm₁ * star (n_II ω bsm₂)) := by
      intro ω
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun bsm₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun bsm₂ _ ↦ ?_
      rw [star_mul]
      ring
    simp_rw [hexp]
    refine MeasureTheory.integrable_finsetSum Finset.univ fun bsm₁ _ ↦ ?_
    exact MeasureTheory.integrable_finsetSum Finset.univ fun bsm₂ _ ↦
      (hn.integrable_mul_star bsm₁ bsm₂).const_mul (a m bsm₁ * star (a m bsm₂))
  have hterm : ∀ m : Fin M,
      (fun ω ↦ ‖phaseIIDirectErrorCaseA p H1_hat ΔH1 μ h_d (n_II ω) u m‖ ^ 2) =
        fun ω ↦ RCLike.re
          ((∑ bsm, a m bsm * n_II ω bsm) * star (∑ bsm, a m bsm * n_II ω bsm)) := by
    intro m; ext ω
    rw [hlin ω m]
    simp only [RCLike.re_eq_complex_re, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hint : ∀ m : Fin M,
      Integrable (fun ω ↦ ‖phaseIIDirectErrorCaseA p H1_hat ΔH1 μ h_d (n_II ω) u m‖ ^ 2) P := by
    intro m
    rw [hterm m]
    exact (hint_prod m).re
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun m _ ↦ hint m)]
  have hentry : ∀ m : Fin M,
      ∫ ω, ‖phaseIIDirectErrorCaseA p H1_hat ΔH1 μ h_d (n_II ω) u m‖ ^ 2 ∂P =
        σSq / (2 * p * ((K : ℝ) - 1)) := by
    intro m
    rw [hterm m, integral_re (hint_prod m), hn.integral_sum_mul_star_sum (a m) (a m)]
    have hsum_a : (∑ bsm : (Fin 2 × Fin (K - 1)) × Fin M, a m bsm * star (a m bsm)) =
        (c * star c) * (2 * ((K - 1 : ℕ) : ℂ)) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m]
      · rw [Fintype.sum_prod_type]
        have hdft : ∀ b : Fin 2,
            (∑ s : Fin (K - 1), a m ((b, s), m) * star (a m ((b, s), m))) =
              (c * star c) * ((K - 1 : ℕ) : ℂ) := by
          intro b
          have h1 : (∑ s : Fin (K - 1), a m ((b, s), m) * star (a m ((b, s), m))) =
              (c * star c) * ∑ s : Fin (K - 1),
                star (dftMatrixUnnorm (K - 1) s u) * dftMatrixUnnorm (K - 1) s u := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            simp only [a, ↓reduceIte, star_mul, star_star]
            ring
          rw [h1, dftMatrixUnnorm_col_inner]
          simp
        simp_rw [hdft]
        simp
        ring
      · intro m' _ hm'
        refine Finset.sum_eq_zero fun bs _ ↦ ?_
        simp [a, hm']
      · intro hm'
        exact absurd (Finset.mem_univ m) hm'
    rw [hsum_a]
    have hK_cast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
      simpa using Nat.cast_sub (by omega : 1 ≤ K)
    have hK_c : ((K - 1 : ℕ) : ℂ) = (K : ℂ) - 1 := by exact_mod_cast hK_cast
    have hp0 : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    have hsqrt0 : (Real.sqrt p : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
    have hK0 : ((K : ℂ) - 1) ≠ 0 := by
      have : (0 : ℝ) < (K : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        linarith
      exact_mod_cast this.ne'
    have hcsq : c * star c = ((p : ℂ) * ((K : ℂ) - 1) * ((K : ℂ) - 1) * 4)⁻¹ := by
      dsimp only [c]
      rw [hK_c]
      have hsqrt : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hp.le
      have hconj : star (((Real.sqrt p : ℂ) * ((K : ℂ) - 1))⁻¹ * (2⁻¹ : ℂ)) =
          ((Real.sqrt p : ℂ) * ((K : ℂ) - 1))⁻¹ * (2⁻¹ : ℂ) := by
        simp [Complex.conj_ofReal]
      rw [hconj]
      field_simp [hsqrt0, hK0]
      rw [← hsqrt]
      ring
    rw [hcsq, hK_c]
    have hval : (σSq : ℂ) * (((p : ℂ) * ((K : ℂ) - 1) * ((K : ℂ) - 1) * 4)⁻¹ *
        (2 * ((K : ℂ) - 1))) = ((σSq / (2 * p * ((K : ℝ) - 1)) : ℝ) : ℂ) := by
      push_cast
      field_simp [hp0, hK0]
      ring
    rw [hval, RCLike.re_eq_complex_re, Complex.ofReal_re]
  simp_rw [hentry, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mseDirectK_2P_caseA_def]
  ring

/-- Concrete proper complex AWGN evaluation of the Phase II ($M \ge N$) direct-channel MSE over
`Measure.pi (fun _ : Fin 2 × Fin (K - 1) ↦ awgnMeasure M σSq)`. -/
theorem phaseIIDirectErrorCaseA_expected_norm_sq_awgn {K M N : ℕ} (hK : 2 ≤ K)
    {p σSq : ℝ} (hp : 0 < p) (hσ : 0 ≤ σSq)
    {H1_hat : Matrix (Fin M) (Fin N) ℂ} (hH1 : Function.Injective H1_hat.mulVec)
    (ΔH1 : Matrix (Fin M) (Fin N) ℂ)
    (μ : Fin (K - 1) → Fin N → ℂ) (h_d : Fin (K - 1) → Fin M → ℂ) (u : Fin (K - 1)) :
    ∫ ω, ∑ m : Fin M,
      ‖phaseIIDirectErrorCaseA p H1_hat ΔH1 μ h_d (fun bsm ↦ ω bsm.1 bsm.2) u m‖ ^ 2
      ∂(Measure.pi fun _ : Fin 2 × Fin (K - 1) ↦ awgnMeasure M σSq) =
      mseDirectK_2P_caseA M K p σSq :=
  phaseIIDirectErrorCaseA_expected_norm_sq
    (P := Measure.pi fun _ : Fin 2 × Fin (K - 1) ↦ awgnMeasure M σSq)
    (n_II := fun ω bsm ↦ ω bsm.1 bsm.2)
    hK hp hH1 ΔH1 μ h_d
    (isWhiteNoiseVec_pi_awgnMeasure (ι := Fin 2 × Fin (K - 1)) M hσ) u

/-- Error covariance matrix $\mathbf{R}_k =
\hat{\mathbf{H}}_1^\dagger \Delta\mathbf{H}_1 \boldsymbol{\mu}_k \boldsymbol{\mu}_k^H
\Delta\mathbf{H}_1^H (\hat{\mathbf{H}}_1^H)^\dagger$. -/
def caseARk {M N : ℕ} (H1_hat ΔH1 : Matrix (Fin M) (Fin N) ℂ) (μ_u : Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  H1_hat.pinv * ΔH1 * Matrix.vecMulVec μ_u (star μ_u) * ΔH1ᴴ * H1_hat.pinvᴴ

/-- Definitional unfolding of `caseARk`. -/
theorem caseARk_def {M N : ℕ} (H1_hat ΔH1 : Matrix (Fin M) (Fin N) ℂ) (μ_u : Fin N → ℂ) :
    caseARk H1_hat ΔH1 μ_u =
      H1_hat.pinv * ΔH1 * Matrix.vecMulVec μ_u (star μ_u) * ΔH1ᴴ * H1_hat.pinvᴴ :=
  rfl

private lemma phaseIIScalingErrorCaseA_eq_add {K M N : ℕ} (hK : 2 ≤ K) {p : ℝ} (hp : 0 < p)
    {H1_hat : Matrix (Fin M) (Fin N) ℂ} (hH1 : Function.Injective H1_hat.mulVec)
    (ΔH1 : Matrix (Fin M) (Fin N) ℂ) (μ : Fin (K - 1) → Fin N → ℂ)
    (h_d : Fin (K - 1) → Fin M → ℂ) (n_II : ((Fin 2 × Fin (K - 1)) × Fin M) → ℂ)
    (u : Fin (K - 1)) :
    phaseIIScalingErrorCaseA p H1_hat ΔH1 μ h_d n_II u =
      ((H1_hat.pinv * ΔH1) *ᵥ μ u) +
        (((Real.sqrt p : ℂ) * ((K - 1 : ℕ) : ℂ))⁻¹ * (2⁻¹ : ℂ)) •
          (H1_hat.pinv *ᵥ fun m ↦
            ∑ s : Fin (K - 1), star (dftMatrixUnnorm (K - 1) s u) *
              (n_II ((0, s), m) - n_II ((1, s), m))) := by
  ext n
  dsimp only [phaseIIScalingErrorCaseA]
  rw [phaseIIEstimatorCaseA_eq_add_error hK hp hH1 ΔH1 μ h_d n_II u]
  simp only [Pi.add_apply, Sum.elim_inl, Pi.smul_apply, smul_eq_mul]
  rw [add_assoc (μ u n), add_sub_cancel_left, pinv_phaseIIBlockMat hH1,
    Matrix.mulVec_mulVec, phaseIIBlockMatPinv_mul_errorMat]
  congr 1
  rw [mul_assoc]
  congr 1
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.mulVec,
    dotProduct, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Fin.isValue, phaseIIBlockMatPinv_apply, phaseIIAuxMatrixCaseA_mulVec]
  have hdiff :
      (∑ s : Fin (K - 1), star (dftMatrixUnnorm (K - 1) s u) * n_II ((0, s), m)) -
      (∑ s : Fin (K - 1), star (dftMatrixUnnorm (K - 1) s u) * n_II ((1, s), m)) =
      ∑ s : Fin (K - 1), star (dftMatrixUnnorm (K - 1) s u) *
        (n_II ((0, s), m) - n_II ((1, s), m)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring
  rw [← hdiff]
  ring

/-- Exact Phase II ($M \ge N$) scaling-vector MSE decomposition:
$\mathbb{E}[\|\Delta\boldsymbol{\mu}_k\|^2] =
\frac{\sigma^2}{2p(K-1)}\mathbb{E}[\mathrm{tr}((\hat{\mathbf{H}}_1^H \hat{\mathbf{H}}_1)^{-1})] +
\mathbb{E}[\mathrm{tr}(\mathbf{R}_k)]$. -/
theorem phaseIIScalingErrorCaseA_decomp {Ω_H Ω_N : Type*}
    [MeasurableSpace Ω_H] [MeasurableSpace Ω_N]
    {P_H : Measure Ω_H} {P_N : Measure Ω_N}
    [IsProbabilityMeasure P_H] [IsProbabilityMeasure P_N]
    {K M N : ℕ} (hK : 2 ≤ K) {p σSq : ℝ} (hp : 0 < p)
    {H1_hat ΔH1 : Ω_H → Matrix (Fin M) (Fin N) ℂ}
    {μ : Ω_H → Fin (K - 1) → Fin N → ℂ} {h_d : Ω_H → Fin (K - 1) → Fin M → ℂ}
    (hH1 : ∀ᵐ ω₁ ∂P_H, Function.Injective (H1_hat ω₁).mulVec)
    (hH1_meas : ∀ m n, AEMeasurable (fun ω₁ ↦ H1_hat ω₁ m n) P_H)
    (hΔ_meas : ∀ m n, AEMeasurable (fun ω₁ ↦ ΔH1 ω₁ m n) P_H)
    (u : Fin (K - 1))
    (hμ_meas : ∀ n, AEMeasurable (fun ω₁ ↦ μ ω₁ u n) P_H)
    (h_int_gram : Integrable (fun ω₁ ↦ (((H1_hat ω₁)ᴴ * H1_hat ω₁)⁻¹).trace.re) P_H)
    (h_int_Rk : Integrable (fun ω₁ ↦ (caseARk (H1_hat ω₁) (ΔH1 ω₁) (μ ω₁ u)).trace.re) P_H)
    {n_II : Ω_N → ((Fin 2 × Fin (K - 1)) × Fin M) → ℂ}
    (hn : IsWhiteNoiseVec P_N n_II σSq) :
    ∫ ω : Ω_H × Ω_N, ∑ n : Fin N,
      ‖phaseIIScalingErrorCaseA p (H1_hat ω.1) (ΔH1 ω.1) (μ ω.1) (h_d ω.1) (n_II ω.2) u n‖ ^ 2
      ∂(P_H.prod P_N) =
      (σSq / (2 * p * ((K : ℝ) - 1))) *
        ∫ ω₁, (((H1_hat ω₁)ᴴ * H1_hat ω₁)⁻¹).trace.re ∂P_H +
      ∫ ω₁, (caseARk (H1_hat ω₁) (ΔH1 ω₁) (μ ω₁ u)).trace.re ∂P_H := by
  let _ : NeZero (K - 1) := ⟨by omega⟩
  let c : ℂ := ((Real.sqrt p : ℂ) * ((K - 1 : ℕ) : ℂ))⁻¹ * (2⁻¹ : ℂ)
  let a : Ω_H → Fin N → ℂ := fun ω₁ ↦ ((H1_hat ω₁).pinv * ΔH1 ω₁) *ᵥ μ ω₁ u
  let B : Ω_H → Matrix (Fin N) (Fin M) ℂ := fun ω₁ ↦ c • (H1_hat ω₁).pinv
  let w : Ω_N → Fin M → ℂ := fun ω₂ m ↦
    ∑ s : Fin (K - 1), star (dftMatrixUnnorm (K - 1) s u) *
      (n_II ω₂ ((0, s), m) - n_II ω₂ ((1, s), m))
  have hpinv_meas := aemeasurable_pinv_of_ae_mulVec_injective P_H hH1 hH1_meas
  have ha_meas : ∀ n, AEMeasurable (fun ω₁ ↦ a ω₁ n) P_H := by
    intro n
    simp only [a, Matrix.mulVec, dotProduct, Matrix.mul_apply]
    refine Finset.aemeasurable_fun_sum Finset.univ fun n' _ ↦ ?_
    refine (Finset.aemeasurable_fun_sum Finset.univ fun m _ ↦ ?_).mul (hμ_meas n')
    exact (hpinv_meas n m).mul (hΔ_meas m n')
  have hB_meas : ∀ n m, AEMeasurable (fun ω₁ ↦ B ω₁ n m) P_H :=
    fun n m ↦ (hpinv_meas n m).const_mul c
  have ha_norm_eq : ∀ ω₁, ∑ n : Fin N, ‖a ω₁ n‖ ^ 2 =
      (caseARk (H1_hat ω₁) (ΔH1 ω₁) (μ ω₁ u)).trace.re := by
    intro ω₁
    rw [sum_norm_sq_mulVec_eq_trace]
    simp only [caseARk_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have ha_int_sq : Integrable (fun ω₁ ↦ ∑ n : Fin N, ‖a ω₁ n‖ ^ 2) P_H := by
    simpa only [ha_norm_eq] using h_int_Rk
  have hK_cast : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
    simpa using Nat.cast_sub (by omega : 1 ≤ K)
  have hK_c : ((K - 1 : ℕ) : ℂ) = (K : ℂ) - 1 := by exact_mod_cast hK_cast
  have hsqrt0 : (Real.sqrt p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  have hK0_c : ((K : ℂ) - 1) ≠ 0 := by
    have : (0 : ℝ) < (K : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith
    exact_mod_cast this.ne'
  have hcsq : c * star c = ((p : ℂ) * ((K : ℂ) - 1) * ((K : ℂ) - 1) * 4)⁻¹ := by
    dsimp only [c]
    rw [hK_c]
    have hsqrt : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hp.le
    have hconj : star (((Real.sqrt p : ℂ) * ((K : ℂ) - 1))⁻¹ * (2⁻¹ : ℂ)) =
        ((Real.sqrt p : ℂ) * ((K : ℂ) - 1))⁻¹ * (2⁻¹ : ℂ) := by
      simp [Complex.conj_ofReal]
    rw [hconj]
    field_simp [hsqrt0, hK0_c]
    rw [← hsqrt]
    ring
  have hcsq_real : c * star c = (((p * ((K : ℝ) - 1) * ((K : ℝ) - 1) * 4)⁻¹ : ℝ) : ℂ) := by
    rw [hcsq]
    push_cast
    rfl
  have hB_trace_eq : (fun ω₁ ↦ (B ω₁ * (B ω₁)ᴴ).trace.re) =ᵐ[P_H]
      fun ω₁ ↦ (p * ((K : ℝ) - 1) * ((K : ℝ) - 1) * 4)⁻¹ *
        (((H1_hat ω₁)ᴴ * H1_hat ω₁)⁻¹).trace.re := by
    filter_upwards [hH1] with ω₁ hω₁
    have hBB : B ω₁ * (B ω₁)ᴴ =
        (c * star c) • (((H1_hat ω₁)ᴴ * H1_hat ω₁)⁻¹) := by
      dsimp only [B]
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        RCLike.star_def, pinv_mul_pinv_conjTranspose_of_mulVec_injective hω₁]
    rw [hBB, Matrix.trace_smul, smul_eq_mul, hcsq_real, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hB_int_sq : Integrable (fun ω₁ ↦ (B ω₁ * (B ω₁)ᴴ).trace.re) P_H :=
    (h_int_gram.const_mul _).congr hB_trace_eq.symm
  have hw_white : IsWhiteNoiseVec P_N w (2 * ((K : ℝ) - 1) * σSq) := by
    let coeff : Fin M → ((Fin 2 × Fin (K - 1)) × Fin M) → ℂ := fun m bsm ↦
      if bsm.2 = m then
        (if bsm.1.1 = 0 then star (dftMatrixUnnorm (K - 1) bsm.1.2 u)
         else -star (dftMatrixUnnorm (K - 1) bsm.1.2 u))
      else 0
    have hw_lin : ∀ ω₂ m, w ω₂ m =
        ∑ bsm : (Fin 2 × Fin (K - 1)) × Fin M, coeff m bsm * n_II ω₂ bsm := by
      intro ω₂ m
      dsimp only [w]
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m]
      · rw [Fintype.sum_prod_type, Fin.sum_univ_two, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        simp only [coeff, ↓reduceIte, Fin.isValue, one_ne_zero]
        ring
      · intro m' _ hm'
        refine Finset.sum_eq_zero fun bs _ ↦ ?_
        simp [coeff, hm']
      · intro hm'
        exact absurd (Finset.mem_univ m) hm'
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro m
      simp_rw [hw_lin]
      exact MeasureTheory.integrable_finsetSum Finset.univ fun bsm _ ↦
        (hn.integrable bsm).const_mul (coeff m bsm)
    · intro m
      simp_rw [hw_lin]
      rw [MeasureTheory.integral_finsetSum Finset.univ fun bsm _ ↦
        (hn.integrable bsm).const_mul (coeff m bsm)]
      refine Finset.sum_eq_zero fun bsm _ ↦ ?_
      rw [MeasureTheory.integral_const_mul, hn.integral_eq_zero bsm, mul_zero]
    · intro m₁ m₂
      simp_rw [hw_lin]
      have hexp : ∀ ω₂,
          (∑ bsm₁, coeff m₁ bsm₁ * n_II ω₂ bsm₁) *
            star (∑ bsm₂, coeff m₂ bsm₂ * n_II ω₂ bsm₂) =
          ∑ bsm₁, ∑ bsm₂,
            (coeff m₁ bsm₁ * star (coeff m₂ bsm₂)) * (n_II ω₂ bsm₁ * star (n_II ω₂ bsm₂)) := by
        intro ω₂
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun bsm₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun bsm₂ _ ↦ ?_
        rw [star_mul]
        ring
      simp_rw [hexp]
      refine MeasureTheory.integrable_finsetSum Finset.univ fun bsm₁ _ ↦ ?_
      exact MeasureTheory.integrable_finsetSum Finset.univ fun bsm₂ _ ↦
        (hn.integrable_mul_star bsm₁ bsm₂).const_mul _
    · intro m₁ m₂
      simp_rw [hw_lin]
      rw [hn.integral_sum_mul_star_sum (coeff m₁) (coeff m₂)]
      by_cases hm : m₁ = m₂
      · subst hm
        simp only [↓reduceIte]
        rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m₁]
        · rw [Fintype.sum_prod_type, Fin.sum_univ_two]
          have h0 : (∑ s : Fin (K - 1),
              coeff m₁ ((0, s), m₁) * star (coeff m₁ ((0, s), m₁))) =
              ((K - 1 : ℕ) : ℂ) := by
            have heq : (∑ s : Fin (K - 1),
                coeff m₁ ((0, s), m₁) * star (coeff m₁ ((0, s), m₁))) =
                ∑ s : Fin (K - 1),
                  star (dftMatrixUnnorm (K - 1) s u) * dftMatrixUnnorm (K - 1) s u := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              simp [coeff]
            rw [heq, dftMatrixUnnorm_col_inner]
            simp
          have h1 : (∑ s : Fin (K - 1),
              coeff m₁ ((1, s), m₁) * star (coeff m₁ ((1, s), m₁))) =
              ((K - 1 : ℕ) : ℂ) := by
            have heq : (∑ s : Fin (K - 1),
                coeff m₁ ((1, s), m₁) * star (coeff m₁ ((1, s), m₁))) =
                ∑ s : Fin (K - 1),
                  star (dftMatrixUnnorm (K - 1) s u) * dftMatrixUnnorm (K - 1) s u := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              simp [coeff]
            rw [heq, dftMatrixUnnorm_col_inner]
            simp
          rw [h0, h1, hK_c]
          push_cast
          ring
        · intro m' _ hm'
          refine Finset.sum_eq_zero fun bs _ ↦ ?_
          simp [coeff, hm']
        · intro hm'
          exact absurd (Finset.mem_univ m₁) hm'
      · have hzero : (∑ bsm : (Fin 2 × Fin (K - 1)) × Fin M,
            coeff m₁ bsm * star (coeff m₂ bsm)) = 0 := by
          refine Finset.sum_eq_zero fun bsm _ ↦ ?_
          by_cases h1 : bsm.2 = m₁
          · have h2 : bsm.2 ≠ m₂ := fun h2 ↦ hm (h1.symm.trans h2)
            simp [coeff, h2]
          · simp [coeff, h1]
        rw [hzero]
        simp [hm]
  have hH1_prod : ∀ᵐ ω : Ω_H × Ω_N ∂(P_H.prod P_N),
      Function.Injective (H1_hat ω.1).mulVec :=
    MeasureTheory.Measure.quasiMeasurePreserving_fst.tendsto_ae hH1
  have hsplit : (fun ω : Ω_H × Ω_N ↦ ∑ n : Fin N,
      ‖phaseIIScalingErrorCaseA p (H1_hat ω.1) (ΔH1 ω.1) (μ ω.1) (h_d ω.1)
        (n_II ω.2) u n‖ ^ 2) =ᵐ[P_H.prod P_N]
      fun ω ↦ ∑ n : Fin N, ‖a ω.1 n + (B ω.1 *ᵥ w ω.2) n‖ ^ 2 := by
    filter_upwards [hH1_prod] with ω hω
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [phaseIIScalingErrorCaseA_eq_add hK hp hω (ΔH1 ω.1) (μ ω.1) (h_d ω.1)
      (n_II ω.2) u]
    dsimp only [a, B, w, c]
    rw [Pi.add_apply, Matrix.smul_mulVec]
  rw [MeasureTheory.integral_congr_ae hsplit,
    expected_add_mulVec_whiteNoise_norm_sq ha_meas hB_meas ha_int_sq hB_int_sq hw_white,
    MeasureTheory.integral_congr_ae hB_trace_eq]
  simp_rw [ha_norm_eq]
  rw [MeasureTheory.integral_const_mul, ← mul_assoc]
  congr 1
  have hp0 : p ≠ 0 := hp.ne'
  have hK0 : (K : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  field_simp [hp0, hK0]
  ring

/-- Certainty-equivalence substitution for the Phase II ($M \ge N$) scaling-vector MSE:
substituting the expected matrices
$\bar{\mathbf{G}} = \mathbb{E}[\hat{\mathbf{H}}_1^H \hat{\mathbf{H}}_1] =
\frac{M(p(N+1)l_1^{\mathrm{UI}}l^{\mathrm{IB}} + \sigma^2)}{p(N+1)} \mathbf{I}_N$ and
$\bar{\mathbf{E}} = \mathbb{E}[\Delta\mathbf{H}_1^H \Delta\mathbf{H}_1] =
\frac{M\sigma^2}{p(N+1)} \mathbf{I}_N$ into the finite-$M$ trace formula yields
`mseScaling_2P_caseA`. -/
theorem proposition1_certainty_equivalence {M N K : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (hK : 2 ≤ K)
    {p σSq lUI1 lIB : ℝ} (hp : 0 < p) (hσ : 0 < σSq) (hlUI1 : 0 ≤ lUI1) (hlIB : 0 ≤ lIB)
    (covMu : Matrix (Fin N) (Fin N) ℂ) :
    let G_bar : Matrix (Fin N) (Fin N) ℂ :=
      (((M : ℝ) * (p * ((N : ℝ) + 1) * lUI1 * lIB + σSq) /
        (p * ((N : ℝ) + 1)) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
    let E_bar : Matrix (Fin N) (Fin N) ℂ :=
      ((mseDirect1_2P M N p σSq : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
    let S_tilde_bar : Matrix (Fin N) (Fin N) ℂ :=
      (((N : ℝ) * lUI1 * lIB : ℝ) : ℂ) • E_bar⁻¹ + (1 : Matrix (Fin N) (Fin N) ℂ)
    (σSq / (2 * p * ((K : ℝ) - 1))) * (G_bar⁻¹).trace.re +
      (covMu * S_tilde_bar⁻¹).trace.re =
      mseScaling_2P_caseA M N K p σSq lUI1 lIB covMu.trace.re := by
  dsimp only
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hK_pos : (0 : ℝ) < (K : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have hden1_pos : 0 < p * ((N : ℝ) + 1) * lUI1 * lIB + σSq := by
    have : 0 ≤ p * ((N : ℝ) + 1) * lUI1 * lIB := by positivity
    linarith
  have hden2_pos : 0 < (N : ℝ) * lUI1 * lIB * p * ((N : ℝ) + 1) + (M : ℝ) * σSq := by
    positivity
  let g_s : ℝ := (M : ℝ) * (p * ((N : ℝ) + 1) * lUI1 * lIB + σSq) / (p * ((N : ℝ) + 1))
  have hg_pos : 0 < g_s := by positivity
  have hg_c : (g_s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hg_pos.ne'
  have hG_inv : (((g_s : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ =
      ((g_s⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    rw [inv_smul_matrix hg_c, inv_one]
    push_cast
    rfl
  have htrace_one : (1 : Matrix (Fin N) (Fin N) ℂ).trace = (N : ℂ) := by
    simp [Matrix.trace]
  have hterm1 : (σSq / (2 * p * ((K : ℝ) - 1))) *
      ((((g_s : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹).trace.re =
      σSq * ((N : ℝ) + 1) * (N : ℝ) /
        (2 * ((K : ℝ) - 1) * (M : ℝ) * (p * ((N : ℝ) + 1) * lUI1 * lIB + σSq)) := by
    rw [hG_inv, Matrix.trace_smul, htrace_one, smul_eq_mul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.natCast_re, Complex.natCast_im]
    simp only [mul_zero, sub_zero]
    dsimp only [g_s]
    have hp0 : p ≠ 0 := hp.ne'
    have hK0 : (K : ℝ) - 1 ≠ 0 := hK_pos.ne'
    have hM0 : (M : ℝ) ≠ 0 := hM_pos.ne'
    have hN10 : (N : ℝ) + 1 ≠ 0 := hN1_pos.ne'
    have hd1 : p * ((N : ℝ) + 1) * lUI1 * lIB + σSq ≠ 0 := hden1_pos.ne'
    field_simp [hp0, hK0, hM0, hN10, hd1]
  let e_s : ℝ := mseDirect1_2P M N p σSq
  have he_pos : 0 < e_s := by
    dsimp only [e_s]
    rw [mseDirect1_2P_def]
    positivity
  have he_c : (e_s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he_pos.ne'
  let s_s : ℝ := ((N : ℝ) * lUI1 * lIB * p * ((N : ℝ) + 1) + (M : ℝ) * σSq) / ((M : ℝ) * σSq)
  have hs_pos : 0 < s_s := by positivity
  have hs_c : (s_s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
  have hS_eq : (((N : ℝ) * lUI1 * lIB : ℝ) : ℂ) •
        (((e_s : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ +
        (1 : Matrix (Fin N) (Fin N) ℂ) =
      ((s_s : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    rw [inv_smul_matrix he_c, inv_one, smul_smul]
    conv_lhs => arg 2; rw [← one_smul ℂ (1 : Matrix (Fin N) (Fin N) ℂ)]
    rw [← add_smul]
    congr 1
    dsimp only [s_s, e_s]
    rw [mseDirect1_2P_def]
    have hp0 : p ≠ 0 := hp.ne'
    have hM0 : (M : ℝ) ≠ 0 := hM_pos.ne'
    have hσ0 : σSq ≠ 0 := hσ.ne'
    have hN10 : (N : ℝ) + 1 ≠ 0 := hN1_pos.ne'
    push_cast
    have hreal : (N : ℝ) * lUI1 * lIB * ((M : ℝ) * σSq / (p * ((N : ℝ) + 1)))⁻¹ + 1 =
        ((N : ℝ) * lUI1 * lIB * p * ((N : ℝ) + 1) + (M : ℝ) * σSq) / ((M : ℝ) * σSq) := by
      field_simp [hp0, hM0, hσ0, hN10]
    exact_mod_cast hreal
  have hterm2 : (covMu *
      ((((N : ℝ) * lUI1 * lIB : ℝ) : ℂ) •
        (((e_s : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹ +
        (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹).trace.re =
      (M : ℝ) * σSq * covMu.trace.re /
        ((N : ℝ) * lUI1 * lIB * p * ((N : ℝ) + 1) + (M : ℝ) * σSq) := by
    rw [hS_eq, inv_smul_matrix hs_c, inv_one, Matrix.mul_smul, Matrix.mul_one,
      Matrix.trace_smul, smul_eq_mul, Complex.mul_re]
    have hinv_re : ((s_s : ℂ)⁻¹).re = s_s⁻¹ := by
      have : (s_s : ℂ)⁻¹ = ((s_s⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    have hinv_im : ((s_s : ℂ)⁻¹).im = 0 := by
      have : (s_s : ℂ)⁻¹ = ((s_s⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_im]
    rw [hinv_re, hinv_im, zero_mul, sub_zero]
    dsimp only [s_s]
    have hd2 : (N : ℝ) * lUI1 * lIB * p * ((N : ℝ) + 1) + (M : ℝ) * σSq ≠ 0 := hden2_pos.ne'
    have hM0 : (M : ℝ) ≠ 0 := hM_pos.ne'
    have hσ0 : σSq ≠ 0 := hσ.ne'
    field_simp [hd2, hM0, hσ0]
  rw [hterm1, hterm2, mseScaling_2P_caseA_def]

/-- Concrete Rayleigh/AWGN integral version of `proposition1_certainty_equivalence`: substituting
the genuine expected Gram matrices of `cascadedReflectedChannel` and `phaseIReflectedError` under
`rayleighVecMeasure` and `awgnMeasure` yields `mseScaling_2P_caseA`. -/
theorem proposition1_certainty_equivalence_rayleigh {M N K : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hK : 2 ≤ K) {p σSq lUI1 lIB : ℝ} (hp : 0 < p) (hσ : 0 < σSq)
    (hlUI1 : 0 ≤ lUI1) (hlIB : 0 ≤ lIB) (covMu : Matrix (Fin N) (Fin N) ℂ) :
    (σSq / (2 * p * ((K : ℝ) - 1))) *
        ((Matrix.of fun n₁ n₂ ↦ ∫ ω,
          (((cascadedReflectedChannel (Matrix.of fun m n ↦ ω.1.1 n m) ω.1.2 -
              phaseIReflectedError p (Matrix.of fun m j ↦ ω.2 j m))ᴴ *
            (cascadedReflectedChannel (Matrix.of fun m n ↦ ω.1.1 n m) ω.1.2 -
              phaseIReflectedError p (Matrix.of fun m j ↦ ω.2 j m))) n₁ n₂)
          ∂(((Measure.pi fun _ : Fin N ↦ rayleighVecMeasure M lIB).prod
              (rayleighVecMeasure N lUI1)).prod
            (Measure.pi fun _ : Fin (N + 1) ↦ awgnMeasure M σSq)))⁻¹).trace.re +
      (covMu *
        ((((N : ℝ) * lUI1 * lIB : ℝ) : ℂ) •
          ((Matrix.of fun n₁ n₂ ↦ ∫ ω₂,
            ((phaseIReflectedError p (Matrix.of fun m j ↦ ω₂ j m))ᴴ *
              phaseIReflectedError p (Matrix.of fun m j ↦ ω₂ j m)) n₁ n₂
            ∂(Measure.pi fun _ : Fin (N + 1) ↦ awgnMeasure M σSq))⁻¹) +
          (1 : Matrix (Fin N) (Fin N) ℂ))⁻¹).trace.re =
      mseScaling_2P_caseA M N K p σSq lUI1 lIB covMu.trace.re := by
  rw [expected_H1Hat_gram_eq_rayleigh M N hp hσ.le hlUI1 hlIB,
    phaseIReflectedError_expected_gram
      (P := Measure.pi fun _ : Fin (N + 1) ↦ awgnMeasure M σSq)
      (N_mat := fun ω₂ ↦ Matrix.of fun m j ↦ ω₂ j m)
      hp (isWhiteNoiseMatrix_pi_awgnMeasure M (N + 1) hσ.le)]
  exact proposition1_certainty_equivalence hM hN hK hp hσ hlUI1 hlIB covMu

/-- Almost-sure large-$M$ convergence of the normalized inverse estimated Gram matrix
$M (\hat{\mathbf{H}}_1^H \hat{\mathbf{H}}_1)^{-1} \to
\frac{p(N+1)}{p(N+1)l_1^{\mathrm{UI}}l^{\mathrm{IB}} + \sigma^2} \mathbf{I}_N$ via the
strong law of large numbers when the rows of $\hat{\mathbf{H}}_1$ are i.i.d. with covariance
$\frac{p(N+1)l_1^{\mathrm{UI}}l^{\mathrm{IB}} + \sigma^2}{p(N+1)} \mathbf{I}_N$. -/
theorem phaseII_caseA_large_M_tendsto_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {N : ℕ} {p σSq lUI1 lIB : ℝ} (hp : 0 < p)
    (hden : 0 < p * ((N : ℝ) + 1) * lUI1 * lIB + σSq)
    (Y : ℕ → Ω → (Fin N → ℂ))
    (hindep : iIndepFun Y P)
    (hident : ∀ t, IdentDistrib (Y t) (Y 0) P P)
    (hint : ∀ n, Integrable (fun ω ↦ ‖Y 0 ω n‖ ^ 2) P)
    (hcov : ∀ n₁ n₂ : Fin N,
      ∫ ω, Y 0 ω n₁ * star (Y 0 ω n₂) ∂P =
        if n₁ = n₂ then
          (((p * ((N : ℝ) + 1) * lUI1 * lIB + σSq) / (p * ((N : ℝ) + 1)) : ℝ) : ℂ)
        else 0) :
    let v : ℝ := (p * ((N : ℝ) + 1) * lUI1 * lIB + σSq) / (p * ((N : ℝ) + 1))
    let H1_hat : (M : ℕ) → Ω → Matrix (Fin M) (Fin N) ℂ :=
      fun _ ω ↦ Matrix.of fun m n ↦ Y m.1 ω n
    ∀ᵐ ω ∂P, ∀ n₁ n₂ : Fin N,
      Filter.Tendsto
        (fun M : ℕ ↦ ((M : ℂ) • (((H1_hat M ω)ᴴ * H1_hat M ω)⁻¹)) n₁ n₂)
        Filter.atTop
        (nhds ((((v⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) n₁ n₂)) := by
  dsimp only
  let v : ℝ := (p * ((N : ℝ) + 1) * lUI1 * lIB + σSq) / (p * ((N : ℝ) + 1))
  let H1_hat : (M : ℕ) → Ω → Matrix (Fin M) (Fin N) ℂ :=
    fun _ ω ↦ Matrix.of fun m n ↦ Y m.1 ω n
  let C : Matrix (Fin N) (Fin N) ℂ := ((v : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
  have hv_pos : 0 < v := by
    dsimp only [v]
    positivity
  have hv_c : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
  have hC : ∀ n₁ n₂ : Fin N, C n₁ n₂ = ∫ ω, Y 0 ω n₁ * star (Y 0 ω n₂) ∂P := by
    intro n₁ n₂
    rw [hcov n₁ n₂]
    dsimp only [C, v]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hC_unit : IsUnit C := by
    dsimp only [C]
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one]
    exact (IsUnit.mk0 (v : ℂ) hv_c).pow (Fintype.card (Fin N))
  have hC_inv : C⁻¹ = ((v⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
    dsimp only [C]
    rw [inv_smul_matrix hv_c, inv_one]
    push_cast
    rfl
  have hslln := ringInverse_sampleCovMatrix_tendsto_ae P Y hindep hident hint C hC hC_unit
  filter_upwards [hslln] with ω hω n₁ n₂
  have hlim_eq : (((v⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) n₁ n₂ = C⁻¹ n₂ n₁ := by
    rw [hC_inv]
    simp [Matrix.smul_apply, Matrix.one_apply, eq_comm]
  rw [hlim_eq]
  refine (hω n₂ n₁).congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hM_c : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have gram_eq : (H1_hat M ω)ᴴ * H1_hat M ω =
      (∑ t ∈ Finset.range M, Matrix.vecMulVec (Y t ω) (star (Y t ω)))ᵀ := by
    ext i j
    simp only [H1_hat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.transpose_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    split_ifs with hlt
    · ring
    · exact absurd (Finset.mem_range.mp ht) hlt
  let S : Matrix (Fin N) (Fin N) ℂ :=
    ∑ t ∈ Finset.range M, Matrix.vecMulVec (Y t ω) (star (Y t ω))
  have h1M : (1 / (M : ℂ)) ≠ 0 := one_div_ne_zero hM_c
  have hinv_eq : Ring.inverse ((1 / (M : ℂ)) • S) = (M : ℂ) • S⁻¹ := by
    rw [← Matrix.nonsing_inv_eq_ringInverse, inv_smul_matrix h1M, one_div, inv_inv]
  have h_entry : Ring.inverse ((1 / (M : ℂ)) • S) n₂ n₁ = ((M : ℂ) • Sᵀ⁻¹) n₁ n₂ := by
    rw [hinv_eq, ← Matrix.transpose_nonsing_inv]
    simp [Matrix.smul_apply, Matrix.transpose_apply]
  simpa only [H1_hat, S, gram_eq] using h_entry

/-- Almost-sure convergence of the $M$-scaled Phase II ($M \ge N$) noise trace term
$M \cdot \frac{\sigma^2}{2p(K-1)} \mathrm{tr}((\hat{\mathbf{H}}_1^H \hat{\mathbf{H}}_1)^{-1})$
to $\frac{\sigma^2(N+1)N}{2(K-1)(p(N+1)l_1^{\mathrm{UI}}l^{\mathrm{IB}} + \sigma^2)}$, and
almost-sure vanishing of the unscaled noise trace term as $M \to \infty$. -/
theorem phaseII_caseA_large_M_trace_tendsto_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω}
    {N K : ℕ} (hK : 2 ≤ K) {p σSq lUI1 lIB : ℝ} (hp : 0 < p)
    (hden : 0 < p * ((N : ℝ) + 1) * lUI1 * lIB + σSq)
    (Y : ℕ → Ω → (Fin N → ℂ))
    (hindep : iIndepFun Y P)
    (hident : ∀ t, IdentDistrib (Y t) (Y 0) P P)
    (hint : ∀ n, Integrable (fun ω ↦ ‖Y 0 ω n‖ ^ 2) P)
    (hcov : ∀ n₁ n₂ : Fin N,
      ∫ ω, Y 0 ω n₁ * star (Y 0 ω n₂) ∂P =
        if n₁ = n₂ then
          (((p * ((N : ℝ) + 1) * lUI1 * lIB + σSq) / (p * ((N : ℝ) + 1)) : ℝ) : ℂ)
        else 0) :
    let H1_hat : (M : ℕ) → Ω → Matrix (Fin M) (Fin N) ℂ :=
      fun _ ω ↦ Matrix.of fun m n ↦ Y m.1 ω n
    (∀ᵐ ω ∂P,
      Filter.Tendsto
        (fun M : ℕ ↦
          (M : ℝ) * ((σSq / (2 * p * ((K : ℝ) - 1))) *
            (((H1_hat M ω)ᴴ * H1_hat M ω)⁻¹).trace.re))
        Filter.atTop
        (nhds (σSq * ((N : ℝ) + 1) * (N : ℝ) /
          (2 * ((K : ℝ) - 1) * (p * ((N : ℝ) + 1) * lUI1 * lIB + σSq))))) ∧
    (∀ᵐ ω ∂P,
      Filter.Tendsto
        (fun M : ℕ ↦
          (σSq / (2 * p * ((K : ℝ) - 1))) * (((H1_hat M ω)ᴴ * H1_hat M ω)⁻¹).trace.re)
        Filter.atTop (nhds 0)) := by
  dsimp only
  let v : ℝ := (p * ((N : ℝ) + 1) * lUI1 * lIB + σSq) / (p * ((N : ℝ) + 1))
  let H1_hat : (M : ℕ) → Ω → Matrix (Fin M) (Fin N) ℂ :=
    fun _ ω ↦ Matrix.of fun m n ↦ Y m.1 ω n
  have hae := phaseII_caseA_large_M_tendsto_ae hp hden Y hindep hident hint hcov
  have hscaled : ∀ᵐ ω ∂P,
      Filter.Tendsto
        (fun M : ℕ ↦
          (M : ℝ) * ((σSq / (2 * p * ((K : ℝ) - 1))) *
            (((H1_hat M ω)ᴴ * H1_hat M ω)⁻¹).trace.re))
        Filter.atTop
        (nhds (σSq * ((N : ℝ) + 1) * (N : ℝ) /
          (2 * ((K : ℝ) - 1) * (p * ((N : ℝ) + 1) * lUI1 * lIB + σSq)))) := by
    filter_upwards [hae] with ω hω
    have hdiag : ∀ n : Fin N,
        Filter.Tendsto
          (fun M : ℕ ↦ (((M : ℂ) • (((H1_hat M ω)ᴴ * H1_hat M ω)⁻¹)) n n).re)
          Filter.atTop (nhds v⁻¹) := by
      intro n
      have h1 : Filter.Tendsto
          (fun M : ℕ ↦ (((M : ℂ) • (((H1_hat M ω)ᴴ * H1_hat M ω)⁻¹)) n n).re)
          Filter.atTop
          (nhds ((((v⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) n n).re) :=
        (Complex.continuous_re.tendsto _).comp (hω n n)
      have hlim : ((((v⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) n n).re = v⁻¹ := by simp
      rwa [hlim] at h1
    have hsum : Filter.Tendsto
        (fun M : ℕ ↦ ∑ n : Fin N, (((M : ℂ) • (((H1_hat M ω)ᴴ * H1_hat M ω)⁻¹)) n n).re)
        Filter.atTop (nhds (∑ _ : Fin N, v⁻¹)) := by
      have hind : ∀ s : Finset (Fin N),
          Filter.Tendsto
            (fun M : ℕ ↦ ∑ n ∈ s, (((M : ℂ) • (((H1_hat M ω)ᴴ * H1_hat M ω)⁻¹)) n n).re)
            Filter.atTop (nhds (∑ _ ∈ s, v⁻¹)) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert n s hn ih =>
          simp_rw [Finset.sum_insert hn]
          exact (hdiag n).add ih
      exact hind Finset.univ
    have hmul := hsum.const_mul (σSq / (2 * p * ((K : ℝ) - 1)))
    have hlim_eq : (σSq / (2 * p * ((K : ℝ) - 1))) * ∑ _ : Fin N, v⁻¹ =
        σSq * ((N : ℝ) + 1) * (N : ℝ) /
          (2 * ((K : ℝ) - 1) * (p * ((N : ℝ) + 1) * lUI1 * lIB + σSq)) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp only [v]
      have hp0 : p ≠ 0 := hp.ne'
      have hK0 : (K : ℝ) - 1 ≠ 0 := by
        have : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        linarith
      have hN10 : (N : ℝ) + 1 ≠ 0 := by positivity
      have hd0 : p * ((N : ℝ) + 1) * lUI1 * lIB + σSq ≠ 0 := hden.ne'
      field_simp [hp0, hK0, hN10, hd0]
    rw [hlim_eq] at hmul
    refine hmul.congr fun M ↦ ?_
    have htr : (((M : ℂ) • (((H1_hat M ω)ᴴ * H1_hat M ω)⁻¹)).trace).re =
        (M : ℝ) * (((H1_hat M ω)ᴴ * H1_hat M ω)⁻¹).trace.re := by
      rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        zero_mul, sub_zero]
    have htr_sum : (((M : ℂ) • (((H1_hat M ω)ᴴ * H1_hat M ω)⁻¹)).trace).re =
        ∑ n : Fin N, (((M : ℂ) • (((H1_hat M ω)ᴴ * H1_hat M ω)⁻¹)) n n).re := by
      rw [Matrix.trace, Complex.re_sum]
      rfl
    rw [← htr_sum, htr]
    ring
  refine ⟨hscaled, ?_⟩
  filter_upwards [hscaled] with ω hω
  have hinv_M : Filter.Tendsto (fun M : ℕ ↦ ((M : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hprod := hinv_M.mul hω
  rw [zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with M hM
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [H1_hat]
  field_simp [hM0]

/-- Exact almost-sure large-$M$ limit of $\mathrm{tr}(\mathbf{R}_k(M))$ for fixed $N$ under i.i.d.
channel and Phase I error rows: as $M \to \infty$,
$\mathrm{tr}(\mathbf{R}_k(M)) \to \big(\frac{\sigma^2}{p(N+1)l_1^{\mathrm{UI}}l^{\mathrm{IB}} +
\sigma^2}\big)^2 \|\boldsymbol{\mu}_u\|^2$. -/
theorem phaseII_caseA_Rk_large_M_tendsto_ae {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} {p σSq lUI1 lIB : ℝ} (hp : 0 < p)
    (hden : 0 < p * ((N : ℝ) + 1) * lUI1 * lIB + σSq)
    (Z : ℕ → Ω → (Fin N → ℂ) × (Fin N → ℂ))
    (hindep : iIndepFun Z P)
    (hident : ∀ t, IdentDistrib (Z t) (Z 0) P P)
    (hint1 : ∀ n, Integrable (fun ω ↦ ‖(Z 0 ω).1 n‖ ^ 2) P)
    (hint2 : ∀ n, Integrable (fun ω ↦ ‖(Z 0 ω).2 n‖ ^ 2) P)
    (hcov_hat : ∀ n₁ n₂ : Fin N,
      ∫ ω, ((Z 0 ω).1 n₁ - (Z 0 ω).2 n₁) * star ((Z 0 ω).1 n₂ - (Z 0 ω).2 n₂) ∂P =
        if n₁ = n₂ then
          (((p * ((N : ℝ) + 1) * lUI1 * lIB + σSq) / (p * ((N : ℝ) + 1)) : ℝ) : ℂ)
        else 0)
    (hcov_cross : ∀ n₁ n₂ : Fin N,
      ∫ ω, star ((Z 0 ω).1 n₁ - (Z 0 ω).2 n₁) * (Z 0 ω).2 n₂ ∂P =
        if n₁ = n₂ then ((-σSq / (p * ((N : ℝ) + 1)) : ℝ) : ℂ) else 0)
    (μ_u : Fin N → ℂ) :
    let H1_hat : (M : ℕ) → Ω → Matrix (Fin M) (Fin N) ℂ :=
      fun _ ω ↦ Matrix.of fun m n ↦ (Z m.1 ω).1 n - (Z m.1 ω).2 n
    let ΔH1 : (M : ℕ) → Ω → Matrix (Fin M) (Fin N) ℂ :=
      fun _ ω ↦ Matrix.of fun m n ↦ (Z m.1 ω).2 n
    ∀ᵐ ω ∂P,
      Filter.Tendsto
        (fun M : ℕ ↦ (caseARk (H1_hat M ω) (ΔH1 M ω) μ_u).trace.re)
        Filter.atTop
        (nhds ((σSq / (p * ((N : ℝ) + 1) * lUI1 * lIB + σSq)) ^ 2 *
          ∑ n : Fin N, ‖μ_u n‖ ^ 2)) := by
  dsimp only
  let subFn : ((Fin N → ℂ) × (Fin N → ℂ)) → (Fin N → ℂ) := fun z n ↦ z.1 n - z.2 n
  have hsub_meas : Measurable subFn :=
    measurable_pi_iff.mpr fun n ↦
      ((measurable_pi_apply n).comp measurable_fst).sub
        ((measurable_pi_apply n).comp measurable_snd)
  let Y : ℕ → Ω → (Fin N → ℂ) := fun t ω ↦ subFn (Z t ω)
  have hY_indep : iIndepFun Y P := hindep.comp (fun _ ↦ subFn) (fun _ ↦ hsub_meas)
  have hY_ident : ∀ t, IdentDistrib (Y t) (Y 0) P P := fun t ↦ (hident t).comp hsub_meas
  have hZ0_meas : AEMeasurable (Z 0) P := (hident 0).aemeasurable_snd
  have hY_int : ∀ n, Integrable (fun ω ↦ ‖Y 0 ω n‖ ^ 2) P := by
    intro n
    have hmeas_n : AEStronglyMeasurable (fun ω ↦ ‖Y 0 ω n‖ ^ 2) P :=
      ((((measurable_pi_apply n).comp hsub_meas).comp_aemeasurable hZ0_meas).norm.pow_const
        2).aestronglyMeasurable
    refine (((hint1 n).const_mul 2).add ((hint2 n).const_mul 2)).mono' hmeas_n
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hpos : 0 ≤ ‖Y 0 ω n‖ ^ 2 := sq_nonneg _
    rw [Real.norm_of_nonneg hpos]
    dsimp only [Y, subFn, Pi.add_apply]
    have htri : ‖(Z 0 ω).1 n - (Z 0 ω).2 n‖ ≤ ‖(Z 0 ω).1 n‖ + ‖(Z 0 ω).2 n‖ :=
      norm_sub_le _ _
    nlinarith [norm_nonneg ((Z 0 ω).1 n), norm_nonneg ((Z 0 ω).2 n),
      norm_nonneg ((Z 0 ω).1 n - (Z 0 ω).2 n), sq_nonneg (‖(Z 0 ω).1 n‖ - ‖(Z 0 ω).2 n‖)]
  let v : ℝ := (p * ((N : ℝ) + 1) * lUI1 * lIB + σSq) / (p * ((N : ℝ) + 1))
  have hv_pos : 0 < v := by dsimp only [v]; positivity
  have hv_c : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
  let C : Matrix (Fin N) (Fin N) ℂ := ((v : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)
  have hC : ∀ n₁ n₂ : Fin N, C n₁ n₂ = ∫ ω, Y 0 ω n₁ * star (Y 0 ω n₂) ∂P := by
    intro n₁ n₂
    rw [hcov_hat n₁ n₂]
    dsimp only [C, v]
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs <;> simp
  have hgram_ae := sampleCovMatrix_tendsto_ae P Y hY_indep hY_ident hY_int C hC
  have hinv_ae := phaseII_caseA_large_M_tendsto_ae hp hden Y hY_indep hY_ident hY_int hcov_hat
  let e_c : ℝ := -σSq / (p * ((N : ℝ) + 1))
  have hcross_entry : ∀ n₁ n₂ : Fin N, ∀ᵐ ω ∂P,
      Filter.Tendsto
        (fun M : ℕ ↦
          (1 / (M : ℂ)) * ∑ t ∈ Finset.range M, star (Y t ω n₁) * (Z t ω).2 n₂)
        Filter.atTop (nhds (if n₁ = n₂ then (e_c : ℂ) else 0)) := by
    intro n₁ n₂
    let ψ : ((Fin N → ℂ) × (Fin N → ℂ)) → ℂ := fun z ↦ star (z.1 n₁ - z.2 n₁) * z.2 n₂
    have hψ1 : Measurable (fun z : (Fin N → ℂ) × (Fin N → ℂ) ↦ star (z.1 n₁ - z.2 n₁)) :=
      continuous_star.measurable.comp
        (((measurable_pi_apply n₁).comp measurable_fst).sub
          ((measurable_pi_apply n₁).comp measurable_snd))
    have hψ2 : Measurable (fun z : (Fin N → ℂ) × (Fin N → ℂ) ↦ z.2 n₂) :=
      (measurable_pi_apply n₂).comp measurable_snd
    have hψ_meas : Measurable ψ := hψ1.mul hψ2
    let W : ℕ → Ω → ℂ := fun t ω ↦ ψ (Z t ω)
    have hW0_int : Integrable (W 0) P := by
      refine ((hY_int n₁).add (hint2 n₂)).mono'
        (hψ_meas.comp_aemeasurable hZ0_meas).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only [W, ψ, Y, subFn]
      simp only [Pi.add_apply, norm_mul, norm_star]
      nlinarith [sq_nonneg (‖(Z 0 ω).1 n₁ - (Z 0 ω).2 n₁‖ - ‖(Z 0 ω).2 n₂‖),
        norm_nonneg ((Z 0 ω).1 n₁ - (Z 0 ω).2 n₁), norm_nonneg ((Z 0 ω).2 n₂)]
    have hW_indep : Pairwise (Function.onFun (fun f g ↦ f ⟂ᵢ[P] g) W) :=
      fun s t hst ↦ (hindep.indepFun hst).comp hψ_meas hψ_meas
    have hW_ident : ∀ t, IdentDistrib (W t) (W 0) P P := fun t ↦ (hident t).comp hψ_meas
    filter_upwards [ProbabilityTheory.strong_law_ae W hW0_int hW_indep hW_ident] with ω hω
    have hint_eq : ∫ ω', W 0 ω' ∂P = if n₁ = n₂ then (e_c : ℂ) else 0 := hcov_cross n₁ n₂
    rw [← hint_eq]
    refine hω.congr fun M ↦ ?_
    simp [W, ψ, Y, subFn, Complex.real_smul, one_div]
  have hcross_ae : ∀ᵐ ω ∂P, ∀ n₁ n₂ : Fin N,
      Filter.Tendsto
        (fun M : ℕ ↦
          (1 / (M : ℂ)) * ∑ t ∈ Finset.range M, star (Y t ω n₁) * (Z t ω).2 n₂)
        Filter.atTop (nhds (if n₁ = n₂ then (e_c : ℂ) else 0)) :=
    MeasureTheory.ae_all_iff.mpr fun n₁ ↦ MeasureTheory.ae_all_iff.mpr fun n₂ ↦
      hcross_entry n₁ n₂
  let H1_hat : (M : ℕ) → Ω → Matrix (Fin M) (Fin N) ℂ :=
    fun _ ω ↦ Matrix.of fun m n ↦ (Z m.1 ω).1 n - (Z m.1 ω).2 n
  let ΔH1 : (M : ℕ) → Ω → Matrix (Fin M) (Fin N) ℂ :=
    fun _ ω ↦ Matrix.of fun m n ↦ (Z m.1 ω).2 n
  let r : ℝ := -σSq / (p * ((N : ℝ) + 1) * lUI1 * lIB + σSq)
  filter_upwards [hgram_ae, hinv_ae, hcross_ae] with ω hgram hinv hcross
  have hgram_mat : Filter.Tendsto
      (fun M : ℕ ↦ (1 / (M : ℂ)) • ((H1_hat M ω)ᴴ * H1_hat M ω))
      Filter.atTop (nhds C) := by
    refine tendsto_pi_nhds.mpr fun n₁ ↦ tendsto_pi_nhds.mpr fun n₂ ↦ ?_
    have hsym : C n₁ n₂ = C n₂ n₁ := by simp [C, Matrix.smul_apply, Matrix.one_apply, eq_comm]
    rw [hsym]
    refine (hgram n₂ n₁).congr fun M ↦ ?_
    simp only [H1_hat, Y, subFn, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
      Pi.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Finset.sum_fin_eq_sum_range, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    split_ifs with hlt
    · ring
    · exact absurd (Finset.mem_range.mp ht) hlt
  have hdet_C : C.det ≠ 0 := by
    dsimp only [C]
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ hv_c
  have hdet_tendsto : Filter.Tendsto
      (fun M : ℕ ↦ ((1 / (M : ℂ)) • ((H1_hat M ω)ᴴ * H1_hat M ω)).det)
      Filter.atTop (nhds C.det) :=
    (Continuous.matrix_det continuous_id).continuousAt.tendsto.comp hgram_mat
  have hev_det : ∀ᶠ M : ℕ in Filter.atTop,
      ((1 / (M : ℂ)) • ((H1_hat M ω)ᴴ * H1_hat M ω)).det ≠ 0 :=
    hdet_tendsto.eventually (isOpen_ne.mem_nhds hdet_C)
  have hev_inj : ∀ᶠ M : ℕ in Filter.atTop, Function.Injective (H1_hat M ω).mulVec := by
    filter_upwards [hev_det] with M hdetM
    rw [Matrix.det_smul] at hdetM
    have hdet_gram : ((H1_hat M ω)ᴴ * H1_hat M ω).det ≠ 0 := right_ne_zero_of_mul hdetM
    exact (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective _).mp
      ((Matrix.isUnit_iff_isUnit_det _).mpr (IsUnit.mk0 _ hdet_gram))
  have hprod_entry : ∀ n₁ n₂ : Fin N,
      Filter.Tendsto
        (fun M : ℕ ↦
          (((M : ℂ) • (((H1_hat M ω)ᴴ * H1_hat M ω)⁻¹)) *
            ((1 / (M : ℂ)) • ((H1_hat M ω)ᴴ * ΔH1 M ω))) n₁ n₂)
        Filter.atTop
        (nhds ((((r : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) n₁ n₂)) := by
    intro n₁ n₂
    have hsum : Filter.Tendsto
        (fun M : ℕ ↦ ∑ k : Fin N,
          ((M : ℂ) • (((H1_hat M ω)ᴴ * H1_hat M ω)⁻¹)) n₁ k *
            ((1 / (M : ℂ)) • ((H1_hat M ω)ᴴ * ΔH1 M ω)) k n₂)
        Filter.atTop
        (nhds (∑ k : Fin N,
          ((((v⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) n₁ k) *
            (if k = n₂ then (e_c : ℂ) else 0))) := by
      have hind : ∀ s : Finset (Fin N),
          Filter.Tendsto
            (fun M : ℕ ↦ ∑ k ∈ s,
              ((M : ℂ) • (((H1_hat M ω)ᴴ * H1_hat M ω)⁻¹)) n₁ k *
                ((1 / (M : ℂ)) • ((H1_hat M ω)ᴴ * ΔH1 M ω)) k n₂)
            Filter.atTop
            (nhds (∑ k ∈ s,
              ((((v⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) n₁ k) *
                (if k = n₂ then (e_c : ℂ) else 0))) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert k s hk ih =>
          simp_rw [Finset.sum_insert hk]
          have hc_k : Filter.Tendsto
              (fun M : ℕ ↦ ((1 / (M : ℂ)) • ((H1_hat M ω)ᴴ * ΔH1 M ω)) k n₂)
              Filter.atTop (nhds (if k = n₂ then (e_c : ℂ) else 0)) := by
            refine (hcross k n₂).congr fun M ↦ ?_
            simp only [H1_hat, ΔH1, Y, subFn, Matrix.smul_apply, Matrix.mul_apply,
              Matrix.conjTranspose_apply, Matrix.of_apply, Finset.sum_fin_eq_sum_range,
              smul_eq_mul]
            congr 1
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            split_ifs with hlt
            · rfl
            · exact absurd (Finset.mem_range.mp ht) hlt
          exact ((hinv n₁ k).mul hc_k).add ih
      exact hind Finset.univ
    have hlim_val : (∑ k : Fin N,
        ((((v⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) n₁ k) *
          (if k = n₂ then (e_c : ℂ) else 0)) =
        (((r : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) n₁ n₂ := by
      rw [Finset.sum_eq_single n₂]
      · simp only [↓reduceIte, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases hn : n₁ = n₂
        · subst hn
          simp only [↓reduceIte, mul_one]
          dsimp only [v, e_c, r]
          have hp0 : p ≠ 0 := hp.ne'
          have hN10 : (N : ℝ) + 1 ≠ 0 := by positivity
          have hd0 : p * ((N : ℝ) + 1) * lUI1 * lIB + σSq ≠ 0 := hden.ne'
          push_cast
          field_simp [hp0, hN10, hd0]
        · simp [hn]
      · intro k _ hk; simp [hk]
      · intro hmem; exact absurd (Finset.mem_univ n₂) hmem
    rw [hlim_val] at hsum
    exact hsum.congr fun M ↦ by rw [Matrix.mul_apply]
  have hpinv_entry : ∀ n₁ n₂ : Fin N,
      Filter.Tendsto
        (fun M : ℕ ↦ ((H1_hat M ω).pinv * ΔH1 M ω) n₁ n₂)
        Filter.atTop
        (nhds ((((r : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) n₁ n₂)) := by
    intro n₁ n₂
    refine (hprod_entry n₁ n₂).congr' ?_
    filter_upwards [hev_inj, Filter.eventually_ge_atTop 1] with M hM_inj hM1
    have hM_c : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hmat :
        ((M : ℂ) • (((H1_hat M ω)ᴴ * H1_hat M ω)⁻¹)) *
          ((1 / (M : ℂ)) • ((H1_hat M ω)ᴴ * ΔH1 M ω)) =
        (H1_hat M ω).pinv * ΔH1 M ω := by
      rw [Matrix.pinv_eq_of_mulVec_injective hM_inj, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul, one_div_mul_cancel hM_c, one_smul, Matrix.mul_assoc]
    rw [hmat]
  have hvec_n : ∀ n : Fin N,
      Filter.Tendsto
        (fun M : ℕ ↦ ‖(((H1_hat M ω).pinv * ΔH1 M ω) *ᵥ μ_u) n‖ ^ 2)
        Filter.atTop (nhds (r ^ 2 * ‖μ_u n‖ ^ 2)) := by
    intro n
    have hlin : Filter.Tendsto
        (fun M : ℕ ↦ (((H1_hat M ω).pinv * ΔH1 M ω) *ᵥ μ_u) n)
        Filter.atTop (nhds ((r : ℂ) * μ_u n)) := by
      have hind : ∀ s : Finset (Fin N),
          Filter.Tendsto
            (fun M : ℕ ↦ ∑ k ∈ s, ((H1_hat M ω).pinv * ΔH1 M ω) n k * μ_u k)
            Filter.atTop
            (nhds (∑ k ∈ s,
              ((((r : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) n k) * μ_u k)) := by
        intro s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert k s hk ih =>
          simp_rw [Finset.sum_insert hk]
          exact ((hpinv_entry n k).mul_const (μ_u k)).add ih
      have hu := hind Finset.univ
      have hval : (∑ k : Fin N,
          ((((r : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ)) n k) * μ_u k) =
          (r : ℂ) * μ_u n := by
        rw [Finset.sum_eq_single n]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro hmem; exact absurd (Finset.mem_univ n) hmem
      rw [hval] at hu
      exact hu
    have hnorm := (continuous_norm.tendsto _).comp hlin
    have hsq := hnorm.pow 2
    have hnorm_eq : ‖(r : ℂ) * μ_u n‖ ^ 2 = r ^ 2 * ‖μ_u n‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    rwa [hnorm_eq] at hsq
  have hsum_norm : Filter.Tendsto
      (fun M : ℕ ↦ ∑ n : Fin N, ‖(((H1_hat M ω).pinv * ΔH1 M ω) *ᵥ μ_u) n‖ ^ 2)
      Filter.atTop (nhds (∑ n : Fin N, (r ^ 2 * ‖μ_u n‖ ^ 2))) := by
    have hind : ∀ s : Finset (Fin N),
        Filter.Tendsto
          (fun M : ℕ ↦ ∑ n ∈ s, ‖(((H1_hat M ω).pinv * ΔH1 M ω) *ᵥ μ_u) n‖ ^ 2)
          Filter.atTop (nhds (∑ n ∈ s, (r ^ 2 * ‖μ_u n‖ ^ 2))) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert n s hn ih =>
        simp_rw [Finset.sum_insert hn]
        exact (hvec_n n).add ih
    exact hind Finset.univ
  have hr_sq : ∑ n : Fin N, (r ^ 2 * ‖μ_u n‖ ^ 2) =
      (σSq / (p * ((N : ℝ) + 1) * lUI1 * lIB + σSq)) ^ 2 * ∑ n : Fin N, ‖μ_u n‖ ^ 2 := by
    rw [← Finset.mul_sum]
    congr 1
    dsimp only [r]
    ring
  rw [hr_sq] at hsum_norm
  refine hsum_norm.congr fun M ↦ ?_
  rw [sum_norm_sq_mulVec_eq_trace]
  simp only [H1_hat, ΔH1, caseARk_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]

end PhaseIICaseAMSE

end Papers.arxiv_2101_03314
