module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tareq Y. Al-Naffouri, Muhammad Moinuddin,
   Anum Ali, "Mean-square Analysis of the NLMS Algorithm", arXiv:2108.03721 (v1),
   https://arxiv.org/abs/2108.03721. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2108_03721.Defs

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Pi
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments

/-!
# Mean-Square Performance Analysis of the NLMS Algorithm

This module formalizes the NLMS system model, unitary diagonalization invariance, trace identities
for diagonal quadratic forms, and the exact one-step weighted variance recursion for the
Normalized Least-Mean-Square (NLMS) adaptive filter driven by circular complex Gaussian inputs in
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_03721.estError`, `Papers.arxiv_2108_03721.nlmsStep`,
  `Papers.arxiv_2108_03721.nlmsWeight`, `Papers.arxiv_2108_03721.plantWeight`,
  `Papers.arxiv_2108_03721.desiredResp`, `Papers.arxiv_2108_03721.weightError`,
  `Papers.arxiv_2108_03721.estError_eq_weightError`,
  `Papers.arxiv_2108_03721.weightError_succ`,
  `Papers.arxiv_2108_03721.weightError_succ_proj`,
  `Papers.arxiv_2108_03721.weightError_unitary_conj`,
  `Papers.arxiv_2108_03721.vecNormSq_weightError_unitary_conj`,
  `Papers.arxiv_2108_03721.dotProduct_weightError_unitary_conj`,
  `Papers.arxiv_2108_03721.hasLaw_map_star_mulVec_properComplexGaussian`.
* `Papers.arxiv_2108_03721.integrable_normSq_div_vecNormSq_sq`,
  `Papers.arxiv_2108_03721.integral_diagQuadForm_div_vecNormSq_sq_eq_sum`,
  `Papers.arxiv_2108_03721.integral_diagQuadForm_div_vecNormSq_sq_eq_trace`.
* `Papers.arxiv_2108_03721.memLp_two_pi_iff`,
  `Papers.arxiv_2108_03721.integral_normSq_dotProduct_of_indepFun_diagComplexGaussian`,
  `Papers.arxiv_2108_03721.weighted_variance_step_memLp`,
  `Papers.arxiv_2108_03721.weighted_variance_step`.

## Source correspondence

* `Report_v2.tex` (`arXiv:2108.03721v1`, Section II and
  Footnote 3):
  - Eq. (1)–(4):
    `estError`, `nlmsStep`, `nlmsWeight`, `plantWeight`, `desiredResp`, `weightError`,
    `estError_eq_weightError`, `weightError_succ`, `weightError_succ_proj`, and the unitary
    diagonalization lemmas.
  - Footnote 3 (Section III): `integrable_normSq_div_vecNormSq_sq`,
    `integral_diagQuadForm_div_vecNormSq_sq_eq_sum`, and
    `integral_diagQuadForm_div_vecNormSq_sq_eq_trace`.
  - Eq. (5): `weighted_variance_step_memLp` and `weighted_variance_step`.

## Formalization notes

None.
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix Topology

namespace Papers.arxiv_2108_03721

@[fun_prop] private lemma measurable_dotProduct {M : ℕ} :
    Measurable fun p : (Fin M → ℂ) × (Fin M → ℂ) ↦ p.1 ⬝ᵥ p.2 := by
  unfold dotProduct; fun_prop

/-! ### 1. NLMS System Model and Unitary Diagonalization Invariance -/

/-- Instantaneous estimation error $e = d - u \cdot w$ for a row-vector regressor
$u \in \mathbb{C}^M$, desired scalar response $d \in \mathbb{C}$, and weight vector
$w \in \mathbb{C}^M$. -/
@[expose] def estError {M : ℕ} (u : Fin M → ℂ) (d : ℂ) (w : Fin M → ℂ) : ℂ :=
  d - u ⬝ᵥ w

theorem estError_def {M : ℕ} (u : Fin M → ℂ) (d : ℂ) (w : Fin M → ℂ) :
    estError u d w = d - u ⬝ᵥ w := rfl

@[fun_prop] theorem measurable_estError {M : ℕ} :
    Measurable fun p : (Fin M → ℂ) × ℂ × (Fin M → ℂ) ↦ estError p.1 p.2.1 p.2.2 := by
  unfold estError dotProduct; fun_prop

/-- Single NLMS weight update step
$w + (\mu / \|u\|^2) e(u, d, w)\,u^*$, matching the totalized convention $0 / 0 = 0$ at
$u = 0$. -/
@[expose] def nlmsStep {M : ℕ} (μ : ℝ) (u : Fin M → ℂ) (d : ℂ) (w : Fin M → ℂ) : Fin M → ℂ :=
  w + ((μ / vecNormSq u : ℝ) : ℂ) • (estError u d w • star u)

theorem nlmsStep_def {M : ℕ} (μ : ℝ) (u : Fin M → ℂ) (d : ℂ) (w : Fin M → ℂ) :
    nlmsStep μ u d w = w + ((μ / vecNormSq u : ℝ) : ℂ) • (estError u d w • star u) := rfl

@[fun_prop] theorem measurable_nlmsStep {M : ℕ} (μ : ℝ) :
    Measurable fun p : (Fin M → ℂ) × ℂ × (Fin M → ℂ) ↦ nlmsStep μ p.1 p.2.1 p.2.2 := by
  unfold nlmsStep; fun_prop

/-- Recursive NLMS adaptive weight sequence initialized at zero. -/
@[expose] def nlmsWeight {M : ℕ} (μ : ℝ) (u : ℕ → Fin M → ℂ) (d : ℕ → ℂ) : ℕ → Fin M → ℂ
  | 0 => 0
  | i + 1 => nlmsStep μ (u i) (d i) (nlmsWeight μ u d i)

@[simp] theorem nlmsWeight_zero {M : ℕ} (μ : ℝ) (u : ℕ → Fin M → ℂ) (d : ℕ → ℂ) :
    nlmsWeight μ u d 0 = 0 := rfl

@[simp] theorem nlmsWeight_succ {M : ℕ} (μ : ℝ) (u : ℕ → Fin M → ℂ) (d : ℕ → ℂ) (i : ℕ) :
    nlmsWeight μ u d (i + 1) = nlmsStep μ (u i) (d i) (nlmsWeight μ u d i) := rfl

/-- Time-varying unknown system weight vector evolving via random-walk increments $q_i$ from
initial vector $w_{\mathrm{init}}$. -/
@[expose] def plantWeight {M : ℕ} (wInit : Fin M → ℂ) (q : ℕ → Fin M → ℂ) : ℕ → Fin M → ℂ
  | 0 => wInit
  | i + 1 => plantWeight wInit q i + q i

@[simp] theorem plantWeight_zero {M : ℕ} (wInit : Fin M → ℂ) (q : ℕ → Fin M → ℂ) :
    plantWeight wInit q 0 = wInit := rfl

@[simp] theorem plantWeight_succ {M : ℕ} (wInit : Fin M → ℂ) (q : ℕ → Fin M → ℂ) (i : ℕ) :
    plantWeight wInit q (i + 1) = plantWeight wInit q i + q i := rfl

/-- Time-invariant plant weight specializes `plantWeight` with zero drift. -/
@[simp] theorem plantWeight_zero_drift {M : ℕ} (wInit : Fin M → ℂ) (i : ℕ) :
    plantWeight wInit 0 i = wInit := by
  induction i with
  | zero => rfl
  | succ i ih => simp [plantWeight_succ, ih]

/-- Desired response $d_i = u_i \cdot w_{i+1}^o + v_i$ in the system identification model. -/
@[expose] def desiredResp {M : ℕ} (u : ℕ → Fin M → ℂ) (wInit : Fin M → ℂ) (q : ℕ → Fin M → ℂ)
    (v : ℕ → ℂ) (i : ℕ) : ℂ :=
  u i ⬝ᵥ plantWeight wInit q (i + 1) + v i

theorem desiredResp_def {M : ℕ} (u : ℕ → Fin M → ℂ) (wInit : Fin M → ℂ) (q : ℕ → Fin M → ℂ)
    (v : ℕ → ℂ) (i : ℕ) :
    desiredResp u wInit q v i = u i ⬝ᵥ plantWeight wInit q (i + 1) + v i := rfl

/-- Weight error vector $\tilde{w}_i = w_i^o - w_i$ tracking the discrepancy between the plant
and NLMS filter weights. -/
@[expose] def weightError {M : ℕ} (μ : ℝ) (u : ℕ → Fin M → ℂ) (wInit : Fin M → ℂ)
    (q : ℕ → Fin M → ℂ) (v : ℕ → ℂ) (i : ℕ) : Fin M → ℂ :=
  plantWeight wInit q i - nlmsWeight μ u (desiredResp u wInit q v) i

theorem weightError_def {M : ℕ} (μ : ℝ) (u : ℕ → Fin M → ℂ) (wInit : Fin M → ℂ)
    (q : ℕ → Fin M → ℂ) (v : ℕ → ℂ) (i : ℕ) :
    weightError μ u wInit q v i =
      plantWeight wInit q i - nlmsWeight μ u (desiredResp u wInit q v) i := rfl

@[simp] theorem weightError_zero {M : ℕ} (μ : ℝ) (u : ℕ → Fin M → ℂ) (wInit : Fin M → ℂ)
    (q : ℕ → Fin M → ℂ) (v : ℕ → ℂ) :
    weightError μ u wInit q v 0 = wInit := by
  simp [weightError]

/-- Estimation error decomposition $e_i = u_i \cdot \tilde{w}_{i-1} + v_i + u_i \cdot q_i$. -/
theorem estError_eq_weightError {M : ℕ} (μ : ℝ) (u : ℕ → Fin M → ℂ) (wInit : Fin M → ℂ)
    (q : ℕ → Fin M → ℂ) (v : ℕ → ℂ) (i : ℕ) :
    estError (u i) (desiredResp u wInit q v i) (nlmsWeight μ u (desiredResp u wInit q v) i) =
      u i ⬝ᵥ weightError μ u wInit q v i + v i + u i ⬝ᵥ q i := by
  rw [estError_def, desiredResp_def, plantWeight_succ, weightError_def, dotProduct_add,
    dotProduct_sub]
  ring

/-- Weight error recursion in terms of the estimation error $e_i$. -/
theorem weightError_succ {M : ℕ} (μ : ℝ) (u : ℕ → Fin M → ℂ) (wInit : Fin M → ℂ)
    (q : ℕ → Fin M → ℂ) (v : ℕ → ℂ) (i : ℕ) :
    weightError μ u wInit q v (i + 1) =
      weightError μ u wInit q v i -
        ((μ / vecNormSq (u i) : ℝ) : ℂ) •
          (estError (u i) (desiredResp u wInit q v i)
            (nlmsWeight μ u (desiredResp u wInit q v) i) • star (u i)) + q i := by
  rw [weightError_def, plantWeight_succ, nlmsWeight_succ, nlmsStep_def, weightError_def]
  abel

/-- Projected weight error recursion expressing $\tilde{w}_i$ directly in terms of
$\tilde{w}_{i-1}$, $q_i$, $u_i$, and $v_i$. -/
theorem weightError_succ_proj {M : ℕ} (μ : ℝ) (u : ℕ → Fin M → ℂ) (wInit : Fin M → ℂ)
    (q : ℕ → Fin M → ℂ) (v : ℕ → ℂ) (i : ℕ) :
    weightError μ u wInit q v (i + 1) =
      (weightError μ u wInit q v i + q i) -
        ((μ / vecNormSq (u i) : ℝ) : ℂ) •
          (((u i ⬝ᵥ (weightError μ u wInit q v i + q i)) + v i) • star (u i)) := by
  rw [weightError_succ, estError_eq_weightError, dotProduct_add]
  have hsum : u i ⬝ᵥ weightError μ u wInit q v i + v i + u i ⬝ᵥ q i =
      (u i ⬝ᵥ weightError μ u wInit q v i + u i ⬝ᵥ q i) + v i := by ring
  rw [hsum]
  abel

/-- Entrywise conjugation of a unitary matrix remains unitary. -/
theorem map_star_mem_unitaryGroup {M : ℕ} {Q : Matrix (Fin M) (Fin M) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin M) ℂ) :
    Q.map star ∈ Matrix.unitaryGroup (Fin M) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  have h1 : Q * star Q = 1 := Matrix.mem_unitaryGroup_iff.mp hQ
  ext i j
  have hij := congrArg star (congrFun (congrFun h1 i) j)
  simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.map_apply, star_star, star_sum, star_mul,
    Matrix.one_apply, apply_ite star, star_one, star_zero] at hij ⊢
  convert hij using 2 with k
  ring

/-- Complex conjugation intertwines matrix-vector multiplication with the entrywise conjugate
matrix: $\overline{Q u} = \overline{Q}\,\bar{u}$. -/
theorem star_mulVec_eq_map_star_mulVec {M : ℕ} (Q : Matrix (Fin M) (Fin M) ℂ) (u : Fin M → ℂ) :
    star (Q *ᵥ u) = (Q.map star) *ᵥ star u := by
  ext i; simp [Matrix.mulVec, dotProduct, star_sum]

/-- Bilinear pairing invariance $(Q u) \cdot (\overline{Q} w) = u \cdot w$ for unitary $Q$. -/
theorem mulVec_dotProduct_map_star_mulVec_of_unitary {M : ℕ} {Q : Matrix (Fin M) (Fin M) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin M) ℂ) (u w : Fin M → ℂ) :
    (Q *ᵥ u) ⬝ᵥ ((Q.map star) *ᵥ w) = u ⬝ᵥ w := by
  have hTQ : Qᵀ * Q.map star = 1 := by
    have hmem : star Q * Q = 1 := Matrix.mem_unitaryGroup_iff'.mp hQ
    ext j k
    have hjk := congrFun (congrFun hmem k) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply, Matrix.star_apply,
      Matrix.one_apply] at hjk ⊢
    convert hjk using 1
    · refine sum_congr rfl fun i _ ↦ by ring
    · simp only [eq_comm]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hTQ, Matrix.vecMul_one]

/-- Conjugating the initial weight, drift sequence, and rotating regressors by a unitary matrix
$Q$ conjugates the entire NLMS weight error trajectory by $\overline{Q}$. -/
theorem weightError_unitary_conj {M : ℕ} (μ : ℝ) {Q : Matrix (Fin M) (Fin M) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin M) ℂ) (u : ℕ → Fin M → ℂ) (wInit : Fin M → ℂ)
    (q : ℕ → Fin M → ℂ) (v : ℕ → ℂ) (i : ℕ) :
    weightError μ (fun j ↦ Q *ᵥ u j) ((Q.map star) *ᵥ wInit)
        (fun j ↦ (Q.map star) *ᵥ q j) v i =
      (Q.map star) *ᵥ weightError μ u wInit q v i := by
  induction i with
  | zero => simp
  | succ i ih =>
      rw [weightError_succ_proj, weightError_succ_proj, ih, ← Matrix.mulVec_add,
        vecNormSq_mulVec_of_unitary hQ, mulVec_dotProduct_map_star_mulVec_of_unitary hQ,
        star_mulVec_eq_map_star_mulVec, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul,
        ← Matrix.mulVec_sub]

/-- Unitary diagonalization preserves the squared Euclidean norm of the weight error vector. -/
theorem vecNormSq_weightError_unitary_conj {M : ℕ} (μ : ℝ) {Q : Matrix (Fin M) (Fin M) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin M) ℂ) (u : ℕ → Fin M → ℂ) (wInit : Fin M → ℂ)
    (q : ℕ → Fin M → ℂ) (v : ℕ → ℂ) (i : ℕ) :
    vecNormSq (weightError μ (fun j ↦ Q *ᵥ u j) ((Q.map star) *ᵥ wInit)
        (fun j ↦ (Q.map star) *ᵥ q j) v i) =
      vecNormSq (weightError μ u wInit q v i) := by
  rw [weightError_unitary_conj μ hQ, vecNormSq_mulVec_of_unitary (map_star_mem_unitaryGroup hQ)]

/-- Unitary diagonalization preserves the a priori estimation error $u_i \cdot \tilde{w}_{i-1}$. -/
theorem dotProduct_weightError_unitary_conj {M : ℕ} (μ : ℝ) {Q : Matrix (Fin M) (Fin M) ℂ}
    (hQ : Q ∈ Matrix.unitaryGroup (Fin M) ℂ) (u : ℕ → Fin M → ℂ) (wInit : Fin M → ℂ)
    (q : ℕ → Fin M → ℂ) (v : ℕ → ℂ) (i : ℕ) :
    (Q *ᵥ u i) ⬝ᵥ weightError μ (fun j ↦ Q *ᵥ u j) ((Q.map star) *ᵥ wInit)
        (fun j ↦ (Q.map star) *ᵥ q j) v i =
      u i ⬝ᵥ weightError μ u wInit q v i := by
  rw [weightError_unitary_conj μ hQ, mulVec_dotProduct_map_star_mulVec_of_unitary hQ]

/-- If $u$ has proper circular complex Gaussian law $\mathcal{CN}(0, C)$ and unitary $Q$
diagonalizes $C$ to $\mathrm{diag}(\lambda)$, then $Q u$ has law `diagComplexGaussian lam`. -/
theorem hasLaw_unitary_mulVec_diagComplexGaussian {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {u : Ω → Fin M → ℂ} {C : Matrix (Fin M) (Fin M) ℂ}
    {Q : Matrix (Fin M) (Fin M) ℂ} {lam : Fin M → ℝ}
    (hu : HasLaw u (TauCeti.Probability.properComplexGaussianMeasure 0 C) P)
    (hC : C.PosSemidef) (hdiag : Q * C * Qᴴ = complexDiag lam) :
    HasLaw (fun ω ↦ Q *ᵥ u ω) (diagComplexGaussian lam) P := by
  have h := hu.affine_properComplexGaussianMeasure hC Q 0
  simpa only [Matrix.mulVec_zero, add_zero, hdiag, diagComplexGaussian_def] using h

/-- Rotating a centered proper complex Gaussian tracking increment $q$ with covariance $R_q$ by
$\overline{Q}$ yields a centered proper complex Gaussian with rotated covariance
$\overline{Q} R_q \overline{Q}^H$. -/
theorem hasLaw_map_star_mulVec_properComplexGaussian {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {q : Ω → Fin M → ℂ} {Rq : Matrix (Fin M) (Fin M) ℂ}
    (Q : Matrix (Fin M) (Fin M) ℂ)
    (hq : HasLaw q (TauCeti.Probability.properComplexGaussianMeasure 0 Rq) P)
    (hRq : Rq.PosSemidef) :
    HasLaw (fun ω ↦ (Q.map star) *ᵥ q ω)
      (TauCeti.Probability.properComplexGaussianMeasure 0
        ((Q.map star) * Rq * (Q.map star)ᴴ)) P := by
  have h := hq.affine_properComplexGaussianMeasure hRq (Q.map star) 0
  simpa only [Matrix.mulVec_zero, add_zero] using h

/-- Every positive definite covariance matrix $C \in M_M(\mathbb{C})$ can be unitarily
diagonalized to `complexDiag lam` with strictly positive diagonal entries $\lambda_k > 0$. -/
theorem exists_unitary_diag_of_posDef {M : ℕ} {C : Matrix (Fin M) (Fin M) ℂ} (hC : C.PosDef) :
    ∃ Q : Matrix (Fin M) (Fin M) ℂ, Q ∈ Matrix.unitaryGroup (Fin M) ℂ ∧
      ∃ lam : Fin M → ℝ, (∀ k, 0 < lam k) ∧ Q * C * Qᴴ = complexDiag lam := by
  let U := hC.isHermitian.eigenvectorUnitary
  let Q : Matrix (Fin M) (Fin M) ℂ := ((star U : Matrix.unitaryGroup (Fin M) ℂ) : Matrix _ _ ℂ)
  refine ⟨Q, (star U).2, hC.isHermitian.eigenvalues, fun k ↦ hC.eigenvalues_pos k, ?_⟩
  have hspec := hC.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  rw [complexDiag_def]
  simpa [Q, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def]
    using hspec

/-! ### 2. Second-Order Inverse-Norm Integrability and Trace Identity -/

/-- Under $\mathcal{CN}(0, I_M)$ with $M \ge 1$, the squared norm $\|\bar{u}\|^2$ has the
$\mathrm{Gamma}(M, 1)$ distribution. -/
theorem map_vecNormSq_stdComplexGaussian {M : ℕ} (hM : 1 ≤ M) :
    (stdComplexGaussian M).map vecNormSq = gammaMeasure M 1 := by
  have _ : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have hcomp : vecNormSq (M := M) =
      (fun x : Fin M → ℝ ↦ ∑ k, x k) ∘ (fun z (k : Fin M) ↦ ‖z k‖ ^ 2) := by
    ext z; simp [vecNormSq_def]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), map_normSq_stdComplexGaussian]
  simpa [expMeasure] using TauCeti.Probability.map_sum_pi_gammaMeasure
    (ι := Fin M) (a := fun _ ↦ (1 : ℝ)) (r := 1) (fun _ ↦ one_pos) one_pos

/-- For $M \ge 2$, $(\|\bar{u}\|^2)^{-1}$ is integrable under $\mathcal{CN}(0, I_M)$. -/
theorem integrable_inv_vecNormSq_stdComplexGaussian {M : ℕ} (hM : 2 ≤ M) :
    Integrable (fun ubar : Fin M → ℂ ↦ (vecNormSq ubar)⁻¹) (stdComplexGaussian M) := by
  have hM1 : 1 ≤ M := by omega
  have hgam : Integrable (fun x : ℝ ↦ (x ^ 1)⁻¹) (gammaMeasure M 1) := by
    rw [TauCeti.Probability.integrable_inv_pow_gammaMeasure_iff (by positivity) one_pos 1]
    exact_mod_cast (by omega : 1 < M)
  have hgam' : Integrable (fun x : ℝ ↦ x⁻¹) ((stdComplexGaussian M).map vecNormSq) := by
    rw [map_vecNormSq_stdComplexGaussian hM1]
    simpa only [pow_one] using hgam
  exact (integrable_map_measure (by fun_prop) measurable_vecNormSq.aemeasurable).mp hgam'

/-- For $M \ge 2$ and $\lambda_k > 0$, $(\|u\|^2)^{-1}$ is integrable under
$\mathcal{CN}(0, \Lambda)$. -/
theorem integrable_inv_vecNormSq_diagComplexGaussian {M : ℕ} (hM : 2 ≤ M) {lam : Fin M → ℝ}
    (hlam : ∀ k, 0 < lam k) :
    Integrable (fun u : Fin M → ℂ ↦ (vecNormSq u)⁻¹) (diagComplexGaussian lam) := by
  have _ : Nonempty (Fin M) := ⟨⟨0, by omega⟩⟩
  let lamMin : ℝ := Finset.univ.inf' Finset.univ_nonempty lam
  have hmin_pos : 0 < lamMin := by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty lam
    dsimp [lamMin]; rw [hk]; exact hlam k
  have hnn : ∀ k, 0 ≤ lam k := fun k ↦ (hlam k).le
  have hbound : ∀ ubar : Fin M → ℂ,
      ‖(diagQuadForm lam ubar)⁻¹‖ ≤ lamMin⁻¹ * (vecNormSq ubar)⁻¹ := fun ubar ↦ by
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (diagQuadForm_nonneg hnn ubar))]
    by_cases hu0 : ubar = 0
    · subst hu0; simp
    · have hpos : 0 < vecNormSq ubar := vecNormSq_pos_of_ne_zero hu0
      have hle : lamMin * vecNormSq ubar ≤ diagQuadForm lam ubar := by
        rw [vecNormSq_def, diagQuadForm_def, mul_sum]
        exact sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right (Finset.inf'_le lam (mem_univ k)) (sq_nonneg _)
      calc (diagQuadForm lam ubar)⁻¹
          ≤ (lamMin * vecNormSq ubar)⁻¹ := inv_anti₀ (mul_pos hmin_pos hpos) hle
        _ = lamMin⁻¹ * (vecNormSq ubar)⁻¹ := by rw [mul_inv]
  have hint_ubar : Integrable (fun ubar : Fin M → ℂ ↦ (diagQuadForm lam ubar)⁻¹)
      (stdComplexGaussian M) :=
    ((integrable_inv_vecNormSq_stdComplexGaussian hM).const_mul lamMin⁻¹).mono'
      (measurable_diagQuadForm lam).inv.aestronglyMeasurable (ae_of_all _ hbound)
  rw [← map_whitenMap_stdComplexGaussian hnn]
  refine (integrable_map_measure (by fun_prop) (measurable_whitenMap lam).aemeasurable).mpr ?_
  simpa only [Function.comp_def, vecNormSq_whitenMap hnn] using hint_ubar

/-- For $M \ge 2$ and $\lambda_k > 0$, each diagonal integrand $|u_k|^2 / (\|u\|^2)^2$ is
integrable under $\mathcal{CN}(0, \Lambda)$. -/
theorem integrable_normSq_div_vecNormSq_sq {M : ℕ} (hM : 2 ≤ M) {lam : Fin M → ℝ}
    (hlam : ∀ k, 0 < lam k) (k : Fin M) :
    Integrable (fun u : Fin M → ℂ ↦ ‖u k‖ ^ 2 / (vecNormSq u) ^ 2)
      (diagComplexGaussian lam) := by
  refine (integrable_inv_vecNormSq_diagComplexGaussian hM hlam).mono'
    (by fun_prop : Measurable fun u : Fin M → ℂ ↦
      ‖u k‖ ^ 2 / (vecNormSq u) ^ 2).aestronglyMeasurable
    (ae_of_all _ fun u ↦ ?_)
  rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))]
  by_cases hu : vecNormSq u = 0
  · simp [hu]
  · have hpos : 0 < vecNormSq u := lt_of_le_of_ne (vecNormSq_nonneg u) (Ne.symm hu)
    have hle : ‖u k‖ ^ 2 ≤ vecNormSq u := by
      rw [vecNormSq_def]; exact single_le_sum (fun j _ ↦ sq_nonneg ‖u j‖) (mem_univ k)
    calc ‖u k‖ ^ 2 / (vecNormSq u) ^ 2
        ≤ vecNormSq u / (vecNormSq u) ^ 2 := div_le_div_of_nonneg_right hle (sq_nonneg _)
      _ = (vecNormSq u)⁻¹ := by rw [sq, div_mul_cancel_left₀ hpos.ne']

/-- For $M \ge 2$ and $\lambda_k > 0$, every entry integrand of `momentCComplex` is integrable
under $\mathcal{CN}(0, \Lambda)$. -/
theorem integrable_momentCComplex_entry {M : ℕ} (hM : 2 ≤ M) {lam : Fin M → ℝ}
    (hlam : ∀ k, 0 < lam k) (k m : Fin M) :
    Integrable (fun u : Fin M → ℂ ↦ (star (u k) * u m) / ((vecNormSq u : ℂ) ^ 2))
      (diagComplexGaussian lam) := by
  refine (integrable_inv_vecNormSq_diagComplexGaussian hM hlam).mono'
    (by fun_prop : Measurable fun u : Fin M → ℂ ↦
      (star (u k) * u m) / ((vecNormSq u : ℂ) ^ 2)).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
  rw [norm_div, norm_mul, norm_star, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (vecNormSq_nonneg u)]
  by_cases hu : vecNormSq u = 0
  · simp [hu]
  · have hpos : 0 < vecNormSq u := lt_of_le_of_ne (vecNormSq_nonneg u) (Ne.symm hu)
    have hk : ‖u k‖ ^ 2 ≤ vecNormSq u := by
      rw [vecNormSq_def]; exact single_le_sum (fun j _ ↦ sq_nonneg ‖u j‖) (mem_univ k)
    have hm' : ‖u m‖ ^ 2 ≤ vecNormSq u := by
      rw [vecNormSq_def]; exact single_le_sum (fun j _ ↦ sq_nonneg ‖u j‖) (mem_univ m)
    have hprod : ‖u k‖ * ‖u m‖ ≤ vecNormSq u := by linarith [two_mul_le_add_sq ‖u k‖ ‖u m‖]
    calc ‖u k‖ * ‖u m‖ / (vecNormSq u) ^ 2
        ≤ vecNormSq u / (vecNormSq u) ^ 2 := div_le_div_of_nonneg_right hprod (sq_nonneg _)
      _ = (vecNormSq u)⁻¹ := by rw [sq, div_mul_cancel_left₀ hpos.ne']

/-- For $M \ge 2$ and $\lambda_k > 0$, $\|u\|_\sigma^2 / (\|u\|^2)^2$ is integrable under
$\mathcal{CN}(0, \Lambda)$ for every weight vector $\sigma : \mathrm{Fin}\,M \to \mathbb{R}$. -/
theorem integrable_diagQuadForm_div_vecNormSq_sq {M : ℕ} (hM : 2 ≤ M) {lam : Fin M → ℝ}
    (hlam : ∀ k, 0 < lam k) (σ : Fin M → ℝ) :
    Integrable (fun u : Fin M → ℂ ↦ diagQuadForm σ u / (vecNormSq u) ^ 2)
      (diagComplexGaussian lam) := by
  rw [show (fun u : Fin M → ℂ ↦ diagQuadForm σ u / (vecNormSq u) ^ 2) =
      fun u ↦ ∑ k, σ k * (‖u k‖ ^ 2 / (vecNormSq u) ^ 2) from funext fun u ↦ by
    simp only [diagQuadForm_def, sum_div]; exact sum_congr rfl fun _ _ ↦ by ring]
  exact integrable_finsetSum _ fun k _ ↦
    (integrable_normSq_div_vecNormSq_sq hM hlam k).const_mul (σ k)

/-- Real diagonal formula $C_{kk} = \mathbb{E}[|u_k|^2 / (\|u\|^2)^2]$ under
$\mathcal{CN}(0, \Lambda)$. -/
theorem momentC_diag_eq {M : ℕ} (lam : Fin M → ℝ) (k : Fin M) :
    momentC lam k k = ∫ u, ‖u k‖ ^ 2 / (vecNormSq u) ^ 2 ∂diagComplexGaussian lam := by
  rw [momentC_def, momentCComplex_def, Matrix.of_apply, Matrix.of_apply,
    show (fun u : Fin M → ℂ ↦ (star (u k) * u k) / ((vecNormSq u : ℂ) ^ 2)) =
      fun u ↦ ((‖u k‖ ^ 2 / (vecNormSq u) ^ 2 : ℝ) : ℂ) from funext fun u ↦ by
      rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_pow,
        ← Complex.ofReal_div], integral_complex_ofReal, Complex.ofReal_re]

/-- Weighted inverse-norm integral expressed as a diagonal trace sum over `momentC`. -/
theorem integral_diagQuadForm_div_vecNormSq_sq_eq_sum {M : ℕ} (hM : 2 ≤ M) {lam : Fin M → ℝ}
    (hlam : ∀ k, 0 < lam k) (σ : Fin M → ℝ) :
    ∫ u, diagQuadForm σ u / (vecNormSq u) ^ 2 ∂diagComplexGaussian lam =
      ∑ k, momentC lam k k * σ k := by
  rw [show (fun u : Fin M → ℂ ↦ diagQuadForm σ u / (vecNormSq u) ^ 2) =
      fun u ↦ ∑ k, σ k * (‖u k‖ ^ 2 / (vecNormSq u) ^ 2) from funext fun u ↦ by
    simp only [diagQuadForm_def, sum_div]; exact sum_congr rfl fun _ _ ↦ by ring,
    integral_finsetSum _ fun k _ ↦ (integrable_normSq_div_vecNormSq_sq hM hlam k).const_mul (σ k)]
  exact sum_congr rfl fun k _ ↦ by rw [integral_const_mul, momentC_diag_eq, mul_comm]

/-- Matrix trace identity
$\mathbb{E}[\|u\|_\sigma^2 / (\|u\|^2)^2] = \mathrm{Tr}(C\,\mathrm{diag}(\sigma))$ for
$M \ge 2$ and $\lambda_k > 0$. -/
theorem integral_diagQuadForm_div_vecNormSq_sq_eq_trace {M : ℕ} (hM : 2 ≤ M) {lam : Fin M → ℝ}
    (hlam : ∀ k, 0 < lam k) (σ : Fin M → ℝ) :
    ∫ u, diagQuadForm σ u / (vecNormSq u) ^ 2 ∂diagComplexGaussian lam =
      (momentC lam * Matrix.diagonal σ).trace := by
  rw [integral_diagQuadForm_div_vecNormSq_sq_eq_sum hM hlam σ, Matrix.trace]
  simp [Matrix.diag, Matrix.mul_diagonal]

/-! ### 3. Exact Weighted Variance Relation -/

/-- Coordinatewise characterization of $L^2(P; \mathbb{C}^M)$. -/
theorem memLp_two_pi_iff {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → Fin M → ℂ} : MemLp f 2 P ↔ ∀ k, MemLp (fun ω ↦ f ω k) 2 P :=
  MeasureTheory.memLp_pi_iff

private lemma memLp_eval_of_memLp {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → Fin M → ℂ} (hf : MemLp f 2 P) (k : Fin M) :
    MemLp (fun ω ↦ f ω k) 2 P := memLp_two_pi_iff.mp hf k

private lemma memLp_two_integrable_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {f : α → E} (hf : MemLp f 2 μ) :
    Integrable (fun x ↦ ‖f x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf

private lemma integrable_vecNormSq_of_memLp {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f : Ω → Fin M → ℂ} (hf : MemLp f 2 P) :
    Integrable (fun ω ↦ vecNormSq (f ω)) P := by
  simp_rw [vecNormSq_def]
  exact integrable_finsetSum _ fun k _ ↦ memLp_two_integrable_sq (memLp_eval_of_memLp hf k)

private lemma integrable_diagQuadForm_of_memLp {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (σ : Fin M → ℝ) {f : Ω → Fin M → ℂ} (hf : MemLp f 2 P) :
    Integrable (fun ω ↦ diagQuadForm σ (f ω)) P := by
  simp_rw [diagQuadForm_def]
  exact integrable_finsetSum _ fun k _ ↦
    (memLp_two_integrable_sq (memLp_eval_of_memLp hf k)).const_mul (σ k)

/-- A random vector with a centered proper complex Gaussian law lies in $L^2$. -/
theorem memLp_two_of_hasLaw_properComplexGaussianMeasure {M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Fin M → ℂ} {R : Matrix (Fin M) (Fin M) ℂ}
    (hZ : HasLaw Z (TauCeti.Probability.properComplexGaussianMeasure 0 R) P) :
    MemLp Z 2 P := by
  refine memLp_two_pi_iff.mpr fun k ↦ ?_
  have hlaw := TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 R k 2 (by simp)
  rw [← hZ.map_eq] at hlaw
  exact (memLp_map_measure_iff hlaw.aestronglyMeasurable hZ.aemeasurable).mp hlaw

/-- Every coordinate of a centered proper complex Gaussian random vector has mean zero. -/
theorem integral_eval_eq_zero_of_hasLaw_properComplexGaussianMeasure {M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Fin M → ℂ} {R : Matrix (Fin M) (Fin M) ℂ}
    (hZ : HasLaw Z (TauCeti.Probability.properComplexGaussianMeasure 0 R) P) (k : Fin M) :
    ∫ ω, Z ω k ∂P = 0 := by
  have hint : ∀ j : Fin M, Integrable (fun z : Fin M → ℂ ↦ z j)
      (TauCeti.Probability.properComplexGaussianMeasure 0 R) := fun j ↦
    (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 R j 2
      (by simp)).integrable one_le_two
  have hmap : ∫ ω, Z ω k ∂P =
      ∫ z : Fin M → ℂ, z k ∂TauCeti.Probability.properComplexGaussianMeasure 0 R := by
    rw [← hZ.map_eq, integral_map hZ.aemeasurable (measurable_pi_apply k).aestronglyMeasurable]
  rw [hmap, ← MeasureTheory.eval_integral hint k,
    TauCeti.Probability.integral_id_properComplexGaussianMeasure]; rfl

/-- Expected diagonal quadratic form of a centered proper complex Gaussian random vector with
positive semidefinite covariance $R$ equals $\mathrm{Re}\,\mathrm{Tr}(R\,\mathrm{diag}(\tau))$. -/
theorem integral_diagQuadForm_of_hasLaw_properComplexGaussianMeasure {M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {Z : Ω → Fin M → ℂ} {R : Matrix (Fin M) (Fin M) ℂ}
    (hZ : HasLaw Z (TauCeti.Probability.properComplexGaussianMeasure 0 R) P)
    (hR : R.PosSemidef) (τ : Fin M → ℝ) :
    ∫ ω, diagQuadForm τ (Z ω) ∂P = (R * complexDiag τ).trace.re := by
  have hmem := memLp_two_of_hasLaw_properComplexGaussianMeasure hZ
  simp_rw [diagQuadForm_def]
  rw [integral_finsetSum _ fun k _ ↦
    (memLp_two_integrable_sq (memLp_eval_of_memLp hmem k)).const_mul (τ k)]
  have htrace : (R * complexDiag τ).trace.re = ∑ k, τ k * (R k k).re := by
    rw [Matrix.trace, Complex.re_sum]; refine sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.diag, complexDiag_def, Matrix.mul_diagonal]
    have h := congrArg Complex.im (hR.isHermitian.apply k k)
    simp only [Complex.star_def, Complex.conj_im] at h
    simp [Complex.mul_re, show (R k k).im = 0 by linarith, mul_comm]
  rw [htrace]; refine sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul]; congr 1
  have hmap : ∫ ω, ‖Z ω k‖ ^ 2 ∂P =
      ∫ z : Fin M → ℂ, ‖z k‖ ^ 2 ∂TauCeti.Probability.properComplexGaussianMeasure 0 R := by
    rw [← hZ.map_eq, integral_map hZ.aemeasurable
      (by fun_prop : Measurable fun z : Fin M → ℂ ↦ ‖z k‖ ^ 2).aestronglyMeasurable]
  rw [hmap]
  simpa only [Pi.zero_apply, sub_zero] using
    TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure 0 hR k

private lemma indepFun_swap_of_indepFun_prod {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → α} {Y : Ω → β} {Z : Ω → γ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hZ : AEMeasurable Z P)
    (h1 : IndepFun X (fun ω ↦ (Y ω, Z ω)) P) (h2 : IndepFun Y Z P) :
    IndepFun (fun ω ↦ (X ω, Z ω)) Y P := by
  have hXZ : IndepFun X Z P := h1.comp measurable_id measurable_snd
  have hm1 : P.map (fun ω ↦ (X ω, (Y ω, Z ω))) =
      (P.map X).prod ((P.map Y).prod (P.map Z)) := by
    rw [h1.map_prod_eq_prod_map_map hX (hY.prodMk hZ), h2.map_prod_eq_prod_map_map hY hZ]
  refine (indepFun_iff_map_prod_eq_prod_map_map (hX.prodMk hZ) hY).mpr ?_
  refine (Measure.prod_eq fun S t hS ht ↦ ?_).symm
  let f : α × β × γ → (α × γ) × β := fun p ↦ ((p.1, p.2.2), p.2.1)
  have hf : Measurable f := by fun_prop
  have hmap_eq : P.map (fun ω ↦ ((X ω, Z ω), Y ω)) =
      (P.map (fun ω ↦ (X ω, (Y ω, Z ω)))).map f := by
    rw [AEMeasurable.map_map_of_aemeasurable hf.aemeasurable (hX.prodMk (hY.prodMk hZ))]; rfl
  rw [hmap_eq, hm1, Measure.map_apply hf (hS.prod ht)]
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hZ).mpr inferInstance
  rw [Measure.prod_apply (hf (hS.prod ht))]
  simp_rw [show ∀ a : α, Prod.mk a ⁻¹' (f ⁻¹' (S ×ˢ t)) = t ×ˢ (Prod.mk a ⁻¹' S) from fun a ↦ by
    ext ⟨b, c⟩; simp [f, and_comm], Measure.prod_prod]
  rw [lintegral_const_mul _ (measurable_measure_prodMk_left hS),
    ← Measure.prod_apply hS, ← hXZ.map_prod_eq_prod_map_map hX hZ, mul_comm]

/-- Expected squared modulus of the inner product $u \cdot w$ when $u \sim \mathcal{CN}(0, \Lambda)$
is independent of $w \in L^2$ equals $\mathbb{E}[\|w\|_\Lambda^2]$. -/
theorem integral_normSq_dotProduct_of_indepFun_diagComplexGaussian {M : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {lam : Fin M → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) {u w : Ω → Fin M → ℂ}
    (hu : HasLaw u (diagComplexGaussian lam) P) (hw : MemLp w 2 P) (huw : IndepFun u w P) :
    Integrable (fun ω ↦ ‖u ω ⬝ᵥ w ω‖ ^ 2) P ∧
      ∫ ω, ‖u ω ⬝ᵥ w ω‖ ^ 2 ∂P = ∫ ω, diagQuadForm lam (w ω) ∂P := by
  have hu_l2 : MemLp u 2 P :=
    memLp_two_of_hasLaw_properComplexGaussianMeasure (by simpa [diagComplexGaussian_def] using hu)
  have hterm_int (k m : Fin M) :
      Integrable (fun ω ↦ (u ω k * star (u ω m)) * (w ω k * star (w ω m))) P := by
    have hind : IndepFun ((fun z : Fin M → ℂ ↦ z k * star (z m)) ∘ u)
        ((fun z : Fin M → ℂ ↦ z k * star (z m)) ∘ w) P := huw.comp (by fun_prop) (by fun_prop)
    exact hind.integrable_mul
      ((memLp_eval_of_memLp hu_l2 k).integrable_mul (memLp_eval_of_memLp hu_l2 m).star)
      ((memLp_eval_of_memLp hw k).integrable_mul (memLp_eval_of_memLp hw m).star)
  have hexp (ω : Ω) : ((‖u ω ⬝ᵥ w ω‖ ^ 2 : ℝ) : ℂ) =
      ∑ k : Fin M, ∑ m : Fin M, (u ω k * star (u ω m)) * (w ω k * star (w ω m)) := by
    rw [show ((‖u ω ⬝ᵥ w ω‖ ^ 2 : ℝ) : ℂ) = (u ω ⬝ᵥ w ω) * star (u ω ⬝ᵥ w ω) by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]]
    simp only [dotProduct, star_sum, star_mul, sum_mul]
    exact sum_congr rfl fun k _ ↦ by rw [mul_sum]; exact sum_congr rfl fun m _ ↦ by ring
  have hint_c : Integrable (fun ω ↦ ((‖u ω ⬝ᵥ w ω‖ ^ 2 : ℝ) : ℂ)) P := by
    simp_rw [hexp]
    exact integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun m _ ↦ hterm_int k m
  refine ⟨by simpa only [RCLike.re_eq_complex_re, Complex.ofReal_re] using hint_c.re, ?_⟩
  rw [show ∫ ω, ‖u ω ⬝ᵥ w ω‖ ^ 2 ∂P = (∫ ω, ((‖u ω ⬝ᵥ w ω‖ ^ 2 : ℝ) : ℂ) ∂P).re by
    rw [integral_complex_ofReal, Complex.ofReal_re]]
  simp_rw [hexp]; rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun m _ ↦ hterm_int k m]
  have hsum_km : (∑ k : Fin M, ∫ ω, ∑ m : Fin M, (u ω k * star (u ω m)) *
      (w ω k * star (w ω m)) ∂P) =
      ∑ k : Fin M, ((lam k : ℂ) * ∫ ω, ((‖w ω k‖ ^ 2 : ℝ) : ℂ) ∂P) := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [integral_finsetSum _ fun m _ ↦ hterm_int k m]
    have hdiag (m : Fin M) : ∫ ω, (u ω k * star (u ω m)) * (w ω k * star (w ω m)) ∂P =
        if m = k then (lam k : ℂ) * ∫ ω, ((‖w ω k‖ ^ 2 : ℝ) : ℂ) ∂P else 0 := by
      have hind : IndepFun ((fun z : Fin M → ℂ ↦ z k * star (z m)) ∘ u)
          ((fun z : Fin M → ℂ ↦ z k * star (z m)) ∘ w) P := huw.comp (by fun_prop) (by fun_prop)
      have hmul := hind.integral_fun_mul_eq_mul_integral
        ((memLp_eval_of_memLp hu_l2 k).integrable_mul
          (memLp_eval_of_memLp hu_l2 m).star).aestronglyMeasurable
        ((memLp_eval_of_memLp hw k).integrable_mul
          (memLp_eval_of_memLp hw m).star).aestronglyMeasurable
      change ∫ ω, (u ω k * star (u ω m)) * (w ω k * star (w ω m)) ∂P =
          (∫ ω, u ω k * star (u ω m) ∂P) * (∫ ω, w ω k * star (w ω m) ∂P) at hmul
      have hu_cov : ∫ ω, u ω k * star (u ω m) ∂P = complexDiag lam k m := by
        have hmap : ∫ ω, u ω k * star (u ω m) ∂P =
            ∫ z : Fin M → ℂ, z k * star (z m) ∂diagComplexGaussian lam := by
          rw [← hu.map_eq, integral_map hu.aemeasurable (by fun_prop)]
        rw [hmap, diagComplexGaussian_def]
        simpa only [Pi.zero_apply, sub_zero] using
          TauCeti.Probability.integral_mul_conj_sub_properComplexGaussianMeasure 0
            (posSemidef_complexDiag_iff.mpr hlam) k m
      rw [hmul, hu_cov]
      by_cases hmk : m = k
      · subst hmk; simp only [↓reduceIte, complexDiag_apply_same]; congr 2; ext ω
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      · simp [hmk, complexDiag_apply_ne lam (Ne.symm hmk)]
    simp only [hdiag, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [hsum_km, Complex.re_sum]
  simp_rw [integral_complex_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, diagQuadForm_def]
  rw [integral_finsetSum _ fun k _ ↦
    (memLp_two_integrable_sq (memLp_eval_of_memLp hw k)).const_mul (lam k)]
  exact sum_congr rfl fun k _ ↦ by rw [integral_const_mul]

private lemma integrable_star_mul_div_vecNormSq {M : ℕ} (lam : Fin M → ℝ) (k m : Fin M) :
    Integrable (fun u : Fin M → ℂ ↦ (star (u k) * u m) / (vecNormSq u : ℂ))
      (diagComplexGaussian lam) := by
  refine Integrable.of_bound (by fun_prop : Measurable fun u : Fin M → ℂ ↦
    (star (u k) * u m) / (vecNormSq u : ℂ)).aestronglyMeasurable 1 (ae_of_all _ fun u ↦ ?_)
  rw [norm_div, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (vecNormSq_nonneg u)]
  by_cases hu : vecNormSq u = 0
  · simp [hu]
  · have hk : ‖u k‖ ^ 2 ≤ vecNormSq u := by
      rw [vecNormSq_def]; exact single_le_sum (fun j _ ↦ sq_nonneg ‖u j‖) (mem_univ k)
    have hm : ‖u m‖ ^ 2 ≤ vecNormSq u := by
      rw [vecNormSq_def]; exact single_le_sum (fun j _ ↦ sq_nonneg ‖u j‖) (mem_univ m)
    exact (div_le_one (lt_of_le_of_ne (vecNormSq_nonneg u) (Ne.symm hu))).mpr
      (by linarith [two_mul_le_add_sq ‖u k‖ ‖u m‖])

private lemma integral_star_mul_div_vecNormSq {M : ℕ} (lam : Fin M → ℝ) (k m : Fin M) :
    ∫ u, (star (u k) * u m) / (vecNormSq u : ℂ) ∂diagComplexGaussian lam =
      (((1 / 2 : ℝ) * momentA lam k m : ℝ) : ℂ) := by
  by_cases hkm : k = m
  · subst hkm
    have hA : momentAComplex lam k k = (momentA lam k k : ℂ) := by
      rw [momentAComplex_eq_map_ofReal, Matrix.map_apply]
    rw [momentAComplex_def, Matrix.of_apply] at hA
    calc ∫ u, (star (u k) * u k) / (vecNormSq u : ℂ) ∂diagComplexGaussian lam
        = (1 / 2 : ℂ) * (2 * ∫ u, (star (u k) * u k) / (vecNormSq u : ℂ)
            ∂diagComplexGaussian lam) := by ring
      _ = (((1 / 2 : ℝ) * momentA lam k k : ℝ) : ℂ) := by rw [hA]; push_cast; ring
  · have h0 : momentAComplex lam k m = 0 := momentAComplex_apply_of_ne lam hkm
    rw [momentAComplex_def, Matrix.of_apply, mul_eq_zero] at h0
    simpa [momentA_apply_of_ne lam hkm] using h0.resolve_left (by norm_num)

private lemma integrable_normSq_mul_star_mul_div_vecNormSq_sq {M : ℕ} (lam : Fin M → ℝ)
    (k m n : Fin M) :
    Integrable (fun u : Fin M → ℂ ↦
        ((‖u k‖ ^ 2 : ℂ) * (u m * star (u n))) / ((vecNormSq u : ℂ) ^ 2))
      (diagComplexGaussian lam) := by
  refine Integrable.of_bound (by fun_prop : Measurable fun u : Fin M → ℂ ↦
    ((‖u k‖ ^ 2 : ℂ) * (u m * star (u n))) / ((vecNormSq u : ℂ) ^ 2)).aestronglyMeasurable 1
    (ae_of_all _ fun u ↦ ?_)
  rw [norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (vecNormSq_nonneg u), norm_star]
  by_cases hu : vecNormSq u = 0
  · simp [hu]
  · have hpos : 0 < vecNormSq u := lt_of_le_of_ne (vecNormSq_nonneg u) (Ne.symm hu)
    have hk : ‖u k‖ ^ 2 ≤ vecNormSq u := by
      rw [vecNormSq_def]; exact single_le_sum (fun j _ ↦ sq_nonneg ‖u j‖) (mem_univ k)
    have hm : ‖u m‖ ^ 2 ≤ vecNormSq u := by
      rw [vecNormSq_def]; exact single_le_sum (fun j _ ↦ sq_nonneg ‖u j‖) (mem_univ m)
    have hn : ‖u n‖ ^ 2 ≤ vecNormSq u := by
      rw [vecNormSq_def]; exact single_le_sum (fun j _ ↦ sq_nonneg ‖u j‖) (mem_univ n)
    have hmn : ‖u m‖ * ‖u n‖ ≤ vecNormSq u := by linarith [two_mul_le_add_sq ‖u m‖ ‖u n‖]
    refine (div_le_one (sq_pos_of_pos hpos)).mpr ?_
    rw [sq, sq]
    exact mul_le_mul (by simpa only [sq] using hk) hmn
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (vecNormSq_nonneg u)

private lemma integral_normSq_mul_star_mul_div_vecNormSq_sq_of_ne {M : ℕ} (lam : Fin M → ℝ)
    (k : Fin M) {m n : Fin M} (hmn : m ≠ n) :
    ∫ u, ((‖u k‖ ^ 2 : ℂ) * (u m * star (u n))) / ((vecNormSq u : ℂ) ^ 2)
      ∂diagComplexGaussian lam = 0 := by
  let ε : Fin M → ℂ := fun j ↦ if j = m then (-1 : ℂ) else 1
  have hε : ∀ j, ‖ε j‖ = 1 := fun j ↦ by dsimp [ε]; split_ifs <;> simp
  set I := ∫ u, ((‖u k‖ ^ 2 : ℂ) * (u m * star (u n))) / ((vecNormSq u : ℂ) ^ 2)
    ∂diagComplexGaussian lam
  have hneg : I = -I := calc
    I = ∫ u, ((‖u k‖ ^ 2 : ℂ) * (u m * star (u n))) / ((vecNormSq u : ℂ) ^ 2)
          ∂(diagComplexGaussian lam).map (phaseFlip ε) := by
        rw [map_phaseFlip_diagComplexGaussian lam hε]
    _ = ∫ u, ((‖phaseFlip ε u k‖ ^ 2 : ℂ) * (phaseFlip ε u m * star (phaseFlip ε u n))) /
          ((vecNormSq (phaseFlip ε u) : ℂ) ^ 2) ∂diagComplexGaussian lam := by
        rw [integral_map (measurable_phaseFlip ε).aemeasurable
          (by rw [map_phaseFlip_diagComplexGaussian lam hε]
              exact (by fun_prop : Measurable fun u : Fin M → ℂ ↦
                ((‖u k‖ ^ 2 : ℂ) * (u m * star (u n))) /
                  ((vecNormSq u : ℂ) ^ 2)).aestronglyMeasurable)]
    _ = ∫ u, -(((‖u k‖ ^ 2 : ℂ) * (u m * star (u n))) / ((vecNormSq u : ℂ) ^ 2))
          ∂diagComplexGaussian lam := by
        refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        dsimp only
        rw [vecNormSq_phaseFlip hε, show ‖phaseFlip ε u k‖ = ‖u k‖ by
          rw [phaseFlip_apply, norm_mul, hε k, one_mul]]
        simp only [phaseFlip_apply, ε, ↓reduceIte, hmn.symm, one_mul]; ring
    _ = -I := integral_neg _
  exact CharZero.eq_neg_self_iff.mp hneg

private lemma integral_normSq_mul_star_mul_div_vecNormSq_sq_self {M : ℕ} (lam : Fin M → ℝ)
    (k m : Fin M) :
    ∫ u, ((‖u k‖ ^ 2 : ℂ) * (u m * star (u m))) / ((vecNormSq u : ℂ) ^ 2)
      ∂diagComplexGaussian lam = (momentB lam k m : ℂ) := by
  rw [show (fun u : Fin M → ℂ ↦
      ((‖u k‖ ^ 2 : ℂ) * (u m * star (u m))) / ((vecNormSq u : ℂ) ^ 2)) =
      fun u ↦ (((‖u k‖ ^ 2 * ‖u m‖ ^ 2) / (vecNormSq u) ^ 2 : ℝ) : ℂ) from funext fun u ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_pow],
    integral_complex_ofReal, momentB_def, Matrix.of_apply]

/-- Symmetry of the fourth-order normalized moment matrix `momentB`. -/
theorem isSymm_momentB {M : ℕ} (lam : Fin M → ℝ) : (momentB lam).IsSymm := by
  ext k m; simp only [Matrix.transpose_apply, momentB_def, Matrix.of_apply, mul_comm]

private lemma normSq_sub_eq (a b : ℂ) :
    ‖a - b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * (a * star b).re := by
  have h1 : ‖a - b‖ ^ 2 = ((a - b) * star (a - b)).re := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have h2 : (a - b) * star (a - b) = a * star a + b * star b - a * star b - b * star a := by
    rw [star_sub]; ring
  have h3 : (b * star a).re = (a * star b).re := by
    have hs := Complex.conj_re (a * star b)
    simp only [Complex.star_def, map_mul, starRingEnd_self_apply] at hs
    simpa only [Complex.star_def, mul_comm] using hs
  rw [h1, h2]
  simp only [Complex.sub_re, Complex.add_re, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [show (b * (starRingEnd ℂ) a).re = (a * (starRingEnd ℂ) b).re from h3]; ring

private lemma normSq_add_eq (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * star b).re := by
  calc ‖a + b‖ ^ 2 = ‖a - (-b)‖ ^ 2 := by rw [sub_neg_eq_add]
    _ = ‖a‖ ^ 2 + ‖-b‖ ^ 2 - 2 * (a * star (-b)).re := normSq_sub_eq a (-b)
    _ = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * star b).re := by simp [star_neg]; ring

private lemma integral_mul_star_re_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℂ} (hXY : IndepFun X Y P) (hX : Integrable X P) (hY : Integrable Y P)
    (hY0 : ∫ ω, Y ω ∂P = 0) :
    Integrable (fun ω ↦ (X ω * star (Y ω)).re) P ∧ ∫ ω, (X ω * star (Y ω)).re ∂P = 0 := by
  have hXYs : IndepFun X (fun ω ↦ star (Y ω)) P :=
    hXY.comp measurable_id Complex.conjCLE.continuous.measurable
  have hYs : Integrable (fun ω ↦ star (Y ω)) P := Complex.conjCLE.integrable_comp_iff.mpr hY
  have hc_int : Integrable (fun ω ↦ X ω * star (Y ω)) P := hXYs.integrable_mul hX hYs
  refine ⟨by simpa only [RCLike.re_eq_complex_re] using hc_int.re, ?_⟩
  have hY0s : ∫ ω, star (Y ω) ∂P = 0 := by
    rw [show (fun ω ↦ star (Y ω)) = fun ω ↦ Complex.conjCLE (Y ω) from rfl,
      Complex.conjCLE.integral_comp_comm (μ := P) Y, hY0, map_zero]
  have hmul :=
    hXYs.integral_fun_mul_eq_mul_integral hX.aestronglyMeasurable hYs.aestronglyMeasurable
  change ∫ ω, X ω * star (Y ω) ∂P = (∫ ω, X ω ∂P) * ∫ ω, star (Y ω) ∂P at hmul
  have hre : ∫ ω, (X ω * star (Y ω)).re ∂P = (∫ ω, X ω * star (Y ω) ∂P).re := by
    simpa only [RCLike.re_eq_complex_re] using integral_re hc_int
  rw [hre, hmul, hY0s, mul_zero, Complex.zero_re]

private lemma integrable_re_c {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℂ}
    (hf : Integrable f P) : Integrable (fun ω ↦ (f ω).re) P := by
  simpa only [RCLike.re_eq_complex_re] using hf.re

private lemma integral_map_diagGaussian {M : ℕ} {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [NormedAddCommGroup β] [NormedSpace ℝ β]
    [SecondCountableTopology β] [BorelSpace β] {lam : Fin M → ℝ} {u : Ω → Fin M → ℂ}
    (hu : HasLaw u (diagComplexGaussian lam) P) (f : (Fin M → ℂ) → β) (hf : Measurable f) :
    ∫ ω, f (u ω) ∂P = ∫ z, f z ∂diagComplexGaussian lam := by
  rw [← hu.map_eq, integral_map hu.aemeasurable hf.aestronglyMeasurable]

private lemma integrable_map_diagGaussian {M : ℕ} {Ω β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] {P : Measure Ω} [NormedAddCommGroup β] [SecondCountableTopology β]
    [BorelSpace β] {lam : Fin M → ℝ} {u : Ω → Fin M → ℂ}
    (hu : HasLaw u (diagComplexGaussian lam) P) {f : (Fin M → ℂ) → β} (hf : Measurable f)
    (h : Integrable f (diagComplexGaussian lam)) :
    Integrable (fun ω ↦ f (u ω)) P := by
  rw [← hu.map_eq] at h
  exact (integrable_map_measure hf.aestronglyMeasurable hu.aemeasurable).mp h

private lemma memLp_two_nlmsProj {M : ℕ} (μ : ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {lam : Fin M → ℝ} {u w : Ω → Fin M → ℂ}
    (hu : HasLaw u (diagComplexGaussian lam) P) (hw : MemLp w 2 P) :
    MemLp (fun ω ↦ ((μ / vecNormSq (u ω) : ℝ) : ℂ) • ((u ω ⬝ᵥ w ω) • star (u ω))) 2 P := by
  refine memLp_two_pi_iff.mpr fun k ↦ ?_
  let f : (Fin M → ℂ) × (Fin M → ℂ) → ℂ := fun p ↦
    ((μ / vecNormSq p.1 : ℝ) : ℂ) * (p.1 ⬝ᵥ p.2) * star (p.1 k)
  have hae : AEStronglyMeasurable (fun ω ↦ f (u ω, w ω)) P :=
    ((by dsimp [f]; fun_prop : Measurable f).comp_aemeasurable
      (hu.aemeasurable.prodMk hw.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  have hsq : Integrable (fun ω ↦ ‖f (u ω, w ω)‖ ^ 2) P := by
    refine ((integrable_vecNormSq_of_memLp hw).const_mul (μ ^ 2)).mono' (hae.norm.pow 2)
      (ae_of_all _ fun ω ↦ ?_)
    dsimp only [f]
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, norm_mul, norm_star, Complex.norm_real,
      mul_pow, mul_pow]
    by_cases hu0 : vecNormSq (u ω) = 0
    · simp only [hu0, div_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_mul]
      exact mul_nonneg (sq_nonneg _) (vecNormSq_nonneg _)
    · have hpos : 0 < vecNormSq (u ω) := lt_of_le_of_ne (vecNormSq_nonneg _) (Ne.symm hu0)
      have hcs : ‖u ω ⬝ᵥ w ω‖ ^ 2 ≤ vecNormSq (u ω) * vecNormSq (w ω) := by
        have htri : ‖u ω ⬝ᵥ w ω‖ ≤ ∑ j : Fin M, ‖u ω j‖ * ‖w ω j‖ := by
          rw [dotProduct]
          calc ‖∑ j : Fin M, u ω j * w ω j‖ ≤ ∑ j : Fin M, ‖u ω j * w ω j‖ := norm_sum_le _ _
            _ = ∑ j : Fin M, ‖u ω j‖ * ‖w ω j‖ := sum_congr rfl fun j _ ↦ norm_mul _ _
        have hcs' := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M))
          (fun j ↦ ‖u ω j‖) (fun j ↦ ‖w ω j‖)
        simpa only [vecNormSq_def] using (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hcs'
      have huk : ‖u ω k‖ ^ 2 ≤ vecNormSq (u ω) := by
        rw [vecNormSq_def]; exact single_le_sum (fun j _ ↦ sq_nonneg ‖u ω j‖) (mem_univ k)
      rw [Real.norm_eq_abs, sq_abs, div_pow]
      calc (μ ^ 2 / vecNormSq (u ω) ^ 2) * ‖u ω ⬝ᵥ w ω‖ ^ 2 * ‖u ω k‖ ^ 2
          ≤ (μ ^ 2 / vecNormSq (u ω) ^ 2) * (vecNormSq (u ω) * vecNormSq (w ω)) *
              vecNormSq (u ω) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hcs (by positivity)) huk (sq_nonneg _)
              (mul_nonneg (by positivity) (mul_nonneg (vecNormSq_nonneg _) (vecNormSq_nonneg _)))
        _ = μ ^ 2 * vecNormSq (w ω) := by field_simp [hpos.ne']
  simpa only [f, Pi.smul_apply, smul_eq_mul, Pi.star_apply, mul_assoc] using
    (memLp_two_iff_integrable_sq_norm hae).mpr hsq

private lemma memLp_two_nlmsNoise {M : ℕ} (hM : 2 ≤ M) {lam : Fin M → ℝ}
    (hlam : ∀ k, 0 < lam k) (μ : ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {u : Ω → Fin M → ℂ} {v : Ω → ℂ}
    (hu : HasLaw u (diagComplexGaussian lam) P) (hv : MemLp v 2 P) (huv : IndepFun u v P) :
    MemLp (fun ω ↦ -(((μ / vecNormSq (u ω) : ℝ) : ℂ) • (v ω • star (u ω)))) 2 P := by
  refine memLp_two_pi_iff.mpr fun k ↦ ?_
  have hu_sq := integrable_map_diagGaussian hu (by fun_prop)
    (integrable_normSq_div_vecNormSq_sq hM hlam k)
  have hind_sq : IndepFun ((fun z : Fin M → ℂ ↦ ‖z k‖ ^ 2 / vecNormSq z ^ 2) ∘ u)
      ((fun x : ℂ ↦ ‖x‖ ^ 2) ∘ v) P := huv.comp (by fun_prop) (by fun_prop)
  let f : (Fin M → ℂ) × ℂ → ℂ := fun p ↦ -(((μ / vecNormSq p.1 : ℝ) : ℂ) * (p.2 * star (p.1 k)))
  have hae : AEStronglyMeasurable (fun ω ↦ f (u ω, v ω)) P :=
    ((by dsimp [f]; fun_prop : Measurable f).comp_aemeasurable
      (hu.aemeasurable.prodMk hv.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
  have hsq : Integrable (fun ω ↦ ‖f (u ω, v ω)‖ ^ 2) P := by
    rw [show (fun ω ↦ ‖f (u ω, v ω)‖ ^ 2) =
        fun ω ↦ μ ^ 2 * ((‖u ω k‖ ^ 2 / (vecNormSq (u ω)) ^ 2) * ‖v ω‖ ^ 2) from funext fun ω ↦ by
      dsimp only [f]
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, norm_star, Real.norm_eq_abs,
        mul_pow, mul_pow, sq_abs, div_pow]; ring]
    exact (hind_sq.integrable_mul hu_sq (memLp_two_integrable_sq hv)).const_mul (μ ^ 2)
  simpa only [f, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, mul_assoc] using
    (memLp_two_iff_integrable_sq_norm hae).mpr hsq

/-- Square-integrability preservation in a single stochastic NLMS update step. -/
theorem weighted_variance_step_memLp {M : ℕ} (hM : 2 ≤ M) {lam : Fin M → ℝ}
    (hlam : ∀ k, 0 < lam k) (μ : ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {wt u q : Ω → Fin M → ℂ} {v : Ω → ℂ}
    (hwt : MemLp wt 2 P) (hu : HasLaw u (diagComplexGaussian lam) P)
    (hv : MemLp v 2 P) (hq : MemLp q 2 P)
    (hu_indep : IndepFun u (fun ω ↦ (wt ω, v ω, q ω)) P) :
    MemLp (fun ω ↦ wt ω + q ω - ((μ / vecNormSq (u ω) : ℝ) : ℂ) •
      (((u ω ⬝ᵥ (wt ω + q ω)) + v ω) • star (u ω))) 2 P := by
  have hsplit : (fun ω ↦ wt ω + q ω - ((μ / vecNormSq (u ω) : ℝ) : ℂ) •
      (((u ω ⬝ᵥ (wt ω + q ω)) + v ω) • star (u ω))) =
      (fun ω ↦ (wt ω + q ω - ((μ / vecNormSq (u ω) : ℝ) : ℂ) •
        ((u ω ⬝ᵥ (wt ω + q ω)) • star (u ω))) +
        (-(((μ / vecNormSq (u ω) : ℝ) : ℂ) • (v ω • star (u ω))))) := by
    ext ω k; simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul,
      Pi.star_apply, add_mul]; ring
  rw [hsplit]
  have huv : IndepFun u v P := hu_indep.comp measurable_id (measurable_fst.comp measurable_snd)
  exact ((hwt.add hq).sub (memLp_two_nlmsProj μ hu (hwt.add hq))).add
    (memLp_two_nlmsNoise hM hlam μ hu hv huv)

private lemma integral_diagQuadForm_nlmsProj {M : ℕ} {lam : Fin M → ℝ} (μ : ℝ) {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {u w : Ω → Fin M → ℂ}
    (hu : HasLaw u (diagComplexGaussian lam) P) (hw : MemLp w 2 P)
    (huw : IndepFun u w P) (σ : Fin M → ℝ) :
    ∫ ω, diagQuadForm σ (w ω - ((μ / vecNormSq (u ω) : ℝ) : ℂ) •
        ((u ω ⬝ᵥ w ω) • star (u ω))) ∂P =
      ∫ ω, diagQuadForm (momentF lam μ *ᵥ σ) (w ω) ∂P := by
  let crossTerm : Fin M → Fin M → Ω → ℂ := fun k m ω ↦
    ((star (u ω k) * u ω m) / (vecNormSq (u ω) : ℂ)) * (star (w ω k) * w ω m)
  let quadTerm : Fin M → Fin M → Fin M → Ω → ℂ := fun k m n ω ↦
    (((‖u ω k‖ ^ 2 : ℂ) * (u ω m * star (u ω n))) / ((vecNormSq (u ω) : ℂ) ^ 2)) *
      (w ω m * star (w ω n))
  have hcross_u (k m : Fin M) := integrable_map_diagGaussian hu
    (by fun_prop : Measurable fun z : Fin M → ℂ ↦ (star (z k) * z m) / (vecNormSq z : ℂ))
    (integrable_star_mul_div_vecNormSq lam k m)
  have hquad_u (k m n : Fin M) := integrable_map_diagGaussian hu
    (by fun_prop : Measurable fun z : Fin M → ℂ ↦
      ((‖z k‖ ^ 2 : ℂ) * (z m * star (z n))) / ((vecNormSq z : ℂ) ^ 2))
    (integrable_normSq_mul_star_mul_div_vecNormSq_sq lam k m n)
  have hw_mul (m n : Fin M) : Integrable (fun ω ↦ w ω m * star (w ω n)) P :=
    (memLp_eval_of_memLp hw m).integrable_mul (memLp_eval_of_memLp hw n).star
  have hw_star (k m : Fin M) : Integrable (fun ω ↦ star (w ω k) * w ω m) P :=
    (memLp_eval_of_memLp hw k).star.integrable_mul (memLp_eval_of_memLp hw m)
  have hcross_int (k m : Fin M) : Integrable (crossTerm k m) P := by
    have hind : IndepFun ((fun z : Fin M → ℂ ↦ (star (z k) * z m) / (vecNormSq z : ℂ)) ∘ u)
        ((fun z : Fin M → ℂ ↦ star (z k) * z m) ∘ w) P := huw.comp (by fun_prop) (by fun_prop)
    exact hind.integrable_mul (hcross_u k m) (hw_star k m)
  have hquad_int (k m n : Fin M) : Integrable (quadTerm k m n) P := by
    have hind : IndepFun
        ((fun z : Fin M → ℂ ↦ ((‖z k‖ ^ 2 : ℂ) * (z m * star (z n))) /
          ((vecNormSq z : ℂ) ^ 2)) ∘ u)
        ((fun z : Fin M → ℂ ↦ z m * star (z n)) ∘ w) P := huw.comp (by fun_prop) (by fun_prop)
    exact hind.integrable_mul (hquad_u k m n) (hw_mul m n)
  have hpt (ω : Ω) : diagQuadForm σ (w ω - ((μ / vecNormSq (u ω) : ℝ) : ℂ) •
      ((u ω ⬝ᵥ w ω) • star (u ω))) =
      diagQuadForm σ (w ω) - 2 * μ * ∑ k : Fin M, σ k * (∑ m : Fin M, (crossTerm k m ω).re) +
        μ ^ 2 * ∑ k : Fin M, σ k * (∑ m : Fin M, ∑ n : Fin M, (quadTerm k m n ω).re) := by
    simp only [diagQuadForm_def]
    have hpt_k (k : Fin M) : ‖(w ω - ((μ / vecNormSq (u ω) : ℝ) : ℂ) •
        ((u ω ⬝ᵥ w ω) • star (u ω))) k‖ ^ 2 =
        ‖w ω k‖ ^ 2 - 2 * μ * ∑ m : Fin M, (crossTerm k m ω).re +
          μ ^ 2 * ∑ m : Fin M, ∑ n : Fin M, (quadTerm k m n ω).re := by
      have hk_eq : ‖w ω k - ((μ / vecNormSq (u ω) : ℝ) : ℂ) * (u ω ⬝ᵥ w ω) * star (u ω k)‖ ^ 2 =
          ‖w ω k‖ ^ 2 - 2 * μ * ∑ m : Fin M, (crossTerm k m ω).re +
            μ ^ 2 * ∑ m : Fin M, ∑ n : Fin M, (quadTerm k m n ω).re := by
        rw [normSq_sub_eq]
        have hmid : (w ω k * star (((μ / vecNormSq (u ω) : ℝ) : ℂ) *
            (u ω ⬝ᵥ w ω) * star (u ω k))).re = μ * ∑ m : Fin M, (crossTerm k m ω).re := by
          have hstar_eq : star (w ω k * star (((μ / vecNormSq (u ω) : ℝ) : ℂ) *
              (u ω ⬝ᵥ w ω) * star (u ω k))) = (μ : ℂ) * ∑ m : Fin M, crossTerm k m ω := by
            rw [star_mul, star_star]
            simp only [dotProduct, crossTerm, Complex.ofReal_div, mul_sum, sum_mul]
            exact sum_congr rfl fun m _ ↦ by ring
          rw [show (w ω k * star (((μ / vecNormSq (u ω) : ℝ) : ℂ) *
              (u ω ⬝ᵥ w ω) * star (u ω k))).re = ((μ : ℂ) * ∑ m : Fin M, crossTerm k m ω).re by
            rw [← hstar_eq]; exact (Complex.conj_re _).symm, Complex.re_ofReal_mul, Complex.re_sum]
        have hsq_term : ‖((μ / vecNormSq (u ω) : ℝ) : ℂ) * (u ω ⬝ᵥ w ω) * star (u ω k)‖ ^ 2 =
            μ ^ 2 * ∑ m : Fin M, ∑ n : Fin M, (quadTerm k m n ω).re := by
          have hnorm_c : ((‖((μ / vecNormSq (u ω) : ℝ) : ℂ) *
              (u ω ⬝ᵥ w ω) * star (u ω k)‖ ^ 2 : ℝ) : ℂ) =
              ((μ ^ 2 : ℝ) : ℂ) * ∑ m : Fin M, ∑ n : Fin M, quadTerm k m n ω := by
            have h1 : ((‖((μ / vecNormSq (u ω) : ℝ) : ℂ) *
                (u ω ⬝ᵥ w ω) * star (u ω k)‖ ^ 2 : ℝ) : ℂ) =
                (((μ / vecNormSq (u ω) : ℝ) : ℂ) * (u ω ⬝ᵥ w ω) * star (u ω k)) *
                  star (((μ / vecNormSq (u ω) : ℝ) : ℂ) * (u ω ⬝ᵥ w ω) * star (u ω k)) := by
              rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
            have hstar_rhs : star (((μ / vecNormSq (u ω) : ℝ) : ℂ) *
                (u ω ⬝ᵥ w ω) * star (u ω k)) =
                ((μ / vecNormSq (u ω) : ℝ) : ℂ) * star (u ω ⬝ᵥ w ω) * u ω k := by
              simp only [star_mul, star_star]
              simp only [Complex.star_def, Complex.conj_ofReal]; ring
            have hdot2 : (u ω ⬝ᵥ w ω) * star (u ω ⬝ᵥ w ω) =
                ∑ m : Fin M, ∑ n : Fin M, (u ω m * star (u ω n)) * (w ω m * star (w ω n)) := by
              simp only [dotProduct, star_sum, star_mul, sum_mul]
              exact sum_congr rfl fun m _ ↦ by rw [mul_sum]; exact sum_congr rfl fun n _ ↦ by ring
            have huk2 : star (u ω k) * u ω k = ((‖u ω k‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
            calc ((‖((μ / vecNormSq (u ω) : ℝ) : ℂ) * (u ω ⬝ᵥ w ω) * star (u ω k)‖ ^ 2 : ℝ) : ℂ)
                = (((μ / vecNormSq (u ω) : ℝ) : ℂ) ^ 2) * (star (u ω k) * u ω k) *
                    ((u ω ⬝ᵥ w ω) * star (u ω ⬝ᵥ w ω)) := by rw [h1, hstar_rhs]; ring
              _ = ((μ ^ 2 : ℝ) : ℂ) * ∑ m : Fin M, ∑ n : Fin M, quadTerm k m n ω := by
                  rw [huk2, hdot2, Complex.ofReal_div, Complex.ofReal_pow, mul_sum, mul_sum]
                  refine sum_congr rfl fun m _ ↦ ?_
                  rw [mul_sum, mul_sum]; refine sum_congr rfl fun n _ ↦ ?_
                  simp only [quadTerm, Complex.ofReal_pow]; ring
          have hre_c := congrArg Complex.re hnorm_c
          rw [Complex.ofReal_re, Complex.re_ofReal_mul] at hre_c
          rw [hre_c, Complex.re_sum]
          exact congrArg _ (sum_congr rfl fun m _ ↦ Complex.re_sum _ _)
        rw [hmid, hsq_term]; ring
      simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, mul_assoc] using hk_eq
    have hcross_sum : ∑ k : Fin M, σ k * (2 * μ * ∑ m, (crossTerm k m ω).re) =
        2 * μ * ∑ k : Fin M, σ k * ∑ m, (crossTerm k m ω).re := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    have hquad_sum : ∑ k : Fin M, σ k * (μ ^ 2 * ∑ m, ∑ n, (quadTerm k m n ω).re) =
        μ ^ 2 * ∑ k : Fin M, σ k * ∑ m, ∑ n, (quadTerm k m n ω).re := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
    simp only [hpt_k, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib, hcross_sum, hquad_sum]
  simp_rw [hpt]
  have hsum1 := integrable_diagQuadForm_of_memLp σ hw
  have hsum2 : Integrable
      (fun ω ↦ 2 * μ * ∑ k : Fin M, σ k * ∑ m : Fin M, (crossTerm k m ω).re) P :=
    (integrable_finsetSum _ fun k _ ↦
      (integrable_finsetSum _ fun m _ ↦ integrable_re_c (hcross_int k m)).const_mul
        (σ k)).const_mul _
  have hsum3 : Integrable (fun ω ↦ μ ^ 2 * ∑ k : Fin M, σ k *
      ∑ m : Fin M, ∑ n : Fin M, (quadTerm k m n ω).re) P :=
    (integrable_finsetSum _ fun k _ ↦ (integrable_finsetSum _ fun m _ ↦
      integrable_finsetSum _ fun n _ ↦ integrable_re_c (hquad_int k m n)).const_mul
        (σ k)).const_mul _
  rw [integral_add (f := fun ω ↦ diagQuadForm σ (w ω) - 2 * μ * ∑ k : Fin M, σ k *
      ∑ m : Fin M, (crossTerm k m ω).re) (hsum1.sub hsum2) hsum3,
    integral_sub (f := fun ω ↦ diagQuadForm σ (w ω)) hsum1 hsum2,
    integral_const_mul, integral_const_mul]
  have hcross_eval : ∫ ω, ∑ k : Fin M, σ k * ∑ m : Fin M, (crossTerm k m ω).re ∂P =
      (1 / 2 : ℝ) * ∫ ω, diagQuadForm (momentA lam *ᵥ σ) (w ω) ∂P := by
    rw [integral_finsetSum _ fun k _ ↦
      (integrable_finsetSum _ fun m _ ↦ integrable_re_c (hcross_int k m)).const_mul (σ k)]
    have hterm_k (k : Fin M) : ∫ ω, σ k * ∑ m : Fin M, (crossTerm k m ω).re ∂P =
        σ k * ((1 / 2 : ℝ) * momentA lam k k * ∫ ω, ‖w ω k‖ ^ 2 ∂P) := by
      rw [integral_const_mul, integral_finsetSum _ fun m _ ↦ integrable_re_c (hcross_int k m)]
      congr 1
      have hkm_eval (m : Fin M) : ∫ ω, (crossTerm k m ω).re ∂P =
          if m = k then (1 / 2 : ℝ) * momentA lam k k * ∫ ω, ‖w ω k‖ ^ 2 ∂P else 0 := by
        have hind : IndepFun ((fun z : Fin M → ℂ ↦ (star (z k) * z m) / (vecNormSq z : ℂ)) ∘ u)
            ((fun z : Fin M → ℂ ↦ star (z k) * z m) ∘ w) P := huw.comp (by fun_prop) (by fun_prop)
        have hmul := hind.integral_fun_mul_eq_mul_integral
          (hcross_u k m).aestronglyMeasurable (hw_star k m).aestronglyMeasurable
        change ∫ ω, crossTerm k m ω ∂P =
            (∫ ω, (star (u ω k) * u ω m) / (vecNormSq (u ω) : ℂ) ∂P) *
              (∫ ω, star (w ω k) * w ω m ∂P) at hmul
        have hu_int : ∫ ω, (star (u ω k) * u ω m) / (vecNormSq (u ω) : ℂ) ∂P =
            (((1 / 2 : ℝ) * momentA lam k m : ℝ) : ℂ) := by
          rw [integral_map_diagGaussian hu
              (fun z : Fin M → ℂ ↦ (star (z k) * z m) / (vecNormSq z : ℂ)) (by fun_prop),
            integral_star_mul_div_vecNormSq]
        have hre_c : ∫ ω, (crossTerm k m ω).re ∂P = (∫ ω, crossTerm k m ω ∂P).re := by
          simpa only [RCLike.re_eq_complex_re] using integral_re (hcross_int k m)
        rw [hre_c, hmul, hu_int, Complex.re_ofReal_mul]
        by_cases hmk : m = k
        · rcases hmk with rfl; simp only [↓reduceIte]
          rw [show (fun ω ↦ star (w ω m) * w ω m) = fun ω ↦ ((‖w ω m‖ ^ 2 : ℝ) : ℂ) from
            funext fun ω ↦ by rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow],
            integral_complex_ofReal, Complex.ofReal_re]
        · simp [hmk, momentA_apply_of_ne lam (Ne.symm hmk)]
      simp only [hkm_eval, sum_ite_eq', mem_univ, ↓reduceIte]
    simp_rw [hterm_k]
    have hdiagA (k : Fin M) : (momentA lam *ᵥ σ) k = momentA lam k k * σ k := by
      rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single k
        (fun m _ hmk ↦ by rw [momentA_apply_of_ne lam hmk.symm, zero_mul])
        (fun hk ↦ absurd (mem_univ k) hk)]
    rw [show (1 / 2 : ℝ) * ∫ ω, diagQuadForm (momentA lam *ᵥ σ) (w ω) ∂P =
        ∑ k : Fin M, σ k * ((1 / 2 : ℝ) * momentA lam k k * ∫ ω, ‖w ω k‖ ^ 2 ∂P) by
      simp_rw [diagQuadForm_def, hdiagA]
      rw [integral_finsetSum _ fun k _ ↦
        (memLp_two_integrable_sq (memLp_eval_of_memLp hw k)).const_mul _, mul_sum]
      exact sum_congr rfl fun k _ ↦ by rw [integral_const_mul]; ring]
  have hquad_eval : ∫ ω, ∑ k : Fin M, σ k * ∑ m : Fin M, ∑ n : Fin M, (quadTerm k m n ω).re ∂P =
      ∫ ω, diagQuadForm (momentB lam *ᵥ σ) (w ω) ∂P := by
    rw [integral_finsetSum _ fun k _ ↦ (integrable_finsetSum _ fun m _ ↦
      integrable_finsetSum _ fun n _ ↦ integrable_re_c (hquad_int k m n)).const_mul (σ k)]
    have hterm_k (k : Fin M) : ∫ ω, σ k * ∑ m : Fin M, ∑ n : Fin M, (quadTerm k m n ω).re ∂P =
        σ k * ∑ m : Fin M, momentB lam k m * ∫ ω, ‖w ω m‖ ^ 2 ∂P := by
      rw [integral_const_mul, integral_finsetSum _ fun m _ ↦
        integrable_finsetSum _ fun n _ ↦ integrable_re_c (hquad_int k m n)]
      congr 1; refine sum_congr rfl fun m _ ↦ ?_
      rw [integral_finsetSum _ fun n _ ↦ integrable_re_c (hquad_int k m n)]
      have hmn_eval (n : Fin M) : ∫ ω, (quadTerm k m n ω).re ∂P =
          if n = m then momentB lam k m * ∫ ω, ‖w ω m‖ ^ 2 ∂P else 0 := by
        have hind : IndepFun
            ((fun z : Fin M → ℂ ↦
              ((‖z k‖ ^ 2 : ℂ) * (z m * star (z n))) / ((vecNormSq z : ℂ) ^ 2)) ∘ u)
            ((fun z : Fin M → ℂ ↦ z m * star (z n)) ∘ w) P := huw.comp (by fun_prop) (by fun_prop)
        have hmul := hind.integral_fun_mul_eq_mul_integral
          (hquad_u k m n).aestronglyMeasurable (hw_mul m n).aestronglyMeasurable
        change ∫ ω, quadTerm k m n ω ∂P =
            (∫ ω, ((‖u ω k‖ ^ 2 : ℂ) * (u ω m * star (u ω n))) / ((vecNormSq (u ω) : ℂ) ^ 2) ∂P) *
              (∫ ω, w ω m * star (w ω n) ∂P) at hmul
        have hre_c : ∫ ω, (quadTerm k m n ω).re ∂P = (∫ ω, quadTerm k m n ω ∂P).re := by
          simpa only [RCLike.re_eq_complex_re] using integral_re (hquad_int k m n)
        rw [hre_c, hmul]
        by_cases hnm : n = m
        · rcases hnm with rfl; simp only [↓reduceIte]
          rw [integral_map_diagGaussian hu
              (fun z : Fin M → ℂ ↦
                ((‖z k‖ ^ 2 : ℂ) * (z n * star (z n))) / ((vecNormSq z : ℂ) ^ 2)) (by fun_prop),
            integral_normSq_mul_star_mul_div_vecNormSq_sq_self,
            show (fun ω ↦ w ω n * star (w ω n)) = fun ω ↦ ((‖w ω n‖ ^ 2 : ℝ) : ℂ) from
              funext fun ω ↦ by rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
                Complex.ofReal_pow],
            Complex.re_ofReal_mul, integral_complex_ofReal, Complex.ofReal_re]
        · simp only [hnm, ↓reduceIte]
          rw [integral_map_diagGaussian hu
              (fun z : Fin M → ℂ ↦
                ((‖z k‖ ^ 2 : ℂ) * (z m * star (z n))) / ((vecNormSq z : ℂ) ^ 2)) (by fun_prop),
            integral_normSq_mul_star_mul_div_vecNormSq_sq_of_ne lam k (Ne.symm hnm),
            zero_mul, Complex.zero_re]
      simp only [hmn_eval, sum_ite_eq', mem_univ, ↓reduceIte]
    simp_rw [hterm_k]
    have hsym : ∑ k : Fin M, σ k * ∑ m : Fin M, momentB lam k m * ∫ ω, ‖w ω m‖ ^ 2 ∂P =
        ∑ m : Fin M, (momentB lam *ᵥ σ) m * ∫ ω, ‖w ω m‖ ^ 2 ∂P := by
      simp_rw [mul_sum]; rw [sum_comm]; refine sum_congr rfl fun m _ ↦ ?_
      rw [Matrix.mulVec, dotProduct, sum_mul]; refine sum_congr rfl fun k _ ↦ ?_
      have hkm : momentB lam k m = momentB lam m k := by
        simpa [Matrix.transpose_apply] using (isSymm_momentB lam).apply m k
      rw [hkm]; ring
    rw [hsym]; symm; simp_rw [diagQuadForm_def]
    rw [integral_finsetSum _ fun m _ ↦
      (memLp_two_integrable_sq (memLp_eval_of_memLp hw m)).const_mul ((momentB lam *ᵥ σ) m)]
    exact sum_congr rfl fun m _ ↦ by rw [integral_const_mul]
  rw [hcross_eval, hquad_eval]
  have hF (ω : Ω) : diagQuadForm (momentF lam μ *ᵥ σ) (w ω) =
      diagQuadForm σ (w ω) - μ * diagQuadForm (momentA lam *ᵥ σ) (w ω) +
        μ ^ 2 * diagQuadForm (momentB lam *ᵥ σ) (w ω) := by
    rw [momentF_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, diagQuadForm_add, diagQuadForm_sub,
      diagQuadForm_smul_left, diagQuadForm_smul_left]
  simp_rw [hF]
  have hi1 := integrable_diagQuadForm_of_memLp σ hw
  have hi2 := (integrable_diagQuadForm_of_memLp (momentA lam *ᵥ σ) hw).const_mul μ
  have hi3 := (integrable_diagQuadForm_of_memLp (momentB lam *ᵥ σ) hw).const_mul (μ ^ 2)
  rw [integral_add (f := fun ω ↦ diagQuadForm σ (w ω) - μ * diagQuadForm (momentA lam *ᵥ σ) (w ω))
      (hi1.sub hi2) hi3,
    integral_sub (f := fun ω ↦ diagQuadForm σ (w ω)) hi1 hi2, integral_const_mul,
    integral_const_mul]; ring

/-- Exact one-step weighted variance relation for the NLMS weight error vector under
$\mathcal{CN}(0, \Lambda)$ regressors (`2 ≤ M`). -/
theorem weighted_variance_step {M : ℕ} (hM : 2 ≤ M) {lam : Fin M → ℝ}
    (hlam : ∀ k, 0 < lam k) (μ σv : ℝ) {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {wt u q : Ω → Fin M → ℂ} {v : Ω → ℂ}
    (hwt : MemLp wt 2 P) (hu : HasLaw u (diagComplexGaussian lam) P)
    (hv : MemLp v 2 P) (hv_mean : ∫ ω, v ω ∂P = 0) (hv_var : ∫ ω, ‖v ω‖ ^ 2 ∂P = σv ^ 2)
    (hq : MemLp q 2 P) (hq_mean : ∀ k, ∫ ω, q ω k ∂P = 0)
    (hu_indep : IndepFun u (fun ω ↦ (wt ω, v ω, q ω)) P)
    (hv_indep : IndepFun v (fun ω ↦ (wt ω, q ω)) P)
    (hwtq_indep : IndepFun wt q P) :
    let wtNext : Ω → Fin M → ℂ := fun ω ↦
      wt ω + q ω - ((μ / vecNormSq (u ω) : ℝ) : ℂ) •
        (((u ω ⬝ᵥ (wt ω + q ω)) + v ω) • star (u ω))
    (∀ k, Integrable (fun ω ↦ ‖wtNext ω k‖ ^ 2) P) ∧
      ∀ σ : Fin M → ℝ,
        ∫ ω, diagQuadForm σ (wtNext ω) ∂P =
          (∫ ω, diagQuadForm (momentF lam μ *ᵥ σ) (wt ω) ∂P) +
            μ ^ 2 * σv ^ 2 *
              (∫ u₀, diagQuadForm σ u₀ / (vecNormSq u₀) ^ 2 ∂diagComplexGaussian lam) +
            ∫ ω, diagQuadForm (momentF lam μ *ᵥ σ) (q ω) ∂P := by
  intro wtNext
  refine ⟨fun k ↦ memLp_two_integrable_sq
    (memLp_eval_of_memLp (weighted_variance_step_memLp hM hlam μ hwt hu hv hq hu_indep) k),
    fun σ ↦ ?_⟩
  let w : Ω → Fin M → ℂ := fun ω ↦ wt ω + q ω
  have hw : MemLp w 2 P := hwt.add hq
  let T1 : Ω → Fin M → ℂ := fun ω ↦
    w ω - ((μ / vecNormSq (u ω) : ℝ) : ℂ) • ((u ω ⬝ᵥ w ω) • star (u ω))
  let T2 : Ω → Fin M → ℂ := fun ω ↦ -(((μ / vecNormSq (u ω) : ℝ) : ℂ) • (v ω • star (u ω)))
  have hsplit : wtNext = fun ω ↦ T1 ω + T2 ω := by
    ext ω k; simp only [wtNext, T1, T2, w, Pi.sub_apply, Pi.add_apply, Pi.neg_apply,
      Pi.smul_apply, smul_eq_mul, Pi.star_apply, add_mul]; ring
  have hT1 : MemLp T1 2 P := hw.sub (memLp_two_nlmsProj μ hu hw)
  have huv : IndepFun u v P := hu_indep.comp measurable_id (measurable_fst.comp measurable_snd)
  have hT2 : MemLp T2 2 P := memLp_two_nlmsNoise hM hlam μ hu hv huv
  have hu_swap : IndepFun (fun ω ↦ (u ω, (wt ω, q ω))) v P :=
    indepFun_swap_of_indepFun_prod hu.aemeasurable hv.aestronglyMeasurable.aemeasurable
      (hwt.aestronglyMeasurable.aemeasurable.prodMk hq.aestronglyMeasurable.aemeasurable)
      (hu_indep.comp measurable_id (Measurable.prodMk (measurable_fst.comp measurable_snd)
        (Measurable.prodMk measurable_fst (measurable_snd.comp measurable_snd)))) hv_indep
  have hcross_pair (k : Fin M) : Integrable (fun ω ↦ (T1 ω k * star (T2 ω k)).re) P ∧
      ∫ ω, (T1 ω k * star (T2 ω k)).re ∂P = 0 := by
    let cfun : (Fin M → ℂ) → ℂ := fun z ↦ -((μ / vecNormSq z : ℝ) : ℂ) * z k
    let g : Ω → ℂ := fun ω ↦ T1 ω k * cfun (u ω)
    have hcoeff_l2 : MemLp (fun ω ↦ cfun (u ω)) 2 P := by
      have hu_sq := integrable_map_diagGaussian hu
        (by fun_prop : Measurable fun z : Fin M → ℂ ↦ ‖z k‖ ^ 2 / vecNormSq z ^ 2)
        (integrable_normSq_div_vecNormSq_sq hM hlam k)
      refine (memLp_two_iff_integrable_sq_norm
        ((by dsimp [cfun]; fun_prop : Measurable cfun).comp_aemeasurable
          hu.aemeasurable).aestronglyMeasurable).mpr ?_
      rw [show (fun ω ↦ ‖(cfun ∘ u) ω‖ ^ 2) = fun ω ↦ μ ^ 2 * (‖u ω k‖ ^ 2 / (vecNormSq (u ω)) ^ 2)
        from funext fun ω ↦ by
          dsimp [cfun]; rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow,
            sq_abs, div_pow]; ring]
      exact hu_sq.const_mul (μ ^ 2)
    have hg_indep : IndepFun g v P := by
      let φ : (Fin M → ℂ) × (Fin M → ℂ) × (Fin M → ℂ) → ℂ := fun p ↦
        ((p.2.1 + p.2.2) k - ((μ / vecNormSq p.1 : ℝ) : ℂ) *
          (p.1 ⬝ᵥ (p.2.1 + p.2.2)) * star (p.1 k)) * cfun p.1
      rw [show g = φ ∘ fun ω ↦ (u ω, (wt ω, q ω)) from funext fun ω ↦ by
        dsimp only [Function.comp_def, φ, g, T1, w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul, Pi.star_apply]
        ring]
      exact hu_swap.comp (by dsimp [φ, cfun]; fun_prop) measurable_id
    rw [show (fun ω ↦ (T1 ω k * star (T2 ω k)).re) = fun ω ↦ (g ω * star (v ω)).re from
      funext fun ω ↦ congrArg Complex.re (by
        simp only [T2, g, cfun, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, star_neg,
          star_mul, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]; ring)]
    exact integral_mul_star_re_eq_zero hg_indep
      ((memLp_eval_of_memLp hT1 k).integrable_mul hcoeff_l2) (hv.integrable one_le_two) hv_mean
  have hstep1 : ∫ ω, diagQuadForm σ (wtNext ω) ∂P =
      (∫ ω, diagQuadForm σ (T1 ω) ∂P) + ∫ ω, diagQuadForm σ (T2 ω) ∂P := by
    rw [show (fun ω ↦ diagQuadForm σ (wtNext ω)) = fun ω ↦
        diagQuadForm σ (T1 ω) + diagQuadForm σ (T2 ω) +
          ∑ k : Fin M, (2 * σ k) * (T1 ω k * star (T2 ω k)).re from funext fun ω ↦ by
      rw [hsplit]; simp only [diagQuadForm_def, Pi.add_apply, normSq_add_eq, mul_add,
        sum_add_distrib]; ring_nf]
    have h1 := integrable_diagQuadForm_of_memLp σ hT1
    have h2 := integrable_diagQuadForm_of_memLp σ hT2
    have h3 : Integrable (fun ω ↦ ∑ k : Fin M, (2 * σ k) * (T1 ω k * star (T2 ω k)).re) P :=
      integrable_finsetSum _ fun k _ ↦ (hcross_pair k).1.const_mul (2 * σ k)
    rw [integral_add (f := fun ω ↦ diagQuadForm σ (T1 ω) + diagQuadForm σ (T2 ω)) (h1.add h2) h3,
      integral_add (f := fun ω ↦ diagQuadForm σ (T1 ω)) h1 h2,
      integral_finsetSum _ fun k _ ↦ (hcross_pair k).1.const_mul (2 * σ k),
      sum_eq_zero fun k _ ↦ by rw [integral_const_mul, (hcross_pair k).2, mul_zero], add_zero]
  have hT2_val : ∫ ω, diagQuadForm σ (T2 ω) ∂P =
      μ ^ 2 * σv ^ 2 *
        ∫ u₀, diagQuadForm σ u₀ / (vecNormSq u₀) ^ 2 ∂diagComplexGaussian lam := by
    have hint_u (k : Fin M) := integrable_map_diagGaussian hu
      (by fun_prop : Measurable fun z : Fin M → ℂ ↦ ‖z k‖ ^ 2 / vecNormSq z ^ 2)
      (integrable_normSq_div_vecNormSq_sq hM hlam k)
    have hind_uv (k : Fin M) : IndepFun ((fun z : Fin M → ℂ ↦ ‖z k‖ ^ 2 / vecNormSq z ^ 2) ∘ u)
        ((fun x : ℂ ↦ ‖x‖ ^ 2) ∘ v) P := huv.comp (by fun_prop) (by fun_prop)
    rw [show (fun ω ↦ diagQuadForm σ (T2 ω)) = fun ω ↦
        ∑ k : Fin M, (μ ^ 2 * σ k) * ((‖u ω k‖ ^ 2 / (vecNormSq (u ω)) ^ 2) * ‖v ω‖ ^ 2) from
      funext fun ω ↦ by
        simp only [diagQuadForm_def]; refine sum_congr rfl fun k _ ↦ ?_
        simp only [T2, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, norm_neg, norm_mul,
          Complex.norm_real, norm_star, Real.norm_eq_abs, mul_pow, sq_abs, div_pow]; ring]
    have hint_prod (k : Fin M) : Integrable (fun ω ↦
        (μ ^ 2 * σ k) * ((‖u ω k‖ ^ 2 / (vecNormSq (u ω)) ^ 2) * ‖v ω‖ ^ 2)) P :=
      ((hind_uv k).integrable_mul (hint_u k) (memLp_two_integrable_sq hv)).const_mul _
    rw [integral_finsetSum _ fun k _ ↦ hint_prod k]
    have hterm (k : Fin M) : ∫ ω, (μ ^ 2 * σ k) *
        ((‖u ω k‖ ^ 2 / (vecNormSq (u ω)) ^ 2) * ‖v ω‖ ^ 2) ∂P =
        μ ^ 2 * σv ^ 2 * (momentC lam k k * σ k) := by
      rw [integral_const_mul]
      have hmul := (hind_uv k).integral_fun_mul_eq_mul_integral
        (hint_u k).aestronglyMeasurable (memLp_two_integrable_sq hv).aestronglyMeasurable
      change ∫ ω, (‖u ω k‖ ^ 2 / (vecNormSq (u ω)) ^ 2) * ‖v ω‖ ^ 2 ∂P =
          (∫ ω, ‖u ω k‖ ^ 2 / (vecNormSq (u ω)) ^ 2 ∂P) * ∫ ω, ‖v ω‖ ^ 2 ∂P at hmul
      rw [hmul, integral_map_diagGaussian hu
          (fun z : Fin M → ℂ ↦ ‖z k‖ ^ 2 / vecNormSq z ^ 2) (by fun_prop),
        momentC_diag_eq, hv_var]; ring
    simp_rw [hterm, ← mul_sum, ← integral_diagQuadForm_div_vecNormSq_sq_eq_sum hM hlam σ]
  have huw_indep : IndepFun u w P :=
    hu_indep.comp measurable_id
      (by fun_prop : Measurable fun p : (Fin M → ℂ) × ℂ × (Fin M → ℂ) ↦ p.1 + p.2.2)
  have hwq_split : ∫ ω, diagQuadForm (momentF lam μ *ᵥ σ) (w ω) ∂P =
      (∫ ω, diagQuadForm (momentF lam μ *ᵥ σ) (wt ω) ∂P) +
        ∫ ω, diagQuadForm (momentF lam μ *ᵥ σ) (q ω) ∂P := by
    let τ : Fin M → ℝ := momentF lam μ *ᵥ σ
    rw [show (fun ω ↦ diagQuadForm (momentF lam μ *ᵥ σ) (w ω)) = fun ω ↦
        diagQuadForm τ (wt ω) + diagQuadForm τ (q ω) +
          ∑ k : Fin M, (2 * τ k) * (wt ω k * star (q ω k)).re from funext fun ω ↦ by
      dsimp only [τ]
      simp only [diagQuadForm_def, w, Pi.add_apply, normSq_add_eq, mul_add, sum_add_distrib]
      ring_nf]
    have h1 := integrable_diagQuadForm_of_memLp τ hwt
    have h2 := integrable_diagQuadForm_of_memLp τ hq
    have hpair (k : Fin M) : Integrable (fun ω ↦ (wt ω k * star (q ω k)).re) P ∧
        ∫ ω, (wt ω k * star (q ω k)).re ∂P = 0 :=
      integral_mul_star_re_eq_zero
        (hwtq_indep.comp (measurable_pi_apply k) (measurable_pi_apply k) :
          IndepFun (fun ω ↦ wt ω k) (fun ω ↦ q ω k) P)
        ((memLp_eval_of_memLp hwt k).integrable one_le_two)
        ((memLp_eval_of_memLp hq k).integrable one_le_two) (hq_mean k)
    have h3 : Integrable (fun ω ↦ ∑ k : Fin M, (2 * τ k) * (wt ω k * star (q ω k)).re) P :=
      integrable_finsetSum _ fun k _ ↦ (hpair k).1.const_mul (2 * τ k)
    rw [integral_add (f := fun ω ↦ diagQuadForm τ (wt ω) + diagQuadForm τ (q ω)) (h1.add h2) h3,
      integral_add (f := fun ω ↦ diagQuadForm τ (wt ω)) h1 h2,
      integral_finsetSum _ fun k _ ↦ (hpair k).1.const_mul (2 * τ k),
      sum_eq_zero fun k _ ↦ by rw [integral_const_mul, (hpair k).2, mul_zero], add_zero]
  rw [hstep1, integral_diagQuadForm_nlmsProj μ hu hw huw_indep σ, hT2_val, hwq_split]; ring

end Papers.arxiv_2108_03721

end
