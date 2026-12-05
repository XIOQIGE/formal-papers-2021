module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung-Yeal Ha, Dohyun Kim, Hansol Park, "An
   algebraic approach for the weak coupling of multiple Lohe tensor models", arXiv:2112.14272
   (v1), https://arxiv.org/abs/2112.14272. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_14272.LoheTensorModel
public import TauCeti.LinearAlgebra.Matrix.Pauli
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Low-Rank Reductions of the Lohe Tensor Model and `U(2)` Pauli Parametrization

This module formalizes the low-rank reductions from Seung-Yeal Ha, Dohyun Kim, and Hansol Park,
*An algebraic approach for the weak coupling of multiple Lohe tensor models* (`arXiv:2112.14272v1`):

- **Lohe Hermitian sphere model** (`\eqref{C-5}`, lines 484–499): `loheHermitianSphereRHS`,
  `IsLoheHermitianSphereSol`, `IsLoheHermitianSphereSol.norm_eq_one`, and
  `isLoheHermitianSphereSol_iff_isLoheTensorSol` (`size = [d]`).
- **Kuramoto model** (`\eqref{C-3}`, lines 505–519): `kuramotoRHS`, `IsKuramotoSol`, and
  `IsKuramotoSol.to_isLoheTensorSol` (`size = []`, `coupling = fun _ ↦ κ / 2`).
- **Swarm sphere model** (`\eqref{C-6}`, lines 523–542): `swarmSphereRHS`, `IsSwarmSphereSol`,
  `isSwarmSphereSol_iff_isLoheTensorSol`, `isSwarmSphereSol_of_isLoheTensorSol` (via
  `IsLoheTensorSol.isRealTensor`), and `swarmSphereCharSymbol_ne_of_ne`.
- **Generalized Lohe matrix and Lohe matrix models** (`\eqref{C-7-1}`, `\eqref{C-7}`,
  `\eqref{C-8}`, lines 593–649): `rankTwoEquiv_loheTensorRHS`, `IsGenLoheMatrixSol`,
  `isGenLoheMatrixSol_iff_isLoheTensorSol`, `IsLoheMatrixSol`, `IsLoheMatrixSol.mem_unitaryGroup`,
  and `isLoheMatrixSol_iff_isLoheTensorODE` for any `(κ₀₁, κ₁₀)` with `κ₀₁ + κ₁₀ = κ / 2`.
- **`U(2)` Pauli parametrization** (`\eqref{D-1}`–`\eqref{D-2}`, lines 695–737): `u2OfPhaseSphere`,
  `omega4`, `IsQuantumLoheSol`, `IsQuantumLoheSol.norm_eq_one`, and
  `IsQuantumLoheSol.to_isLoheMatrixSol`.

## Source discrepancy notes

- Section 3.2, Eq. `\eqref{C-6}` (line 526) writes `\sum_{j=1}^N` instead of `\sum_{k=1}^N`.
- Section 3.2, Eq. `\eqref{C-7-2}` (line 639) writes `2\kappa := \kappa_{01} + \kappa_{10}`,
  whereas `\eqref{C-8}` and lines 645–646 satisfy `\kappa_{01} + \kappa_{10} = \kappa / 2`.
- Section 3.2, lines 642–649 treats `\eqref{C-8}` as a `CharSymbol`, whereas a `d × d` unitary
  matrix has Frobenius norm `√d`, so `\eqref{C-8}` reduces to `IsLoheTensorODE` for general `d`.
-/

@[expose] public section

open Filter Metric Set Topology
open Complex (I)
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

noncomputable section

namespace Papers.arxiv_2112_14272

/-! ### 1. Differential Inequality and Derivative Helpers -/

section Helpers

private lemma continuous_fin_sum {N : ℕ} {f : Fin N → ℝ → ℝ}
    (hf : ∀ k, Continuous (f k)) : Continuous (fun s ↦ ∑ k : Fin N, f k s) := by
  induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a).add ih

private lemma eq_zero_of_abs_deriv_le {f f' C : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (f' t) t) (hf0 : f 0 = 0) (hf_nn : ∀ t, 0 ≤ f t)
    (hC : Continuous C) (hle : ∀ t, |f' t| ≤ C t * f t) (t : ℝ) : f t = 0 := by
  have hpos : ∀ (g g' D : ℝ → ℝ), (∀ s, HasDerivAt g (g' s) s) → g 0 = 0 →
      (∀ s, 0 ≤ g s) → Continuous D → (∀ s, |g' s| ≤ D s * g s) →
      ∀ r ≥ 0, g r = 0 := fun g g' D hg hg0 hgn hDc hgle r hr ↦ by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hDc.continuousOn (s := Icc 0 r))
    exact TauCeti.eq_zero_on_interval_of_deriv_le_mul
      (continuous_iff_continuousAt.2 fun s ↦ (hg s).continuousAt).continuousOn
      (fun s _ ↦ (hg s).differentiableAt) hg0 (fun s _ ↦ hgn s)
      (fun s hs ↦ by
        rw [(hg s).deriv]
        exact (le_abs_self _).trans ((hgle s).trans (mul_le_mul_of_nonneg_right
          ((le_abs_self _).trans (hM s (Ioo_subset_Icc_self hs))) (hgn s)))) ⟨hr, le_rfl⟩
  rcases le_total 0 t with ht | ht
  · exact hpos f f' C hf hf0 hf_nn hC hle t ht
  · simpa [neg_neg] using hpos (fun s ↦ f (-s)) (fun s ↦ -f' (-s)) (fun s ↦ C (-s))
      (fun s ↦ ((hf (-s)).comp s (hasDerivAt_neg s)).congr_deriv (by ring))
      (by simpa using hf0) (fun s ↦ hf_nn (-s)) (hC.comp continuous_neg)
      (fun s ↦ by simpa [abs_neg] using hle (-s)) (-t) (neg_nonneg.2 ht)

private lemma hasDerivAt_norm_sq_complex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {f : ℝ → E} {f' : E} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * (⟪f t, f'⟫_ℂ).re) t := by
  have hre : HasDerivAt (fun s ↦ (⟪f s, f s⟫_ℂ).re) ((⟪f t, f'⟫_ℂ + ⟪f', f t⟫_ℂ).re) t := by
    simpa only [Function.comp_def, Complex.reCLM_apply] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hf.inner ℂ hf)
  refine (hre.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · dsimp only; rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
  · rw [Complex.add_re, ← inner_conj_symm (f t) f', Complex.conj_re]; ring

private lemma hasDerivAt_of_norm_eq {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace ℝ E] [NormedSpace ℝ F] (φ : E →ₗ[ℝ] F) (hnorm : ∀ x, ‖φ x‖ ≤ 1 * ‖x‖)
    {f : ℝ → E} {f' : E} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ φ (f s)) (φ f') t := by
  simpa only [Function.comp_def, ContinuousLinearMap.fderiv, LinearMap.mkContinuous_apply] using
    (φ.mkContinuous 1 hnorm).hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_conjTranspose {d : ℕ} {f : ℝ → Matrix (Fin d) (Fin d) ℂ}
    {f' : Matrix (Fin d) (Fin d) ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s)ᴴ) (f'ᴴ) t :=
  hasDerivAt_of_norm_eq
    { toFun := Matrix.conjTranspose, map_add' := Matrix.conjTranspose_add
      map_smul' := fun r A ↦ by ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul] }
    (fun A ↦ by dsimp; rw [one_mul, Matrix.frobenius_norm_conjTranspose]) hf

private lemma hasDerivAt_matrix_norm_sq {d : ℕ} {G G' : ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hG : ∀ s, HasDerivAt G (G' s) s) (s : ℝ) :
    HasDerivAt (fun r ↦ ‖G r‖ ^ 2) (2 * (⟪G s, G' s⟫_ℂ).re) s := by
  have hent : ∀ a b : Fin d, HasDerivAt (fun r ↦ G r a b) (G' s a b) s := fun a b ↦
    hasDerivAt_of_norm_eq
      { toFun := fun M : Matrix (Fin d) (Fin d) ℂ ↦ M a b, map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
      (fun M ↦ by dsimp; rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm M a b) (hG s)
  have hsum : HasDerivAt (fun r ↦ ∑ a : Fin d, ∑ b : Fin d, ‖G r a b‖ ^ 2)
      (∑ a : Fin d, ∑ b : Fin d, 2 * (⟪G s a b, G' s a b⟫_ℂ).re) s :=
    HasDerivAt.fun_sum fun a _ ↦ HasDerivAt.fun_sum fun b _ ↦
      hasDerivAt_norm_sq_complex (hent a b)
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv ?_
  · simp only [Matrix.frobenius_norm_sq_eq_sum_normSq, Complex.normSq_eq_norm_sq]
  · simp only [Matrix.frobenius_inner_def, Complex.re_sum, Finset.mul_sum]

private lemma hasDerivAt_rankTwoEquiv {d₁ d₂ : ℕ} {f : ℝ → TensorSpace [d₁, d₂]}
    {f' : TensorSpace [d₁, d₂]} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ TensorSpace.rankTwoEquiv d₁ d₂ (f s))
      (TensorSpace.rankTwoEquiv d₁ d₂ f') t :=
  hasDerivAt_of_norm_eq
    ((TensorSpace.rankTwoEquiv d₁ d₂).toLinearEquiv.toLinearMap.restrictScalars ℝ)
    (fun _ ↦ by dsimp; simp) hf

private lemma norm_eq_one_of_sq_deriv {u r : ℝ → ℝ} (hu0 : u 0 = 1) (hr : Continuous r)
    (hdu : ∀ t, HasDerivAt u (2 * r t * (1 - u t)) t) (t : ℝ) : u t = 1 := by
  have hd : ∀ s, HasDerivAt (fun x ↦ (u x - 1) ^ 2) ((-4 * r s) * (u s - 1) ^ 2) s := fun s ↦
    ((hdu s).sub_const 1).pow 2 |>.congr_deriv (by ring)
  have hz := eq_zero_of_abs_deriv_le hd (by simp [hu0]) (fun _ ↦ sq_nonneg _)
    (C := fun s ↦ |-4 * r s|) ((continuous_const.mul hr).abs) (fun s ↦ by
      rw [abs_mul, abs_of_nonneg (sq_nonneg (u s - 1))]) t
  exact sub_eq_zero.1 (sq_eq_zero_iff.1 hz)

end Helpers

/-! ### 2. Lohe Hermitian Sphere Model (`\eqref{C-5}`) -/

section LoheHermitianSphere

/-- Right-hand side vector field of the Lohe Hermitian sphere model on `ℂ^d`. -/
def loheHermitianSphereRHS {N d : ℕ} (κ₀ κ₁ : ℝ) (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (z : Fin N → EuclideanSpace ℂ (Fin d)) (j : Fin N) : EuclideanSpace ℂ (Fin d) :=
  WithLp.toLp 2 (Ω j *ᵥ (z j).ofLp) +
    ((κ₀ / (N : ℝ) : ℝ)) • ∑ k : Fin N, (z k - ⟪z k, z j⟫_ℂ • z j) +
    ((κ₁ / (N : ℝ) : ℝ)) • ∑ k : Fin N, (⟪z j, z k⟫_ℂ - ⟪z k, z j⟫_ℂ) • z j

/-- Explicit formula defining `loheHermitianSphereRHS`. -/
theorem loheHermitianSphereRHS_def {N d : ℕ} (κ₀ κ₁ : ℝ) (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (z : Fin N → EuclideanSpace ℂ (Fin d)) (j : Fin N) :
    loheHermitianSphereRHS κ₀ κ₁ Ω z j =
      WithLp.toLp 2 (Ω j *ᵥ (z j).ofLp) +
        ((κ₀ / (N : ℝ) : ℝ)) • ∑ k : Fin N, (z k - ⟪z k, z j⟫_ℂ • z j) +
        ((κ₁ / (N : ℝ) : ℝ)) • ∑ k : Fin N, (⟪z j, z k⟫_ℂ - ⟪z k, z j⟫_ℂ) • z j := rfl

/-- Global Cauchy-problem solution predicate for the Lohe Hermitian sphere model. -/
def IsLoheHermitianSphereSol {N d : ℕ} (κ₀ κ₁ : ℝ) (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (z₀ : Fin N → EuclideanSpace ℂ (Fin d)) (z : ℝ → Fin N → EuclideanSpace ℂ (Fin d)) : Prop :=
  (∀ j, (Ω j)ᴴ = -Ω j) ∧ (∀ j, ‖z₀ j‖ = 1) ∧ (∀ j, z 0 j = z₀ j) ∧
    ∀ t j, HasDerivAt (fun s ↦ z s j) (loheHermitianSphereRHS κ₀ κ₁ Ω (z t) j) t

/-- Definitional characterization of `IsLoheHermitianSphereSol`. -/
@[simp, grind =]
theorem isLoheHermitianSphereSol_iff {N d : ℕ} (κ₀ κ₁ : ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) (z₀ : Fin N → EuclideanSpace ℂ (Fin d))
    (z : ℝ → Fin N → EuclideanSpace ℂ (Fin d)) :
    IsLoheHermitianSphereSol κ₀ κ₁ Ω z₀ z ↔
      (∀ j, (Ω j)ᴴ = -Ω j) ∧ (∀ j, ‖z₀ j‖ = 1) ∧ (∀ j, z 0 j = z₀ j) ∧
        ∀ t j, HasDerivAt (fun s ↦ z s j) (loheHermitianSphereRHS κ₀ κ₁ Ω (z t) j) t :=
  Iff.rfl

private lemma re_inner_skewHermitian_mulVec {d : ℕ} {Ω : Matrix (Fin d) (Fin d) ℂ}
    (hΩ : Ωᴴ = -Ω) (z : EuclideanSpace ℂ (Fin d)) :
    (⟪z, WithLp.toLp 2 (Ω *ᵥ z.ofLp)⟫_ℂ).re = 0 := by
  have hconj : star ⟪z, WithLp.toLp 2 (Ω *ᵥ z.ofLp)⟫_ℂ = -⟪z, WithLp.toLp 2 (Ω *ᵥ z.ofLp)⟫_ℂ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply', Matrix.mulVec, dotProduct, Finset.mul_sum,
      Complex.star_def, map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsk : (starRingEnd ℂ) (Ω k i) = -Ω i k := congr_fun (congr_fun hΩ i) k
    rw [hsk]; ring
  have hre := congrArg Complex.re hconj
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
  linarith

/-- Conservation of unit norm `‖z t j‖ = 1` along any Lohe Hermitian sphere solution. -/
theorem IsLoheHermitianSphereSol.norm_eq_one {N d : ℕ} {κ₀ κ₁ : ℝ}
    {Ω : Fin N → Matrix (Fin d) (Fin d) ℂ} {z₀ : Fin N → EuclideanSpace ℂ (Fin d)}
    {z : ℝ → Fin N → EuclideanSpace ℂ (Fin d)}
    (hsol : IsLoheHermitianSphereSol κ₀ κ₁ Ω z₀ z) (t : ℝ) (j : Fin N) : ‖z t j‖ = 1 := by
  rcases hsol with ⟨hΩ, hz₀, hz_init, hz_deriv⟩
  have hcont : ∀ k, Continuous (fun s ↦ z s k) := fun k ↦
    continuous_iff_continuousAt.2 fun s ↦ (hz_deriv s k).continuousAt
  let r : ℝ → ℝ := fun s ↦ (κ₀ / (N : ℝ)) * ∑ k : Fin N, (⟪z s j, z s k⟫_ℂ).re
  have hdu : ∀ s, HasDerivAt (fun x ↦ ‖z x j‖ ^ 2) (2 * r s * (1 - ‖z s j‖ ^ 2)) s := fun s ↦ by
    have hre : (⟪z s j, loheHermitianSphereRHS κ₀ κ₁ Ω (z s) j⟫_ℂ).re =
        r s * (1 - ‖z s j‖ ^ 2) := by
      rw [loheHermitianSphereRHS_def, inner_add_right, inner_add_right, Complex.add_re,
        Complex.add_re, re_inner_skewHermitian_mulVec (hΩ j), zero_add]
      have hk₀ : (⟪z s j, ((κ₀ / (N : ℝ) : ℝ)) •
            ∑ k : Fin N, (z s k - ⟪z s k, z s j⟫_ℂ • z s j)⟫_ℂ).re =
          r s * (1 - ‖z s j‖ ^ 2) := by
        rw [inner_smul_right_eq_smul, Complex.real_smul, Complex.re_ofReal_mul, inner_sum,
          Complex.re_sum, mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hn : ⟪z s j, z s j⟫_ℂ = ((‖z s j‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; push_cast; rfl
        rw [inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re,
          ← inner_conj_symm (z s k) (z s j), Complex.conj_re, Complex.conj_im,
          hn, Complex.ofReal_re, Complex.ofReal_im]
        ring
      have hk₁ : (⟪z s j, ((κ₁ / (N : ℝ) : ℝ)) •
            ∑ k : Fin N, (⟪z s j, z s k⟫_ℂ - ⟪z s k, z s j⟫_ℂ) • z s j⟫_ℂ).re = 0 := by
        have hn : ⟪z s j, z s j⟫_ℂ = ((‖z s j‖ ^ 2 : ℝ) : ℂ) := by
          rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; push_cast; rfl
        rw [inner_smul_right_eq_smul, Complex.real_smul, Complex.re_ofReal_mul, inner_sum,
          Complex.re_sum, Finset.sum_eq_zero (fun k _ ↦ by
            rw [inner_smul_right, hn, ← inner_conj_symm (z s j) (z s k), Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.conj_re, sub_self,
          zero_mul, mul_zero, sub_zero]), mul_zero]
      rw [hk₀, hk₁, add_zero]
    exact (hasDerivAt_norm_sq_complex (hz_deriv s j)).congr_deriv (by rw [hre]; ring)
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 <| by
    simpa using norm_eq_one_of_sq_deriv (by simp [hz_init j, hz₀ j])
      (continuous_const.mul (continuous_fin_sum fun k ↦
        Complex.continuous_re.comp ((hcont j).inner (hcont k)))) hdu t

/-- Construct a rank-2 natural frequency tensor `[d]` from a `d × d` skew-Hermitian matrix. -/
def natFreqTensorOfSkewHermitian {d : ℕ} (Ω : Matrix (Fin d) (Fin d) ℂ) (hΩ : Ωᴴ = -Ω) :
    NatFreqTensor [d] where
  toMatrix := Matrix.of fun α β ↦ Ω (TensorIdx.finEquiv d α) (TensorIdx.finEquiv d β)
  skewHermitian := by
    ext α β; simpa [Matrix.conjTranspose_apply] using
      congr_fun (congr_fun hΩ (TensorIdx.finEquiv d α)) (TensorIdx.finEquiv d β)

/-- Rank-1 coupling strength tensor mapping `false ↦ κ₀` and `true ↦ κ₁`. -/
def loheHermitianSphereCoupling (κ₀ κ₁ : ℝ) : CouplingTensor 1 := fun i ↦ if i 0 then κ₁ else κ₀

/-- Canonical rank-1 characteristic symbol for the Lohe Hermitian sphere model `\eqref{C-5}`. -/
def loheHermitianSphereCharSymbol {N d : ℕ} (κ₀ κ₁ : ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) (hΩ : ∀ j, (Ω j)ᴴ = -Ω j)
    (z₀ : Fin N → EuclideanSpace ℂ (Fin d)) (hz₀ : ∀ j, ‖z₀ j‖ = 1) : CharSymbol N where
  size := [d]
  coupling := loheHermitianSphereCoupling κ₀ κ₁
  freq j := natFreqTensorOfSkewHermitian (Ω j) (hΩ j)
  init j := (TensorSpace.rankOneEquiv d).symm (z₀ j)
  init_norm j := by simp [hz₀ j]

private lemma rankOneEquiv_coupling (b : Bool) {d : ℕ} (u v : EuclideanSpace ℂ (Fin d)) :
    TensorSpace.rankOneEquiv d (loheTensorCouplingTerm (fun _ ↦ b)
        ((TensorSpace.rankOneEquiv d).symm u) ((TensorSpace.rankOneEquiv d).symm v)) =
      if b then (⟪u, v⟫_ℂ - ⟪v, u⟫_ℂ) • u else ((‖u‖ ^ 2 : ℝ) : ℂ) • v - ⟪v, u⟫_ℂ • u := by
  have hun : ∑ k : Fin d, star (u k) * u k = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u
    simp only [PiLp.inner_apply, RCLike.inner_apply'] at h; exact mod_cast h
  have hvu : ∑ k : Fin d, star (v k) * u k = ⟪v, u⟫_ℂ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply', Complex.star_def]
  have huv : ∑ k : Fin d, star (u k) * v k = ⟪u, v⟫_ℂ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply', Complex.star_def]
  cases b <;> ext i <;> rw [TensorSpace.rankOneEquiv_apply, loheTensorCouplingTerm_apply]
  · rw [Fintype.sum_equiv (TensorIdx.finEquiv d) _
      (fun k : Fin d ↦ v i * star (u k) * u k - u i * star (v k) * u k)]
    · rw [Finset.sum_sub_distrib]
      simp_rw [mul_assoc, ← Finset.mul_sum, hun, hvu]
      simp [mul_comm]
    · intro α
      have ht : (fun _ : Fin ([d] : List ℕ).length ↦ !false) = (fun _ ↦ true) := rfl
      simp only [TensorSpace.rankOneEquiv_symm_apply, ht, TensorIdx.mix_false,
        TensorIdx.mix_true, Equiv.apply_symm_apply]
  · rw [Fintype.sum_equiv (TensorIdx.finEquiv d) _
      (fun k : Fin d ↦ (star (u k) * v k) * u i - (star (v k) * u k) * u i)]
    · rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul, huv, hvu]
      simp [sub_mul]
    · intro α
      have hf : (fun _ : Fin ([d] : List ℕ).length ↦ !true) = (fun _ ↦ false) := rfl
      simp only [TensorSpace.rankOneEquiv_symm_apply, hf, TensorIdx.mix_false,
        TensorIdx.mix_true, Equiv.apply_symm_apply]
      ring

private lemma rankOneEquiv_loheTensorRHS {N d : ℕ} (κ₀ κ₁ : ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℂ) (hΩ : ∀ j, (Ω j)ᴴ = -Ω j)
    {z : Fin N → EuclideanSpace ℂ (Fin d)} (hz : ∀ k, ‖z k‖ = 1) (j : Fin N) :
    TensorSpace.rankOneEquiv d (loheTensorRHS (loheHermitianSphereCoupling κ₀ κ₁)
        (fun k ↦ natFreqTensorOfSkewHermitian (Ω k) (hΩ k))
        (fun k ↦ (TensorSpace.rankOneEquiv d).symm (z k)) j) =
      loheHermitianSphereRHS κ₀ κ₁ Ω z j := by
  have hfreq : TensorSpace.rankOneEquiv d ((natFreqTensorOfSkewHermitian (Ω j) (hΩ j)).apply
      ((TensorSpace.rankOneEquiv d).symm (z j))) = WithLp.toLp 2 (Ω j *ᵥ (z j).ofLp) := by
    ext i; rw [TensorSpace.rankOneEquiv_apply, NatFreqTensor.apply_apply]
    simpa [natFreqTensorOfSkewHermitian, Matrix.mulVec, dotProduct] using
      Fintype.sum_equiv (TensorIdx.finEquiv d) _ (fun k ↦ Ω j i k * z j k) fun _ ↦ rfl
  let e : (Fin ([d] : List ℕ).length → Bool) ≃ Bool :=
    ⟨fun i ↦ i 0, fun b _ ↦ b, fun i ↦ by ext r; fin_cases r; rfl, fun _ ↦ rfl⟩
  let g : (Fin ([d] : List ℕ).length → Bool) → EuclideanSpace ℂ (Fin d) := fun i ↦
    TensorSpace.rankOneEquiv d (((loheHermitianSphereCoupling κ₀ κ₁ i / (N : ℝ) : ℝ)) •
      ∑ k : Fin N, loheTensorCouplingTerm i ((TensorSpace.rankOneEquiv d).symm (z j))
        ((TensorSpace.rankOneEquiv d).symm (z k)))
  have hsum : (∑ i : Fin ([d] : List ℕ).length → Bool, g i) =
      g (fun _ ↦ false) + g (fun _ ↦ true) := by
    rw [Fintype.sum_equiv e g (fun b ↦ g (fun _ ↦ b))
      (fun i ↦ by congr 1; ext r; fin_cases r; rfl), Fintype.sum_bool, add_comm]
  have hsmulT : ∀ (r : ℝ) (X : TensorSpace [d]), r • X = (r : ℂ) • X := fun _ _ ↦ rfl
  have hsmulE : ∀ (r : ℝ) (X : EuclideanSpace ℂ (Fin d)), r • X = (r : ℂ) • X := fun _ _ ↦ rfl
  rw [loheTensorRHS_def, map_add, hfreq, map_sum]
  change WithLp.toLp 2 (Ω j *ᵥ (z j).ofLp) + ∑ i, g i = _
  rw [hsum]
  simp only [g, loheHermitianSphereCoupling, Bool.false_eq_true, ↓reduceIte, hsmulT, hsmulE,
    map_smul, map_sum, rankOneEquiv_coupling, hz j, one_pow, Complex.ofReal_one, one_smul,
    loheHermitianSphereRHS_def]
  abel

/-- Exact equivalence between the Lohe Hermitian sphere model `\eqref{C-5}` and the rank-1 Lohe
tensor model. -/
theorem isLoheHermitianSphereSol_iff_isLoheTensorSol {N d : ℕ} {κ₀ κ₁ : ℝ}
    {Ω : Fin N → Matrix (Fin d) (Fin d) ℂ} (hΩ : ∀ j, (Ω j)ᴴ = -Ω j)
    {z₀ : Fin N → EuclideanSpace ℂ (Fin d)} (hz₀ : ∀ j, ‖z₀ j‖ = 1)
    {z : ℝ → Fin N → EuclideanSpace ℂ (Fin d)} :
    IsLoheHermitianSphereSol κ₀ κ₁ Ω z₀ z ↔
      IsLoheTensorSol (loheHermitianSphereCharSymbol κ₀ κ₁ Ω hΩ z₀ hz₀)
        (fun t j ↦ (TensorSpace.rankOneEquiv d).symm (z t j)) := by
  constructor
  · intro hsol
    refine ⟨fun j ↦ congrArg (TensorSpace.rankOneEquiv d).symm (hsol.2.2.1 j), fun t j ↦ ?_⟩
    have hrhs := congrArg (TensorSpace.rankOneEquiv d).symm
      (rankOneEquiv_loheTensorRHS κ₀ κ₁ Ω hΩ (fun k ↦ hsol.norm_eq_one t k) j)
    rw [LinearIsometryEquiv.symm_apply_apply] at hrhs
    have hd := hasDerivAt_of_norm_eq
      ((TensorSpace.rankOneEquiv d).symm.toLinearEquiv.toLinearMap.restrictScalars ℝ)
      (fun _ ↦ by dsimp; simp) (hsol.2.2.2 t j)
    dsimp at hd; exact hrhs ▸ hd
  · intro hsol
    refine ⟨hΩ, hz₀, fun j ↦ (TensorSpace.rankOneEquiv d).symm.injective (hsol.init j),
      fun t j ↦ ?_⟩
    have hnorm : ∀ k, ‖z t k‖ = 1 := fun k ↦
      (LinearIsometryEquiv.norm_map ((TensorSpace.rankOneEquiv d).symm) (z t k)).symm.trans
        (hsol.norm_eq_one t k)
    have hd := hasDerivAt_of_norm_eq
      ((TensorSpace.rankOneEquiv d).toLinearEquiv.toLinearMap.restrictScalars ℝ)
      (fun _ ↦ by dsimp; simp) (hsol.hasDerivAt t j)
    dsimp at hd
    simpa only [loheHermitianSphereCharSymbol, rankOneEquiv_loheTensorRHS κ₀ κ₁ Ω hΩ hnorm j,
      LinearIsometryEquiv.apply_symm_apply] using hd

end LoheHermitianSphere

/-! ### 3. Kuramoto Model (`\eqref{C-3}`) -/

section Kuramoto

/-- Right-hand side of the Kuramoto phase oscillator ODE. -/
def kuramotoRHS {N : ℕ} (κ : ℝ) (ν : Fin N → ℝ) (θ : Fin N → ℝ) (j : Fin N) : ℝ :=
  ν j + (κ / (N : ℝ)) * ∑ k : Fin N, Real.sin (θ k - θ j)

/-- Explicit formula defining `kuramotoRHS`. -/
theorem kuramotoRHS_def {N : ℕ} (κ : ℝ) (ν : Fin N → ℝ) (θ : Fin N → ℝ) (j : Fin N) :
    kuramotoRHS κ ν θ j = ν j + (κ / (N : ℝ)) * ∑ k : Fin N, Real.sin (θ k - θ j) := rfl

/-- Global Cauchy-problem solution predicate for the Kuramoto model. -/
def IsKuramotoSol {N : ℕ} (κ : ℝ) (ν θ₀ : Fin N → ℝ) (θ : ℝ → Fin N → ℝ) : Prop :=
  (∀ j, θ 0 j = θ₀ j) ∧ ∀ t j, HasDerivAt (fun s ↦ θ s j) (kuramotoRHS κ ν (θ t) j) t

/-- Definitional characterization of `IsKuramotoSol`. -/
@[simp, grind =]
theorem isKuramotoSol_iff {N : ℕ} (κ : ℝ) (ν θ₀ : Fin N → ℝ) (θ : ℝ → Fin N → ℝ) :
    IsKuramotoSol κ ν θ₀ θ ↔
      (∀ j, θ 0 j = θ₀ j) ∧
        ∀ t j, HasDerivAt (fun s ↦ θ s j) (kuramotoRHS κ ν (θ t) j) t :=
  Iff.rfl

/-- Rank-0 characteristic symbol for the Kuramoto model (`size = []`, `coupling = fun _ ↦ κ / 2`).
-/
def kuramotoCharSymbol {N : ℕ} (κ : ℝ) (ν θ₀ : Fin N → ℝ) : CharSymbol N where
  size := []
  coupling := fun _ ↦ κ / 2
  freq j :=
    { toMatrix := Matrix.of fun _ _ ↦ I * (ν j : ℂ)
      skewHermitian := by ext α β; simp [Matrix.conjTranspose_apply] }
  init j := TensorSpace.rankZeroEquiv.symm (Complex.exp (I * (θ₀ j : ℂ)))
  init_norm j := by simp [Complex.norm_exp_I_mul_ofReal]

@[simp] theorem kuramotoCharSymbol_size {N : ℕ} (κ : ℝ) (ν θ₀ : Fin N → ℝ) :
    (kuramotoCharSymbol κ ν θ₀).size = [] := rfl

@[simp] theorem kuramotoCharSymbol_coupling {N : ℕ} (κ : ℝ) (ν θ₀ : Fin N → ℝ) :
    (kuramotoCharSymbol κ ν θ₀).coupling = fun _ ↦ κ / 2 := rfl

@[simp] theorem kuramotoCharSymbol_freq_toMatrix {N : ℕ} (κ : ℝ) (ν θ₀ : Fin N → ℝ) (j : Fin N) :
    ((kuramotoCharSymbol κ ν θ₀).freq j).toMatrix = Matrix.of fun _ _ ↦ I * (ν j : ℂ) := rfl

@[simp] theorem kuramotoCharSymbol_init {N : ℕ} (κ : ℝ) (ν θ₀ : Fin N → ℝ) (j : Fin N) :
    (kuramotoCharSymbol κ ν θ₀).init j =
      TensorSpace.rankZeroEquiv.symm (Complex.exp (I * (θ₀ j : ℂ))) := rfl

/-- Rank-0 Lohe tensor reduction of the Kuramoto model `\eqref{C-3}`. -/
theorem IsKuramotoSol.to_isLoheTensorSol {N : ℕ} {κ : ℝ} {ν θ₀ : Fin N → ℝ}
    {θ : ℝ → Fin N → ℝ} (hsol : IsKuramotoSol κ ν θ₀ θ) :
    IsLoheTensorSol (kuramotoCharSymbol κ ν θ₀)
      (fun t j ↦ TensorSpace.rankZeroEquiv.symm (Complex.exp (I * (θ t j : ℂ)))) := by
  refine ⟨fun j ↦ by simp [kuramotoCharSymbol, hsol.1 j], fun t j ↦ ?_⟩
  have hexp : HasDerivAt (fun s ↦ Complex.exp (I * (θ s j : ℂ)))
      (Complex.exp (I * (θ t j : ℂ)) * (I * (kuramotoRHS κ ν (θ t) j : ℂ))) t :=
    (((hsol.2 t j).ofReal_comp).const_mul I).cexp
  have hrhs : TensorSpace.rankZeroEquiv.symm
      (Complex.exp (I * (θ t j : ℂ)) * (I * (kuramotoRHS κ ν (θ t) j : ℂ))) =
      loheTensorRHS (kuramotoCharSymbol κ ν θ₀).coupling (kuramotoCharSymbol κ ν θ₀).freq
        (fun k ↦ TensorSpace.rankZeroEquiv.symm (Complex.exp (I * (θ t k : ℂ)))) j := by
    apply TensorSpace.rankZeroEquiv.injective
    rw [TensorSpace.rankZeroEquiv.apply_symm_apply]
    have hsin : ∀ (i : Fin ([] : List ℕ).length → Bool) (k : Fin N),
        (loheTensorCouplingTerm i
            (TensorSpace.rankZeroEquiv.symm (Complex.exp (I * (θ t j : ℂ))))
            (TensorSpace.rankZeroEquiv.symm (Complex.exp (I * (θ t k : ℂ))))) default =
          (2 * I * (Real.sin (θ t k - θ t j) : ℂ)) * Complex.exp (I * (θ t j : ℂ)) := fun i k ↦ by
      have hstar : ∀ r : ℝ, star (Complex.exp (I * (r : ℂ))) = Complex.exp (-I * (r : ℂ)) :=
        fun r ↦ by rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
          Complex.conj_ofReal]
      simp only [loheTensorCouplingTerm_apply, TensorIdx.mix_nil, Fintype.sum_unique,
        TensorSpace.rankZeroEquiv_symm_apply, hstar, ← Complex.exp_add]
      have h1 : I * (θ t k : ℂ) + -I * (θ t j : ℂ) + I * (θ t j : ℂ) =
          ((θ t k - θ t j : ℝ) : ℂ) * I + I * (θ t j : ℂ) := by push_cast; ring
      have h2 : I * (θ t j : ℂ) + -I * (θ t k : ℂ) + I * (θ t j : ℂ) =
          ((-(θ t k - θ t j) : ℝ) : ℂ) * I + I * (θ t j : ℂ) := by push_cast; ring
      rw [h1, h2, Complex.exp_add, Complex.exp_add, Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]
      push_cast; ring
    have hsum_k : ∀ (i : Fin ([] : List ℕ).length → Bool),
        (∑ k : Fin N, loheTensorCouplingTerm i
          (TensorSpace.rankZeroEquiv.symm (Complex.exp (I * (θ t j : ℂ))))
          (TensorSpace.rankZeroEquiv.symm (Complex.exp (I * (θ t k : ℂ))))) default =
        ∑ k : Fin N, (2 * I * (Real.sin (θ t k - θ t j) : ℂ)) *
          Complex.exp (I * (θ t j : ℂ)) := fun i ↦ by
      have hcoe : (∑ k : Fin N, loheTensorCouplingTerm i
          (TensorSpace.rankZeroEquiv.symm (Complex.exp (I * (θ t j : ℂ))))
          (TensorSpace.rankZeroEquiv.symm (Complex.exp (I * (θ t k : ℂ))))) default =
          ∑ k : Fin N, (loheTensorCouplingTerm i
            (TensorSpace.rankZeroEquiv.symm (Complex.exp (I * (θ t j : ℂ))))
            (TensorSpace.rankZeroEquiv.symm (Complex.exp (I * (θ t k : ℂ))))) default := by
        induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp only [Finset.sum_insert ha, PiLp.add_apply, ih]
      rw [hcoe]
      exact Finset.sum_congr rfl fun k _ ↦ hsin i k
    dsimp only [kuramotoCharSymbol]
    have hsmul : ∀ (r : ℝ) (X : TensorSpace []), r • X = (r : ℂ) • X := fun _ _ ↦ rfl
    have hbool : ∀ f : (Fin ([] : List ℕ).length → Bool) → TensorSpace [],
        ∑ i, f i = f (fun _ ↦ true) := fun f ↦
      Finset.sum_eq_single (fun _ ↦ true)
        (fun i _ hi ↦ absurd (funext fun x ↦ Fin.elim0 x) hi)
        (fun h ↦ absurd (Finset.mem_univ _) h)
    rw [loheTensorRHS_def, map_add, hbool, hsmul, map_smul,
      TensorSpace.rankZeroEquiv_apply, TensorSpace.rankZeroEquiv_apply,
      NatFreqTensor.apply_apply, Fintype.sum_unique, smul_eq_mul, hsum_k]
    simp only [Matrix.of_apply, TensorSpace.rankZeroEquiv_symm_apply]
    rw [← Finset.sum_mul, ← Finset.mul_sum, kuramotoRHS_def]; push_cast; ring
  have hd := hasDerivAt_of_norm_eq
    ((TensorSpace.rankZeroEquiv.symm.toLinearEquiv.toLinearMap).restrictScalars ℝ)
    (fun _ ↦ by dsimp; simp) hexp
  dsimp at hd; exact hrhs ▸ hd

end Kuramoto

/-! ### 4. Swarm Sphere Model (`\eqref{C-6}`) -/

section SwarmSphere

/-- Right-hand side vector field of the real swarm sphere model on `ℝ^d`. -/
def swarmSphereRHS {N d : ℕ} (κ : ℝ) (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Ω j *ᵥ (x j).ofLp) +
    ((κ / (N : ℝ) : ℝ)) • ∑ k : Fin N, (x k - ⟪x k, x j⟫_ℝ • x j)

/-- Explicit formula defining `swarmSphereRHS`. -/
theorem swarmSphereRHS_def {N d : ℕ} (κ : ℝ) (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N) :
    swarmSphereRHS κ Ω x j = WithLp.toLp 2 (Ω j *ᵥ (x j).ofLp) +
      ((κ / (N : ℝ) : ℝ)) • ∑ k : Fin N, (x k - ⟪x k, x j⟫_ℝ • x j) := rfl

/-- Global Cauchy-problem solution predicate for the swarm sphere model `\eqref{C-6}`. -/
def IsSwarmSphereSol {N d : ℕ} (κ : ℝ) (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ j, (Ω j)ᵀ = -Ω j) ∧ (∀ j, ‖x₀ j‖ = 1) ∧ (∀ j, x 0 j = x₀ j) ∧
    ∀ t j, HasDerivAt (fun s ↦ x s j) (swarmSphereRHS κ Ω (x t) j) t

/-- Definitional characterization of `IsSwarmSphereSol`. -/
@[simp, grind =]
theorem isSwarmSphereSol_iff {N d : ℕ} (κ : ℝ) (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) :
    IsSwarmSphereSol κ Ω x₀ x ↔
      (∀ j, (Ω j)ᵀ = -Ω j) ∧ (∀ j, ‖x₀ j‖ = 1) ∧ (∀ j, x 0 j = x₀ j) ∧
        ∀ t j, HasDerivAt (fun s ↦ x s j) (swarmSphereRHS κ Ω (x t) j) t :=
  Iff.rfl

/-- Real isometric embedding `ℝ^d →ₗᵢ[ℝ] ℂ^d`. -/
def realVecToComplex (d : ℕ) : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin d) where
  toFun v := WithLp.toLp 2 fun i ↦ (v i : ℂ)
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp [Complex.real_smul]
  norm_map' v := by simp [EuclideanSpace.norm_eq]

/-- Real isometric embedding `ℝ^d →ₗᵢ[ℝ] TensorSpace [d]`. -/
def realVecToTensor (d : ℕ) : EuclideanSpace ℝ (Fin d) →ₗᵢ[ℝ] TensorSpace [d] :=
  { toLinearMap := ((TensorSpace.rankOneEquiv d).symm.toLinearMap.restrictScalars ℝ).comp
      (realVecToComplex d).toLinearMap
    norm_map' := fun v ↦ by simp }

@[simp]
theorem realVecToComplex_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    realVecToComplex d v i = (v i : ℂ) := by rfl

@[simp]
theorem realVecToTensor_apply {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (α : TensorIdx [d]) :
    realVecToTensor d v α = (v (TensorIdx.finEquiv d α) : ℂ) := by
  change (TensorSpace.rankOneEquiv d).symm (realVecToComplex d v) α = _
  rw [TensorSpace.rankOneEquiv_symm_apply, realVecToComplex_apply]

private def complexToRealVec (d : ℕ) : EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ WithLp.toLp 2 fun i ↦ (z i).re
      map_add' := fun _ _ ↦ by ext i; simp
      map_smul' := fun r z ↦ by ext i; simp [Complex.real_smul] } 1
    (fun z ↦ by
      dsimp; rw [one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ by
        simpa [sq, Complex.normSq_eq_norm_sq] using Complex.re_sq_le_normSq (z i)))

/-- A real matrix embeds as a complex skew-Hermitian matrix iff it is skew-symmetric. -/
@[simp]
theorem complex_ofReal_skewSymm_iff {d : ℕ} (Ω : Matrix (Fin d) (Fin d) ℝ) :
    (Ω.map ((↑) : ℝ → ℂ))ᴴ = -(Ω.map ((↑) : ℝ → ℂ)) ↔ Ωᵀ = -Ω := by
  constructor
  · intro h; ext i j
    exact Complex.ofReal_injective
      (by simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun h i) j)
  · intro h; ext i j
    simpa [Matrix.conjTranspose_apply] using congrArg ((↑) : ℝ → ℂ) (congr_fun (congr_fun h i) j)

/-- Characteristic symbol for the swarm sphere model parameterized by arbitrary `κ₁ : ℝ`. -/
def swarmSphereCharSymbol {N d : ℕ} (κ κ₁ : ℝ) (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (hΩ : ∀ j, (Ω j)ᵀ = -Ω j) (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) (hx₀ : ∀ j, ‖x₀ j‖ = 1) :
    CharSymbol N :=
  loheHermitianSphereCharSymbol κ κ₁ (fun j ↦ (Ω j).map ((↑) : ℝ → ℂ))
    (fun j ↦ (complex_ofReal_skewSymm_iff (Ω j)).2 (hΩ j))
    (fun j ↦ realVecToComplex d (x₀ j)) (fun j ↦ by simp [hx₀ j])

/-- The swarm sphere characteristic symbol is real for every choice of `κ₁ : ℝ`. -/
theorem swarmSphereCharSymbol_isReal {N d : ℕ} (κ κ₁ : ℝ) (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ)
    (hΩ : ∀ j, (Ω j)ᵀ = -Ω j) (x₀ : Fin N → EuclideanSpace ℝ (Fin d)) (hx₀ : ∀ j, ‖x₀ j‖ = 1) :
    (swarmSphereCharSymbol κ κ₁ Ω hΩ x₀ hx₀).IsReal := by
  dsimp only [swarmSphereCharSymbol, loheHermitianSphereCharSymbol]
  exact ⟨fun j α β ↦ by simp [natFreqTensorOfSkewHermitian],
    fun j α ↦ by simp [realVecToComplex]⟩

private lemma realVecToComplex_swarmSphereRHS {N d : ℕ} (κ κ₁ : ℝ)
    (Ω : Fin N → Matrix (Fin d) (Fin d) ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N) :
    realVecToComplex d (swarmSphereRHS κ Ω x j) =
      loheHermitianSphereRHS κ κ₁ (fun k ↦ (Ω k).map ((↑) : ℝ → ℂ))
        (fun k ↦ realVecToComplex d (x k)) j := by
  have hin : ∀ u v : EuclideanSpace ℝ (Fin d),
      ⟪realVecToComplex d u, realVecToComplex d v⟫_ℂ = (⟪u, v⟫_ℝ : ℂ) := fun u v ↦ by
    simp [PiLp.inner_apply, realVecToComplex]
  rw [swarmSphereRHS_def, loheHermitianSphereRHS_def]
  simp_rw [hin, real_inner_comm (x j)]
  ext i
  simp [realVecToComplex, Matrix.mulVec, dotProduct]

/-- Exact equivalence between the swarm sphere model `\eqref{C-6}` and the rank-1 Lohe tensor model
for every `κ₁ : ℝ`. -/
theorem isSwarmSphereSol_iff_isLoheTensorSol {N d : ℕ} {κ : ℝ} (κ₁ : ℝ)
    {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} (hΩ : ∀ j, (Ω j)ᵀ = -Ω j)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hx₀ : ∀ j, ‖x₀ j‖ = 1)
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} :
    IsSwarmSphereSol κ Ω x₀ x ↔
      IsLoheTensorSol (swarmSphereCharSymbol κ κ₁ Ω hΩ x₀ hx₀)
        (fun t j ↦ realVecToTensor d (x t j)) := by
  have heq : (fun t j ↦ realVecToTensor d (x t j)) =
      (fun t j ↦ (TensorSpace.rankOneEquiv d).symm (realVecToComplex d (x t j))) := rfl
  change _ ↔ IsLoheTensorSol (loheHermitianSphereCharSymbol κ κ₁ _ _ _ _) _
  rw [heq, ← isLoheHermitianSphereSol_iff_isLoheTensorSol
    (fun j ↦ (complex_ofReal_skewSymm_iff (Ω j)).2 (hΩ j)) (fun j ↦ by simp [hx₀ j])]
  constructor
  · intro hsol
    refine ⟨fun j ↦ (complex_ofReal_skewSymm_iff (Ω j)).2 (hΩ j), fun j ↦ by simp [hx₀ j],
      fun j ↦ congrArg (realVecToComplex d) (hsol.2.2.1 j), fun t j ↦ ?_⟩
    simpa only [Function.comp_def, ContinuousLinearMap.fderiv,
      LinearIsometry.coe_toContinuousLinearMap, realVecToComplex_swarmSphereRHS κ κ₁] using
      (realVecToComplex d).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hsol.2.2.2 t j)
  · intro hsol
    refine ⟨hΩ, hx₀, fun j ↦ (realVecToComplex d).injective (hsol.2.2.1 j), fun t j ↦ ?_⟩
    have hproj : ∀ v, complexToRealVec d (realVecToComplex d v) = v := fun v ↦ by
      ext i; simp [complexToRealVec, realVecToComplex]
    simpa only [Function.comp_def, ContinuousLinearMap.fderiv, hproj,
      ← realVecToComplex_swarmSphereRHS κ κ₁] using
      (complexToRealVec d).hasFDerivAt.comp_hasDerivAt t (hsol.2.2.2 t j)

/-- Remark 3.1 recovery: any rank-1 LT solution of `swarmSphereCharSymbol` remains real-valued
(by `IsLoheTensorSol.isRealTensor`) and projects to a solution of `\eqref{C-6}`. -/
theorem isSwarmSphereSol_of_isLoheTensorSol {N d : ℕ} {κ κ₁ : ℝ}
    {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} (hΩ : ∀ j, (Ω j)ᵀ = -Ω j)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hx₀ : ∀ j, ‖x₀ j‖ = 1)
    {T : ℝ → Fin N → TensorSpace [d]}
    (hsol : IsLoheTensorSol (swarmSphereCharSymbol κ κ₁ Ω hΩ x₀ hx₀) T) :
    ∃ x : ℝ → Fin N → EuclideanSpace ℝ (Fin d),
      IsSwarmSphereSol κ Ω x₀ x ∧ ∀ t j, realVecToTensor d (x t j) = T t j := by
  have hreal := hsol.isRealTensor (swarmSphereCharSymbol_isReal κ κ₁ Ω hΩ x₀ hx₀)
  let x : ℝ → Fin N → EuclideanSpace ℝ (Fin d) :=
    fun t j ↦ WithLp.toLp 2 fun i ↦ (TensorSpace.rankOneEquiv d (T t j) i).re
  have hT_eq : ∀ t j, realVecToTensor d (x t j) = T t j := fun t j ↦ by
    apply (TensorSpace.rankOneEquiv d).injective
    ext i
    have him : (T t j ((TensorIdx.finEquiv d).symm i)).im = 0 :=
      (hreal t j).im_eq_zero ((TensorIdx.finEquiv d).symm i)
    exact Complex.ext (by simp [x, realVecToTensor, realVecToComplex])
      (by simp [x, realVecToTensor, realVecToComplex, him])
  refine ⟨x, (isSwarmSphereSol_iff_isLoheTensorSol κ₁ hΩ hx₀).2 ?_, hT_eq⟩
  simpa only [hT_eq] using hsol

/-- Non-uniqueness of the characteristic symbol for `\eqref{C-6}`: distinct values of `κ₁` give
distinct characteristic symbols for the same swarm sphere system. -/
theorem swarmSphereCharSymbol_ne_of_ne {N d : ℕ} {κ κ₁ κ₁' : ℝ} (hκ : κ₁ ≠ κ₁')
    {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} (hΩ : ∀ j, (Ω j)ᵀ = -Ω j)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} (hx₀ : ∀ j, ‖x₀ j‖ = 1) :
    swarmSphereCharSymbol κ κ₁ Ω hΩ x₀ hx₀ ≠ swarmSphereCharSymbol κ κ₁' Ω hΩ x₀ hx₀ := by
  intro heq
  have h := congrArg (fun C : CharSymbol N ↦ C.coupling (fun _ ↦ true)) heq
  simp only [swarmSphereCharSymbol, loheHermitianSphereCharSymbol, loheHermitianSphereCoupling,
    ↓reduceIte] at h
  exact hκ h

end SwarmSphere

/-! ### 5. Generalized Lohe Matrix and Lohe Matrix Models -/

section MatrixModels

/-- Rank-2 coupling tensor `(κ₀₀, κ₀₁, κ₁₀, κ₁₁)` on `Fin 2 → Bool`. -/
def rankTwoCoupling (κ₀₀ κ₀₁ κ₁₀ κ₁₁ : ℝ) : CouplingTensor 2 :=
  fun i ↦ match i 0, i 1 with
  | false, false => κ₀₀ | false, true => κ₀₁ | true, false => κ₁₀ | true, true => κ₁₁

/-- Contraction action of a rank-4 natural frequency tensor on a `d₁ × d₂` complex matrix. -/
def natFreqMatrixApply {d₁ d₂ : ℕ} (A : NatFreqTensor [d₁, d₂])
    (M : Matrix (Fin d₁) (Fin d₂) ℂ) : Matrix (Fin d₁) (Fin d₂) ℂ :=
  TensorSpace.rankTwoEquiv d₁ d₂ (A.apply ((TensorSpace.rankTwoEquiv d₁ d₂).symm M))

/-- Explicit entrywise contraction formula `[A M]_{α β} = ∑_{γ, δ} A_{α β γ δ} M_{γ δ}`. -/
theorem natFreqMatrixApply_apply {d₁ d₂ : ℕ} (A : NatFreqTensor [d₁, d₂])
    (M : Matrix (Fin d₁) (Fin d₂) ℂ) (α : Fin d₁) (β : Fin d₂) :
    natFreqMatrixApply A M α β = ∑ γ : Fin d₁, ∑ δ : Fin d₂,
      A.toMatrix ((TensorIdx.prodFinEquiv d₁ d₂).symm (α, β))
        ((TensorIdx.prodFinEquiv d₁ d₂).symm (γ, δ)) * M γ δ := by
  rw [natFreqMatrixApply, TensorSpace.rankTwoEquiv_apply, NatFreqTensor.apply_apply,
    Fintype.sum_equiv (TensorIdx.prodFinEquiv d₁ d₂) _
      (fun p : Fin d₁ × Fin d₂ ↦ A.toMatrix ((TensorIdx.prodFinEquiv d₁ d₂).symm (α, β))
        ((TensorIdx.prodFinEquiv d₁ d₂).symm p) * M p.1 p.2) (fun γ ↦ by simp),
    Fintype.sum_prod_type]

/-- Full 4-coupling rank-2 matrix RHS matching `\eqref{C-7-1}`. -/
def fullGenLoheMatrixRHS {N d₁ d₂ : ℕ} (κ₀₀ κ₀₁ κ₁₀ κ₁₁ : ℝ)
    (A : Fin N → NatFreqTensor [d₁, d₂]) (T : Fin N → Matrix (Fin d₁) (Fin d₂) ℂ) (j : Fin N) :
    Matrix (Fin d₁) (Fin d₂) ℂ :=
  natFreqMatrixApply (A j) (T j) +
    ((κ₀₀ / (N : ℝ) : ℝ)) • ∑ k : Fin N,
      (((T j)ᴴ * T j).trace • T k - ((T k)ᴴ * T j).trace • T j) +
    ((κ₀₁ / (N : ℝ) : ℝ)) • ∑ k : Fin N, (T k * (T j)ᴴ * T j - T j * (T k)ᴴ * T j) +
    ((κ₁₀ / (N : ℝ) : ℝ)) • ∑ k : Fin N, (T j * (T j)ᴴ * T k - T j * (T k)ᴴ * T j) +
    ((κ₁₁ / (N : ℝ) : ℝ)) • ∑ k : Fin N, (((T j)ᴴ * T k - (T k)ᴴ * T j).trace • T j)

/-- Right-hand side of the generalized Lohe matrix model `\eqref{C-7}` (`κ₀₀ = κ₁₁ = 0`). -/
def genLoheMatrixRHS {N d₁ d₂ : ℕ} (κ₀₁ κ₁₀ : ℝ) (A : Fin N → NatFreqTensor [d₁, d₂])
    (T : Fin N → Matrix (Fin d₁) (Fin d₂) ℂ) (j : Fin N) : Matrix (Fin d₁) (Fin d₂) ℂ :=
  natFreqMatrixApply (A j) (T j) +
    ((κ₀₁ / (N : ℝ) : ℝ)) • ∑ k : Fin N, (T k * (T j)ᴴ * T j - T j * (T k)ᴴ * T j) +
    ((κ₁₀ / (N : ℝ) : ℝ)) • ∑ k : Fin N, (T j * (T j)ᴴ * T k - T j * (T k)ᴴ * T j)

/-- Global Cauchy-problem solution predicate for the generalized Lohe matrix model `\eqref{C-7}`.
-/
def IsGenLoheMatrixSol {N d₁ d₂ : ℕ} (κ₀₁ κ₁₀ : ℝ) (A : Fin N → NatFreqTensor [d₁, d₂])
    (T₀ : Fin N → Matrix (Fin d₁) (Fin d₂) ℂ) (T : ℝ → Fin N → Matrix (Fin d₁) (Fin d₂) ℂ) :
    Prop :=
  (∀ j, ‖T₀ j‖ = 1) ∧ (∀ j, T 0 j = T₀ j) ∧
    ∀ t j, HasDerivAt (fun s ↦ T s j) (genLoheMatrixRHS κ₀₁ κ₁₀ A (T t) j) t

/-- Definitional characterization of `IsGenLoheMatrixSol`. -/
@[simp, grind =]
theorem isGenLoheMatrixSol_iff {N d₁ d₂ : ℕ} (κ₀₁ κ₁₀ : ℝ) (A : Fin N → NatFreqTensor [d₁, d₂])
    (T₀ : Fin N → Matrix (Fin d₁) (Fin d₂) ℂ) (T : ℝ → Fin N → Matrix (Fin d₁) (Fin d₂) ℂ) :
    IsGenLoheMatrixSol κ₀₁ κ₁₀ A T₀ T ↔
      (∀ j, ‖T₀ j‖ = 1) ∧ (∀ j, T 0 j = T₀ j) ∧
        ∀ t j, HasDerivAt (fun s ↦ T s j) (genLoheMatrixRHS κ₀₁ κ₁₀ A (T t) j) t :=
  Iff.rfl

private lemma prodFinEquiv_mix {d₁ d₂ : ℕ} (i : Fin ([d₁, d₂] : List ℕ).length → Bool)
    (a₀ a₁ : Fin d₁) (c₀ c₁ : Fin d₂) :
    TensorIdx.prodFinEquiv d₁ d₂
        (TensorIdx.mix (d := [d₁, d₂]) i
          ((TensorIdx.prodFinEquiv d₁ d₂).symm (a₀, c₀))
          ((TensorIdx.prodFinEquiv d₁ d₂).symm (a₁, c₁))) =
      (if i 0 then a₁ else a₀, if i 1 then c₁ else c₀) := by
  apply (TensorIdx.prodFinEquiv d₁ d₂).symm.injective
  apply TensorIdx.ext_getElem
  intro r
  rw [Equiv.symm_apply_apply, TensorIdx.getElem_mix]
  rcases r with ⟨_ | _ | _, hk⟩
  · cases h : i 0 <;> simp [h]
  · cases h : i 1 <;> simp [h]
  · simp at hk

private lemma rankTwoEquiv_couplingTerm {d₁ d₂ : ℕ} (b₀ b₁ : Bool)
    (M K' : Matrix (Fin d₁) (Fin d₂) ℂ) (a₀ : Fin d₁) (c₀ : Fin d₂) :
    TensorSpace.rankTwoEquiv d₁ d₂ (loheTensorCouplingTerm (d := [d₁, d₂]) ![b₀, b₁]
        ((TensorSpace.rankTwoEquiv d₁ d₂).symm M)
        ((TensorSpace.rankTwoEquiv d₁ d₂).symm K')) a₀ c₀ =
      ∑ a₁ : Fin d₁, ∑ c₁ : Fin d₂,
        (K' (if b₀ then a₁ else a₀) (if b₁ then c₁ else c₀) * star (M a₁ c₁) *
            M (if !b₀ then a₁ else a₀) (if !b₁ then c₁ else c₀) -
          M (if b₀ then a₁ else a₀) (if b₁ then c₁ else c₀) * star (K' a₁ c₁) *
            M (if !b₀ then a₁ else a₀) (if !b₁ then c₁ else c₀)) := by
  rw [TensorSpace.rankTwoEquiv_apply, loheTensorCouplingTerm_apply]
  rw [Fintype.sum_equiv (TensorIdx.prodFinEquiv d₁ d₂) _
    (fun p : Fin d₁ × Fin d₂ ↦
      K' (if b₀ then p.1 else a₀) (if b₁ then p.2 else c₀) * star (M p.1 p.2) *
          M (if !b₀ then p.1 else a₀) (if !b₁ then p.2 else c₀) -
        M (if b₀ then p.1 else a₀) (if b₁ then p.2 else c₀) * star (K' p.1 p.2) *
          M (if !b₀ then p.1 else a₀) (if !b₁ then p.2 else c₀))]
  · rw [Fintype.sum_prod_type]
  · intro α₁
    obtain ⟨⟨a₁, c₁⟩, rfl⟩ := (TensorIdx.prodFinEquiv d₁ d₂).symm.surjective α₁
    simp only [TensorSpace.rankTwoEquiv_symm_apply, Equiv.apply_symm_apply, prodFinEquiv_mix]
    cases b₀ <;> cases b₁ <;> simp

private lemma rankTwoEquiv_coupling_cases {d₁ d₂ : ℕ} (M K' : Matrix (Fin d₁) (Fin d₂) ℂ) :
    (TensorSpace.rankTwoEquiv d₁ d₂ (loheTensorCouplingTerm ![false, false]
        ((TensorSpace.rankTwoEquiv d₁ d₂).symm M) ((TensorSpace.rankTwoEquiv d₁ d₂).symm K')) =
        (Mᴴ * M).trace • K' - (K'ᴴ * M).trace • M) ∧
    (TensorSpace.rankTwoEquiv d₁ d₂ (loheTensorCouplingTerm ![false, true]
        ((TensorSpace.rankTwoEquiv d₁ d₂).symm M) ((TensorSpace.rankTwoEquiv d₁ d₂).symm K')) =
        K' * Mᴴ * M - M * K'ᴴ * M) ∧
    (TensorSpace.rankTwoEquiv d₁ d₂ (loheTensorCouplingTerm ![true, false]
        ((TensorSpace.rankTwoEquiv d₁ d₂).symm M) ((TensorSpace.rankTwoEquiv d₁ d₂).symm K')) =
        M * Mᴴ * K' - M * K'ᴴ * M) ∧
    (TensorSpace.rankTwoEquiv d₁ d₂ (loheTensorCouplingTerm ![true, true]
        ((TensorSpace.rankTwoEquiv d₁ d₂).symm M) ((TensorSpace.rankTwoEquiv d₁ d₂).symm K')) =
        (Mᴴ * K' - K'ᴴ * M).trace • M) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext a₀ c₀ <;> rw [rankTwoEquiv_couplingTerm]
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Finset.sum_sub_distrib,
      Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
    congr 1
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c₁ _ ↦
        Finset.sum_congr rfl fun a₁ _ ↦ by ring
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c₁ _ ↦
        Finset.sum_congr rfl fun a₁ _ ↦ by ring
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true,
      Finset.sum_sub_distrib, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.sum_mul]
  · simp only [↓reduceIte, Bool.false_eq_true, Bool.not_true, Bool.not_false,
      Finset.sum_sub_distrib, Matrix.sub_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.sum_mul]
    congr 1 <;> refine Finset.sum_congr rfl fun a₁ _ ↦
      Finset.sum_congr rfl fun c₁ _ ↦ by ring
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Finset.sum_sub_distrib,
      Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply, Matrix.sub_apply,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, sub_mul]
    congr 1
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c₁ _ ↦
        Finset.sum_congr rfl fun a₁ _ ↦ by ring
    · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c₁ _ ↦
        Finset.sum_congr rfl fun a₁ _ ↦ by ring

/-- Exact rank-2 matrix formula for the general Lohe tensor vector field (`\eqref{C-7-1}`). -/
theorem rankTwoEquiv_loheTensorRHS {N d₁ d₂ : ℕ} (K : CouplingTensor 2)
    (A : Fin N → NatFreqTensor [d₁, d₂]) (T : Fin N → Matrix (Fin d₁) (Fin d₂) ℂ) (j : Fin N) :
    TensorSpace.rankTwoEquiv d₁ d₂ (loheTensorRHS K A
        (fun k ↦ (TensorSpace.rankTwoEquiv d₁ d₂).symm (T k)) j) =
      fullGenLoheMatrixRHS (K ![false, false]) (K ![false, true]) (K ![true, false])
        (K ![true, true]) A T j := by
  let e : (Fin ([d₁, d₂] : List ℕ).length → Bool) ≃ Bool × Bool :=
    ⟨fun i ↦ (i 0, i 1), fun p ↦ ![p.1, p.2], fun i ↦ by ext r; fin_cases r <;> rfl,
      fun _ ↦ rfl⟩
  let g : (Fin ([d₁, d₂] : List ℕ).length → Bool) → Matrix (Fin d₁) (Fin d₂) ℂ := fun i ↦
    TensorSpace.rankTwoEquiv d₁ d₂ (((K i / (N : ℝ) : ℝ)) • ∑ k : Fin N, loheTensorCouplingTerm i
      ((TensorSpace.rankTwoEquiv d₁ d₂).symm (T j)) ((TensorSpace.rankTwoEquiv d₁ d₂).symm (T k)))
  have hsum : (∑ i : Fin ([d₁, d₂] : List ℕ).length → Bool, g i) =
      g ![false, false] + g ![false, true] + g ![true, false] + g ![true, true] := by
    rw [Fintype.sum_equiv e g (fun p ↦ g ![p.1, p.2])
      (fun i ↦ by congr 1; ext r; fin_cases r <;> rfl), Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]; abel
  have hsmulT : ∀ (r : ℝ) (X : TensorSpace [d₁, d₂]), r • X = (r : ℂ) • X := fun _ _ ↦ rfl
  have hsmulM : ∀ (r : ℝ) (X : Matrix (Fin d₁) (Fin d₂) ℂ), r • X = (r : ℂ) • X := fun _ _ ↦ rfl
  rw [loheTensorRHS_def, map_add, map_sum]
  change TensorSpace.rankTwoEquiv d₁ d₂ ((A j).apply _) + ∑ i, g i = _
  rw [hsum]
  simp only [g, hsmulT, hsmulM, map_smul, map_sum, rankTwoEquiv_coupling_cases,
    fullGenLoheMatrixRHS, natFreqMatrixApply, add_assoc]

/-- Characteristic symbol for the generalized Lohe matrix model `\eqref{C-7}`. -/
def genLoheMatrixCharSymbol {N d₁ d₂ : ℕ} (κ₀₁ κ₁₀ : ℝ)
    (A : Fin N → NatFreqTensor [d₁, d₂]) (T₀ : Fin N → Matrix (Fin d₁) (Fin d₂) ℂ)
    (hT₀ : ∀ j, ‖T₀ j‖ = 1) : CharSymbol N where
  size := [d₁, d₂]
  coupling := rankTwoCoupling 0 κ₀₁ κ₁₀ 0
  freq := A
  init j := (TensorSpace.rankTwoEquiv d₁ d₂).symm (T₀ j)
  init_norm j := by simp [hT₀ j]

/-- Exact equivalence between the generalized Lohe matrix model `\eqref{C-7}` and the rank-2 Lohe
tensor model. -/
theorem isGenLoheMatrixSol_iff_isLoheTensorSol {N d₁ d₂ : ℕ} {κ₀₁ κ₁₀ : ℝ}
    {A : Fin N → NatFreqTensor [d₁, d₂]} {T₀ : Fin N → Matrix (Fin d₁) (Fin d₂) ℂ}
    (hT₀ : ∀ j, ‖T₀ j‖ = 1) {T : ℝ → Fin N → Matrix (Fin d₁) (Fin d₂) ℂ} :
    IsGenLoheMatrixSol κ₀₁ κ₁₀ A T₀ T ↔
      IsLoheTensorSol (genLoheMatrixCharSymbol κ₀₁ κ₁₀ A T₀ hT₀)
        (fun t j ↦ (TensorSpace.rankTwoEquiv d₁ d₂).symm (T t j)) := by
  have hrhs : ∀ t j, TensorSpace.rankTwoEquiv d₁ d₂ (loheTensorRHS (rankTwoCoupling 0 κ₀₁ κ₁₀ 0) A
      (fun k ↦ (TensorSpace.rankTwoEquiv d₁ d₂).symm (T t k)) j) =
      genLoheMatrixRHS κ₀₁ κ₁₀ A (T t) j := fun t j ↦ by
    rw [rankTwoEquiv_loheTensorRHS]; simp [rankTwoCoupling, fullGenLoheMatrixRHS, genLoheMatrixRHS]
  constructor
  · intro hsol
    refine ⟨fun j ↦ congrArg (TensorSpace.rankTwoEquiv d₁ d₂).symm (hsol.2.1 j), fun t j ↦ ?_⟩
    have hrhs' := congrArg (TensorSpace.rankTwoEquiv d₁ d₂).symm (hrhs t j)
    rw [LinearIsometryEquiv.symm_apply_apply] at hrhs'
    have hd := hasDerivAt_of_norm_eq
      ((TensorSpace.rankTwoEquiv d₁ d₂).symm.toLinearEquiv.toLinearMap.restrictScalars ℝ)
      (fun _ ↦ by dsimp; simp) (hsol.2.2 t j)
    dsimp at hd; exact hrhs' ▸ hd
  · intro hsol
    refine ⟨hT₀, fun j ↦ (TensorSpace.rankTwoEquiv d₁ d₂).symm.injective (hsol.init j),
      fun t j ↦ ?_⟩
    simpa only [genLoheMatrixCharSymbol, hrhs, LinearIsometryEquiv.apply_symm_apply] using
      hasDerivAt_rankTwoEquiv (hsol.hasDerivAt t j)

/-- Right-hand side of the Lohe matrix model `\eqref{C-8}` on `U(d)`. -/
def loheMatrixRHS {N d : ℕ} (κ : ℝ) (H : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (U : Fin N → Matrix (Fin d) (Fin d) ℂ) (j : Fin N) : Matrix (Fin d) (Fin d) ℂ :=
  (-I) • (H j * U j) +
    ((κ / (2 * (N : ℝ)) : ℝ)) • ∑ k : Fin N, (U k * (U j)ᴴ * U j - U j * (U k)ᴴ * U j)

/-- Global Cauchy-problem solution predicate for the Lohe matrix model `\eqref{C-8}`. -/
def IsLoheMatrixSol {N d : ℕ} (κ : ℝ) (H : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ) (U : ℝ → Fin N → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ j, (H j).IsHermitian) ∧ (∀ j, U₀ j ∈ Matrix.unitaryGroup (Fin d) ℂ) ∧
    (∀ j, U 0 j = U₀ j) ∧ ∀ t j, HasDerivAt (fun s ↦ U s j) (loheMatrixRHS κ H (U t) j) t

/-- Definitional characterization of `IsLoheMatrixSol`. -/
@[simp, grind =]
theorem isLoheMatrixSol_iff {N d : ℕ} (κ : ℝ) (H : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ) (U : ℝ → Fin N → Matrix (Fin d) (Fin d) ℂ) :
    IsLoheMatrixSol κ H U₀ U ↔
      (∀ j, (H j).IsHermitian) ∧ (∀ j, U₀ j ∈ Matrix.unitaryGroup (Fin d) ℂ) ∧
        (∀ j, U 0 j = U₀ j) ∧ ∀ t j, HasDerivAt (fun s ↦ U s j) (loheMatrixRHS κ H (U t) j) t :=
  Iff.rfl

/-- Construct a rank-4 natural frequency tensor `[d, d]` representing left multiplication by
`-I • H` for a Hermitian matrix `H`. -/
def natFreqTensorOfHermitianMul {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian) :
    NatFreqTensor [d, d] where
  toMatrix := Matrix.of fun α β ↦
    let p := TensorIdx.prodFinEquiv d d α; let q := TensorIdx.prodFinEquiv d d β
    if p.2 = q.2 then -I * H p.1 q.1 else 0
  skewHermitian := by
    ext α β; simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.neg_apply]
    by_cases h : (TensorIdx.prodFinEquiv d d α).2 = (TensorIdx.prodFinEquiv d d β).2
    · have hHji : star (H (TensorIdx.prodFinEquiv d d β).1 (TensorIdx.prodFinEquiv d d α).1) =
          H (TensorIdx.prodFinEquiv d d α).1 (TensorIdx.prodFinEquiv d d β).1 :=
        congr_fun (congr_fun hH _) _
      simp only [h, ↓reduceIte, Complex.star_def, map_mul, map_neg, Complex.conj_I]
      rw [← Complex.star_def, hHji]; ring
    · have h' : (TensorIdx.prodFinEquiv d d β).2 ≠ (TensorIdx.prodFinEquiv d d α).2 := mt Eq.symm h
      simp only [h, h', ↓reduceIte, star_zero, neg_zero]

private lemma natFreqMatrixApply_ofHermitianMul {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ)
    (hH : H.IsHermitian) (M : Matrix (Fin d) (Fin d) ℂ) :
    natFreqMatrixApply (natFreqTensorOfHermitianMul H hH) M = (-I) • (H * M) := by
  ext a b; rw [natFreqMatrixApply_apply]
  simp only [natFreqTensorOfHermitianMul, Matrix.of_apply, Equiv.apply_symm_apply, ite_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun c _ ↦ by ring

private lemma mem_unitaryGroup_of_conjTranspose_mul_eq_one {d : ℕ}
    {U : Matrix (Fin d) (Fin d) ℂ} (h : Uᴴ * U = 1) : U ∈ Matrix.unitaryGroup (Fin d) ℂ :=
  Matrix.mem_unitaryGroup_iff.2 ((Matrix.mul_eq_one_comm_of_equiv (Equiv.refl (Fin d))).2 h)

private lemma rankTwo_gram_deriv {N d : ℕ} (κ₀₁ κ₁₀ : ℝ) (H : Matrix (Fin d) (Fin d) ℂ)
    (hH : H.IsHermitian) (U : Fin N → Matrix (Fin d) (Fin d) ℂ) (j : Fin N) :
    let M := U j; let G := Mᴴ * M - 1
    let R := fullGenLoheMatrixRHS 0 κ₀₁ κ₁₀ 0 (fun _ ↦ natFreqTensorOfHermitianMul H hH) U j
    Rᴴ * M + Mᴴ * R = ((κ₁₀ / (N : ℝ) : ℝ)) •
      ∑ k : Fin N, (((U k)ᴴ * M - Mᴴ * U k) * G - G * ((U k)ᴴ * M - Mᴴ * U k)) := by
  intro M G R
  have hfree : ((-I) • (H * M))ᴴ * M + Mᴴ * ((-I) • (H * M)) = 0 := by
    simp only [Matrix.conjTranspose_smul, Complex.star_def, map_neg, Complex.conj_I, neg_neg,
      Matrix.conjTranspose_mul, hH.eq, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    module
  have h01 : ∑ k : Fin N, ((U k * Mᴴ * M - M * (U k)ᴴ * M)ᴴ * M +
      Mᴴ * (U k * Mᴴ * M - M * (U k)ᴴ * M)) = 0 := Finset.sum_eq_zero fun k _ ↦ by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  have h10 : ∑ k : Fin N, ((M * Mᴴ * U k - M * (U k)ᴴ * M)ᴴ * M +
      Mᴴ * (M * Mᴴ * U k - M * (U k)ᴴ * M)) =
      ∑ k : Fin N, (((U k)ᴴ * M - Mᴴ * U k) * G - G * ((U k)ᴴ * M - Mᴴ * U k)) :=
    Finset.sum_congr rfl fun k _ ↦ by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
        G, M, one_mul, mul_one]; abel
  have hR : R = (-I) • (H * M) + ((κ₀₁ / (N : ℝ) : ℝ)) • ∑ k : Fin N,
        (U k * Mᴴ * M - M * (U k)ᴴ * M) +
      ((κ₁₀ / (N : ℝ) : ℝ)) • ∑ k : Fin N, (M * Mᴴ * U k - M * (U k)ᴴ * M) := by
    simp [R, fullGenLoheMatrixRHS, natFreqMatrixApply_ofHermitianMul, M]
  have hsmulM : ∀ (r : ℝ) (X : Matrix (Fin d) (Fin d) ℂ), r • X = (r : ℂ) • X := fun _ _ ↦ rfl
  have h01' : (((κ₀₁ / (N : ℝ) : ℝ)) • ∑ k : Fin N, (U k * Mᴴ * M - M * (U k)ᴴ * M))ᴴ * M +
      Mᴴ * (((κ₀₁ / (N : ℝ) : ℝ)) • ∑ k : Fin N, (U k * Mᴴ * M - M * (U k)ᴴ * M)) = 0 := by
    rw [hsmulM, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, ← smul_add, Matrix.conjTranspose_sum, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib, h01, smul_zero]
  have h10' : (((κ₁₀ / (N : ℝ) : ℝ)) • ∑ k : Fin N, (M * Mᴴ * U k - M * (U k)ᴴ * M))ᴴ * M +
      Mᴴ * (((κ₁₀ / (N : ℝ) : ℝ)) • ∑ k : Fin N, (M * Mᴴ * U k - M * (U k)ᴴ * M)) =
      ((κ₁₀ / (N : ℝ) : ℝ)) • ∑ k : Fin N,
        (((U k)ᴴ * M - Mᴴ * U k) * G - G * ((U k)ᴴ * M - Mᴴ * U k)) := by
    rw [hsmulM, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, ← smul_add, ← hsmulM, Matrix.conjTranspose_sum, Finset.sum_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib, h10]
  calc Rᴴ * M + Mᴴ * R
      = (((-I) • (H * M))ᴴ * M + Mᴴ * ((-I) • (H * M))) +
          ((((κ₀₁ / (N : ℝ) : ℝ)) • ∑ k : Fin N, (U k * Mᴴ * M - M * (U k)ᴴ * M))ᴴ * M +
            Mᴴ * (((κ₀₁ / (N : ℝ) : ℝ)) • ∑ k : Fin N, (U k * Mᴴ * M - M * (U k)ᴴ * M))) +
          ((((κ₁₀ / (N : ℝ) : ℝ)) • ∑ k : Fin N, (M * Mᴴ * U k - M * (U k)ᴴ * M))ᴴ * M +
            Mᴴ * (((κ₁₀ / (N : ℝ) : ℝ)) • ∑ k : Fin N, (M * Mᴴ * U k - M * (U k)ᴴ * M))) := by
        rw [hR, Matrix.conjTranspose_add, Matrix.conjTranspose_add, Matrix.add_mul,
          Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]; abel
    _ = ((κ₁₀ / (N : ℝ) : ℝ)) • ∑ k : Fin N,
          (((U k)ᴴ * M - Mᴴ * U k) * G - G * ((U k)ᴴ * M - Mᴴ * U k)) := by
        rw [hfree, h01', h10', zero_add, zero_add]

private lemma unitary_conservation_of_rankTwo_ode {N d : ℕ} (κ₀₁ κ₁₀ : ℝ)
    (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (hH : ∀ j, (H j).IsHermitian)
    {U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ} (hU₀ : ∀ j, U₀ j ∈ Matrix.unitaryGroup (Fin d) ℂ)
    {U : ℝ → Fin N → Matrix (Fin d) (Fin d) ℂ} (hinit : ∀ j, U 0 j = U₀ j)
    (hderiv : ∀ t j, HasDerivAt (fun s ↦ U s j)
      (fullGenLoheMatrixRHS 0 κ₀₁ κ₁₀ 0
        (fun k ↦ natFreqTensorOfHermitianMul (H k) (hH k)) (U t) j) t)
    (t : ℝ) (j : Fin N) : U t j ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  have hcont : ∀ k, Continuous (fun s ↦ U s k) := fun k ↦
    continuous_iff_continuousAt.2 fun s ↦ (hderiv s k).continuousAt
  let G : ℝ → Matrix (Fin d) (Fin d) ℂ := fun s ↦ (U s j)ᴴ * U s j - 1
  let A_k : ℝ → Fin N → Matrix (Fin d) (Fin d) ℂ := fun s k ↦
    (U s k)ᴴ * U s j - (U s j)ᴴ * U s k
  let G' : ℝ → Matrix (Fin d) (Fin d) ℂ := fun s ↦
    ((κ₁₀ / (N : ℝ) : ℝ)) • ∑ k : Fin N, (A_k s k * G s - G s * A_k s k)
  have hG_deriv : ∀ s, HasDerivAt G (G' s) s := fun s ↦ by
    refine (((hasDerivAt_conjTranspose (hderiv s j)).mul (hderiv s j)).sub_const 1).congr_deriv ?_
    have heq := rankTwo_gram_deriv κ₀₁ κ₁₀ (H j) (hH j) (U s) j
    have hRHS_eq : fullGenLoheMatrixRHS 0 κ₀₁ κ₁₀ 0
          (fun k ↦ natFreqTensorOfHermitianMul (H k) (hH k)) (U s) j =
        fullGenLoheMatrixRHS 0 κ₀₁ κ₁₀ 0
          (fun _ ↦ natFreqTensorOfHermitianMul (H j) (hH j)) (U s) j := by
      simp [fullGenLoheMatrixRHS]
    rwa [hRHS_eq]
  have h0 : ‖G 0‖ ^ 2 = 0 := by
    have hu := (Matrix.mem_unitaryGroup_iff').1 (hU₀ j)
    simp only [G, hinit j, Matrix.star_eq_conjTranspose] at *
    rw [hu, sub_self, norm_zero, sq, mul_zero]
  let C : ℝ → ℝ := fun s ↦ 8 * |κ₁₀ / (N : ℝ)| * ∑ k : Fin N, ‖U s k‖ * ‖U s j‖
  have hf_zero : ‖G t‖ ^ 2 = 0 := eq_zero_of_abs_deriv_le (f := fun s ↦ ‖G s‖ ^ 2)
    (hasDerivAt_matrix_norm_sq hG_deriv) h0 (fun _ ↦ sq_nonneg _)
    (continuous_const.mul (continuous_fin_sum fun k ↦ (hcont k).norm.mul (hcont j).norm))
    (fun s ↦ by
      have hG'le : ‖G' s‖ ≤ (4 * |κ₁₀ / (N : ℝ)| * ∑ k : Fin N, ‖U s k‖ * ‖U s j‖) * ‖G s‖ := by
        calc ‖G' s‖ = |κ₁₀ / (N : ℝ)| * ‖∑ k : Fin N, (A_k s k * G s - G s * A_k s k)‖ := by
              rw [norm_smul, Real.norm_eq_abs]
          _ ≤ |κ₁₀ / (N : ℝ)| * ∑ k : Fin N, ‖A_k s k * G s - G s * A_k s k‖ := by
              gcongr; exact norm_sum_le _ _
          _ ≤ |κ₁₀ / (N : ℝ)| * ∑ k : Fin N, (4 * (‖U s k‖ * ‖U s j‖) * ‖G s‖) := by
              gcongr with k _
              have hAk : ‖A_k s k‖ ≤ 2 * (‖U s k‖ * ‖U s j‖) :=
                (norm_sub_le _ _).trans ((add_le_add
                  ((Matrix.frobenius_norm_mul (U s k)ᴴ (U s j)).trans
                    (by rw [Matrix.frobenius_norm_conjTranspose]))
                  ((Matrix.frobenius_norm_mul (U s j)ᴴ (U s k)).trans
                    (by rw [Matrix.frobenius_norm_conjTranspose, mul_comm]))).trans_eq (by ring))
              calc ‖A_k s k * G s - G s * A_k s k‖
                  ≤ ‖A_k s k * G s‖ + ‖G s * A_k s k‖ := norm_sub_le _ _
                _ ≤ ‖A_k s k‖ * ‖G s‖ + ‖G s‖ * ‖A_k s k‖ := add_le_add
                    (Matrix.frobenius_norm_mul (A_k s k) (G s))
                    (Matrix.frobenius_norm_mul (G s) (A_k s k))
                _ ≤ 4 * (‖U s k‖ * ‖U s j‖) * ‖G s‖ := by nlinarith [norm_nonneg (G s)]
          _ = (4 * |κ₁₀ / (N : ℝ)| * ∑ k : Fin N, ‖U s k‖ * ‖U s j‖) * ‖G s‖ := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
      calc |2 * (⟪G s, G' s⟫_ℂ).re|
          ≤ 2 * ‖⟪G s, G' s⟫_ℂ‖ := by
            rw [abs_mul, abs_of_pos two_pos]
            exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) two_pos.le
        _ ≤ 2 * (‖G s‖ * ‖G' s‖) := mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) two_pos.le
        _ ≤ C s * ‖G s‖ ^ 2 := by
            calc 2 * (‖G s‖ * ‖G' s‖)
                ≤ 2 * (‖G s‖ * ((4 * |κ₁₀ / (N : ℝ)| * ∑ k : Fin N, ‖U s k‖ * ‖U s j‖) *
                    ‖G s‖)) := by gcongr
              _ = C s * ‖G s‖ ^ 2 := by dsimp [C]; ring) t
  exact mem_unitaryGroup_of_conjTranspose_mul_eq_one
    (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hf_zero)))

/-- Unitary invariance along the Lohe matrix model `\eqref{C-8}`: every solution stays in
`Matrix.unitaryGroup (Fin d) ℂ` for all `t : ℝ`. -/
theorem IsLoheMatrixSol.mem_unitaryGroup {N d : ℕ} {κ : ℝ}
    {H : Fin N → Matrix (Fin d) (Fin d) ℂ} {U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ}
    {U : ℝ → Fin N → Matrix (Fin d) (Fin d) ℂ} (hsol : IsLoheMatrixSol κ H U₀ U)
    (t : ℝ) (j : Fin N) : U t j ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  refine unitary_conservation_of_rankTwo_ode (κ / 2) 0 H hsol.1 hsol.2.1 hsol.2.2.1
    (fun s k ↦ ?_) t j
  have heq : fullGenLoheMatrixRHS 0 (κ / 2) 0 0
      (fun l ↦ natFreqTensorOfHermitianMul (H l) (hsol.1 l)) (U s) k =
      loheMatrixRHS κ H (U s) k := by
    simp [fullGenLoheMatrixRHS, natFreqMatrixApply_ofHermitianMul, loheMatrixRHS, div_div, mul_comm]
  exact heq ▸ hsol.2.2.2 s k

private lemma loheMatrixRHS_eq_fullGen {N d : ℕ} (κ κ₀₁ κ₁₀ : ℝ) (hκ : κ₀₁ + κ₁₀ = κ / 2)
    (H : Fin N → Matrix (Fin d) (Fin d) ℂ) (hH : ∀ j, (H j).IsHermitian)
    {U : Fin N → Matrix (Fin d) (Fin d) ℂ} (hU : ∀ j, U j ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (j : Fin N) :
    fullGenLoheMatrixRHS 0 κ₀₁ κ₁₀ 0 (fun k ↦ natFreqTensorOfHermitianMul (H k) (hH k)) U j =
      loheMatrixRHS κ H U j := by
  have hunit : ∀ k, U j * (U j)ᴴ * U k = U k * (U j)ᴴ * U j := fun k ↦ by
    have hL : U j * (U j)ᴴ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.1 (hU j)
    have hR : (U j)ᴴ * U j = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.1 (hU j)
    rw [hL, one_mul, Matrix.mul_assoc, hR, mul_one]
  simp only [fullGenLoheMatrixRHS, natFreqMatrixApply_ofHermitianMul, zero_div, zero_smul,
    add_zero, loheMatrixRHS]
  simp_rw [hunit]
  rw [add_assoc, ← add_smul, ← add_div, hκ, div_div, mul_comm (2 : ℝ) (N : ℝ)]

/-- Exact equivalence between the Lohe matrix model `\eqref{C-8}` and `IsLoheTensorODE` for any
off-diagonal coupling pair `(κ₀₁, κ₁₀)` satisfying `κ₀₁ + κ₁₀ = κ / 2`. -/
theorem isLoheMatrixSol_iff_isLoheTensorODE {N d : ℕ} {κ κ₀₁ κ₁₀ : ℝ}
    (hκ : κ₀₁ + κ₁₀ = κ / 2)
    {H : Fin N → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ j, (H j).IsHermitian)
    {U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ} (hU₀ : ∀ j, U₀ j ∈ Matrix.unitaryGroup (Fin d) ℂ)
    {U : ℝ → Fin N → Matrix (Fin d) (Fin d) ℂ} :
    IsLoheMatrixSol κ H U₀ U ↔
      IsLoheTensorODE (rankTwoCoupling 0 κ₀₁ κ₁₀ 0)
        (fun j ↦ natFreqTensorOfHermitianMul (H j) (hH j))
        (fun j ↦ (TensorSpace.rankTwoEquiv d d).symm (U₀ j))
        (fun t j ↦ (TensorSpace.rankTwoEquiv d d).symm (U t j)) := by
  have hRHS_eq : ∀ (V : Fin N → Matrix (Fin d) (Fin d) ℂ) (j : Fin N),
      TensorSpace.rankTwoEquiv d d (loheTensorRHS (rankTwoCoupling 0 κ₀₁ κ₁₀ 0)
        (fun k ↦ natFreqTensorOfHermitianMul (H k) (hH k))
        (fun k ↦ (TensorSpace.rankTwoEquiv d d).symm (V k)) j) =
        fullGenLoheMatrixRHS 0 κ₀₁ κ₁₀ 0 (fun k ↦ natFreqTensorOfHermitianMul (H k) (hH k)) V j :=
    fun V j ↦ by rw [rankTwoEquiv_loheTensorRHS]; rfl
  constructor
  · intro hsol
    refine ⟨fun j ↦ congrArg (TensorSpace.rankTwoEquiv d d).symm (hsol.2.2.1 j), fun t j ↦ ?_⟩
    have hunit := hRHS_eq (U t) j
    rw [loheMatrixRHS_eq_fullGen κ κ₀₁ κ₁₀ hκ H hH (hsol.mem_unitaryGroup t) j] at hunit
    have hunit' := congrArg (TensorSpace.rankTwoEquiv d d).symm hunit
    rw [LinearIsometryEquiv.symm_apply_apply] at hunit'
    have hd := hasDerivAt_of_norm_eq
      ((TensorSpace.rankTwoEquiv d d).symm.toLinearEquiv.toLinearMap.restrictScalars ℝ)
      (fun _ ↦ by dsimp; simp) (hsol.2.2.2 t j)
    dsimp at hd; exact hunit' ▸ hd
  · intro hsol
    have hderiv_full : ∀ t j, HasDerivAt (fun s ↦ U s j)
        (fullGenLoheMatrixRHS 0 κ₀₁ κ₁₀ 0 (fun k ↦ natFreqTensorOfHermitianMul (H k) (hH k))
          (U t) j) t := fun t j ↦ by
      simpa only [hRHS_eq, LinearIsometryEquiv.apply_symm_apply] using
        hasDerivAt_rankTwoEquiv (hsol.hasDerivAt t j)
    have hUinit : ∀ j, U 0 j = U₀ j :=
      fun j ↦ (TensorSpace.rankTwoEquiv d d).symm.injective (hsol.init j)
    refine ⟨hH, hU₀, hUinit, fun t j ↦ ?_⟩
    have hUt : ∀ k, U t k ∈ Matrix.unitaryGroup (Fin d) ℂ := fun k ↦
      unitary_conservation_of_rankTwo_ode κ₀₁ κ₁₀ H hH hU₀ hUinit hderiv_full t k
    simpa only [loheMatrixRHS_eq_fullGen κ κ₀₁ κ₁₀ hκ H hH hUt j] using hderiv_full t j

end MatrixModels

/-! ### 6. `U(2)` Pauli Reduction (`\eqref{D-1}` and `\eqref{D-2}`) -/

section PauliReduction

/-- `U(2)` phase-sphere parametrization `exp(-iθ) (i ∑_{k=1}^3 x_k σ_k + x_4 I₂)`. -/
def u2OfPhaseSphere (θ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) : Matrix (Fin 2) (Fin 2) ℂ :=
  Complex.exp (-I * (θ : ℂ)) • (I • TauCeti.pauli ![x 0, x 1, x 2] + (x 3 : ℂ) • 1)

/-- Explicit formula defining `u2OfPhaseSphere`. -/
theorem u2OfPhaseSphere_def (θ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    u2OfPhaseSphere θ x =
      Complex.exp (-I * (θ : ℂ)) • (I • TauCeti.pauli ![x 0, x 1, x 2] + (x 3 : ℂ) • 1) := rfl

private lemma u2OfPhaseSphere_conjTranspose (θ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (u2OfPhaseSphere θ x)ᴴ =
      Complex.exp (I * (θ : ℂ)) • (-I • TauCeti.pauli ![x 0, x 1, x 2] + (x 3 : ℂ) • 1) := by
  have hexp : star (Complex.exp (-I * (θ : ℂ))) = Complex.exp (I * (θ : ℂ)) := by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, neg_neg,
      Complex.conj_ofReal]
  have hH := (TauCeti.isHermitian_pauli ![x 0, x 1, x 2]).eq
  simp only [u2OfPhaseSphere, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
    Matrix.conjTranspose_one]
  rw [hexp, Complex.star_def, Complex.conj_I, hH, neg_smul]
  simp only [Complex.conj_ofReal]

private def quatImProd (a b : EuclideanSpace ℝ (Fin 4)) : Fin 3 → ℝ :=
  ![a 0, a 1, a 2] ⨯₃ ![b 0, b 1, b 2] + b 3 • ![a 0, a 1, a 2] - a 3 • ![b 0, b 1, b 2]

private lemma quatImProd_self (x : EuclideanSpace ℝ (Fin 4)) : quatImProd x x = 0 := by
  simp [quatImProd, cross_self]

private lemma quatImProd_zero_left (b : EuclideanSpace ℝ (Fin 4)) : quatImProd 0 b = 0 := by
  ext m; fin_cases m <;> simp [quatImProd, cross_apply]

private lemma quatImProd_add_left (a₁ a₂ b : EuclideanSpace ℝ (Fin 4)) :
    quatImProd (a₁ + a₂) b = quatImProd a₁ b + quatImProd a₂ b := by
  ext m; fin_cases m <;> simp [quatImProd, cross_apply] <;> ring

private lemma quatImProd_smul_left (r : ℝ) (a b : EuclideanSpace ℝ (Fin 4)) :
    quatImProd (r • a) b = r • quatImProd a b := by
  ext m; fin_cases m <;> simp [quatImProd, cross_apply] <;> ring

private lemma quatImProd_sub_left (a₁ a₂ b : EuclideanSpace ℝ (Fin 4)) :
    quatImProd (a₁ - a₂) b = quatImProd a₁ b - quatImProd a₂ b := by
  rw [sub_eq_add_neg, quatImProd_add_left, ← neg_one_smul ℝ a₂, quatImProd_smul_left]; module

private lemma u2Base_mul_conjTranspose (a b : EuclideanSpace ℝ (Fin 4)) :
    (I • TauCeti.pauli ![a 0, a 1, a 2] + (a 3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
        (-I • TauCeti.pauli ![b 0, b 1, b 2] + (b 3 : ℂ) • 1) =
      ((⟪b, a⟫_ℝ : ℂ)) • 1 + I • TauCeti.pauli (quatImProd a b) := by
  have hdot : ![a 0, a 1, a 2] ⬝ᵥ ![b 0, b 1, b 2] + a 3 * b 3 = ⟪b, a⟫_ℝ := by
    simp [PiLp.inner_apply, dotProduct, Fin.sum_univ_three, Fin.sum_univ_four]
  ext p q
  fin_cases p <;> fin_cases q <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, TauCeti.pauli_apply, quatImProd, cross_apply,
      ← hdot, dotProduct, Fin.sum_univ_three] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Gram identity `(u2OfPhaseSphere θ x)ᴴ * u2OfPhaseSphere θ x = ‖x‖^2 • 1`. -/
theorem u2OfPhaseSphere_conjTranspose_mul (θ : ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    (u2OfPhaseSphere θ x)ᴴ * u2OfPhaseSphere θ x = ((‖x‖ ^ 2 : ℝ) : ℂ) • 1 := by
  rw [u2OfPhaseSphere_conjTranspose, u2OfPhaseSphere_def, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← Complex.exp_add, ← add_mul, add_neg_cancel, zero_mul, Complex.exp_zero, one_smul]
  have hsym : (-I • TauCeti.pauli ![x 0, x 1, x 2] + (x 3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
      (I • TauCeti.pauli ![x 0, x 1, x 2] + (x 3 : ℂ) • 1) =
      (I • TauCeti.pauli ![x 0, x 1, x 2] + (x 3 : ℂ) • 1) *
      (-I • TauCeti.pauli ![x 0, x 1, x 2] + (x 3 : ℂ) • 1) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, TauCeti.pauli_mul_self]; ext p q; simp; ring
  rw [hsym, u2Base_mul_conjTranspose, quatImProd_self, real_inner_self_eq_norm_sq]; simp

/-- Unit sphere vectors map into `Matrix.unitaryGroup (Fin 2) ℂ` under `u2OfPhaseSphere`. -/
theorem u2OfPhaseSphere_mem_unitaryGroup {θ : ℝ} {x : EuclideanSpace ℝ (Fin 4)} (hx : ‖x‖ = 1) :
    u2OfPhaseSphere θ x ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
  mem_unitaryGroup_of_conjTranspose_mul_eq_one
    (by rw [u2OfPhaseSphere_conjTranspose_mul, hx, one_pow, Complex.ofReal_one, one_smul])

/-- Skew-symmetric `4 × 4` generator matrix induced by a frequency vector `ω : Fin 3 → ℝ`. -/
def omega4 (ω : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -ω 2, ω 1, -ω 0; ω 2, 0, -ω 0, -ω 1; -ω 1, ω 0, 0, -ω 2; ω 0, ω 1, ω 2, 0]

/-- Skew-symmetry `(omega4 ω)ᵀ = -omega4 ω`. -/
theorem omega4_transpose (ω : Fin 3 → ℝ) : (omega4 ω)ᵀ = -omega4 ω := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [omega4]

private lemma omega4_mulVec (ω : Fin 3 → ℝ) (v : Fin 4 → ℝ) :
    omega4 ω *ᵥ v = ![-ω 2 * v 1 + ω 1 * v 2 - ω 0 * v 3, ω 2 * v 0 - ω 0 * v 2 - ω 1 * v 3,
      -ω 1 * v 0 + ω 0 * v 1 - ω 2 * v 3, ω 0 * v 0 + ω 1 * v 1 + ω 2 * v 2] := by
  ext i; fin_cases i <;> simp [omega4, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

private lemma quatImProd_omega4 (ω : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    quatImProd (WithLp.toLp 2 (omega4 ω *ᵥ x.ofLp)) x = -(‖x‖ ^ 2) • ω := by
  have hn : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_four, sq]
  ext m; fin_cases m <;>
    simp [quatImProd, cross_apply, omega4_mulVec, hn] <;> ring

/-- Phase equation RHS of the coupled Kuramoto–swarm-sphere system `\eqref{D-2}`. -/
def quantumLohePhaseRHS {N : ℕ} (κ : ℝ) (ν : Fin N → ℝ)
    (θ : Fin N → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 4)) (i : Fin N) : ℝ :=
  ν i + (κ / (N : ℝ)) * ∑ k : Fin N, ⟪x i, x k⟫_ℝ * Real.sin (θ k - θ i)

/-- Sphere equation RHS of the coupled Kuramoto–swarm-sphere system `\eqref{D-2}`. -/
def quantumLoheSphereRHS {N : ℕ} (κ : ℝ) (ω : Fin N → Fin 3 → ℝ)
    (θ : Fin N → ℝ) (x : Fin N → EuclideanSpace ℝ (Fin 4)) (i : Fin N) :
    EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (omega4 (ω i) *ᵥ (x i).ofLp) +
    ((κ / (N : ℝ) : ℝ)) • ∑ k : Fin N, Real.cos (θ k - θ i) • (x k - ⟪x i, x k⟫_ℝ • x i)

/-- Global Cauchy-problem solution predicate for the coupled Kuramoto–swarm-sphere system
`\eqref{D-2}`. -/
def IsQuantumLoheSol {N : ℕ} (κ : ℝ) (ν : Fin N → ℝ) (ω : Fin N → Fin 3 → ℝ)
    (θ₀ : Fin N → ℝ) (x₀ : Fin N → EuclideanSpace ℝ (Fin 4))
    (θ : ℝ → Fin N → ℝ) (x : ℝ → Fin N → EuclideanSpace ℝ (Fin 4)) : Prop :=
  (∀ i, θ 0 i = θ₀ i) ∧ (∀ i, x 0 i = x₀ i) ∧
    (∀ t i, HasDerivAt (fun s ↦ θ s i) (quantumLohePhaseRHS κ ν (θ t) (x t) i) t) ∧
    (∀ t i, HasDerivAt (fun s ↦ x s i) (quantumLoheSphereRHS κ ω (θ t) (x t) i) t)

/-- Definitional characterization of `IsQuantumLoheSol`. -/
@[simp, grind =]
theorem isQuantumLoheSol_iff {N : ℕ} (κ : ℝ) (ν : Fin N → ℝ) (ω : Fin N → Fin 3 → ℝ)
    (θ₀ : Fin N → ℝ) (x₀ : Fin N → EuclideanSpace ℝ (Fin 4))
    (θ : ℝ → Fin N → ℝ) (x : ℝ → Fin N → EuclideanSpace ℝ (Fin 4)) :
    IsQuantumLoheSol κ ν ω θ₀ x₀ θ x ↔
      (∀ i, θ 0 i = θ₀ i) ∧ (∀ i, x 0 i = x₀ i) ∧
        (∀ t i, HasDerivAt (fun s ↦ θ s i) (quantumLohePhaseRHS κ ν (θ t) (x t) i) t) ∧
        (∀ t i, HasDerivAt (fun s ↦ x s i) (quantumLoheSphereRHS κ ω (θ t) (x t) i) t) :=
  Iff.rfl

private lemma inner_omega4_self (ω : Fin 3 → ℝ) (x : EuclideanSpace ℝ (Fin 4)) :
    ⟪x, WithLp.toLp 2 (omega4 ω *ᵥ x.ofLp)⟫_ℝ = 0 := by
  simp [PiLp.inner_apply, Fin.sum_univ_four, omega4_mulVec]; ring

/-- Sphere norm conservation `‖x t i‖ = 1` along any solution of `\eqref{D-2}` starting on `S³`.
-/
theorem IsQuantumLoheSol.norm_eq_one {N : ℕ} {κ : ℝ} {ν : Fin N → ℝ} {ω : Fin N → Fin 3 → ℝ}
    {θ₀ : Fin N → ℝ} {x₀ : Fin N → EuclideanSpace ℝ (Fin 4)} (hx₀ : ∀ i, ‖x₀ i‖ = 1)
    {θ : ℝ → Fin N → ℝ} {x : ℝ → Fin N → EuclideanSpace ℝ (Fin 4)}
    (hsol : IsQuantumLoheSol κ ν ω θ₀ x₀ θ x) (t : ℝ) (i : Fin N) : ‖x t i‖ = 1 := by
  have hcont_θ : ∀ k, Continuous (fun s ↦ θ s k) := fun k ↦
    continuous_iff_continuousAt.2 fun s ↦ (hsol.2.2.1 s k).continuousAt
  have hcont_x : ∀ k, Continuous (fun s ↦ x s k) := fun k ↦
    continuous_iff_continuousAt.2 fun s ↦ (hsol.2.2.2 s k).continuousAt
  let r : ℝ → ℝ := fun s ↦
    (κ / (N : ℝ)) * ∑ k : Fin N, Real.cos (θ s k - θ s i) * ⟪x s i, x s k⟫_ℝ
  have hdu : ∀ s, HasDerivAt (fun y ↦ ‖x y i‖ ^ 2) (2 * r s * (1 - ‖x s i‖ ^ 2)) s := fun s ↦ by
    have hinner : ⟪x s i, quantumLoheSphereRHS κ ω (θ s) (x s) i⟫_ℝ = r s * (1 - ‖x s i‖ ^ 2) := by
      rw [quantumLoheSphereRHS, inner_add_right, inner_omega4_self, zero_add, inner_smul_right,
        inner_sum, mul_assoc, Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_right, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
    exact (hsol.2.2.2 s i).norm_sq.congr_deriv (by rw [hinner]; ring)
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 <| by
    simpa using norm_eq_one_of_sq_deriv (by simp [hsol.2.1 i, hx₀ i])
      (continuous_const.mul (continuous_fin_sum fun k ↦
        (Real.continuous_cos.comp ((hcont_θ k).sub (hcont_θ i))).mul
          ((hcont_x i).inner (hcont_x k)))) hdu t

private def u2BaseCLM : EuclideanSpace ℝ (Fin 4) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ I • TauCeti.pauli ![x 0, x 1, x 2] + (x 3 : ℂ) • 1
      map_add' := fun x y ↦ by
        ext i j; fin_cases i <;> fin_cases j <;> simp [TauCeti.pauli_apply] <;> ring
      map_smul' := fun r x ↦ by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [TauCeti.pauli_apply, Complex.real_smul] <;> ring } 2
    (fun x ↦ by
      have hsq : ‖I • TauCeti.pauli ![x 0, x 1, x 2] + (x 3 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ^
          2 = 2 * ‖x‖ ^ 2 := by
        rw [Matrix.frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_two, EuclideanSpace.norm_sq_eq]
        simp [TauCeti.pauli_apply, Complex.normSq_apply, Fin.sum_univ_two, Fin.sum_univ_four,
          Real.norm_eq_abs, sq_abs]
        ring
      change ‖I • TauCeti.pauli ![x 0, x 1, x 2] + (x 3 : ℂ) • 1‖ ≤ 2 * ‖x‖
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), hsq, mul_pow]
      nlinarith [sq_nonneg ‖x‖])

private lemma u2OfPhaseSphere_pair_sub (θi θk : ℝ) (xi xk : EuclideanSpace ℝ (Fin 4)) :
    u2OfPhaseSphere θk xk * (u2OfPhaseSphere θi xi)ᴴ -
        u2OfPhaseSphere θi xi * (u2OfPhaseSphere θk xk)ᴴ =
      (2 * I) • ((-Real.sin (θk - θi) * ⟪xi, xk⟫_ℝ : ℂ) • 1 +
        (Real.cos (θk - θi) : ℂ) • TauCeti.pauli (quatImProd xk xi)) := by
  have hexp : ∀ a b : ℝ, Complex.exp (-I * (a : ℂ)) * Complex.exp (I * (b : ℂ)) =
      Complex.exp (((-(a - b) : ℝ) : ℂ) * I) := fun a b ↦ by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hanti : quatImProd xi xk = -quatImProd xk xi := by
    simp only [quatImProd, ← cross_anticomm ![xk 0, xk 1, xk 2] ![xi 0, xi 1, xi 2]]; abel
  rw [u2OfPhaseSphere_conjTranspose, u2OfPhaseSphere_conjTranspose, u2OfPhaseSphere_def,
    u2OfPhaseSphere_def, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, smul_smul, hexp θk θi, hexp θi θk, u2Base_mul_conjTranspose xk xi,
    u2Base_mul_conjTranspose xi xk, real_inner_comm xk xi, hanti, map_neg, smul_neg,
    show -(θi - θk) = θk - θi by ring, Complex.exp_mul_I, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  ext p q; simp; ring

private lemma u2OfPhaseSphere_deriv_mul (θ θ' : ℝ) (x x' : EuclideanSpace ℝ (Fin 4)) :
    I • ((Complex.exp (-I * (θ : ℂ)) * (-I * (θ' : ℂ))) • u2BaseCLM x +
        Complex.exp (-I * (θ : ℂ)) • u2BaseCLM x') * (u2OfPhaseSphere θ x)ᴴ =
      (((θ' * ‖x‖ ^ 2 : ℝ) : ℂ) + I * (⟪x', x⟫_ℝ : ℂ)) • 1 - TauCeti.pauli (quatImProd x' x) := by
  have hUUh : u2BaseCLM x * (-I • TauCeti.pauli ![x 0, x 1, x 2] + (x 3 : ℂ) • 1) =
      ((‖x‖ ^ 2 : ℝ) : ℂ) • 1 := by
    change (I • TauCeti.pauli ![x 0, x 1, x 2] + (x 3 : ℂ) • 1) * _ = _
    rw [u2Base_mul_conjTranspose, quatImProd_self, real_inner_self_eq_norm_sq]; simp
  have hexp1 : Complex.exp (-I * (θ : ℂ)) * Complex.exp (I * (θ : ℂ)) = 1 := by
    rw [← Complex.exp_add, ← add_mul, neg_add_cancel, zero_mul, Complex.exp_zero]
  rw [u2OfPhaseSphere_conjTranspose, Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, smul_smul]
  simp only [mul_left_comm, mul_assoc, hexp1, mul_one, one_smul, hUUh]
  change I • ((-I * (θ' : ℂ)) • ((‖x‖ ^ 2 : ℝ) : ℂ) • 1 +
      (I • TauCeti.pauli ![x' 0, x' 1, x' 2] + (x' 3 : ℂ) • 1) *
        (-I • TauCeti.pauli ![x 0, x 1, x 2] + (x 3 : ℂ) • 1)) = _
  rw [u2Base_mul_conjTranspose, real_inner_comm x x']
  ext p q; fin_cases p <;> fin_cases q <;> simp <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Exact reduction from the coupled Kuramoto–swarm-sphere system `\eqref{D-2}` to the Lohe matrix
model on `U(2)` (`\eqref{D-1}` / `\eqref{C-8}`): if `(θ, x)` with `‖x₀ i‖ = 1` solves
`IsQuantumLoheSol`, then `U t i := u2OfPhaseSphere (θ t i) (x t i)` solves `IsLoheMatrixSol` with
`H i = TauCeti.pauli (ω i) + (ν i : ℂ) • 1` and satisfies `\eqref{D-1}`. -/
theorem IsQuantumLoheSol.to_isLoheMatrixSol {N : ℕ} {κ : ℝ} {ν : Fin N → ℝ}
    {ω : Fin N → Fin 3 → ℝ} {θ₀ : Fin N → ℝ} {x₀ : Fin N → EuclideanSpace ℝ (Fin 4)}
    (hx₀ : ∀ i, ‖x₀ i‖ = 1) {θ : ℝ → Fin N → ℝ} {x : ℝ → Fin N → EuclideanSpace ℝ (Fin 4)}
    (hsol : IsQuantumLoheSol κ ν ω θ₀ x₀ θ x) :
    let H : Fin N → Matrix (Fin 2) (Fin 2) ℂ := fun i ↦ TauCeti.pauli (ω i) + (ν i : ℂ) • 1
    let U₀ : Fin N → Matrix (Fin 2) (Fin 2) ℂ := fun i ↦ u2OfPhaseSphere (θ₀ i) (x₀ i)
    let U : ℝ → Fin N → Matrix (Fin 2) (Fin 2) ℂ := fun t i ↦ u2OfPhaseSphere (θ t i) (x t i)
    IsLoheMatrixSol κ H U₀ U ∧
      ∀ t i, I • loheMatrixRHS κ H (U t) i * (U t i)ᴴ =
        H i + ((I * (κ : ℂ) / (2 * (N : ℂ)))) •
          ∑ k : Fin N, (U t k * (U t i)ᴴ - U t i * (U t k)ᴴ) := by
  intro H U₀ U
  have hH : ∀ i, (H i).IsHermitian := fun i ↦ by
    ext a b; fin_cases a <;> fin_cases b <;> simp [H, TauCeti.pauli_apply, Complex.ext_iff]
  have hU₀ : ∀ i, U₀ i ∈ Matrix.unitaryGroup (Fin 2) ℂ :=
    fun i ↦ u2OfPhaseSphere_mem_unitaryGroup (hx₀ i)
  have hnorm : ∀ t i, ‖x t i‖ = 1 := fun t i ↦ hsol.norm_eq_one hx₀ t i
  have hD1_eq : ∀ t i, I • loheMatrixRHS κ H (U t) i * (U t i)ᴴ =
      H i + ((I * (κ : ℂ) / (2 * (N : ℂ)))) •
        ∑ k : Fin N, (U t k * (U t i)ᴴ - U t i * (U t k)ᴴ) := fun t i ↦ by
    have hUUh : U t i * (U t i)ᴴ = 1 := by
      simpa only [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.1 (u2OfPhaseSphere_mem_unitaryGroup (hnorm t i))
    have hH_mul : I • ((-I) • (H i * U t i)) * (U t i)ᴴ = H i := by
      simp only [Matrix.mul_assoc, hUUh, mul_one, smul_smul, mul_neg,
        Complex.I_mul_I, neg_neg, one_smul]
    have hsum : (∑ k : Fin N, (U t k * (U t i)ᴴ * U t i - U t i * (U t k)ᴴ * U t i)) * (U t i)ᴴ =
        ∑ k : Fin N, (U t k * (U t i)ᴴ - U t i * (U t k)ᴴ) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [Matrix.sub_mul, Matrix.mul_assoc, hUUh, mul_one]
    have hsm0 : ∀ (r : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ), r • M = (r : ℂ) • M := fun _ _ ↦ rfl
    have hcoeff : I * ((κ / (2 * (N : ℝ)) : ℝ) : ℂ) = I * (κ : ℂ) / (2 * (N : ℂ)) := by
      push_cast; ring
    rw [loheMatrixRHS, smul_add, Matrix.add_mul, hH_mul, Matrix.smul_mul, Matrix.smul_mul,
      hsum, hsm0, smul_smul, hcoeff]
  have hderiv_U : ∀ t i, HasDerivAt (fun s ↦ U s i) (loheMatrixRHS κ H (U t) i) t := by
    intro t i
    have hexp := (((hsol.2.2.1 t i).ofReal_comp).const_mul (-I)).cexp
    have hbase := u2BaseCLM.hasFDerivAt.comp_hasDerivAt t (hsol.2.2.2 t i)
    have hprod := hexp.smul hbase
    set U' := (Complex.exp (-I * (θ t i : ℂ)) *
        (-I * (quantumLohePhaseRHS κ ν (θ t) (x t) i : ℂ))) • u2BaseCLM (x t i) +
      Complex.exp (-I * (θ t i : ℂ)) • u2BaseCLM (quantumLoheSphereRHS κ ω (θ t) (x t) i)
    have hU'h : I • U' * (U t i)ᴴ = I • loheMatrixRHS κ H (U t) i * (U t i)ᴴ := by
      rw [u2OfPhaseSphere_deriv_mul, hD1_eq]
      have hsub_inner : ⟪quantumLoheSphereRHS κ ω (θ t) (x t) i, x t i⟫_ℝ = 0 := by
        have h0 : ⟪WithLp.toLp 2 (omega4 (ω i) *ᵥ (x t i).ofLp), x t i⟫_ℝ = 0 := by
          rw [real_inner_comm]; exact inner_omega4_self _ _
        rw [quantumLoheSphereRHS, inner_add_left, h0, zero_add, inner_smul_left, conj_trivial,
          sum_inner]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦ ?_)
        rw [inner_smul_left, conj_trivial, inner_sub_left, inner_smul_left, conj_trivial,
          real_inner_self_eq_norm_sq, hnorm t i, one_pow, mul_one, real_inner_comm, sub_self,
          mul_zero]
      have hvec_eq : quatImProd (quantumLoheSphereRHS κ ω (θ t) (x t) i) (x t i) =
          -ω i + (κ / (N : ℝ)) • ∑ k : Fin N, Real.cos (θ t k - θ t i) •
            quatImProd (x t k) (x t i) := by
        rw [quantumLoheSphereRHS, quatImProd_add_left, quatImProd_omega4, hnorm t i, one_pow,
          neg_smul, one_smul, quatImProd_smul_left]
        congr 2
        induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
        | empty => simp [quatImProd_zero_left]
        | insert k s hk ih =>
          rw [Finset.sum_insert hk, Finset.sum_insert hk, quatImProd_add_left, ih]
          congr 1; rw [quatImProd_smul_left, quatImProd_sub_left, quatImProd_smul_left,
            quatImProd_self, smul_zero, sub_zero]
      rw [hsub_inner, Complex.ofReal_zero, mul_zero, add_zero, hnorm t i, one_pow, mul_one,
        hvec_eq, map_add, map_neg, map_smul]
      have hc : (I * (κ : ℂ) / (2 * (N : ℂ))) * (2 * I) = -((κ : ℂ) / (N : ℂ)) := by
        rcases eq_or_ne (N : ℂ) 0 with h0 | h0
        · simp [h0]
        · field_simp [h0]; ring_nf; simp [Complex.I_sq]
      dsimp only [U]
      simp only [u2OfPhaseSphere_pair_sub, quantumLohePhaseRHS, H, Finset.smul_sum, smul_add,
        smul_smul]
      have hp1 : (κ / (N : ℝ)) • TauCeti.pauli (∑ k : Fin N,
          Real.cos (θ t k - θ t i) • quatImProd (x t k) (x t i)) =
          ((κ : ℂ) / (N : ℂ)) • ∑ k : Fin N, (Real.cos (θ t k - θ t i) : ℂ) •
            TauCeti.pauli (quatImProd (x t k) (x t i)) := by
        have hsm : ∀ (r : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ), r • M = (r : ℂ) • M := fun _ _ ↦ rfl
        rw [map_sum, hsm, Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [map_smul, hsm, Complex.ofReal_div, Complex.ofReal_natCast]
      rw [hp1, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
        Complex.ofReal_sum, Finset.mul_sum, add_smul, Finset.smul_sum]
      have hsin_c : ∀ k : Fin N,
          (I * (κ : ℂ) / (2 * (N : ℂ))) * (2 * I * (-((Real.sin (θ t k - θ t i) : ℝ) : ℂ) *
            (⟪x t i, x t k⟫_ℝ : ℂ))) =
          ((κ : ℂ) / (N : ℂ)) * ((⟪x t i, x t k⟫_ℝ : ℂ) * (Real.sin (θ t k - θ t i) : ℂ)) :=
        fun k ↦ by rw [← mul_assoc, hc]; ring
      have hcos_c : ∀ k : Fin N,
          (I * (κ : ℂ) / (2 * (N : ℂ))) * (2 * I * (Real.cos (θ t k - θ t i) : ℂ)) =
          -(((κ : ℂ) / (N : ℂ)) * (Real.cos (θ t k - θ t i) : ℂ)) :=
        fun k ↦ by rw [← mul_assoc, hc]; ring
      simp_rw [Complex.ofReal_mul, Finset.sum_add_distrib, hsin_c, hcos_c, neg_smul,
        Finset.sum_neg_distrib, ← Finset.sum_smul, smul_smul]
      abel
    have hU'_eq : U' = loheMatrixRHS κ H (U t) i := by
      have h1 := congrArg (fun M ↦ (-I) • M * U t i) hU'h
      have hUhU : (U t i)ᴴ * U t i = 1 := by
        simpa only [Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff'.1 (u2OfPhaseSphere_mem_unitaryGroup (hnorm t i))
      simpa only [Matrix.smul_mul, Matrix.mul_assoc, smul_smul, hUhU, mul_one,
        show (-I) * I = 1 by ring_nf; simp [Complex.I_sq], one_smul] using h1
    rw [← hU'_eq]
    exact (hprod.congr_deriv (add_comm _ _)).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  exact ⟨⟨hH, hU₀, fun i ↦ by simp [U, U₀, hsol.1 i, hsol.2.1 i], hderiv_U⟩, hD1_eq⟩

end PauliReduction

end Papers.arxiv_2112_14272
