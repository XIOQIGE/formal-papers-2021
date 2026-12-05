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

public import Papers.arxiv_2112_14272.MultipleTensor
public import Papers.arxiv_2112_14272.ZeroFreeFlow
public import Papers.arxiv_2112_14272.DoubleMatrix
public import Papers.arxiv_2112_14272.LowRankWeakCoupling
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Papers.arxiv_2112_14272.LowRankReductions
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Gradient Flow Formulation of Zero-Free-Flow Lohe Tensor Models (Section 5.4)

This module formalizes Section 5.4 of Seung-Yeal Ha, Dohyun Kim, and Hansol Park,
*An algebraic approach for the weak coupling of multiple Lohe tensor models* (`arXiv:2112.14272v1`):

- **Ensemble potentials and tensor-product factorizations** (`main.tex` lines 1504–1552):
  - `TensorEnsemble N d := PiLp 2 (fun _ : Fin N ↦ TensorSpace d)`, `lohePotential`
    (`\eqref{E-20}`), `doubleLohePotential`, and `multiLohePotential`.
  - Unconditional complex and real tensor-product potential factorizations
    (`lohePotential_tensorProd_complex`, `lohePotential_tensorProdFin_complex`,
    `lohePotential_tensorProd_eq_doubleLohePotential`,
    `lohePotential_tensorProdFin_eq_multiLohePotential`).
- **Fréchet / Hilbert gradients and Riemannian tangent projection** (`main.tex` lines 1509–1552):
  - Explicit `HasGradientAt` and `gradient` formulas (`hasGradientAt_lohePotential`,
    `hasGradientAt_doubleLohePotential_left`, `hasGradientAt_doubleLohePotential_right`,
    `hasGradientAt_multiLohePotential`, `hasGradientAt_lohePotential_tensorProdFin`).
  - Canonical `ℝ`-linear cubic Riemannian tangent operator `loheCubicProj`, **Theorem 5.2**
    (`doubleTensor_gradientFlow_theorem`), its **`n`-factor Corollary**
    (`multiTensor_gradientFlow_corollary`), and zero-free-flow potential monotonicity
    (`multiLohePotential_deriv_nonneg`).
- **Remark instantiations and sign witness** (`main.tex` lines 1528–1539):
  - Orthogonal tangent projections and gradient-flow instantiations on `𝕊^{d₁-1} × 𝕊^{d₂-1}`
    (`sphereTangentProj_gradient_sphereDoublePotential`) and `U(d₁) × U(d₂)`
    (`unitaryTangentProj_gradient_fusedPotential`), plus the `𝕊¹` sign witness
    `sphere_gradient_sign_counterexample` confirming `+∇𝒱 = -∇(-𝒱)`.

## Source notes

- Section 5.4, Remark (`main.tex:1531, 1536`) writes `-\nabla \mathcal{V}` for `\eqref{E-20}`,
  whereas the right-hand sides equal `+\nabla \mathcal{V}|_{TM} = -\nabla(-\mathcal{V})|_{TM}`.
-/

public section

open Filter Metric Set Topology
open scoped Gradient InnerProductSpace Matrix Matrix.Norms.Frobenius

noncomputable section

namespace Papers.arxiv_2112_14272

/-! ### 1. Gradient Flow Formulation, Theorem 5.2, and Corollary (Section 5.4) -/

section GradientFlowFormulation

/-- Canonical `L²` Hilbert space of `N`-tensor ensembles `(T_1, …, T_N)` of shape `d`, carrying the
real Frobenius inner product `⟪X, Y⟫_ℝ = ∑ i, RCLike.re ⟪X i, Y i⟫_ℂ`. -/
abbrev TensorEnsemble (N : ℕ) (d : List ℕ) : Type :=
  PiLp 2 (fun _ : Fin N ↦ TensorSpace d)

private lemma tensorSpace_real_inner_eq_re {d : List ℕ} (X Y : TensorSpace d) :
    ⟪X, Y⟫_ℝ = RCLike.re ⟪X, Y⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, RCLike.re_eq_complex_re, Complex.re_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [Complex.inner, RCLike.inner_apply', mul_comm]

/-- Real inner product on `TensorEnsemble N d` equals `∑ i, RCLike.re ⟪X i, Y i⟫_ℂ`. -/
theorem tensorEnsemble_real_inner {N : ℕ} {d : List ℕ} (X Y : TensorEnsemble N d) :
    ⟪X, Y⟫_ℝ = ∑ i : Fin N, RCLike.re ⟪X i, Y i⟫_ℂ := by
  rw [PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ tensorSpace_real_inner_eq_re _ _

/-- Lohe tensor alignment potential `\eqref{E-20}` (`main.tex:1509`):
`𝒱(T) = (κ / (2 N)) ∑_{i, j} Re ⟪T_i, T_j⟫_ℂ`. -/
def lohePotential {N : ℕ} {d : List ℕ} (κ : ℝ) (T : TensorEnsemble N d) : ℝ :=
  (κ / (2 * (N : ℝ))) * ∑ i : Fin N, ∑ j : Fin N, RCLike.re ⟪T i, T j⟫_ℂ

/-- Explicit formula defining `lohePotential`. -/
theorem lohePotential_def {N : ℕ} {d : List ℕ} (κ : ℝ) (T : TensorEnsemble N d) :
    lohePotential κ T =
      (κ / (2 * (N : ℝ))) * ∑ i : Fin N, ∑ j : Fin N, RCLike.re ⟪T i, T j⟫_ℂ := by rfl

/-- `lohePotential` equals `(κ N / 2) ‖loheCentroid T‖²` when `0 < N`. -/
theorem lohePotential_eq_norm_sq_loheCentroid {N : ℕ} (hN : 0 < N) {d : List ℕ}
    (κ : ℝ) (T : TensorEnsemble N d) :
    lohePotential κ T = (κ * (N : ℝ) / 2) * ‖loheCentroid T.ofLp‖ ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have hcent : loheCentroid T.ofLp = ((1 / (N : ℝ) : ℝ)) • ∑ k : Fin N, T k := by
    ext α; rw [loheCentroid_apply]
    have hs : (∑ k : Fin N, T k) α = ∑ k : Fin N, T k α := by
      induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
      | empty => rfl
      | insert k s hk ih => simp only [Finset.sum_insert hk, PiLp.add_apply, ih]
    simp [hs]
  have hsq : ‖loheCentroid T.ofLp‖ ^ 2 =
      (1 / (N : ℝ)) ^ 2 * ∑ i : Fin N, ∑ j : Fin N, RCLike.re ⟪T i, T j⟫_ℂ := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ) (loheCentroid T.ofLp), hcent,
      inner_smul_left_eq_smul, inner_smul_right_eq_smul, Complex.real_smul, Complex.real_smul]
    simp only [sum_inner, inner_sum, RCLike.re_eq_complex_re]
    rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.re_sum]
    simp_rw [Complex.re_sum]
    rw [Finset.sum_comm]; ring
  rw [lohePotential_def, hsq]
  field_simp [hN0]

/-- Binary product potential `𝒱_2(T₁, T₂) = (κ / (2 N)) ∑_{i, j} Re (⟪T₁_i, T₁_j⟫ · ⟪T₂_i, T₂_j⟫)`
(`main.tex:1513, 1525`). -/
def doubleLohePotential {N : ℕ} {d₁ d₂ : List ℕ} (κ : ℝ)
    (T₁ : TensorEnsemble N d₁) (T₂ : TensorEnsemble N d₂) : ℝ :=
  (κ / (2 * (N : ℝ))) * ∑ i : Fin N, ∑ j : Fin N,
    RCLike.re (⟪T₁ i, T₁ j⟫_ℂ * ⟪T₂ i, T₂ j⟫_ℂ)

/-- Explicit formula defining `doubleLohePotential`. -/
theorem doubleLohePotential_def {N : ℕ} {d₁ d₂ : List ℕ} (κ : ℝ)
    (T₁ : TensorEnsemble N d₁) (T₂ : TensorEnsemble N d₂) :
    doubleLohePotential κ T₁ T₂ = (κ / (2 * (N : ℝ))) * ∑ i : Fin N, ∑ j : Fin N,
      RCLike.re (⟪T₁ i, T₁ j⟫_ℂ * ⟪T₂ i, T₂ j⟫_ℂ) := by rfl

/-- `n`-factor product potential `𝒱_n(T) = (κ / (2 N)) ∑_{i, j} Re (∏_ℓ ⟪T_ℓ_i, T_ℓ_j⟫)`
(`main.tex:1550`). -/
def multiLohePotential {N n : ℕ} {d : Fin n → List ℕ} (κ : ℝ)
    (T : ∀ ℓ, TensorEnsemble N (d ℓ)) : ℝ :=
  (κ / (2 * (N : ℝ))) * ∑ i : Fin N, ∑ j : Fin N,
    RCLike.re (∏ ℓ : Fin n, ⟪T ℓ i, T ℓ j⟫_ℂ)

/-- Explicit formula defining `multiLohePotential`. -/
theorem multiLohePotential_def {N n : ℕ} {d : Fin n → List ℕ} (κ : ℝ)
    (T : ∀ ℓ, TensorEnsemble N (d ℓ)) :
    multiLohePotential κ T = (κ / (2 * (N : ℝ))) * ∑ i : Fin N, ∑ j : Fin N,
      RCLike.re (∏ ℓ : Fin n, ⟪T ℓ i, T ℓ j⟫_ℂ) := by rfl

/-- Unconditional complex tensor-product expansion of `lohePotential` on `T₁ j ⊗ T₂ j`. -/
theorem lohePotential_tensorProd_complex {N : ℕ} {d₁ d₂ : List ℕ} (κ : ℝ)
    (T₁ : TensorEnsemble N d₁) (T₂ : TensorEnsemble N d₂) :
    lohePotential κ (WithLp.toLp 2 fun j ↦ TensorSpace.tensorProd (T₁ j) (T₂ j)) =
      (κ / (2 * (N : ℝ))) * ∑ i : Fin N, ∑ j : Fin N,
        RCLike.re (⟪T₁ i, T₁ j⟫_ℂ * ⟪T₂ i, T₂ j⟫_ℂ) := by
  simp only [lohePotential_def, TensorSpace.inner_tensorProd]

/-- Unconditional complex `n`-fold tensor-product expansion of `lohePotential` on `tensorProdFin`.
-/
theorem lohePotential_tensorProdFin_complex {N n : ℕ} {d : Fin n → List ℕ} (κ : ℝ)
    (T : ∀ ℓ, TensorEnsemble N (d ℓ)) :
    lohePotential κ (WithLp.toLp 2 fun j ↦ tensorProdFin (fun ℓ ↦ T ℓ j)) =
      (κ / (2 * (N : ℝ))) * ∑ i : Fin N, ∑ j : Fin N,
        RCLike.re (∏ ℓ : Fin n, ⟪T ℓ i, T ℓ j⟫_ℂ) := by
  simp only [lohePotential_def, inner_tensorProdFin]

/-- Unconditional binary equality `lohePotential κ (T₁ ⊗ T₂) = doubleLohePotential κ T₁ T₂`
(`main.tex:1513, 1525`). -/
theorem lohePotential_tensorProd_eq_doubleLohePotential {N : ℕ} {d₁ d₂ : List ℕ} (κ : ℝ)
    (T₁ : TensorEnsemble N d₁) (T₂ : TensorEnsemble N d₂) :
    lohePotential κ (WithLp.toLp 2 fun j ↦ TensorSpace.tensorProd (T₁ j) (T₂ j)) =
      doubleLohePotential κ T₁ T₂ :=
  lohePotential_tensorProd_complex κ T₁ T₂

/-- Binary factorwise real-part formula whenever at least one factor has real inner products. -/
theorem doubleLohePotential_eq_real_prod {N : ℕ} {d₁ d₂ : List ℕ} (κ : ℝ)
    (T₁ : TensorEnsemble N d₁) (T₂ : TensorEnsemble N d₂)
    (him : ∀ i j, (⟪T₁ i, T₁ j⟫_ℂ).im = 0 ∨ (⟪T₂ i, T₂ j⟫_ℂ).im = 0) :
    doubleLohePotential κ T₁ T₂ = (κ / (2 * (N : ℝ))) * ∑ i : Fin N, ∑ j : Fin N,
      RCLike.re ⟪T₁ i, T₁ j⟫_ℂ * RCLike.re ⟪T₂ i, T₂ j⟫_ℂ := by
  rw [doubleLohePotential_def]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.re_eq_complex_re, Complex.mul_re]
  rcases him i j with h1 | h2
  · simp [h1]
  · simp [h2]

/-- Binary potential factorization holds automatically when `T₁` or `T₂` consists of real tensors.
-/
theorem doubleLohePotential_of_isRealTensor {N : ℕ} {d₁ d₂ : List ℕ} (κ : ℝ)
    (T₁ : TensorEnsemble N d₁) (T₂ : TensorEnsemble N d₂)
    (hreal : (∀ j, (T₁ j).IsRealTensor) ∨ (∀ j, (T₂ j).IsRealTensor)) :
    doubleLohePotential κ T₁ T₂ = (κ / (2 * (N : ℝ))) * ∑ i : Fin N, ∑ j : Fin N,
      RCLike.re ⟪T₁ i, T₁ j⟫_ℂ * RCLike.re ⟪T₂ i, T₂ j⟫_ℂ :=
  doubleLohePotential_eq_real_prod κ T₁ T₂ fun i j ↦
    hreal.imp (fun h ↦ (h i).inner_im_eq_zero (h j)) (fun h ↦ (h i).inner_im_eq_zero (h j))

/-- Unconditional `n`-fold equality `lohePotential κ (⨂_ℓ T_ℓ) = multiLohePotential κ T`
(`main.tex:1550`). -/
theorem lohePotential_tensorProdFin_eq_multiLohePotential {N n : ℕ} {d : Fin n → List ℕ} (κ : ℝ)
    (T : ∀ ℓ, TensorEnsemble N (d ℓ)) :
    lohePotential κ (WithLp.toLp 2 fun j ↦ tensorProdFin (fun ℓ ↦ T ℓ j)) =
      multiLohePotential κ T :=
  lohePotential_tensorProdFin_complex κ T

/-- `n`-fold factorwise real-part formula whenever all factorwise inner products are real. -/
theorem multiLohePotential_eq_real_prod {N n : ℕ} {d : Fin n → List ℕ} (κ : ℝ)
    (T : ∀ ℓ, TensorEnsemble N (d ℓ)) (him : ∀ ℓ i j, (⟪T ℓ i, T ℓ j⟫_ℂ).im = 0) :
    multiLohePotential κ T = (κ / (2 * (N : ℝ))) * ∑ i : Fin N, ∑ j : Fin N,
      ∏ ℓ : Fin n, RCLike.re ⟪T ℓ i, T ℓ j⟫_ℂ := by
  rw [multiLohePotential_def]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hre : ∀ ℓ, ⟪T ℓ i, T ℓ j⟫_ℂ = ((RCLike.re ⟪T ℓ i, T ℓ j⟫_ℂ : ℝ) : ℂ) := fun ℓ ↦
    Complex.ext (by simp) (by rw [Complex.ofReal_im, him ℓ i j])
  have hprod : (∏ ℓ : Fin n, ⟪T ℓ i, T ℓ j⟫_ℂ) =
      ((∏ ℓ : Fin n, RCLike.re ⟪T ℓ i, T ℓ j⟫_ℂ : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]; exact Finset.prod_congr rfl fun ℓ _ ↦ hre ℓ
  rw [hprod, RCLike.re_eq_complex_re, Complex.ofReal_re]

/-- `n`-fold factorwise real-part formula for real tensors (`IsRealTensor`). -/
theorem multiLohePotential_of_isRealTensor {N n : ℕ} {d : Fin n → List ℕ} (κ : ℝ)
    (T : ∀ ℓ, TensorEnsemble N (d ℓ)) (hreal : ∀ ℓ j, (T ℓ j).IsRealTensor) :
    multiLohePotential κ T = (κ / (2 * (N : ℝ))) * ∑ i : Fin N, ∑ j : Fin N,
      ∏ ℓ : Fin n, RCLike.re ⟪T ℓ i, T ℓ j⟫_ℂ :=
  multiLohePotential_eq_real_prod κ T
    fun ℓ i j ↦ (hreal ℓ i).inner_im_eq_zero (hreal ℓ j)

private lemma hasGradientAt_hermitian_ensemble {N : ℕ} {d : List ℕ} (κ : ℝ)
    {w : Fin N → Fin N → ℂ} (hw : ∀ i j, star (w i j) = w j i) (X : TensorEnsemble N d) :
    HasGradientAt
      (fun Y : TensorEnsemble N d ↦
        (κ / (2 * (N : ℝ))) * ∑ i : Fin N, ∑ j : Fin N, RCLike.re (w i j * ⟪Y i, Y j⟫_ℂ))
      (WithLp.toLp 2 fun j ↦ ((κ / (N : ℝ) : ℝ)) • ∑ k : Fin N, w j k • X k) X := by
  let Φ : TensorEnsemble N d → ℝ := fun Y ↦
    (κ / (2 * (N : ℝ))) * ∑ i : Fin N, ∑ j : Fin N, RCLike.re (w i j * ⟪Y i, Y j⟫_ℂ)
  let G : TensorEnsemble N d :=
    WithLp.toLp 2 fun j ↦ ((κ / (N : ℝ) : ℝ)) • ∑ k : Fin N, w j k • X k
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have hrem : ∀ H : TensorEnsemble N d,
      Φ (X + H) - Φ X - ⟪G, H⟫_ℝ =
        (κ / (2 * (N : ℝ))) * ∑ i : Fin N, ∑ j : Fin N, RCLike.re (w i j * ⟪H i, H j⟫_ℂ) := by
    intro H
    have hexp : ∀ i j : Fin N,
        RCLike.re (w i j * ⟪(X + H) i, (X + H) j⟫_ℂ) - RCLike.re (w i j * ⟪X i, X j⟫_ℂ) =
          RCLike.re (w i j * ⟪H i, X j⟫_ℂ) + RCLike.re (w i j * ⟪X i, H j⟫_ℂ) +
            RCLike.re (w i j * ⟪H i, H j⟫_ℂ) := fun i j ↦ by
      simp only [PiLp.add_apply, inner_add_left, inner_add_right, mul_add, map_add]; ring
    have h1 : (∑ i : Fin N, ∑ j : Fin N, RCLike.re (w i j * ⟪H i, X j⟫_ℂ)) =
        ∑ i : Fin N, RCLike.re ⟪∑ k : Fin N, w i k • X k, H i⟫_ℂ := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sum_inner, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_left, ← inner_conj_symm (X j) (H i), ← Complex.star_def, ← star_mul',
        RCLike.re_eq_complex_re, Complex.star_def, Complex.conj_re]
    have h2 : (∑ i : Fin N, ∑ j : Fin N, RCLike.re (w i j * ⟪X i, H j⟫_ℂ)) =
        ∑ i : Fin N, RCLike.re ⟪∑ k : Fin N, w i k • X k, H i⟫_ℂ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [sum_inner, map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [inner_smul_left, ← Complex.star_def, hw i j]
    have hGH : ⟪G, H⟫_ℝ =
        (κ / (N : ℝ)) * ∑ i : Fin N, RCLike.re ⟪∑ k : Fin N, w i k • X k, H i⟫_ℂ := by
      rw [tensorEnsemble_real_inner, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change RCLike.re ⟪((κ / (N : ℝ) : ℝ)) • ∑ k : Fin N, w i k • X k, H i⟫_ℂ = _
      rw [inner_smul_left_eq_smul, Complex.real_smul, RCLike.re_eq_complex_re,
        Complex.re_ofReal_mul]
    have hlin : (κ / (2 * (N : ℝ))) *
          (2 * ∑ i : Fin N, RCLike.re ⟪∑ k : Fin N, w i k • X k, H i⟫_ℂ) =
        (κ / (N : ℝ)) * ∑ i : Fin N, RCLike.re ⟪∑ k : Fin N, w i k • X k, H i⟫_ℂ := by
      rcases eq_or_ne (N : ℝ) 0 with hN0 | hN0
      · simp [hN0]
      · field_simp [hN0]
    dsimp only [Φ]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, hexp, Finset.sum_add_distrib]
    rw [h1, h2, hGH, ← two_mul, mul_add, hlin]; ring
  let M : ℝ := |κ / (2 * (N : ℝ))| * ∑ i : Fin N, ∑ j : Fin N, ‖w i j‖
  have hbd : ∀ H : TensorEnsemble N d, ‖Φ (X + H) - Φ X - ⟪G, H⟫_ℝ‖ ≤ (M * ‖H‖) * ‖H‖ := by
    intro H
    rw [hrem H, Real.norm_eq_abs, abs_mul]
    have hsum_le : |∑ i : Fin N, ∑ j : Fin N, RCLike.re (w i j * ⟪H i, H j⟫_ℂ)| ≤
        (∑ i : Fin N, ∑ j : Fin N, ‖w i j‖) * (‖H‖ * ‖H‖) := by
      calc |∑ i : Fin N, ∑ j : Fin N, RCLike.re (w i j * ⟪H i, H j⟫_ℂ)|
          ≤ ∑ i : Fin N, |∑ j : Fin N, RCLike.re (w i j * ⟪H i, H j⟫_ℂ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin N, ∑ j : Fin N, |RCLike.re (w i j * ⟪H i, H j⟫_ℂ)| :=
            Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin N, ∑ j : Fin N, ‖w i j‖ * (‖H‖ * ‖H‖) := by
            refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
            calc |RCLike.re (w i j * ⟪H i, H j⟫_ℂ)|
                ≤ ‖w i j * ⟪H i, H j⟫_ℂ‖ := RCLike.abs_re_le_norm _
              _ = ‖w i j‖ * ‖⟪H i, H j⟫_ℂ‖ := norm_mul _ _
              _ ≤ ‖w i j‖ * (‖H i‖ * ‖H j‖) :=
                  mul_le_mul_of_nonneg_left (norm_inner_le_norm _ _) (norm_nonneg _)
              _ ≤ ‖w i j‖ * (‖H‖ * ‖H‖) := mul_le_mul_of_nonneg_left
                  (mul_le_mul (PiLp.norm_apply_le H i) (PiLp.norm_apply_le H j)
                    (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
        _ = (∑ i : Fin N, ∑ j : Fin N, ‖w i j‖) * (‖H‖ * ‖H‖) := by
            simp_rw [← Finset.sum_mul]
    calc |κ / (2 * (N : ℝ))| * |∑ i : Fin N, ∑ j : Fin N, RCLike.re (w i j * ⟪H i, H j⟫_ℂ)|
        ≤ |κ / (2 * (N : ℝ))| * ((∑ i : Fin N, ∑ j : Fin N, ‖w i j‖) * (‖H‖ * ‖H‖)) :=
          mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
      _ = (M * ‖H‖) * ‖H‖ := by dsimp only [M]; ring
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  have htend : Tendsto (fun H : TensorEnsemble N d ↦ M * ‖H‖) (𝓝 0) (𝓝 0) := by
    simpa only [norm_zero, mul_zero] using
      (tendsto_const_nhds (x := M)).mul (continuous_norm.tendsto (0 : TensorEnsemble N d))
  filter_upwards [htend.eventually (gt_mem_nhds hε)] with H hH
  exact (hbd H).trans (mul_le_mul_of_nonneg_right hH.le (norm_nonneg H))

/-- Explicit `HasGradientAt` formula for `lohePotential κ` (`\eqref{E-20}`). -/
theorem hasGradientAt_lohePotential {N : ℕ} {d : List ℕ} (κ : ℝ) (T : TensorEnsemble N d) :
    HasGradientAt (lohePotential κ)
      (WithLp.toLp 2 fun _ ↦ ((κ / (N : ℝ) : ℝ)) • ∑ k : Fin N, T k) T := by
  have h := hasGradientAt_hermitian_ensemble κ (w := fun _ _ ↦ 1) (fun _ _ ↦ star_one ℂ) T
  simp only [one_mul, one_smul] at h
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun Y ↦ by simp [lohePotential_def])

/-- Explicit `gradient` formula for `lohePotential κ`. -/
theorem gradient_lohePotential {N : ℕ} {d : List ℕ} (κ : ℝ) (T : TensorEnsemble N d) :
    gradient (lohePotential κ) T =
      WithLp.toLp 2 fun _ ↦ ((κ / (N : ℝ) : ℝ)) • ∑ k : Fin N, T k :=
  (hasGradientAt_lohePotential κ T).gradient

/-- Explicit `HasGradientAt` formula for `doubleLohePotential κ` in its first ensemble argument. -/
theorem hasGradientAt_doubleLohePotential_left {N : ℕ} {d₁ d₂ : List ℕ} (κ : ℝ)
    (T₁ : TensorEnsemble N d₁) (T₂ : TensorEnsemble N d₂) :
    HasGradientAt (fun X ↦ doubleLohePotential κ X T₂)
      (WithLp.toLp 2 fun j ↦ ((κ / (N : ℝ) : ℝ)) • ∑ k : Fin N, ⟪T₂ j, T₂ k⟫_ℂ • T₁ k) T₁ := by
  have hw : ∀ i j : Fin N, star ⟪T₂ i, T₂ j⟫_ℂ = ⟪T₂ j, T₂ i⟫_ℂ := fun i j ↦
    inner_conj_symm (T₂ j) (T₂ i)
  have h := hasGradientAt_hermitian_ensemble κ hw T₁
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun Y ↦ ?_)
  dsimp only
  rw [doubleLohePotential_def]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm]

/-- Explicit `HasGradientAt` formula for `doubleLohePotential κ` in its second ensemble argument. -/
theorem hasGradientAt_doubleLohePotential_right {N : ℕ} {d₁ d₂ : List ℕ} (κ : ℝ)
    (T₁ : TensorEnsemble N d₁) (T₂ : TensorEnsemble N d₂) :
    HasGradientAt (fun Y ↦ doubleLohePotential κ T₁ Y)
      (WithLp.toLp 2 fun j ↦ ((κ / (N : ℝ) : ℝ)) • ∑ k : Fin N, ⟪T₁ j, T₁ k⟫_ℂ • T₂ k) T₂ := by
  have hsym : ∀ Y : TensorEnsemble N d₂,
      doubleLohePotential κ T₁ Y = doubleLohePotential κ Y T₁ := fun Y ↦ by
    simp only [doubleLohePotential_def, mul_comm]
  simpa only [hsym] using hasGradientAt_doubleLohePotential_left κ T₂ T₁

/-- Unconditional complex `HasGradientAt` formula for the `ℓ`-th factor of the fused potential
`X ↦ lohePotential κ (fun j ↦ tensorProdFin (Function.update T ℓ X · j))`. -/
theorem hasGradientAt_lohePotential_tensorProdFin {N n : ℕ} {d : Fin n → List ℕ} (κ : ℝ)
    (T : ∀ ℓ, TensorEnsemble N (d ℓ)) (ℓ : Fin n) :
    HasGradientAt
      (fun X ↦ lohePotential κ
        (WithLp.toLp 2 fun j ↦ tensorProdFin (fun m ↦ Function.update T ℓ X m j)))
      (WithLp.toLp 2 fun j ↦ ((κ / (N : ℝ) : ℝ)) •
        ∑ k : Fin N, (∏ m ∈ Finset.univ.erase ℓ, ⟪T m j, T m k⟫_ℂ) • T ℓ k) (T ℓ) := by
  let w : Fin N → Fin N → ℂ := fun i j ↦ ∏ m ∈ Finset.univ.erase ℓ, ⟪T m i, T m j⟫_ℂ
  have hw : ∀ i j : Fin N, star (w i j) = w j i := fun i j ↦ by
    dsimp only [w]; rw [Complex.star_def, map_prod]
    exact Finset.prod_congr rfl fun m _ ↦ inner_conj_symm (T m j) (T m i)
  have h := hasGradientAt_hermitian_ensemble κ hw (T ℓ)
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun Y ↦ ?_)
  dsimp only
  rw [lohePotential_tensorProdFin_complex κ (Function.update T ℓ Y)]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ (fun m ↦ ⟪Function.update T ℓ Y m i,
    Function.update T ℓ Y m j⟫_ℂ) (Finset.mem_univ ℓ), Function.update_self, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun m hm ↦ by rw [Function.update_of_ne (Finset.mem_erase.1 hm).1]

/-- Explicit `HasGradientAt` formula for the `ℓ`-th factor of `multiLohePotential κ`. -/
theorem hasGradientAt_multiLohePotential {N n : ℕ} {d : Fin n → List ℕ} (κ : ℝ)
    (T : ∀ ℓ, TensorEnsemble N (d ℓ)) (ℓ : Fin n) :
    HasGradientAt (fun X ↦ multiLohePotential κ (Function.update T ℓ X))
      (WithLp.toLp 2 fun j ↦ ((κ / (N : ℝ) : ℝ)) •
        ∑ k : Fin N, (∏ m ∈ Finset.univ.erase ℓ, ⟪T m j, T m k⟫_ℂ) • T ℓ k) (T ℓ) :=
  (hasGradientAt_lohePotential_tensorProdFin κ T ℓ).congr_of_eventuallyEq
    (Eventually.of_forall fun X ↦
      (lohePotential_tensorProdFin_eq_multiLohePotential κ (Function.update T ℓ X)).symm)

/-- Explicit `gradient` formula for the `ℓ`-th factor of `multiLohePotential κ`. -/
theorem gradient_multiLohePotential {N n : ℕ} {d : Fin n → List ℕ} (κ : ℝ)
    (T : ∀ ℓ, TensorEnsemble N (d ℓ)) (ℓ : Fin n) :
    gradient (fun X ↦ multiLohePotential κ (Function.update T ℓ X)) (T ℓ) =
      WithLp.toLp 2 fun j ↦ ((κ / (N : ℝ) : ℝ)) •
        ∑ k : Fin N, (∏ m ∈ Finset.univ.erase ℓ, ⟪T m j, T m k⟫_ℂ) • T ℓ k :=
  (hasGradientAt_multiLohePotential κ T ℓ).gradient

/-- Canonical `ℝ`-linear cubic Riemannian tangent operator `z ↦ ∑ i, K_i • (G_i(x, z) - L_i(x, z))`
underlying the Lohe tensor coupling vector field at state `x : TensorSpace d`. -/
def loheCubicProj {d : List ℕ} (K : CouplingTensor d.length) (x : TensorSpace d) :
    TensorSpace d →ₗ[ℝ] TensorSpace d where
  toFun z := ∑ i : Fin d.length → Bool, K i • (tensorGain i x z - tensorLoss i x z)
  map_add' z₁ z₂ := by
    rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← smul_add]; congr 1; ext α₀
    simp only [PiLp.add_apply, PiLp.sub_apply, tensorGain_apply, tensorLoss_apply, star_add,
      add_mul, mul_add, Finset.sum_add_distrib]
    abel_nf
  map_smul' r z := by
    rw [RingHom.id_apply, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_comm]; congr 1; ext α₀
    simp only [PiLp.sub_apply, PiLp.smul_apply, tensorGain_apply, tensorLoss_apply,
      Complex.real_smul, Complex.star_def, map_mul, Complex.conj_ofReal, Finset.mul_sum, mul_sub]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Explicit formula for `loheCubicProj`. -/
theorem loheCubicProj_apply {d : List ℕ} (K : CouplingTensor d.length) (x z : TensorSpace d) :
    loheCubicProj K x z =
      ∑ i : Fin d.length → Bool, K i • (tensorGain i x z - tensorLoss i x z) := by rfl

/-- Sesquilinear action of `loheCubicProj K x` on a complex scalar multiple `w • y`:
`tensorGain` scales by `w` while `tensorLoss` scales by `star w`. -/
theorem loheCubicProj_complex_smul {d : List ℕ} (K : CouplingTensor d.length) (w : ℂ)
    (x y : TensorSpace d) :
    loheCubicProj K x (w • y) =
      ∑ i : Fin d.length → Bool, K i • (w • tensorGain i x y - star w • tensorLoss i x y) := by
  rw [loheCubicProj_apply]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (K i • ·) ?_
  ext α₀
  simp only [PiLp.sub_apply, PiLp.smul_apply, tensorGain_apply, tensorLoss_apply, smul_eq_mul,
    star_mul', Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Every zero-free-flow (`A = 0`) Lohe tensor vector field with `κ ≠ 0` is the Riemannian gradient
ascent `(1 / κ) • loheCubicProj K (T j) ((∇ (lohePotential κ) T) j)` (`= -(1 / κ) • P(∇(-𝒱))`). -/
theorem loheTensorRHS_zero_eq_loheCubicProj_gradient {N : ℕ} {d : List ℕ} {κ : ℝ} (hκ : κ ≠ 0)
    (K : CouplingTensor d.length) (T : Fin N → TensorSpace d) (j : Fin N) :
    loheTensorRHS K 0 T j =
      (1 / κ) • loheCubicProj K (T j)
        ((gradient (lohePotential κ) (WithLp.toLp 2 T)).ofLp j) := by
  rw [gradient_lohePotential, PiLp.toLp_apply, map_smul, map_sum, smul_smul]
  have hκN : (1 / κ) * (κ / (N : ℝ)) = 1 / (N : ℝ) := by field_simp [hκ]
  rw [hκN, loheTensorRHS_def, Pi.zero_apply, NatFreqTensor.zero_apply, zero_add]
  simp_rw [loheCubicProj_apply, loheTensorCouplingTerm_eq_tensorGain_sub_tensorLoss]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.smul_sum, smul_smul, div_eq_mul_inv, mul_comm (1 / (N : ℝ)), one_div]

private lemma doubleTensorField₁_zero_eq_loheCubicProj_gradient {N : ℕ} {d₁ d₂ : List ℕ}
    {κ : ℝ} (hκ : κ ≠ 0) (K₁ : CouplingTensor d₁.length)
    (T₁ : Fin N → TensorSpace d₁) (T₂ : Fin N → TensorSpace d₂) (j : Fin N) :
    doubleTensorField₁ K₁ 0 T₁ T₂ j =
      (1 / κ) • loheCubicProj K₁ (T₁ j)
        ((gradient (fun X ↦ doubleLohePotential κ X (WithLp.toLp 2 T₂))
          (WithLp.toLp 2 T₁)).ofLp j) := by
  rw [(hasGradientAt_doubleLohePotential_left κ (WithLp.toLp 2 T₁) (WithLp.toLp 2 T₂)).gradient,
    PiLp.toLp_apply, map_smul, map_sum, smul_smul]
  have hκN : (1 / κ) * (κ / (N : ℝ)) = 1 / (N : ℝ) := by field_simp [hκ]
  rw [hκN, doubleTensorField₁_def, Pi.zero_apply, NatFreqTensor.zero_apply, zero_add,
    Finset.smul_sum]
  simp_rw [loheCubicProj_complex_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hkj : ⟪T₂ k, T₂ j⟫_ℂ = star ⟪T₂ j, T₂ k⟫_ℂ := (inner_conj_symm (T₂ k) (T₂ j)).symm
  have hsc : ∀ (r : ℝ) (Z : TensorSpace d₁), r • Z = (r : ℂ) • Z := fun _ _ ↦ rfl
  change ((K₁ i / (N : ℝ) : ℝ)) •
      (⟪T₂ j, T₂ k⟫_ℂ • tensorGain i (T₁ j) (T₁ k) -
        ⟪T₂ k, T₂ j⟫_ℂ • tensorLoss i (T₁ j) (T₁ k)) =
    ((1 / (N : ℝ) : ℝ)) • (K₁ i •
      (⟪T₂ j, T₂ k⟫_ℂ • tensorGain i (T₁ j) (T₁ k) -
        star ⟪T₂ j, T₂ k⟫_ℂ • tensorLoss i (T₁ j) (T₁ k)))
  rw [hkj, hsc, hsc, hsc, smul_sub, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul,
    smul_smul, smul_smul, smul_smul]
  congr 1 <;> [congr 1; congr 1] <;> push_cast <;> ring

/-- Every zero-free-flow (`A = 0`) `n`-fold multiple tensor vector field with `κ ≠ 0` equals the
Riemannian gradient ascent of the fused potential `lohePotential κ (⨂_ℓ T_ℓ)` unconditionally for
all complex tensors `T`. -/
theorem multiTensorField_zero_eq_loheCubicProj_fusedGradient {N n : ℕ} {d : Fin n → List ℕ}
    {κ : ℝ} (hκ : κ ≠ 0) (K : ∀ ℓ, CouplingTensor (d ℓ).length)
    (T : ∀ ℓ, Fin N → TensorSpace (d ℓ)) (ℓ : Fin n) (j : Fin N) :
    multiTensorField K 0 T ℓ j =
      (1 / κ) • loheCubicProj (K ℓ) (T ℓ j)
        ((gradient (fun X ↦ lohePotential κ
          (WithLp.toLp 2 fun k ↦ tensorProdFin
            (fun m ↦ Function.update (fun p ↦ WithLp.toLp 2 (T p)) ℓ X m k)))
          (WithLp.toLp 2 (T ℓ))).ofLp j) := by
  rw [(hasGradientAt_lohePotential_tensorProdFin κ (fun p ↦ WithLp.toLp 2 (T p)) ℓ).gradient,
    PiLp.toLp_apply, map_smul, map_sum, smul_smul]
  have hκN : (1 / κ) * (κ / (N : ℝ)) = 1 / (N : ℝ) := by field_simp [hκ]
  rw [hκN, multiTensorField_def, Pi.zero_apply, Pi.zero_apply, NatFreqTensor.zero_apply, zero_add,
    Finset.smul_sum]
  simp_rw [loheCubicProj_complex_smul, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hstar : star (∏ m ∈ Finset.univ.erase ℓ, ⟪T m j, T m k⟫_ℂ) =
      ∏ m ∈ Finset.univ.erase ℓ, ⟪T m k, T m j⟫_ℂ := by
    rw [Complex.star_def, map_prod]
    exact Finset.prod_congr rfl fun p _ ↦ inner_conj_symm (T p k) (T p j)
  change ((K ℓ i / (N : ℝ) : ℝ)) •
      ((∏ m ∈ Finset.univ.erase ℓ, ⟪T m j, T m k⟫_ℂ) • tensorGain i (T ℓ j) (T ℓ k) -
        (∏ m ∈ Finset.univ.erase ℓ, ⟪T m k, T m j⟫_ℂ) • tensorLoss i (T ℓ j) (T ℓ k)) =
    ((1 / (N : ℝ) : ℝ)) • ((K ℓ i) •
      ((∏ m ∈ Finset.univ.erase ℓ, ⟪T m j, T m k⟫_ℂ) • tensorGain i (T ℓ j) (T ℓ k) -
        (star (∏ m ∈ Finset.univ.erase ℓ, ⟪T m j, T m k⟫_ℂ)) • tensorLoss i (T ℓ j) (T ℓ k)))
  have hsc : ∀ (r : ℝ) (Z : TensorSpace (d ℓ)), r • Z = (r : ℂ) • Z := fun _ _ ↦ rfl
  rw [hstar, hsc, hsc, hsc, smul_sub, smul_sub, smul_sub, smul_smul, smul_smul, smul_smul,
    smul_smul, smul_smul, smul_smul]
  congr 1 <;> [congr 1; congr 1] <;> push_cast <;> ring

/-- Unconditionally, `multiTensorField K 0 T ℓ j` equals the Riemannian gradient ascent
`(1 / κ) • loheCubicProj (K ℓ) (T ℓ j) ((∇_ℓ multiLohePotential κ T) j)`. -/
theorem multiTensorField_zero_eq_loheCubicProj_gradient {N n : ℕ} {d : Fin n → List ℕ}
    {κ : ℝ} (hκ : κ ≠ 0) (K : ∀ ℓ, CouplingTensor (d ℓ).length)
    (T : ∀ ℓ, Fin N → TensorSpace (d ℓ)) (ℓ : Fin n) (j : Fin N) :
    multiTensorField K 0 T ℓ j =
      (1 / κ) • loheCubicProj (K ℓ) (T ℓ j)
        ((gradient (fun X ↦ multiLohePotential κ
          (Function.update (fun p ↦ WithLp.toLp 2 (T p)) ℓ X))
          (WithLp.toLp 2 (T ℓ))).ofLp j) := by
  rw [multiTensorField_zero_eq_loheCubicProj_fusedGradient hκ K T ℓ j,
    (hasGradientAt_lohePotential_tensorProdFin κ (fun p ↦ WithLp.toLp 2 (T p)) ℓ).gradient,
    gradient_multiLohePotential]

/-- **Theorem 5.2 (`\label{T5.2}`, `main.tex:1517–1527`)**: for zero-free-flow (`freq = 0`)
characteristic symbols `C₁, C₂` and `κ ≠ 0`, each decoupled LT model is the Riemannian gradient flow
of `lohePotential κ`, and every solution `T` of `C₁ * C₂` decomposes uniquely into `(T₁, T₂)`
evolving by the Riemannian gradient flow of `doubleLohePotential κ`. -/
theorem doubleTensor_gradientFlow_theorem {N : ℕ} (C₁ C₂ : CharSymbol N)
    (hA₁ : C₁.freq = 0) (hA₂ : C₂.freq = 0)
    {κ : ℝ} (hκ : κ ≠ 0) {T : ℝ → Fin N → TensorSpace (C₁ * C₂).size}
    (hsol : IsLoheTensorSol (C₁ * C₂) T) :
    (∀ (U₁ : Fin N → TensorSpace C₁.size) (j : Fin N),
      loheTensorRHS C₁.coupling C₁.freq U₁ j =
        (1 / κ) • loheCubicProj C₁.coupling (U₁ j)
          ((gradient (lohePotential κ) (WithLp.toLp 2 U₁)).ofLp j)) ∧
    (∀ (U₂ : Fin N → TensorSpace C₂.size) (j : Fin N),
      loheTensorRHS C₂.coupling C₂.freq U₂ j =
        (1 / κ) • loheCubicProj C₂.coupling (U₂ j)
          ((gradient (lohePotential κ) (WithLp.toLp 2 U₂)).ofLp j)) ∧
    ∃ (T₁ : ℝ → Fin N → TensorSpace C₁.size) (T₂ : ℝ → Fin N → TensorSpace C₂.size),
      IsDoubleTensorSol C₁ C₂ T₁ T₂ ∧
      (∀ t j, T t j = TensorSpace.tensorProd (T₁ t j) (T₂ t j)) ∧
      (∀ t, lohePotential κ (WithLp.toLp 2 (T t)) =
        doubleLohePotential κ (WithLp.toLp 2 (T₁ t)) (WithLp.toLp 2 (T₂ t))) ∧
      (∀ t j, HasDerivAt (fun s ↦ T₁ s j)
        ((1 / κ) • loheCubicProj C₁.coupling (T₁ t j)
          ((gradient (fun X ↦ doubleLohePotential κ X (WithLp.toLp 2 (T₂ t)))
            (WithLp.toLp 2 (T₁ t))).ofLp j)) t) ∧
      (∀ t j, HasDerivAt (fun s ↦ T₂ s j)
        ((1 / κ) • loheCubicProj C₂.coupling (T₂ t j)
          ((gradient (fun Y ↦ doubleLohePotential κ (WithLp.toLp 2 (T₁ t)) Y)
            (WithLp.toLp 2 (T₂ t))).ofLp j)) t) := by
  refine ⟨fun U₁ j ↦ hA₁ ▸ loheTensorRHS_zero_eq_loheCubicProj_gradient hκ C₁.coupling U₁ j,
    fun U₂ j ↦ hA₂ ▸ loheTensorRHS_zero_eq_loheCubicProj_gradient hκ C₂.coupling U₂ j, ?_⟩
  obtain ⟨T₁, T₂, h12, hdecomp⟩ := loheTensorSol_fuse_decomp C₁ C₂ hsol
  refine ⟨T₁, T₂, h12, hdecomp, fun t ↦ ?_, fun t j ↦ ?_, fun t j ↦ ?_⟩
  · have hT_eq : WithLp.toLp 2 (T t) =
        WithLp.toLp 2 fun j ↦ TensorSpace.tensorProd (T₁ t j) (T₂ t j) := by
      ext j α; exact congrArg (· α) (hdecomp t j)
    rw [hT_eq]
    exact lohePotential_tensorProd_eq_doubleLohePotential κ (WithLp.toLp 2 (T₁ t))
      (WithLp.toLp 2 (T₂ t))
  · refine (h12.2.2.1 t j).congr_deriv ?_
    rw [hA₁]
    exact doubleTensorField₁_zero_eq_loheCubicProj_gradient hκ C₁.coupling (T₁ t) (T₂ t) j
  · refine (h12.2.2.2 t j).congr_deriv ?_
    rw [hA₂]
    have h := doubleTensorField₁_zero_eq_loheCubicProj_gradient hκ C₂.coupling (T₂ t) (T₁ t) j
    have hsym : gradient (fun X ↦ doubleLohePotential κ X (WithLp.toLp 2 (T₁ t)))
          (WithLp.toLp 2 (T₂ t)) =
        gradient (fun Y ↦ doubleLohePotential κ (WithLp.toLp 2 (T₁ t)) Y)
          (WithLp.toLp 2 (T₂ t)) := by
      rw [(hasGradientAt_doubleLohePotential_left κ (WithLp.toLp 2 (T₂ t))
        (WithLp.toLp 2 (T₁ t))).gradient,
        (hasGradientAt_doubleLohePotential_right κ (WithLp.toLp 2 (T₁ t))
        (WithLp.toLp 2 (T₂ t))).gradient]
    rwa [hsym] at h

/-- **Corollary to Theorem 5.2 (`main.tex:1543–1552`)**: for any `n`-tuple of zero-free-flow
(`freq = 0`) characteristic symbols `C : Fin n → CharSymbol N` and `κ ≠ 0`, each `C ℓ` is the
Riemannian gradient flow of `lohePotential κ`, and every solution `T` of `(List.ofFn C).prod`
decomposes uniquely into `Tf` evolving by the Riemannian gradient flow of `multiLohePotential κ`.
-/
theorem multiTensor_gradientFlow_corollary {N n : ℕ} (C : Fin n → CharSymbol N)
    (hA : ∀ ℓ, (C ℓ).freq = 0)
    {κ : ℝ} (hκ : κ ≠ 0) {T : ℝ → Fin N → TensorSpace (List.ofFn C).prod.size}
    (hsol : IsLoheTensorSol (List.ofFn C).prod T) :
    (∀ ℓ (U : Fin N → TensorSpace (C ℓ).size) (j : Fin N),
      loheTensorRHS (C ℓ).coupling (C ℓ).freq U j =
        (1 / κ) • loheCubicProj (C ℓ).coupling (U j)
          ((gradient (lohePotential κ) (WithLp.toLp 2 U)).ofLp j)) ∧
    ∃ Tf : ∀ ℓ, ℝ → Fin N → TensorSpace (C ℓ).size,
      IsMultiTensorSol C Tf ∧
      (∀ t j, T t j = TensorSpace.cast (charSymbol_listProd_size C).symm
        (tensorProdFin (fun ℓ ↦ Tf ℓ t j))) ∧
      (∀ t, lohePotential κ (WithLp.toLp 2 (T t)) =
        multiLohePotential κ (fun ℓ ↦ WithLp.toLp 2 (Tf ℓ t))) ∧
      (∀ ℓ t j, HasDerivAt (fun s ↦ Tf ℓ s j)
        ((1 / κ) • loheCubicProj (C ℓ).coupling (Tf ℓ t j)
          ((gradient (fun X ↦ multiLohePotential κ
            (Function.update (fun p ↦ WithLp.toLp 2 (Tf p t)) ℓ X))
            (WithLp.toLp 2 (Tf ℓ t))).ofLp j)) t) := by
  refine ⟨fun ℓ U j ↦ hA ℓ ▸ loheTensorRHS_zero_eq_loheCubicProj_gradient hκ (C ℓ).coupling U j,
    ?_⟩
  obtain ⟨Tf, hTf, hdecomp⟩ := loheTensorSol_listProd_decomp C hsol
  refine ⟨Tf, hTf, hdecomp, fun t ↦ ?_, fun ℓ t j ↦ ?_⟩
  · have hcast_pot : lohePotential κ (WithLp.toLp 2 (T t)) =
        lohePotential κ (WithLp.toLp 2 fun j ↦ tensorProdFin (fun ℓ ↦ Tf ℓ t j)) := by
      simp only [lohePotential_def]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      change RCLike.re ⟪T t i, T t j⟫_ℂ = RCLike.re ⟪tensorProdFin _, tensorProdFin _⟫_ℂ
      rw [hdecomp t i, hdecomp t j,
        LinearIsometryEquiv.inner_map_map (TensorSpace.cast (charSymbol_listProd_size C).symm)]
    rw [hcast_pot]
    exact lohePotential_tensorProdFin_eq_multiLohePotential κ (fun ℓ ↦ WithLp.toLp 2 (Tf ℓ t))
  · refine (hTf.2 ℓ t j).congr_deriv ?_
    have hA0 : (fun p ↦ (C p).freq) = 0 := funext hA
    change multiTensorField (fun p ↦ (C p).coupling) (fun p ↦ (C p).freq)
      (fun p ↦ Tf p t) ℓ j = _
    rw [hA0]
    exact multiTensorField_zero_eq_loheCubicProj_gradient hκ (fun p ↦ (C p).coupling)
      (fun p ↦ Tf p t) ℓ j

/-- Energy monotonicity `(d/dt) multiLohePotential κ (T(t)) ≥ 0` along any zero-free-flow (`A = 0`)
multiple tensor trajectory with `0 < N`, `0 ≤ κ`, and `0 ≤ K ℓ i`. -/
theorem multiLohePotential_deriv_nonneg {N n : ℕ} (hN : 0 < N) {d : Fin n → List ℕ}
    {K : ∀ ℓ, CouplingTensor (d ℓ).length} (hK : ∀ ℓ i, 0 ≤ K ℓ i)
    {T₀ : ∀ ℓ, Fin N → TensorSpace (d ℓ)}
    {T : ∀ ℓ, ℝ → Fin N → TensorSpace (d ℓ)} (hsol : IsMultiTensorODE K 0 T₀ T)
    {κ : ℝ} (hκ : 0 ≤ κ) (t : ℝ) :
    ∃ v' : ℝ, 0 ≤ v' ∧ HasDerivAt
      (fun s ↦ multiLohePotential κ (fun ℓ ↦ WithLp.toLp 2 (T ℓ s))) v' t := by
  have hfuse : ∀ {m : ℕ} {dm : Fin m → List ℕ},
      fuseFreqFin (fun ℓ : Fin m ↦ (0 : NatFreqTensor (dm ℓ))) = 0 := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro dm; rw [fuseFreqFin_succ]
      have htl : fuseFreqFin (Fin.tail fun ℓ : Fin (m + 1) ↦ (0 : NatFreqTensor (dm ℓ))) = 0 :=
        ih (dm := Fin.tail dm)
      rw [htl]; ext μ ν; rw [NatFreqTensor.fuseFreq_def]; simp; rfl
  have hlohe : IsLoheTensorODE (fuseCouplingFin K) 0
      (fun j ↦ tensorProdFin (fun ℓ ↦ T₀ ℓ j))
      (fun s j ↦ tensorProdFin (fun ℓ ↦ T ℓ s j)) := by
    have h := multiTensor_to_loheTensor hsol
    have hf : (fun j : Fin N ↦ fuseFreqFin (fun ℓ ↦ (0 : ∀ p, Fin N → NatFreqTensor (d p)) ℓ j)) =
        0 := funext fun _ ↦ hfuse
    rwa [hf] at h
  have hd_cent := hasDerivAt_norm_sq_loheCentroid hN hlohe t
  have hK_fuse : ∀ {m : ℕ} {dm : Fin m → List ℕ} {Km : ∀ ℓ, CouplingTensor (dm ℓ).length},
      (∀ ℓ i, 0 ≤ Km ℓ i) → ∀ istar, 0 ≤ fuseCouplingFin Km istar := by
    intro m; induction m with
    | zero => intro _ _ _ istar; simp [fuseCouplingFin_zero]
    | succ m ih =>
      intro dm Km hKm istar
      let K' : ∀ ℓ : Fin m, CouplingTensor (Fin.tail dm ℓ).length := Fin.tail Km
      let i' : Fin (dm 0 ++ tensorListSize (Fin.tail dm)).length → Bool := istar
      change 0 ≤ CouplingTensor.cast
        (@List.length_append _ (dm 0) (tensorListSize (Fin.tail dm))).symm
        (fuseCoupling (Km 0) (fuseCouplingFin K')) i'
      rw [CouplingTensor.cast_apply, fuseCoupling_eq_kronecker]
      have h1 := hKm 0 (fun a ↦ i' (Fin.cast List.length_append.symm (Fin.castAdd _ a)))
      have h2 := ih (dm := Fin.tail dm) (Km := K') (fun ℓ ↦ hKm ℓ.succ)
        (fun b ↦ i' (Fin.cast List.length_append.symm (Fin.natAdd _ b)))
      split_ifs <;> linarith
  have hc_nonneg : 0 ≤ ∑ istar, (fuseCouplingFin K istar / (N : ℝ)) *
      ∑ j, ∑ x₀, ∑ x₁, ‖loheCommutator istar
        (loheCentroid fun k ↦ tensorProdFin (fun ℓ ↦ T ℓ t k))
        (tensorProdFin (fun ℓ ↦ T ℓ t j)) x₀ x₁‖ ^ 2 :=
    Finset.sum_nonneg fun istar _ ↦ mul_nonneg
      (div_nonneg (hK_fuse hK istar) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hd_pot := HasDerivAt.const_mul (κ * (N : ℝ) / 2) hd_cent
  refine ⟨_, mul_nonneg (div_nonneg (mul_nonneg hκ (Nat.cast_nonneg _)) zero_le_two) hc_nonneg,
    hd_pot.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)⟩
  change multiLohePotential κ (fun ℓ ↦ WithLp.toLp 2 (T ℓ s)) =
    (κ * (N : ℝ) / 2) * ‖loheCentroid fun j ↦ tensorProdFin (fun ℓ ↦ T ℓ s j)‖ ^ 2
  rw [← lohePotential_tensorProdFin_eq_multiLohePotential κ (fun ℓ ↦ WithLp.toLp 2 (T ℓ s)),
    lohePotential_eq_norm_sq_loheCentroid hN]

end GradientFlowFormulation

/-! ### 4. Remark Instantiations (`𝕊^{d₁-1} × 𝕊^{d₂-1}`, `U(d₁) × U(d₂)`) and Sign Witness -/

section RemarkInstantiations

/-- Orthogonal projection `v - ⟪v, x⟫ x` onto `T_x 𝕊^{d-1} = {w | ⟪x, w⟫ = 0}`. -/
def sphereTangentProj {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  v - ⟪v, x⟫_ℝ • x

/-- Explicit formula defining `sphereTangentProj`. -/
theorem sphereTangentProj_def {d : ℕ} (x v : EuclideanSpace ℝ (Fin d)) :
    sphereTangentProj x v = v - ⟪v, x⟫_ℝ • x := by rfl

/-- For `‖x‖ = 1`, `sphereTangentProj x` projects orthogonally onto `{w | ⟪x, w⟫_ℝ = 0}` with
`⟪v, sphereTangentProj x v⟫_ℝ = ‖sphereTangentProj x v‖² ≥ 0`. -/
theorem sphereTangentProj_isOrthogonalProj {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1)
    (v w : EuclideanSpace ℝ (Fin d)) (hw : ⟪x, w⟫_ℝ = 0) :
    ⟪x, sphereTangentProj x v⟫_ℝ = 0 ∧
      ⟪v - sphereTangentProj x v, w⟫_ℝ = 0 ∧
      ⟪v, sphereTangentProj x v⟫_ℝ = ‖sphereTangentProj x v‖ ^ 2 := by
  have hxx : ⟪x, x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hx, one_pow]
  have horth : ⟪x, sphereTangentProj x v⟫_ℝ = 0 := by
    rw [sphereTangentProj_def, inner_sub_right, inner_smul_right, hxx, mul_one, real_inner_comm]
    exact sub_self _
  refine ⟨horth, ?_, ?_⟩
  · rw [sphereTangentProj_def, sub_sub_cancel, inner_smul_left, conj_trivial, hw, mul_zero]
  · rw [← real_inner_self_eq_norm_sq, sphereTangentProj_def, inner_sub_left, inner_smul_left,
      conj_trivial, ← sphereTangentProj_def, horth, mul_zero, sub_zero]

/-- Double-sphere potential on `(PiLp 2 ℝ^{d₁}) × (PiLp 2 ℝ^{d₂})`. -/
def sphereDoublePotential {N d₁ d₂ : ℕ} (κ : ℝ)
    (x : PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d₁))
    (y : PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d₂)) : ℝ :=
  (κ / (2 * (N : ℝ))) * ∑ i : Fin N, ∑ j : Fin N, ⟪x i, x j⟫_ℝ * ⟪y i, y j⟫_ℝ

/-- Explicit formula defining `sphereDoublePotential`. -/
theorem sphereDoublePotential_def {N d₁ d₂ : ℕ} (κ : ℝ)
    (x : PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d₁))
    (y : PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d₂)) :
    sphereDoublePotential κ x y =
      (κ / (2 * (N : ℝ))) * ∑ i : Fin N, ∑ j : Fin N, ⟪x i, x j⟫_ℝ * ⟪y i, y j⟫_ℝ := by rfl

private def realEnsembleToTensor (N d : ℕ) :
    (PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) →ₗᵢ[ℝ] TensorEnsemble N [d] where
  toFun x := WithLp.toLp 2 fun j ↦ realVecToTensor d (x j)
  map_add' _ _ := by ext j α; simp [map_add]
  map_smul' _ _ := by ext j α; simp [map_smul]
  norm_map' x := by simp [PiLp.norm_eq_of_L2]

/-- `HasGradientAt` for `sphereDoublePotential κ` in the first sphere ensemble. -/
theorem hasGradientAt_sphereDoublePotential_left {N d₁ d₂ : ℕ} (κ : ℝ)
    (x : PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d₁))
    (y : PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d₂)) :
    HasGradientAt (fun X ↦ sphereDoublePotential κ X y)
      (WithLp.toLp 2 fun j ↦ ((κ / (N : ℝ) : ℝ)) • ∑ k : Fin N, ⟪y j, y k⟫_ℝ • x k) x := by
  let L₁ := realEnsembleToTensor N d₁
  let L₂ := realEnsembleToTensor N d₂
  let g : PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d₁) :=
    WithLp.toLp 2 fun j ↦ ((κ / (N : ℝ) : ℝ)) • ∑ k : Fin N, ⟪y j, y k⟫_ℝ • x k
  have hinC : ∀ {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)),
      ⟪realVecToTensor d u, realVecToTensor d v⟫_ℂ = ((⟪u, v⟫_ℝ : ℝ) : ℂ) := fun {d} u v ↦ by
    have hreal : ∀ w : EuclideanSpace ℝ (Fin d), (realVecToTensor d w).IsRealTensor := fun w α ↦ by
      change ((TensorSpace.rankOneEquiv d).symm (realVecToComplex d w) α).im = 0
      rw [TensorSpace.rankOneEquiv_symm_apply]
      exact Complex.ofReal_im _
    have him : (⟪realVecToTensor d u, realVecToTensor d v⟫_ℂ).im = 0 :=
      (hreal u).inner_im_eq_zero (hreal v)
    have hre : RCLike.re ⟪realVecToTensor d u, realVecToTensor d v⟫_ℂ = ⟪u, v⟫_ℝ := by
      rw [← tensorSpace_real_inner_eq_re]
      exact LinearIsometry.inner_map_map (realVecToTensor d) u v
    exact Complex.ext (by simpa [RCLike.re_eq_complex_re] using hre)
      (by rw [Complex.ofReal_im, him])
  have hpot : ∀ X, sphereDoublePotential κ X y = doubleLohePotential κ (L₁ X) (L₂ y) := fun X ↦ by
    simp only [sphereDoublePotential_def, doubleLohePotential_def, L₁, L₂, realEnsembleToTensor,
      LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hinC, hinC, ← Complex.ofReal_mul, RCLike.re_eq_complex_re, Complex.ofReal_re]
  have hLg : L₁ g = WithLp.toLp 2 fun j ↦ ((κ / (N : ℝ) : ℝ)) •
      ∑ k : Fin N, ⟪(L₂ y) j, (L₂ y) k⟫_ℂ • (L₁ x) k := by
    ext j α
    simp only [L₁, L₂, g, realEnsembleToTensor, LinearIsometry.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, PiLp.toLp_apply, map_smul, map_sum, hinC]
    rfl
  have hgT := hasGradientAt_doubleLohePotential_left κ (L₁ x) (L₂ y)
  rw [← hLg, hasGradientAt_iff_isLittleO_nhds_zero] at hgT
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have hcomp := hgT.comp_tendsto (L₁.continuous.tendsto' 0 0 (map_zero L₁))
  rw [Asymptotics.isLittleO_iff] at hcomp ⊢
  intro ε hε
  filter_upwards [hcomp hε] with H hH
  simpa only [Function.comp_def, hpot, L₁.map_add, LinearIsometry.inner_map_map,
    LinearIsometry.norm_map] using hH

/-- **Remark instantiation on `𝕊^{d₁-1} × 𝕊^{d₂-1}` (`main.tex:1530–1534`)**: projecting the
gradient of `sphereDoublePotential κ` (`= -∇(-sphereDoublePotential κ)`) onto `T_{x_j} 𝕊^{d₁-1}`
produces the exact double-sphere alignment vector field `\eqref{B-1}`. -/
theorem sphereTangentProj_gradient_sphereDoublePotential {N d₁ d₂ : ℕ} (κ : ℝ)
    (x : PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d₁))
    (y : PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d₂)) (j : Fin N) :
    sphereTangentProj (x j)
        ((gradient (fun X ↦ sphereDoublePotential κ X y) x).ofLp j) =
      ((κ / (N : ℝ) : ℝ)) • ∑ k : Fin N, ⟪y j, y k⟫_ℝ • (x k - ⟪x k, x j⟫_ℝ • x j) ∧
    -sphereTangentProj (x j)
        ((gradient (fun X ↦ -sphereDoublePotential κ X y) x).ofLp j) =
      ((κ / (N : ℝ) : ℝ)) • ∑ k : Fin N, ⟪y j, y k⟫_ℝ • (x k - ⟪x k, x j⟫_ℝ • x j) := by
  let G : PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d₁) :=
    WithLp.toLp 2 fun i ↦ ((κ / (N : ℝ) : ℝ)) • ∑ k : Fin N, ⟪y i, y k⟫_ℝ • x k
  have hg : gradient (fun X ↦ sphereDoublePotential κ X y) x = G :=
    (hasGradientAt_sphereDoublePotential_left κ x y).gradient
  have hneg : HasGradientAt (fun X ↦ -sphereDoublePotential κ X y) (-G) x := by
    have h := hasGradientAt_sphereDoublePotential_left (-κ) x y
    have hG : (WithLp.toLp 2 fun i ↦ ((-κ / (N : ℝ) : ℝ)) • ∑ k : Fin N, ⟪y i, y k⟫_ℝ • x k) =
        -G := by ext i a; simp [G, neg_div]
    rw [hG] at h
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun X ↦ by
      simp [sphereDoublePotential_def, neg_div])
  have h1 : sphereTangentProj (x j) (G.ofLp j) =
      ((κ / (N : ℝ) : ℝ)) • ∑ k : Fin N, ⟪y j, y k⟫_ℝ • (x k - ⟪x k, x j⟫_ℝ • x j) := by
    change G j - ⟪G j, x j⟫_ℝ • x j = _
    have hGj : G j = ((κ / (N : ℝ) : ℝ)) • ∑ k : Fin N, ⟪y j, y k⟫_ℝ • x k := rfl
    rw [hGj, inner_smul_left, conj_trivial, sum_inner, ← smul_smul, ← smul_sub,
      Finset.sum_smul, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [inner_smul_left, conj_trivial, ← smul_smul, ← smul_sub]
  have hneg_proj : -sphereTangentProj (x j) ((-G).ofLp j) = sphereTangentProj (x j) (G.ofLp j) := by
    change -((-G j) - ⟪-G j, x j⟫_ℝ • x j) = G j - ⟪G j, x j⟫_ℝ • x j
    rw [inner_neg_left, neg_smul]; abel
  rw [hg, hneg.gradient, hneg_proj]
  exact ⟨h1, h1⟩

/-- Orthogonal projection `(1 / 2) • (G - U * Gᴴ * U)` onto `T_U U(d) = {X | Uᴴ * X + Xᴴ * U = 0}`
under the Frobenius real inner product `Re tr(Xᴴ Y)`. -/
def unitaryTangentProj {d : ℕ} (U G : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • (G - U * Gᴴ * U)

/-- Explicit formula defining `unitaryTangentProj`. -/
theorem unitaryTangentProj_def {d : ℕ} (U G : Matrix (Fin d) (Fin d) ℂ) :
    unitaryTangentProj U G = ((1 / 2 : ℝ) : ℂ) • (G - U * Gᴴ * U) := by rfl

/-- For `U ∈ U(d)`, `unitaryTangentProj U` maps into `T_U U(d)`, fixes every `X ∈ T_U U(d)`, is
orthogonal to `T_U U(d)` under `Re ⟪·, ·⟫_ℂ`, and satisfies `Re ⟪G, unitaryTangentProj U G⟫_ℂ =
‖unitaryTangentProj U G‖² ≥ 0`. -/
theorem unitaryTangentProj_isOrthogonalProj {d : ℕ} {U : Matrix (Fin d) (Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d) ℂ) (G X : Matrix (Fin d) (Fin d) ℂ)
    (hX : Uᴴ * X + Xᴴ * U = 0) :
    Uᴴ * unitaryTangentProj U G + (unitaryTangentProj U G)ᴴ * U = 0 ∧
      unitaryTangentProj U X = X ∧
      RCLike.re ⟪G - unitaryTangentProj U G, X⟫_ℂ = 0 ∧
      RCLike.re ⟪G, unitaryTangentProj U G⟫_ℂ = ‖unitaryTangentProj U G‖ ^ 2 := by
  have hUhU : Uᴴ * U = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.1 hU
  have hUUh : U * Uᴴ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.1 hU
  have hmem : Uᴴ * unitaryTangentProj U G + (unitaryTangentProj U G)ᴴ * U = 0 := by
    simp only [unitaryTangentProj_def, Matrix.mul_smul, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      ← smul_add]
    refine smul_eq_zero_of_right _ ?_
    have ha : Uᴴ * (U * Gᴴ * U) = Gᴴ * U := by
      rw [← Matrix.mul_assoc Uᴴ (U * Gᴴ) U, ← Matrix.mul_assoc Uᴴ U Gᴴ, hUhU, one_mul]
    have hb : Uᴴ * (G * Uᴴ) * U = Uᴴ * G := by
      rw [Matrix.mul_assoc Uᴴ (G * Uᴴ) U, Matrix.mul_assoc G Uᴴ U, hUhU, mul_one]
    rw [ha, hb]; abel
  have hid : unitaryTangentProj U X = X := by
    have hXhU : Xᴴ * U = -(Uᴴ * X) := eq_neg_of_add_eq_zero_right hX
    calc unitaryTangentProj U X
        = ((1 / 2 : ℝ) : ℂ) • (X - U * (Xᴴ * U)) := by
            simp [unitaryTangentProj_def, Matrix.mul_assoc]
      _ = ((1 / 2 : ℝ) : ℂ) • (X + (U * Uᴴ) * X) := by
          rw [hXhU, Matrix.mul_neg, sub_neg_eq_add, Matrix.mul_assoc]
      _ = X := by rw [hUUh, one_mul, ← two_smul ℂ X, smul_smul]; norm_num
  have horth_any : ∀ Y : Matrix (Fin d) (Fin d) ℂ,
      Uᴴ * Y + Yᴴ * U = 0 → RCLike.re ⟪G - unitaryTangentProj U G, Y⟫_ℂ = 0 := fun Y hY ↦ by
    have hrem : G - unitaryTangentProj U G = ((1 / 2 : ℝ) : ℂ) • (G + U * Gᴴ * U) := by
      ext a b; simp [unitaryTangentProj_def, Matrix.sub_apply, Matrix.add_apply]; ring
    have htr : (((G + U * Gᴴ * U)ᴴ * Y).trace).re = 0 := by
      have hsum0 : ((G + U * Gᴴ * U)ᴴ * Y).trace + star (((G + U * Gᴴ * U)ᴴ * Y).trace) = 0 := by
        rw [← Matrix.trace_conjTranspose]
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.add_mul]
        have h1 : (Yᴴ * (U * Gᴴ * U)).trace = -((Gᴴ * Y).trace) := by
          calc (Yᴴ * (U * Gᴴ * U)).trace
              = ((Yᴴ * U) * (Gᴴ * U)).trace := by simp [Matrix.mul_assoc]
            _ = -((Uᴴ * Y) * (Gᴴ * U)).trace := by
                rw [eq_neg_of_add_eq_zero_right hY, Matrix.neg_mul, Matrix.trace_neg]
            _ = -(((Gᴴ * U) * (Uᴴ * Y)).trace) := by
                rw [Matrix.trace_mul_comm (Uᴴ * Y) (Gᴴ * U)]
            _ = -((Gᴴ * (U * Uᴴ) * Y).trace) := by simp [Matrix.mul_assoc]
            _ = -((Gᴴ * Y).trace) := by rw [hUUh, mul_one]
        have h2 : (Uᴴ * (G * Uᴴ) * Y).trace = -((Yᴴ * G).trace) := by
          calc (Uᴴ * (G * Uᴴ) * Y).trace
              = ((Uᴴ * G) * (Uᴴ * Y)).trace := by simp [Matrix.mul_assoc]
            _ = -((Uᴴ * G) * (Yᴴ * U)).trace := by
                rw [eq_neg_of_add_eq_zero_left hY, Matrix.mul_neg, Matrix.trace_neg]
            _ = -(((Yᴴ * U) * (Uᴴ * G)).trace) := by
                rw [Matrix.trace_mul_comm (Uᴴ * G) (Yᴴ * U)]
            _ = -((Yᴴ * (U * Uᴴ) * G).trace) := by simp [Matrix.mul_assoc]
            _ = -((Yᴴ * G).trace) := by rw [hUUh, mul_one]
        rw [Matrix.trace_add, Matrix.trace_add, h1, h2]; ring
      have := congrArg Complex.re hsum0
      simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at this
      linarith
    have hinner_tr : ∀ A B : Matrix (Fin d) (Fin d) ℂ, ⟪A, B⟫_ℂ = (Aᴴ * B).trace :=
      fun A B ↦ Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B
    rw [hrem, hinner_tr, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.trace_smul, RCLike.re_eq_complex_re, smul_eq_mul,
      Complex.re_ofReal_mul, htr, mul_zero]
  refine ⟨hmem, hid, horth_any X hX, ?_⟩
  have hdecomp : G = (G - unitaryTangentProj U G) + unitaryTangentProj U G :=
    (sub_add_cancel _ _).symm
  nth_rw 1 [hdecomp]
  rw [inner_add_left, map_add, horth_any (unitaryTangentProj U G) hmem, zero_add]
  exact (norm_sq_eq_re_inner (𝕜 := ℂ) (unitaryTangentProj U G)).symm

/-- **Remark instantiation on `U(d₁) × U(d₂)` (`main.tex:1534–1538`)**: projecting the Frobenius
gradient of the fused potential `lohePotential κ (U ⊗ V)` (`= -∇(-𝒱)`) onto `T_{U_j} U(d₁)` via
`unitaryTangentProj (U j)` yields the exact double-matrix alignment expression on `main.tex:1536`
(and `2 • unitaryTangentProj` under the `(1/2) Re tr` metric yields `doubleMatrixFieldU κ 0 U V j`).
-/
theorem unitaryTangentProj_gradient_fusedPotential {N d₁ d₂ : ℕ} (κ : ℝ)
    {U : Fin N → Matrix (Fin d₁) (Fin d₁) ℂ} (V : Fin N → Matrix (Fin d₂) (Fin d₂) ℂ)
    {j : Fin N} (hUj : U j ∈ Matrix.unitaryGroup (Fin d₁) ℂ) :
    let TU : TensorEnsemble N [d₁, d₁] :=
      WithLp.toLp 2 fun k ↦ (TensorSpace.rankTwoEquiv d₁ d₁).symm (U k)
    let TV : TensorEnsemble N [d₂, d₂] :=
      WithLp.toLp 2 fun k ↦ (TensorSpace.rankTwoEquiv d₂ d₂).symm (V k)
    let G_j : Matrix (Fin d₁) (Fin d₁) ℂ := TensorSpace.rankTwoEquiv d₁ d₁
      ((gradient (fun X ↦ lohePotential κ
        (WithLp.toLp 2 fun k ↦ TensorSpace.tensorProd (X k) (TV k))) TU).ofLp j)
    unitaryTangentProj (U j) G_j = ((κ / (2 * (N : ℝ)) : ℝ)) • ∑ k : Fin N,
        (⟪V j, V k⟫_ℂ • U k - ⟪V k, V j⟫_ℂ • (U j * (U k)ᴴ * U j)) ∧
      (2 : ℝ) • unitaryTangentProj (U j) G_j = doubleMatrixFieldU κ 0 U V j := by
  intro TU TV G_j
  have hUhU : (U j)ᴴ * U j = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.1 hUj
  have hinV : ∀ a b : Fin N, ⟪TV a, TV b⟫_ℂ = ⟪V a, V b⟫_ℂ := fun a b ↦ by
    rw [PiLp.inner_apply, Matrix.frobenius_inner_eq_sum_conj_mul]
    exact (Fintype.sum_equiv (TensorIdx.prodFinEquiv d₂ d₂) _
      (fun p : Fin d₂ × Fin d₂ ↦ (starRingEnd ℂ) (V a p.1 p.2) * V b p.1 p.2) fun α ↦ by
        rw [RCLike.inner_apply', TensorSpace.rankTwoEquiv_symm_apply,
          TensorSpace.rankTwoEquiv_symm_apply, mul_comm]).trans (Fintype.sum_prod_type _)
  have hgrad : G_j = ((κ / (N : ℝ) : ℝ)) • ∑ k : Fin N, ⟪V j, V k⟫_ℂ • U k := by
    have hw : ∀ a b : Fin N, star ⟪TV a, TV b⟫_ℂ = ⟪TV b, TV a⟫_ℂ :=
      fun a b ↦ inner_conj_symm (TV b) (TV a)
    have hg : HasGradientAt
        (fun X : TensorEnsemble N [d₁, d₁] ↦
          lohePotential κ (WithLp.toLp 2 fun k ↦ TensorSpace.tensorProd (X k) (TV k)))
        (WithLp.toLp 2 fun j ↦ ((κ / (N : ℝ) : ℝ)) • ∑ k : Fin N, ⟪TV j, TV k⟫_ℂ • TU k)
        TU :=
      (hasGradientAt_hermitian_ensemble κ hw TU).congr_of_eventuallyEq
        (Eventually.of_forall fun X : TensorEnsemble N [d₁, d₁] ↦ by
          dsimp only
          rw [lohePotential_tensorProd_complex]
          congr 1; refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
          rw [mul_comm (⟪TV a, TV b⟫_ℂ) (⟪X a, X b⟫_ℂ)])
    dsimp only [G_j]
    rw [hg.gradient, PiLp.toLp_apply]
    have hsm : ∀ (r : ℝ) (Z : TensorSpace [d₁, d₁]), r • Z = (r : ℂ) • Z := fun _ _ ↦ rfl
    have hsmM : ∀ (r : ℝ) (Z : Matrix (Fin d₁) (Fin d₁) ℂ), r • Z = (r : ℂ) • Z := fun _ _ ↦ rfl
    rw [hsm, map_smul, map_sum, hsmM]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, hinV j k]; simp [TU]
  have hproj : unitaryTangentProj (U j) G_j = ((κ / (2 * (N : ℝ)) : ℝ)) • ∑ k : Fin N,
      (⟪V j, V k⟫_ℂ • U k - ⟪V k, V j⟫_ℂ • (U j * (U k)ᴴ * U j)) := by
    rw [hgrad, unitaryTangentProj_def]
    have hsmM : ∀ (r : ℝ) (Z : Matrix (Fin d₁) (Fin d₁) ℂ), r • Z = (r : ℂ) • Z := fun _ _ ↦ rfl
    rw [hsmM (κ / (N : ℝ)), hsmM (κ / (2 * (N : ℝ))), Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub, smul_smul,
      Matrix.conjTranspose_sum, Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
    have hc : ((1 / 2 : ℝ) : ℂ) * ((κ / (N : ℝ) : ℝ) : ℂ) = ((κ / (2 * (N : ℝ)) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul]
    congr 2; exact inner_conj_symm (V k) (V j)
  refine ⟨hproj, ?_⟩
  have hdf : doubleMatrixFieldU κ 0 U V j = (κ / (N : ℝ) : ℝ) • ∑ k : Fin N,
      (⟪V j, V k⟫_ℂ • U k - ⟪V k, V j⟫_ℂ • (U j * (U k)ᴴ * U j)) := by
    change TensorSpace.rankTwoEquiv d₁ d₁ ((0 : NatFreqTensor [d₁, d₁]).apply _) + _ = _
    rw [NatFreqTensor.zero_apply, map_zero, zero_add]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_assoc, hUhU, mul_one]
  rw [hproj, hdf, smul_smul]
  have hc2 : (2 : ℝ) * (κ / (2 * (N : ℝ))) = κ / (N : ℝ) := by ring
  rw [hc2]

/-- **Sign witness on `𝕊¹` (`N = 2, κ = 1`, `main.tex:1531`)**: for orthogonal unit vectors
`e₁ = (1, 0)` and `e₂ = (0, 1)` on `𝕊¹` (with aligned partner `y = (e₁, e₁)`), the double-sphere
alignment velocity at `j = 0` equals `+(1 / 2) • e₂ = -proj_{T_{e₁} 𝕊¹}((∇_1 (-𝒱))_0)`, whereas
`-proj_{T_{e₁} 𝕊¹}((∇_1 (+𝒱))_0) = -(1 / 2) • e₂ ≠ +(1 / 2) • e₂`. -/
theorem sphere_gradient_sign_counterexample :
    let e₁ : EuclideanSpace ℝ (Fin 2) := phaseToCircle 0
    let e₂ : EuclideanSpace ℝ (Fin 2) := phaseToCircle (Real.pi / 2)
    let x : PiLp 2 fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![e₁, e₂]
    let y : PiLp 2 fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![e₁, e₁]
    ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫_ℝ = 0 ∧
      -sphereTangentProj (x 0) ((gradient (fun X ↦ -sphereDoublePotential 1 X y) x).ofLp 0) =
        ((1 / 2 : ℝ)) • e₂ ∧
      -sphereTangentProj (x 0) ((gradient (fun X ↦ sphereDoublePotential 1 X y) x).ofLp 0) =
        -((1 / 2 : ℝ)) • e₂ ∧
      -sphereTangentProj (x 0) ((gradient (fun X ↦ sphereDoublePotential 1 X y) x).ofLp 0) ≠
        ((1 / 2 : ℝ)) • e₂ := by
  intro e₁ e₂ x y
  have he₁ : ‖e₁‖ = 1 := norm_phaseToCircle 0
  have he₂ : ‖e₂‖ = 1 := norm_phaseToCircle (Real.pi / 2)
  have horth : ⟪e₁, e₂⟫_ℝ = 0 := by rw [inner_phaseToCircle, sub_zero, Real.cos_pi_div_two]
  have he₁_self : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have hproj := sphereTangentProj_gradient_sphereDoublePotential 1 x y 0
  have hrhs : ((1 / ((2 : ℕ) : ℝ) : ℝ)) • ∑ k : Fin 2, ⟪y 0, y k⟫_ℝ • (x k - ⟪x k, x 0⟫_ℝ • x 0) =
      ((1 / 2 : ℝ)) • e₂ := by
    rw [Fin.sum_univ_two]
    have horth' : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm, horth]
    have hx0 : x 0 = e₁ := rfl
    have hx1 : x 1 = e₂ := rfl
    have hy0 : y 0 = e₁ := rfl
    have hy1 : y 1 = e₁ := rfl
    simp only [hx0, hx1, hy0, hy1, he₁_self, horth', one_smul, zero_smul, sub_self, sub_zero,
      zero_add]
    norm_num
  have hpos : sphereTangentProj (x 0)
      ((gradient (fun X ↦ sphereDoublePotential 1 X y) x).ofLp 0) = ((1 / 2 : ℝ)) • e₂ :=
    hproj.1.trans hrhs
  have hneg : -sphereTangentProj (x 0)
      ((gradient (fun X ↦ -sphereDoublePotential 1 X y) x).ofLp 0) = ((1 / 2 : ℝ)) • e₂ :=
    hproj.2.trans hrhs
  refine ⟨he₁, he₂, horth, hneg, by simpa [neg_smul] using congrArg Neg.neg hpos, ?_⟩
  rw [hpos]
  intro heq
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
  simp [e₂, phaseToCircle_one, Real.sin_pi_div_two] at h1
  linarith

end RemarkInstantiations

end Papers.arxiv_2112_14272
