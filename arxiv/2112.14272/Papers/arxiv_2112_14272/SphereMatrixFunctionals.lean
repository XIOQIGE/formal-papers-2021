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

public import Papers.arxiv_2112_14272.SphereMatrixModel
public import Mathlib.Topology.Order.LiminfLimsup

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Sphere–Matrix Rank-3 Reduction, Collective Functionals, and Derivative Identities

This module formalizes the Section 6.0 rank-3 tensor reduction, Definition 6.1, collective
functionals, time-derivative identities, and Section 6.1–6.3 coupling comparison bounds from
Seung-Yeal Ha, Dohyun Kim, and Hansol Park, *An algebraic approach for the weak coupling of multiple
Lohe tensor models* (`arXiv:2112.14272v1`, `main.tex` lines
1940–2142):

- Rank-3 Lohe tensor reduction `\eqref{F-1}` (`sphereMatrix_to_isLoheTensorODE`) via the isometric
  matrix embedding `realMatToTensor`, tensor product `sphereMatrixTensor`, fused coupling
  `sphereMatrixCoupling`, and fused natural frequency `sphereMatrixNatFreq`.
- Definition 6.1: complete aggregation (`ExhibitsCompleteAggregation`), practical
  aggregation (`ExhibitsPracticalAggregation`), and convergence to a partially locked state
  (`TendsToPartiallyLockedState`).
- Ensemble alignment and diameter functionals (`smSphereAlign`, `smSphereDiam`, `smMatAlign`,
  `smMatDiam`), squared-distance identities (`norm_sub_sq_sphere`, `smSphereDiam_sq`,
  `norm_sub_sq_mat_SO`, `smMatDiam_sq`, `smMatAlign_eq_dim_sub_half_smMatDiam_sq`), general
  time-derivative identities `\eqref{F-8}` / `\eqref{F-17}` (`hasDerivAt_inner_sphereMatrix`,
  `hasDerivAt_relMat_sphereMatrix`, `hasDerivAt_norm_sub_sq_mat_sphereMatrix`), and shared extremal
  coupling bounds (`inner_homog_at_min_ge`, `mat_haRyoo_coupling_le`).

## Main declarations

- `Papers.arxiv_2112_14272.realMatToTensor`,
  `Papers.arxiv_2112_14272.sphereMatrixTensor`,
  `Papers.arxiv_2112_14272.sphereMatrixCoupling`,
  `Papers.arxiv_2112_14272.sphereMatrixNatFreq`,
  `Papers.arxiv_2112_14272.sphereMatrix_to_isLoheTensorODE`:
  rank-3 Lohe tensor reduction corresponding to `\eqref{F-1}`.
- `Papers.arxiv_2112_14272.ExhibitsCompleteAggregation`,
  `Papers.arxiv_2112_14272.ExhibitsPracticalAggregation`,
  `Papers.arxiv_2112_14272.TendsToPartiallyLockedState`:
  collective asymptotic behaviors from Definition 6.1.
- `Papers.arxiv_2112_14272.smSphereAlign`, `Papers.arxiv_2112_14272.smSphereDiam`,
  `Papers.arxiv_2112_14272.smMatAlign`, `Papers.arxiv_2112_14272.smMatDiam`,
  `Papers.arxiv_2112_14272.norm_sub_sq_sphere`,
  `Papers.arxiv_2112_14272.smSphereDiam_sq`,
  `Papers.arxiv_2112_14272.norm_sub_sq_mat_SO`,
  `Papers.arxiv_2112_14272.smMatDiam_sq`,
  `Papers.arxiv_2112_14272.smMatAlign_eq_dim_sub_half_smMatDiam_sq`:
  alignment/diameter functionals and sphere/`O(n)` squared-distance relations.
- `Papers.arxiv_2112_14272.hasDerivAt_inner_sphereMatrix`,
  `Papers.arxiv_2112_14272.hasDerivAt_relMat_sphereMatrix`,
  `Papers.arxiv_2112_14272.hasDerivAt_norm_sub_sq_mat_sphereMatrix`,
  `Papers.arxiv_2112_14272.inner_homog_at_min_ge`,
  `Papers.arxiv_2112_14272.mat_haRyoo_coupling_le`:
  general derivative formulas (`\eqref{F-8}`, `\eqref{F-17}`) and extremal coupling bounds.

## Source correspondence

- `main.tex`:
  - Section 6.0 (`\label{sec:6}`, lines 1940–2024): Eq. `\eqref{F-1}` and Definition 6.1.
  - Section 6.1 (`\label{sec:6.1}`, lines 2039–2142): functionals `\eqref{F-6}`, derivative
    identities `\eqref{F-8}`, and extremal coupling estimates for Lemma 6.1 / Theorem 6.1.
  - Section 6.2 (`\label{sec:6.2}`, lines 2175–2210): derivative identities `\eqref{F-17}` and
    `\eqref{F-18}`.

## Source discrepancy notes

- In `main.tex` line 1946 (`\eqref{F-1}`), the rank-2 coupling matrix places `\kappa / 2` in entry
  `(0, 1)` (`rankTwoCoupling 0 (κ / 2) 0 0`); for `n ≥ 2`, `‖U₀ j‖_F = √n` whereas unit-norm
  characteristic symbols require `‖T₀ j‖ = 1`, so `sphereMatrix_to_isLoheTensorODE` gives
  `IsLoheTensorODE` for `x_j ⊗ U_j`.
- In `main.tex` line 2044, `\mathcal{A}(\mathcal{X}) := \min_{i \neq j} \langle x_i, x_j \rangle`;
  for `N = 1` the off-diagonal minimum is empty, so `smSphereAlign` minimizes over all
  `(i, j) : Fin N × Fin N` (which equals the off-diagonal minimum whenever `2 ≤ N` by
  `smSphereAlign_eq_inf'_offDiag`).
- In `main.tex` lines 2077 and 2184, `‖U_i - U_j‖_F² = 2(n - g_{ij})` is written with `d` in
  place of `n`.
-/

public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal

noncomputable section

namespace Papers.arxiv_2112_14272

/-! ### 1. Rank-3 Lohe Tensor Reduction (`\eqref{F-1}`) -/

section TensorReduction

/-- Real isometric embedding `ℝ^{n × n} →ₗᵢ[ℝ] TensorSpace [n, n]`. -/
def realMatToTensor (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →ₗᵢ[ℝ] TensorSpace [n, n] where
  toFun M := (TensorSpace.rankTwoEquiv n n).symm (M.map ((↑) : ℝ → ℂ))
  map_add' M₁ M₂ := by ext α; simp
  map_smul' r M := by ext α; simp [Complex.real_smul]
  norm_map' M := by
    change ‖(TensorSpace.rankTwoEquiv n n).symm (M.map ((↑) : ℝ → ℂ))‖ = ‖M‖
    rw [LinearIsometryEquiv.norm_map, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      Matrix.frobenius_norm_sq_eq_sum_normSq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_real_inner_eq_sum_mul]
    simp [Matrix.map_apply, Complex.normSq_ofReal]

/-- Entrywise evaluation of `realMatToTensor`. -/
@[simp]
theorem realMatToTensor_apply (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (α : TensorIdx [n, n]) :
    realMatToTensor n M α =
      (M (TensorIdx.prodFinEquiv n n α).1 (TensorIdx.prodFinEquiv n n α).2 : ℂ) := by rfl

private lemma realSkewNatFreq_toMatrix {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : Aᵀ = -A)
    (α β : TensorIdx [d]) :
    (realSkewNatFreq A hA).toMatrix α β =
      (A (TensorIdx.finEquiv d α) (TensorIdx.finEquiv d β) : ℂ) := rfl

private lemma realVecToTensor_inner {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    ⟪realVecToTensor d u, realVecToTensor d v⟫_ℂ = (⟪u, v⟫_ℝ : ℂ) := by
  rw [PiLp.inner_apply, Fintype.sum_equiv (TensorIdx.finEquiv d) _
    (fun i : Fin d ↦ (u i : ℂ) * (v i : ℂ))
    (fun α ↦ by simp only [RCLike.inner_apply', realVecToTensor_apply, Complex.conj_ofReal])]
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
  push_cast
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma realMatToTensor_inner {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℝ) :
    ⟪realMatToTensor n U, realMatToTensor n V⟫_ℂ = (⟪U, V⟫_ℝ : ℂ) := by
  rw [PiLp.inner_apply, Fintype.sum_equiv (TensorIdx.prodFinEquiv n n) _
    (fun p : Fin n × Fin n ↦ (U p.1 p.2 : ℂ) * (V p.1 p.2 : ℂ))
    (fun α ↦ by simp only [RCLike.inner_apply', realMatToTensor_apply, Complex.conj_ofReal])]
  rw [Fintype.sum_prod_type, Matrix.frobenius_real_inner_eq_sum_mul]
  push_cast
  simp

/-- Rank-3 tensor `x ⊗ U` of shape `[d, n, n]` combining a sphere vector `x` and matrix `U`. -/
def sphereMatrixTensor {d n : ℕ} (x : EuclideanSpace ℝ (Fin d)) (U : Matrix (Fin n) (Fin n) ℝ) :
    TensorSpace [d, n, n] :=
  TensorSpace.tensorProd (realVecToTensor d x) (realMatToTensor n U)

/-- Explicit formula defining `sphereMatrixTensor`. -/
theorem sphereMatrixTensor_def {d n : ℕ} (x : EuclideanSpace ℝ (Fin d))
    (U : Matrix (Fin n) (Fin n) ℝ) :
    sphereMatrixTensor x U =
      TensorSpace.tensorProd (realVecToTensor d x) (realMatToTensor n U) := by rfl

/-- Coupling strength tensor of `\eqref{F-1}` obtained by fusing `loheHermitianSphereCoupling κ 0`
and `rankTwoCoupling 0 (κ / 2) 0 0`. -/
def sphereMatrixCoupling (d n : ℕ) (κ : ℝ) : CouplingTensor ([d, n, n] : List ℕ).length :=
  CouplingTensor.cast
    (rfl : ([d] : List ℕ).length + ([n, n] : List ℕ).length = ([d, n, n] : List ℕ).length)
    (fuseCoupling (loheHermitianSphereCoupling κ 0) (rankTwoCoupling 0 (κ / 2) 0 0))

/-- Explicit formula defining `sphereMatrixCoupling`. -/
theorem sphereMatrixCoupling_def (d n : ℕ) (κ : ℝ) :
    sphereMatrixCoupling d n κ =
      CouplingTensor.cast
        (rfl : ([d] : List ℕ).length + ([n, n] : List ℕ).length = ([d, n, n] : List ℕ).length)
        (fuseCoupling (loheHermitianSphereCoupling κ 0) (rankTwoCoupling 0 (κ / 2) 0 0)) := by rfl

/-- Natural frequency tensor of shape `[d, n, n]` for `\eqref{F-1}` induced by real skew-symmetric
matrices `Ω` and `A`. -/
def sphereMatrixNatFreq {d n : ℕ} (Ω : Matrix (Fin d) (Fin d) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (hΩ : Ωᵀ = -Ω) (hA : Aᵀ = -A) : NatFreqTensor [d, n, n] :=
  NatFreqTensor.fuseFreq (realSkewNatFreq Ω hΩ)
    (NatFreqTensor.fuseFreq (realSkewNatFreq A hA) (0 : NatFreqTensor [n]))

/-- Explicit formula defining `sphereMatrixNatFreq`. -/
theorem sphereMatrixNatFreq_def {d n : ℕ} (Ω : Matrix (Fin d) (Fin d) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (hΩ : Ωᵀ = -Ω) (hA : Aᵀ = -A) :
    sphereMatrixNatFreq Ω A hΩ hA =
      NatFreqTensor.fuseFreq (realSkewNatFreq Ω hΩ)
        (NatFreqTensor.fuseFreq (realSkewNatFreq A hA) (0 : NatFreqTensor [n])) := by rfl

private lemma prodFinEquiv_eq_appendEquiv_sm {d₁ d₂ : ℕ} (a : Fin d₁) (b : Fin d₂) :
    (TensorIdx.prodFinEquiv d₁ d₂).symm (a, b) =
      TensorIdx.appendEquiv [d₁] [d₂]
        ((TensorIdx.finEquiv d₁).symm a, (TensorIdx.finEquiv d₂).symm b) := by
  ext1; rfl

private lemma prodFinEquiv_appendEquiv {d₁ d₂ : ℕ} (α : TensorIdx [d₁]) (β : TensorIdx [d₂]) :
    TensorIdx.prodFinEquiv d₁ d₂ (TensorIdx.appendEquiv [d₁] [d₂] (α, β)) =
      (TensorIdx.finEquiv d₁ α, TensorIdx.finEquiv d₂ β) := by
  obtain ⟨a, rfl⟩ := (TensorIdx.finEquiv d₁).symm.surjective α
  obtain ⟨b, rfl⟩ := (TensorIdx.finEquiv d₂).symm.surjective β
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← prodFinEquiv_eq_appendEquiv_sm,
    Equiv.apply_symm_apply]

private lemma natFreq_rankOne_real {d : ℕ} (Ω : Matrix (Fin d) (Fin d) ℝ) (hΩ : Ωᵀ = -Ω)
    (x : EuclideanSpace ℝ (Fin d)) :
    (realSkewNatFreq Ω hΩ).apply (realVecToTensor d x) =
      realVecToTensor d ((Ω.toEuclideanLin) x) := by
  ext α
  rw [realSkewNatFreq_apply, realVecToTensor_apply]
  simp only [realVecToTensor_apply, Equiv.apply_symm_apply, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]

private lemma natFreq_rankTwo_left {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hA : Aᵀ = -A)
    (U : Matrix (Fin n) (Fin n) ℝ) :
    (NatFreqTensor.fuseFreq (realSkewNatFreq A hA) (0 : NatFreqTensor [n])).apply
        (realMatToTensor n U) =
      realMatToTensor n (A * U) := by
  ext γ
  obtain ⟨⟨a, b⟩, rfl⟩ := (TensorIdx.prodFinEquiv n n).symm.surjective γ
  rw [NatFreqTensor.apply_apply, realMatToTensor_apply, Equiv.apply_symm_apply,
    Matrix.mul_apply, prodFinEquiv_eq_appendEquiv_sm]
  rw [Fintype.sum_equiv (TensorIdx.appendEquiv [n] [n]).symm _
      (fun p : TensorIdx [n] × TensorIdx [n] ↦
        (if (TensorIdx.finEquiv n).symm b = p.2 then
          (A a (TensorIdx.finEquiv n p.1) : ℂ) else 0) *
        (U (TensorIdx.finEquiv n p.1) (TensorIdx.finEquiv n p.2) : ℂ))
      (fun β ↦ by
        obtain ⟨⟨α₁, β₁⟩, rfl⟩ := (TensorIdx.appendEquiv [n] [n]).surjective β
        rw [Equiv.symm_apply_apply, NatFreqTensor.fuseFreq_toMatrix_appendEquiv,
          realSkewNatFreq_toMatrix, NatFreqTensor.toMatrix_zero, Matrix.zero_apply,
          ite_self, add_zero, Equiv.apply_symm_apply]
        have hU : realMatToTensor n U (TensorIdx.appendEquiv [n] [n] (α₁, β₁)) =
            (U (TensorIdx.finEquiv n α₁) (TensorIdx.finEquiv n β₁) : ℂ) := by
          rw [realMatToTensor_apply, prodFinEquiv_appendEquiv]
        rw [hU])]
  rw [Fintype.sum_prod_type]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Equiv.apply_symm_apply, Complex.ofReal_sum, Complex.ofReal_mul]
  exact Fintype.sum_equiv (TensorIdx.finEquiv n) _ _ fun _ ↦ rfl

private lemma loheTensorCouplingTerm_tensorProd_left_sm {d₁ d₂ : List ℕ}
    (i₁ : Fin d₁.length → Bool) (X₁ X₂ : TensorSpace d₁) {Y₁ Y₂ : TensorSpace d₂}
    (hY : ⟪Y₁, Y₂⟫_ℂ = ⟪Y₂, Y₁⟫_ℂ) :
    loheTensorCouplingTerm
        (fun r : Fin (d₁ ++ d₂).length ↦
          Fin.addCases i₁ (onesVec d₂.length) (Fin.cast List.length_append r))
        (TensorSpace.tensorProd X₁ Y₁) (TensorSpace.tensorProd X₂ Y₂) =
      TensorSpace.tensorProd (loheTensorCouplingTerm i₁ X₁ X₂) (⟪Y₁, Y₂⟫_ℂ • Y₁) := by
  ext γ; obtain ⟨⟨α₀, β₀⟩, rfl⟩ := (TensorIdx.appendEquiv d₁ d₂).surjective γ
  rw [loheTensorCouplingTerm_apply, TensorSpace.tensorProd_apply_appendEquiv,
    loheTensorCouplingTerm_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : (fun a ↦ Fin.addCases i₁ (onesVec d₂.length) (Fin.cast List.length_append
      (Fin.cast List.length_append.symm (Fin.castAdd d₂.length a)))) = i₁ := by
    ext a; simp [Fin.addCases]
  have h2 : (fun b ↦ Fin.addCases i₁ (onesVec d₂.length) (Fin.cast List.length_append
      (Fin.cast List.length_append.symm (Fin.natAdd d₁.length b)))) = onesVec d₂.length := by
    ext b; simp [Fin.addCases]
  have h3 : (fun a ↦ !(Fin.addCases i₁ (onesVec d₂.length) (Fin.cast List.length_append
      (Fin.cast List.length_append.symm (Fin.castAdd d₂.length a))))) = fun a ↦ !(i₁ a) := by
    ext a; simp [Fin.addCases]
  have h4 : (fun b ↦ !(Fin.addCases i₁ (onesVec d₂.length) (Fin.cast List.length_append
      (Fin.cast List.length_append.symm (Fin.natAdd d₁.length b))))) = fun _ ↦ false := by
    ext b; simp [Fin.addCases]
  have hmt : (fun _ : Fin d₂.length ↦ true) = onesVec d₂.length := rfl
  let i : Fin (d₁ ++ d₂).length → Bool := fun r ↦
    Fin.addCases i₁ (onesVec d₂.length) (Fin.cast List.length_append r)
  have hgain : (∑ γ₁ : TensorIdx (d₁ ++ d₂),
      (TensorSpace.tensorProd X₂ Y₂) (TensorIdx.mix i (TensorIdx.appendEquiv d₁ d₂ (α₀, β₀)) γ₁) *
        star ((TensorSpace.tensorProd X₁ Y₁) γ₁) *
        (TensorSpace.tensorProd X₁ Y₁)
          (TensorIdx.mix (fun r ↦ !(i r)) (TensorIdx.appendEquiv d₁ d₂ (α₀, β₀)) γ₁)) =
      (∑ α₁ : TensorIdx d₁, X₂ (TensorIdx.mix i₁ α₀ α₁) * star (X₁ α₁) *
        X₁ (TensorIdx.mix (fun a ↦ !(i₁ a)) α₀ α₁)) * (⟪Y₁, Y₂⟫_ℂ * Y₁ β₀) := by
    rw [Fintype.sum_equiv (TensorIdx.appendEquiv d₁ d₂).symm _
        (fun p : TensorIdx d₁ × TensorIdx d₂ ↦
          (X₂ (TensorIdx.mix i₁ α₀ p.1) * star (X₁ p.1) *
              X₁ (TensorIdx.mix (fun a ↦ !(i₁ a)) α₀ p.1)) *
          ((star (Y₁ p.2) * Y₂ p.2) * Y₁ β₀))
        (fun γ₁ ↦ by
          obtain ⟨⟨α₁, β₁⟩, rfl⟩ := (TensorIdx.appendEquiv d₁ d₂).surjective γ₁
          rw [Equiv.symm_apply_apply, TensorIdx.mix_appendEquiv, TensorIdx.mix_appendEquiv]
          change (TensorSpace.tensorProd X₂ Y₂) (TensorIdx.appendEquiv d₁ d₂
              (TensorIdx.mix _ α₀ α₁, TensorIdx.mix _ β₀ β₁)) * _ * _ = _
          rw [h1, h2, h3, h4, ← hmt, TensorIdx.mix_true, TensorIdx.mix_false,
            TensorSpace.tensorProd_apply_appendEquiv, TensorSpace.tensorProd_apply_appendEquiv,
            TensorSpace.tensorProd_apply_appendEquiv, star_mul']
          ring)]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
    dsimp only; rw [← Finset.mul_sum]; congr 1
    rw [← Finset.sum_mul]; congr 1
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [RCLike.inner_apply, mul_comm]
  have hloss : (∑ γ₁ : TensorIdx (d₁ ++ d₂),
      (TensorSpace.tensorProd X₁ Y₁) (TensorIdx.mix i (TensorIdx.appendEquiv d₁ d₂ (α₀, β₀)) γ₁) *
        star ((TensorSpace.tensorProd X₂ Y₂) γ₁) *
        (TensorSpace.tensorProd X₁ Y₁)
          (TensorIdx.mix (fun r ↦ !(i r)) (TensorIdx.appendEquiv d₁ d₂ (α₀, β₀)) γ₁)) =
      (∑ α₁ : TensorIdx d₁, X₁ (TensorIdx.mix i₁ α₀ α₁) * star (X₂ α₁) *
        X₁ (TensorIdx.mix (fun a ↦ !(i₁ a)) α₀ α₁)) * (⟪Y₁, Y₂⟫_ℂ * Y₁ β₀) := by
    rw [Fintype.sum_equiv (TensorIdx.appendEquiv d₁ d₂).symm _
        (fun p : TensorIdx d₁ × TensorIdx d₂ ↦
          (X₁ (TensorIdx.mix i₁ α₀ p.1) * star (X₂ p.1) *
              X₁ (TensorIdx.mix (fun a ↦ !(i₁ a)) α₀ p.1)) *
          ((star (Y₂ p.2) * Y₁ p.2) * Y₁ β₀))
        (fun γ₁ ↦ by
          obtain ⟨⟨α₁, β₁⟩, rfl⟩ := (TensorIdx.appendEquiv d₁ d₂).surjective γ₁
          rw [Equiv.symm_apply_apply, TensorIdx.mix_appendEquiv, TensorIdx.mix_appendEquiv]
          change (TensorSpace.tensorProd X₁ Y₁) (TensorIdx.appendEquiv d₁ d₂
              (TensorIdx.mix _ α₀ α₁, TensorIdx.mix _ β₀ β₁)) * _ * _ = _
          rw [h1, h2, h3, h4, ← hmt, TensorIdx.mix_true, TensorIdx.mix_false,
            TensorSpace.tensorProd_apply_appendEquiv, TensorSpace.tensorProd_apply_appendEquiv,
            TensorSpace.tensorProd_apply_appendEquiv, star_mul']
          ring)]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α₁ _ ↦ ?_
    dsimp only; rw [← Finset.mul_sum]; congr 1
    rw [← Finset.sum_mul]; congr 1
    rw [hY, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [RCLike.inner_apply, mul_comm]
  rw [Finset.sum_sub_distrib, hgain, hloss, ← sub_mul, ← Finset.sum_sub_distrib, Finset.sum_mul]

private lemma loheTensorCouplingTerm_tensorProd_right_sm {d₁ d₂ : List ℕ}
    (i₂ : Fin d₂.length → Bool) {X₁ X₂ : TensorSpace d₁} (Y₁ Y₂ : TensorSpace d₂)
    (hX : ⟪X₁, X₂⟫_ℂ = ⟪X₂, X₁⟫_ℂ) :
    loheTensorCouplingTerm
        (fun r : Fin (d₁ ++ d₂).length ↦
          Fin.addCases (onesVec d₁.length) i₂ (Fin.cast List.length_append r))
        (TensorSpace.tensorProd X₁ Y₁) (TensorSpace.tensorProd X₂ Y₂) =
      TensorSpace.tensorProd (⟪X₁, X₂⟫_ℂ • X₁) (loheTensorCouplingTerm i₂ Y₁ Y₂) := by
  ext γ; obtain ⟨⟨α₀, β₀⟩, rfl⟩ := (TensorIdx.appendEquiv d₁ d₂).surjective γ
  rw [loheTensorCouplingTerm_apply, TensorSpace.tensorProd_apply_appendEquiv,
    loheTensorCouplingTerm_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : (fun a ↦ Fin.addCases (onesVec d₁.length) i₂ (Fin.cast List.length_append
      (Fin.cast List.length_append.symm (Fin.castAdd d₂.length a)))) = onesVec d₁.length := by
    ext a; simp [Fin.addCases]
  have h2 : (fun b ↦ Fin.addCases (onesVec d₁.length) i₂ (Fin.cast List.length_append
      (Fin.cast List.length_append.symm (Fin.natAdd d₁.length b)))) = i₂ := by
    ext b; simp [Fin.addCases]
  have h3 : (fun a ↦ !(Fin.addCases (onesVec d₁.length) i₂ (Fin.cast List.length_append
      (Fin.cast List.length_append.symm (Fin.castAdd d₂.length a))))) = fun _ ↦ false := by
    ext a; simp [Fin.addCases]
  have h4 : (fun b ↦ !(Fin.addCases (onesVec d₁.length) i₂ (Fin.cast List.length_append
      (Fin.cast List.length_append.symm (Fin.natAdd d₁.length b))))) = fun b ↦ !(i₂ b) := by
    ext b; simp [Fin.addCases]
  have hmt : (fun _ : Fin d₁.length ↦ true) = onesVec d₁.length := rfl
  let i : Fin (d₁ ++ d₂).length → Bool := fun r ↦
    Fin.addCases (onesVec d₁.length) i₂ (Fin.cast List.length_append r)
  have hgain : (∑ γ₁ : TensorIdx (d₁ ++ d₂),
      (TensorSpace.tensorProd X₂ Y₂) (TensorIdx.mix i (TensorIdx.appendEquiv d₁ d₂ (α₀, β₀)) γ₁) *
        star ((TensorSpace.tensorProd X₁ Y₁) γ₁) *
        (TensorSpace.tensorProd X₁ Y₁)
          (TensorIdx.mix (fun r ↦ !(i r)) (TensorIdx.appendEquiv d₁ d₂ (α₀, β₀)) γ₁)) =
      (⟪X₁, X₂⟫_ℂ * X₁ α₀) *
        (∑ β₁ : TensorIdx d₂, Y₂ (TensorIdx.mix i₂ β₀ β₁) * star (Y₁ β₁) *
          Y₁ (TensorIdx.mix (fun b ↦ !(i₂ b)) β₀ β₁)) := by
    rw [Fintype.sum_equiv (TensorIdx.appendEquiv d₁ d₂).symm _
        (fun p : TensorIdx d₁ × TensorIdx d₂ ↦
          ((star (X₁ p.1) * X₂ p.1) * X₁ α₀) *
          (Y₂ (TensorIdx.mix i₂ β₀ p.2) * star (Y₁ p.2) *
              Y₁ (TensorIdx.mix (fun b ↦ !(i₂ b)) β₀ p.2)))
        (fun γ₁ ↦ by
          obtain ⟨⟨α₁, β₁⟩, rfl⟩ := (TensorIdx.appendEquiv d₁ d₂).surjective γ₁
          rw [Equiv.symm_apply_apply, TensorIdx.mix_appendEquiv, TensorIdx.mix_appendEquiv]
          change (TensorSpace.tensorProd X₂ Y₂) (TensorIdx.appendEquiv d₁ d₂
              (TensorIdx.mix _ α₀ α₁, TensorIdx.mix _ β₀ β₁)) * _ * _ = _
          rw [h1, h2, h3, h4, ← hmt, TensorIdx.mix_true, TensorIdx.mix_false,
            TensorSpace.tensorProd_apply_appendEquiv, TensorSpace.tensorProd_apply_appendEquiv,
            TensorSpace.tensorProd_apply_appendEquiv, star_mul']
          ring)]
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β₁ _ ↦ ?_
    dsimp only; rw [← Finset.sum_mul]; congr 1
    rw [← Finset.sum_mul]; congr 1
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [RCLike.inner_apply, mul_comm]
  have hloss : (∑ γ₁ : TensorIdx (d₁ ++ d₂),
      (TensorSpace.tensorProd X₁ Y₁) (TensorIdx.mix i (TensorIdx.appendEquiv d₁ d₂ (α₀, β₀)) γ₁) *
        star ((TensorSpace.tensorProd X₂ Y₂) γ₁) *
        (TensorSpace.tensorProd X₁ Y₁)
          (TensorIdx.mix (fun r ↦ !(i r)) (TensorIdx.appendEquiv d₁ d₂ (α₀, β₀)) γ₁)) =
      (⟪X₁, X₂⟫_ℂ * X₁ α₀) *
        (∑ β₁ : TensorIdx d₂, Y₁ (TensorIdx.mix i₂ β₀ β₁) * star (Y₂ β₁) *
          Y₁ (TensorIdx.mix (fun b ↦ !(i₂ b)) β₀ β₁)) := by
    rw [Fintype.sum_equiv (TensorIdx.appendEquiv d₁ d₂).symm _
        (fun p : TensorIdx d₁ × TensorIdx d₂ ↦
          ((star (X₂ p.1) * X₁ p.1) * X₁ α₀) *
          (Y₁ (TensorIdx.mix i₂ β₀ p.2) * star (Y₂ p.2) *
              Y₁ (TensorIdx.mix (fun b ↦ !(i₂ b)) β₀ p.2)))
        (fun γ₁ ↦ by
          obtain ⟨⟨α₁, β₁⟩, rfl⟩ := (TensorIdx.appendEquiv d₁ d₂).surjective γ₁
          rw [Equiv.symm_apply_apply, TensorIdx.mix_appendEquiv, TensorIdx.mix_appendEquiv]
          change (TensorSpace.tensorProd X₁ Y₁) (TensorIdx.appendEquiv d₁ d₂
              (TensorIdx.mix _ α₀ α₁, TensorIdx.mix _ β₀ β₁)) * _ * _ = _
          rw [h1, h2, h3, h4, ← hmt, TensorIdx.mix_true, TensorIdx.mix_false,
            TensorSpace.tensorProd_apply_appendEquiv, TensorSpace.tensorProd_apply_appendEquiv,
            TensorSpace.tensorProd_apply_appendEquiv, star_mul']
          ring)]
    rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β₁ _ ↦ ?_
    dsimp only; rw [← Finset.sum_mul]; congr 1
    rw [← Finset.sum_mul]; congr 1
    rw [hX, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp [RCLike.inner_apply, mul_comm]
  rw [Finset.sum_sub_distrib, hgain, hloss, ← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]

private lemma rankOne_coupling_real {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) :
    loheTensorCouplingTerm (fun _ ↦ false) (realVecToTensor d u) (realVecToTensor d v) =
      realVecToTensor d (‖u‖ ^ 2 • v - ⟪v, u⟫_ℝ • u) := by
  have hun : ∑ k : Fin d, (u k : ℂ) * (u k : ℂ) = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.real_norm_sq_eq]; push_cast; simp_rw [sq]
  have hvu : ∑ k : Fin d, (v k : ℂ) * (u k : ℂ) = (⟪v, u⟫_ℝ : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
    push_cast; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  ext α
  rw [loheTensorCouplingTerm_apply, realVecToTensor_apply, PiLp.sub_apply, PiLp.smul_apply,
    PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [Fintype.sum_equiv (TensorIdx.finEquiv d) _
      (fun k : Fin d ↦ (v (TensorIdx.finEquiv d α) : ℂ) * (u k : ℂ) * (u k : ℂ) -
        (u (TensorIdx.finEquiv d α) : ℂ) * (v k : ℂ) * (u k : ℂ))
      (fun β ↦ by
        have ht : (fun _ : Fin ([d] : List ℕ).length ↦ !false) = (fun _ ↦ true) := rfl
        simp only [ht, TensorIdx.mix_false, TensorIdx.mix_true, realVecToTensor_apply,
          Complex.star_def, Complex.conj_ofReal])]
  rw [Finset.sum_sub_distrib]
  simp_rw [mul_assoc, ← Finset.mul_sum, hun, hvu]
  push_cast; ring

private lemma rankTwo_coupling_01_real {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℝ) :
    loheTensorCouplingTerm (d := [n, n]) ![false, true]
        (realMatToTensor n U) (realMatToTensor n V) =
      realMatToTensor n (V * Uᵀ * U - U * Vᵀ * U) := by
  ext γ
  obtain ⟨⟨a, b⟩, rfl⟩ := (TensorIdx.prodFinEquiv n n).symm.surjective γ
  rw [loheTensorCouplingTerm_apply, realMatToTensor_apply, Equiv.apply_symm_apply]
  rw [Fintype.sum_equiv (TensorIdx.prodFinEquiv n n) _
      (fun p : Fin n × Fin n ↦
        (V a p.2 : ℂ) * (U p.1 p.2 : ℂ) * (U p.1 b : ℂ) -
        (U a p.2 : ℂ) * (V p.1 p.2 : ℂ) * (U p.1 b : ℂ))
      (fun α₁ ↦ by
        obtain ⟨⟨a₁, b₁⟩, rfl⟩ := (TensorIdx.prodFinEquiv n n).symm.surjective α₁
        have hm1 : TensorIdx.prodFinEquiv n n
            (TensorIdx.mix (d := [n, n]) ![false, true]
              ((TensorIdx.prodFinEquiv n n).symm (a, b))
              ((TensorIdx.prodFinEquiv n n).symm (a₁, b₁))) = (a, b₁) := by
          apply (TensorIdx.prodFinEquiv n n).symm.injective; apply TensorIdx.ext_getElem; intro r
          rw [Equiv.symm_apply_apply, TensorIdx.getElem_mix]
          rcases r with ⟨_ | _ | _, hk⟩ <;> simp at hk ⊢
        have hm2 : TensorIdx.prodFinEquiv n n
            (TensorIdx.mix (d := [n, n]) (fun r ↦ !(![false, true] r))
              ((TensorIdx.prodFinEquiv n n).symm (a, b))
              ((TensorIdx.prodFinEquiv n n).symm (a₁, b₁))) = (a₁, b) := by
          apply (TensorIdx.prodFinEquiv n n).symm.injective; apply TensorIdx.ext_getElem; intro r
          rw [Equiv.symm_apply_apply, TensorIdx.getElem_mix]
          rcases r with ⟨_ | _ | _, hk⟩ <;> simp at hk ⊢
        have hV1 : realMatToTensor n V
            (TensorIdx.mix (d := [n, n]) ![false, true]
              ((TensorIdx.prodFinEquiv n n).symm (a, b))
              ((TensorIdx.prodFinEquiv n n).symm (a₁, b₁))) = (V a b₁ : ℂ) := by
          rw [realMatToTensor_apply, hm1]
        have hU1 : realMatToTensor n U ((TensorIdx.prodFinEquiv n n).symm (a₁, b₁)) =
            (U a₁ b₁ : ℂ) := by rw [realMatToTensor_apply, Equiv.apply_symm_apply]
        have hU2 : realMatToTensor n U
            (TensorIdx.mix (d := [n, n]) (fun r ↦ !(![false, true] r))
              ((TensorIdx.prodFinEquiv n n).symm (a, b))
              ((TensorIdx.prodFinEquiv n n).symm (a₁, b₁))) = (U a₁ b : ℂ) := by
          rw [realMatToTensor_apply, hm2]
        have hU3 : realMatToTensor n U
            (TensorIdx.mix (d := [n, n]) ![false, true]
              ((TensorIdx.prodFinEquiv n n).symm (a, b))
              ((TensorIdx.prodFinEquiv n n).symm (a₁, b₁))) = (U a b₁ : ℂ) := by
          rw [realMatToTensor_apply, hm1]
        have hV2 : realMatToTensor n V ((TensorIdx.prodFinEquiv n n).symm (a₁, b₁)) =
            (V a₁ b₁ : ℂ) := by rw [realMatToTensor_apply, Equiv.apply_symm_apply]
        rw [hV1, hU1, hU2, hU3, hV2]
        simp only [Complex.star_def, Complex.conj_ofReal, Equiv.apply_symm_apply])]
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_sub_distrib, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul]
  congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ by rw [Finset.sum_mul]

private def smTensorEntryCLM {d : List ℕ} (α : TensorIdx d) : TensorSpace d →L[ℝ] ℂ :=
  ({ toFun := fun T ↦ T α, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    TensorSpace d →ₗ[ℝ] ℂ).toContinuousLinearMap

private def smPiToTensorCLM {d : List ℕ} : (TensorIdx d → ℂ) →L[ℝ] TensorSpace d :=
  ({ toFun := WithLp.toLp 2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
    (TensorIdx d → ℂ) →ₗ[ℝ] TensorSpace d).toContinuousLinearMap

private lemma tensorProd_sum_left_sm {ι : Type*} [Fintype ι] {d₁ d₂ : List ℕ}
    (f : ι → TensorSpace d₁) (T₂ : TensorSpace d₂) :
    TensorSpace.tensorProd (∑ i, f i) T₂ = ∑ i, TensorSpace.tensorProd (f i) T₂ := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [TensorSpace.tensorProd_zero_left]
  | insert a s ha ih => simp only [Finset.sum_insert ha, TensorSpace.tensorProd_add_left, ih]

private lemma tensorProd_sum_right_sm {ι : Type*} [Fintype ι] {d₁ d₂ : List ℕ}
    (T₁ : TensorSpace d₁) (f : ι → TensorSpace d₂) :
    TensorSpace.tensorProd T₁ (∑ i, f i) = ∑ i, TensorSpace.tensorProd T₁ (f i) := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp [TensorSpace.tensorProd_zero_right]
  | insert a s ha ih => simp only [Finset.sum_insert ha, TensorSpace.tensorProd_add_right, ih]

private lemma hasDerivAt_tensorProd_sm {d₁ d₂ : List ℕ}
    {f₁ : ℝ → TensorSpace d₁} {f₂ : ℝ → TensorSpace d₂}
    {f₁' : TensorSpace d₁} {f₂' : TensorSpace d₂} {t : ℝ}
    (hf₁ : HasDerivAt f₁ f₁' t) (hf₂ : HasDerivAt f₂ f₂' t) :
    HasDerivAt (fun s ↦ TensorSpace.tensorProd (f₁ s) (f₂ s))
      (TensorSpace.tensorProd f₁' (f₂ t) + TensorSpace.tensorProd (f₁ t) f₂') t := by
  have hent : ∀ γ : TensorIdx (d₁ ++ d₂),
      HasDerivAt (fun s ↦ TensorSpace.tensorProd (f₁ s) (f₂ s) γ)
        ((TensorSpace.tensorProd f₁' (f₂ t) + TensorSpace.tensorProd (f₁ t) f₂') γ) t := by
    intro γ; let p := (TensorIdx.appendEquiv d₁ d₂).symm γ
    have h1 := (smTensorEntryCLM p.1).hasFDerivAt.comp_hasDerivAt t hf₁
    have h2 := (smTensorEntryCLM p.2).hasFDerivAt.comp_hasDerivAt t hf₂
    exact (h1.mul h2).congr_deriv (by dsimp [smTensorEntryCLM, PiLp.add_apply]; rfl)
  exact smPiToTensorCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.2 hent)

/-- **Rank-3 Lohe tensor reduction (`\eqref{F-1}`)**: if `(x, U)` solves `\eqref{F-3}` on
$\mathbb{S}^{d-1} \times SO(n)$, then `T t j := sphereMatrixTensor (x t j) (U t j)` solves
`IsLoheTensorODE` with coupling `sphereMatrixCoupling d n κ` and frequency `sphereMatrixNatFreq`
(corresponding to the fusion of `swarmSphereCharSymbol` and the rank-2 Lohe matrix symbol). -/
theorem sphereMatrix_to_isLoheTensorODE {N d n : ℕ} {κ : ℝ}
    {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hΩ : ∀ j, (Ω j)ᵀ = -Ω j) (hA : ∀ j, (A j)ᵀ = -A j)
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hsol : IsSphereMatrixSol κ Ω A x₀ U₀ x U) :
    IsLoheTensorODE (sphereMatrixCoupling d n κ)
      (fun j ↦ sphereMatrixNatFreq (Ω j) (A j) (hΩ j) (hA j))
      (fun j ↦ sphereMatrixTensor (x₀ j) (U₀ j))
      (fun t j ↦ sphereMatrixTensor (x t j) (U t j)) := by
  refine ⟨fun j ↦ by simp [sphereMatrixTensor_def, hsol.init_x j, hsol.init_U j], fun t j ↦ ?_⟩
  have hdx := (realVecToTensor d).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hsol.hasDerivAt_x t j)
  have hdU := (realMatToTensor n).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (hsol.hasDerivAt_U t j)
  have hderiv := hasDerivAt_tensorProd_sm hdx hdU
  simp_rw [sphereMatrixTensor_def]
  refine hderiv.congr_deriv ?_
  change sphereMatrixTensor (sphereMatrixFieldX κ Ω (x t) (U t) j) (U t j) +
      sphereMatrixTensor (x t j) (sphereMatrixFieldU κ A (x t) (U t) j) =
    loheTensorRHS (sphereMatrixCoupling d n κ)
      (fun k ↦ sphereMatrixNatFreq (Ω k) (A k) (hΩ k) (hA k))
      (fun k ↦ sphereMatrixTensor (x t k) (U t k)) j
  have hx1 : ∀ k, ‖x t k‖ = 1 := fun k ↦ hsol.norm_eq_one t k
  have hUO' : ∀ k, (U t k)ᵀ * U t k = 1 := fun k ↦
    (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 (hsol.mem_specialOrthogonalGroup t k).1
  let idx011 : Fin ([d, n, n] : List ℕ).length → Bool := ![false, true, true]
  let idx101 : Fin ([d, n, n] : List ℕ).length → Bool := ![true, false, true]
  have hsum_idx : ∀ f : (Fin ([d, n, n] : List ℕ).length → Bool) → TensorSpace [d, n, n],
      ∑ i, f i = f ![false, true, true] + f ![true, true, true] +
        f ![true, false, false] + f ![true, false, true] + f ![true, true, false] +
        f ![false, false, false] + f ![false, false, true] + f ![false, true, false] := by
    intro f
    let e : (Fin ([d, n, n] : List ℕ).length → Bool) ≃ Bool × Bool × Bool :=
      ⟨fun i ↦ (i 0, i 1, i 2), fun p r ↦ match r with | 0 => p.1 | 1 => p.2.1 | 2 => p.2.2,
        fun i ↦ by ext r; fin_cases r <;> rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
    rw [Fintype.sum_equiv e f (fun p ↦ f (e.symm p)) (fun i ↦ by rw [e.symm_apply_apply])]
    simp_rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have h000 : e.symm (false, false, false) = ![false, false, false] := by
      ext r; fin_cases r <;> rfl
    have h001 : e.symm (false, false, true) = ![false, false, true] := by
      ext r; fin_cases r <;> rfl
    have h010 : e.symm (false, true, false) = ![false, true, false] := by
      ext r; fin_cases r <;> rfl
    have h011 : e.symm (false, true, true) = ![false, true, true] := by
      ext r; fin_cases r <;> rfl
    have h100 : e.symm (true, false, false) = ![true, false, false] := by
      ext r; fin_cases r <;> rfl
    have h101 : e.symm (true, false, true) = ![true, false, true] := by
      ext r; fin_cases r <;> rfl
    have h110 : e.symm (true, true, false) = ![true, true, false] := by
      ext r; fin_cases r <;> rfl
    have h111 : e.symm (true, true, true) = ![true, true, true] := by
      ext r; fin_cases r <;> rfl
    rw [h000, h001, h010, h011, h100, h101, h110, h111]; abel
  have hK_val : ∀ i : Fin ([d, n, n] : List ℕ).length → Bool,
      sphereMatrixCoupling d n κ i =
        if i = idx011 then κ else if i = idx101 then κ / 2 else 0 := fun i ↦ by
    rw [sphereMatrixCoupling_def, CouplingTensor.cast_apply, fuseCoupling_eq_kronecker]
    have hlohe : ∀ b : Fin 1 → Bool, loheHermitianSphereCoupling κ 0 b = if b 0 then 0 else κ :=
      fun _ ↦ rfl
    have hrank2 : ∀ b : Fin 2 → Bool,
        rankTwoCoupling 0 (κ / 2) 0 0 b = if !b 0 ∧ b 1 then κ / 2 else 0 := fun b ↦ by
      change (match b 0, b 1 with
        | false, false => 0 | false, true => κ / 2 | true, false => 0 | true, true => 0) = _
      cases b 0 <;> cases b 1 <;> rfl
    have h0 : i = idx011 ↔ (i 0 = false ∧ i 1 = true ∧ i 2 = true) :=
      ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩,
       fun ⟨ha, hb, hc⟩ ↦ funext fun r ↦ by fin_cases r <;> assumption⟩
    have h1 : i = idx101 ↔ (i 0 = true ∧ i 1 = false ∧ i 2 = true) :=
      ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩,
       fun ⟨ha, hb, hc⟩ ↦ funext fun r ↦ by fin_cases r <;> assumption⟩
    have hones1 : (fun a : Fin ([d] : List ℕ).length ↦
        i (Fin.cast (rfl : ([d] : List ℕ).length + ([n, n] : List ℕ).length =
            ([d, n, n] : List ℕ).length) (Fin.castAdd [n, n].length a))) =
        onesVec [d].length ↔ i 0 = true :=
      ⟨fun h ↦ congrFun h 0, fun ha ↦ funext fun a ↦ by fin_cases a; exact ha⟩
    have hones2 : (fun b : Fin ([n, n] : List ℕ).length ↦
        i (Fin.cast (rfl : ([d] : List ℕ).length + ([n, n] : List ℕ).length =
            ([d, n, n] : List ℕ).length) (Fin.natAdd [d].length b))) =
        onesVec [n, n].length ↔ (i 1 = true ∧ i 2 = true) :=
      ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩,
       fun ⟨hb, hc⟩ ↦ funext fun b ↦ by fin_cases b <;> assumption⟩
    have hc0 : Fin.cast (rfl : ([d] : List ℕ).length + ([n, n] : List ℕ).length =
        ([d, n, n] : List ℕ).length) (Fin.castAdd [n, n].length 0) = 0 := by ext; rfl
    have hc1 : Fin.cast (rfl : ([d] : List ℕ).length + ([n, n] : List ℕ).length =
        ([d, n, n] : List ℕ).length) (Fin.natAdd [d].length 0) = 1 := by ext; rfl
    have hc2 : Fin.cast (rfl : ([d] : List ℕ).length + ([n, n] : List ℕ).length =
        ([d, n, n] : List ℕ).length) (Fin.natAdd [d].length 1) = 2 := by ext; rfl
    simp only [hlohe, hrank2, hones1, hones2, h0, h1, hc0, hc1, hc2]
    by_cases hi0 : i 0 <;> by_cases hi1 : i 1 <;> by_cases hi2 : i 2 <;> simp [hi0, hi1, hi2]
  rw [loheTensorRHS_def, hsum_idx]
  simp_rw [hK_val]
  have hdiff : ∀ (u v : Fin ([d, n, n] : List ℕ).length → Bool) (r : Fin 3),
      u r ≠ v r → u ≠ v := fun u v r hr h ↦ hr (congrArg (fun f ↦ f r) h)
  have h011_eq : (![false, true, true] : Fin ([d, n, n] : List ℕ).length → Bool) = idx011 := rfl
  have h101_eq : (![true, false, true] : Fin ([d, n, n] : List ℕ).length → Bool) = idx101 := rfl
  have hne : idx101 ≠ idx011 := hdiff _ _ 0 (by simp [idx011, idx101])
  simp only [h011_eq, h101_eq, eq_self, ↓reduceIte, hne,
    hdiff ![true, true, true] idx011 0 (by simp [idx011]),
    hdiff ![true, true, true] idx101 1 (by simp [idx101]),
    hdiff ![true, false, false] idx011 0 (by simp [idx011]),
    hdiff ![true, false, false] idx101 2 (by simp [idx101]),
    hdiff ![true, true, false] idx011 0 (by simp [idx011]),
    hdiff ![true, true, false] idx101 1 (by simp [idx101]),
    hdiff ![false, false, false] idx011 1 (by simp [idx011]),
    hdiff ![false, false, false] idx101 0 (by simp [idx101]),
    hdiff ![false, false, true] idx011 1 (by simp [idx011]),
    hdiff ![false, false, true] idx101 0 (by simp [idx101]),
    hdiff ![false, true, false] idx011 2 (by simp [idx011]),
    hdiff ![false, true, false] idx101 0 (by simp [idx101]),
    zero_div, zero_smul, add_zero]
  have hfreq : (sphereMatrixNatFreq (Ω j) (A j) (hΩ j) (hA j)).apply
      (sphereMatrixTensor (x t j) (U t j)) =
      sphereMatrixTensor ((Ω j).toEuclideanLin (x t j)) (U t j) +
        sphereMatrixTensor (x t j) (A j * U t j) := by
    rw [sphereMatrixNatFreq_def, sphereMatrixTensor_def, NatFreqTensor.fuseFreq_apply_tensorProd,
      natFreq_rankOne_real, natFreq_rankTwo_left, sphereMatrixTensor_def, sphereMatrixTensor_def]
  have hc_x : ∀ k, loheTensorCouplingTerm idx011
      (sphereMatrixTensor (x t j) (U t j)) (sphereMatrixTensor (x t k) (U t k)) =
      TensorSpace.tensorProd
        (realVecToTensor d (x t k - ⟪x t k, x t j⟫_ℝ • x t j))
        ((⟪U t j, U t k⟫_ℝ : ℂ) • realMatToTensor n (U t j)) := fun k ↦ by
    have hidx : idx011 =
        fun r : Fin ([d] ++ [n, n] : List ℕ).length ↦
          Fin.addCases (motive := fun _ ↦ Bool)
            (fun _ ↦ false) (onesVec [n, n].length) (Fin.cast List.length_append r) := by
      ext r; fin_cases r <;> rfl
    have hY : ⟪realMatToTensor n (U t j), realMatToTensor n (U t k)⟫_ℂ =
        ⟪realMatToTensor n (U t k), realMatToTensor n (U t j)⟫_ℂ := by
      rw [realMatToTensor_inner, realMatToTensor_inner, real_inner_comm]
    rw [sphereMatrixTensor_def, sphereMatrixTensor_def, hidx,
      loheTensorCouplingTerm_tensorProd_left_sm _ _ _ hY, rankOne_coupling_real, hx1 j, one_pow,
      one_smul, realMatToTensor_inner]
  have hc_U : ∀ k, loheTensorCouplingTerm idx101
      (sphereMatrixTensor (x t j) (U t j)) (sphereMatrixTensor (x t k) (U t k)) =
      TensorSpace.tensorProd
        ((⟪x t j, x t k⟫_ℝ : ℂ) • realVecToTensor d (x t j))
        (realMatToTensor n (U t k - U t j * (U t k)ᵀ * U t j)) := fun k ↦ by
    have hidx : idx101 =
        fun r : Fin ([d] ++ [n, n] : List ℕ).length ↦
          Fin.addCases (motive := fun _ ↦ Bool)
            (onesVec [d].length) (![false, true] : Fin [n, n].length → Bool)
            (Fin.cast List.length_append r) := by
      ext r; fin_cases r <;> rfl
    have hX : ⟪realVecToTensor d (x t j), realVecToTensor d (x t k)⟫_ℂ =
        ⟪realVecToTensor d (x t k), realVecToTensor d (x t j)⟫_ℂ := by
      rw [realVecToTensor_inner, realVecToTensor_inner, real_inner_comm]
    have hUeq : U t k * (U t j)ᵀ * U t j = U t k := by
      rw [Matrix.mul_assoc, hUO' j, Matrix.mul_one]
    rw [sphereMatrixTensor_def, sphereMatrixTensor_def, hidx,
      loheTensorCouplingTerm_tensorProd_right_sm _ _ _ hX, realVecToTensor_inner,
      rankTwo_coupling_01_real, hUeq]
  have hsmul_T : ∀ (r : ℝ) (T : TensorSpace [d, n, n]), r • T = (r : ℂ) • T := fun _ _ ↦ rfl
  have hsmul_V : ∀ (r : ℝ) (v : EuclideanSpace ℝ (Fin d)),
      realVecToTensor d (r • v) = (r : ℂ) • realVecToTensor d v := fun r v ↦ by
    rw [map_smul]; rfl
  have hsmul_M : ∀ (r : ℝ) (M : Matrix (Fin n) (Fin n) ℝ),
      realMatToTensor n (r • M) = (r : ℂ) • realMatToTensor n M := fun r M ↦ by
    rw [map_smul]; rfl
  have hsumX : ((κ / (N : ℝ)) • ∑ k : Fin N,
        loheTensorCouplingTerm idx011
          (sphereMatrixTensor (x t j) (U t j)) (sphereMatrixTensor (x t k) (U t k))) =
      sphereMatrixTensor
        ((κ / (N : ℝ)) • ∑ k : Fin N, ⟪U t j, U t k⟫_ℝ • (x t k - ⟪x t k, x t j⟫_ℝ • x t j))
        (U t j) := by
    simp_rw [hc_x, TensorSpace.tensorProd_smul_right, ← TensorSpace.tensorProd_smul_left,
      ← hsmul_V]
    rw [← tensorProd_sum_left_sm, ← map_sum, sphereMatrixTensor_def, hsmul_T,
      ← TensorSpace.tensorProd_smul_left, ← hsmul_V]
  have hsumU : (((κ / 2) / (N : ℝ)) • ∑ k : Fin N,
        loheTensorCouplingTerm idx101
          (sphereMatrixTensor (x t j) (U t j)) (sphereMatrixTensor (x t k) (U t k))) =
      sphereMatrixTensor (x t j)
        ((κ / (2 * (N : ℝ))) • ∑ k : Fin N,
          ⟪x t j, x t k⟫_ℝ • (U t k - U t j * (U t k)ᵀ * U t j)) := by
    simp_rw [hc_U, TensorSpace.tensorProd_smul_left, ← TensorSpace.tensorProd_smul_right,
      ← hsmul_M]
    rw [← tensorProd_sum_right_sm, ← map_sum, sphereMatrixTensor_def, hsmul_T,
      ← TensorSpace.tensorProd_smul_right, ← hsmul_M, div_div]
  rw [hfreq, hsumX, hsumU, sphereMatrixFieldX_def, sphereMatrixFieldU_def]
  simp only [sphereMatrixTensor_def, map_add, TensorSpace.tensorProd_add_left,
    TensorSpace.tensorProd_add_right]
  abel

end TensorReduction

/-! ### 2. Definition 6.1, Ensemble Functionals, and General Derivative Identities -/

section Functionals

/-- **Definition 6.1(1)**: complete aggregation for `(x, U)`, meaning
`max_{i,j} (‖x_i(t) - x_j(t)‖ + ‖U_i(t) - U_j(t)‖_F) → 0` as `t → ∞`. -/
def ExhibitsCompleteAggregation {N d n : ℕ} (hN : 0 < N)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) (U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ) :
    Prop :=
  Tendsto (fun t ↦ (Finset.univ : Finset (Fin N × Fin N)).sup'
    ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
    fun p ↦ ‖x t p.1 - x t p.2‖ + ‖U t p.1 - U t p.2‖) atTop (𝓝 0)

/-- Definitional unfolding of `ExhibitsCompleteAggregation`. -/
@[simp]
theorem exhibitsCompleteAggregation_iff {N d n : ℕ} (hN : 0 < N)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) (U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ) :
    ExhibitsCompleteAggregation hN x U ↔
      Tendsto (fun t ↦ (Finset.univ : Finset (Fin N × Fin N)).sup'
        ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
        fun p ↦ ‖x t p.1 - x t p.2‖ + ‖U t p.1 - U t p.2‖) atTop (𝓝 0) :=
  Iff.rfl

/-- **Definition 6.1(2)**: practical aggregation for a `κ`-indexed family of
solutions `(x κ, U κ)`, meaning
`lim_{κ → ∞} limsup_{t → ∞} max_{i,j} (‖x_i(t) - x_j(t)‖ + ‖U_i(t) - U_j(t)‖_F) = 0`. -/
def ExhibitsPracticalAggregation {N d n : ℕ} (hN : 0 < N)
    (x : ℝ → ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (U : ℝ → ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Tendsto (fun κ ↦ Filter.limsup (fun t ↦ (Finset.univ : Finset (Fin N × Fin N)).sup'
    ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
    fun p ↦ ‖x κ t p.1 - x κ t p.2‖ + ‖U κ t p.1 - U κ t p.2‖) atTop) atTop (𝓝 0)

/-- Definitional unfolding of `ExhibitsPracticalAggregation`. -/
@[simp]
theorem exhibitsPracticalAggregation_iff {N d n : ℕ} (hN : 0 < N)
    (x : ℝ → ℝ → Fin N → EuclideanSpace ℝ (Fin d))
    (U : ℝ → ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ) :
    ExhibitsPracticalAggregation hN x U ↔
      Tendsto (fun κ ↦ Filter.limsup (fun t ↦ (Finset.univ : Finset (Fin N × Fin N)).sup'
        ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
        fun p ↦ ‖x κ t p.1 - x κ t p.2‖ + ‖U κ t p.1 - U κ t p.2‖) atTop) atTop (𝓝 0) :=
  Iff.rfl

/-- **Definition 6.1(3)**: convergence to a partially locked state, meaning
`max_{i,j} ‖x_i(t) - x_j(t)‖ → 0` and every `U_i(t) U_j(t)ᵀ` converges in `SO(n)` as `t → ∞`. -/
def TendsToPartiallyLockedState {N d n : ℕ} (hN : 0 < N)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) (U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ) :
    Prop :=
  Tendsto (fun t ↦ (Finset.univ : Finset (Fin N × Fin N)).sup'
    ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
    fun p ↦ ‖x t p.1 - x t p.2‖) atTop (𝓝 0) ∧
  ∀ i j : Fin N, ∃ G_inf ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
    Tendsto (fun t ↦ U t i * (U t j)ᵀ) atTop (𝓝 G_inf)

/-- Definitional unfolding of `TendsToPartiallyLockedState`. -/
@[simp]
theorem tendsToPartiallyLockedState_iff {N d n : ℕ} (hN : 0 < N)
    (x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)) (U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ) :
    TendsToPartiallyLockedState hN x U ↔
      Tendsto (fun t ↦ (Finset.univ : Finset (Fin N × Fin N)).sup'
        ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
        fun p ↦ ‖x t p.1 - x t p.2‖) atTop (𝓝 0) ∧
      ∀ i j : Fin N, ∃ G_inf ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ,
        Tendsto (fun t ↦ U t i * (U t j)ᵀ) atTop (𝓝 G_inf) :=
  Iff.rfl

/-- Minimal pairwise Euclidean inner product `A(X) = min_{i, j} ⟪x_i, x_j⟫_ℝ`. -/
def smSphereAlign {N d : ℕ} (hN : 0 < N) (X : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Finset.univ : Finset (Fin N × Fin N)).inf' ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
    fun p ↦ ⟪X p.1, X p.2⟫_ℝ

/-- Explicit formula defining `smSphereAlign`. -/
theorem smSphereAlign_def {N d : ℕ} (hN : 0 < N) (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    smSphereAlign hN X = (Finset.univ : Finset (Fin N × Fin N)).inf'
      ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ fun p ↦ ⟪X p.1, X p.2⟫_ℝ := by rfl

/-- Maximal pairwise Euclidean distance `D(X) = max_{i, j} ‖x_i - x_j‖`. -/
def smSphereDiam {N d : ℕ} (hN : 0 < N) (X : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (Finset.univ : Finset (Fin N × Fin N)).sup' ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
    fun p ↦ ‖X p.1 - X p.2‖

/-- Explicit formula defining `smSphereDiam`. -/
theorem smSphereDiam_def {N d : ℕ} (hN : 0 < N) (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    smSphereDiam hN X = (Finset.univ : Finset (Fin N × Fin N)).sup'
      ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ fun p ↦ ‖X p.1 - X p.2‖ := by rfl

/-- Minimal pairwise matrix Frobenius inner product `A(U) = min_{i, j} tr(U_i U_jᵀ)`. -/
def smMatAlign {N n : ℕ} (hN : 0 < N) (U : Fin N → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Finset.univ : Finset (Fin N × Fin N)).inf' ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
    fun p ↦ (U p.1 * (U p.2)ᵀ).trace

/-- Explicit formula defining `smMatAlign`. -/
theorem smMatAlign_def {N n : ℕ} (hN : 0 < N) (U : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    smMatAlign hN U = (Finset.univ : Finset (Fin N × Fin N)).inf'
      ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ fun p ↦ (U p.1 * (U p.2)ᵀ).trace := by rfl

/-- Maximal pairwise matrix Frobenius distance `D(U) = max_{i, j} ‖U_i - U_j‖_F`. -/
def smMatDiam {N n : ℕ} (hN : 0 < N) (U : Fin N → Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (Finset.univ : Finset (Fin N × Fin N)).sup' ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩
    fun p ↦ ‖U p.1 - U p.2‖

/-- Explicit formula defining `smMatDiam`. -/
theorem smMatDiam_def {N n : ℕ} (hN : 0 < N) (U : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    smMatDiam hN U = (Finset.univ : Finset (Fin N × Fin N)).sup'
      ⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ fun p ↦ ‖U p.1 - U p.2‖ := by rfl

/-- Every pairwise inner product is at least `smSphereAlign`. -/
theorem smSphereAlign_le {N d : ℕ} (hN : 0 < N) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (i j : Fin N) : smSphereAlign hN X ≤ ⟪X i, X j⟫_ℝ := by
  rw [smSphereAlign_def]
  exact Finset.inf'_le (fun p : Fin N × Fin N ↦ ⟪X p.1, X p.2⟫_ℝ) (Finset.mem_univ (i, j))

/-- Every pairwise Euclidean distance is at most `smSphereDiam`. -/
theorem le_smSphereDiam {N d : ℕ} (hN : 0 < N) (X : Fin N → EuclideanSpace ℝ (Fin d))
    (i j : Fin N) : ‖X i - X j‖ ≤ smSphereDiam hN X := by
  rw [smSphereDiam_def]
  exact Finset.le_sup' (fun p : Fin N × Fin N ↦ ‖X p.1 - X p.2‖) (Finset.mem_univ (i, j))

/-- Every pairwise trace `tr(U_i U_jᵀ)` is at least `smMatAlign`. -/
theorem smMatAlign_le {N n : ℕ} (hN : 0 < N) (U : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin N) : smMatAlign hN U ≤ (U i * (U j)ᵀ).trace := by
  rw [smMatAlign_def]
  exact Finset.inf'_le (fun p : Fin N × Fin N ↦ (U p.1 * (U p.2)ᵀ).trace)
    (Finset.mem_univ (i, j))

/-- Every pairwise Frobenius distance is at most `smMatDiam`. -/
theorem le_smMatDiam {N n : ℕ} (hN : 0 < N) (U : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin N) : ‖U i - U j‖ ≤ smMatDiam hN U := by
  rw [smMatDiam_def]
  exact Finset.le_sup' (fun p : Fin N × Fin N ↦ ‖U p.1 - U p.2‖) (Finset.mem_univ (i, j))

/-- Nonnegativity of `smSphereDiam`. -/
theorem smSphereDiam_nonneg {N d : ℕ} (hN : 0 < N) (X : Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ smSphereDiam hN X :=
  (norm_nonneg _).trans (le_smSphereDiam hN X ⟨0, hN⟩ ⟨0, hN⟩)

/-- Nonnegativity of `smMatDiam`. -/
theorem smMatDiam_nonneg {N n : ℕ} (hN : 0 < N) (U : Fin N → Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ smMatDiam hN U :=
  (norm_nonneg _).trans (le_smMatDiam hN U ⟨0, hN⟩ ⟨0, hN⟩)

/-- Unit-sphere alignment satisfies `smSphereAlign hN X ≤ 1`. -/
theorem smSphereAlign_le_one {N d : ℕ} (hN : 0 < N) {X : Fin N → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ j, ‖X j‖ = 1) : smSphereAlign hN X ≤ 1 := by
  have h := smSphereAlign_le hN X ⟨0, hN⟩ ⟨0, hN⟩
  rwa [real_inner_self_eq_norm_sq, hX ⟨0, hN⟩, one_pow] at h

/-- When `2 ≤ N`, `smSphereAlign` over all pairs coincides with the off-diagonal minimum in
`main.tex` line 2044. -/
theorem smSphereAlign_eq_inf'_offDiag {N d : ℕ} (hN : 2 ≤ N)
    {X : Fin N → EuclideanSpace ℝ (Fin d)} (hX : ∀ j, ‖X j‖ = 1) :
    let S := Finset.univ.filter (fun p : Fin N × Fin N ↦ p.1 ≠ p.2)
    have hS : S.Nonempty := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [S, Fin.ext_iff]⟩
    smSphereAlign (by omega) X = S.inf' hS (fun p ↦ ⟪X p.1, X p.2⟫_ℝ) := by
  intro S hS
  refine le_antisymm (Finset.le_inf' hS _ fun p _ ↦ smSphereAlign_le (by omega) X p.1 p.2) ?_
  rw [smSphereAlign_def]
  refine Finset.le_inf' _ _ fun p _ ↦ ?_
  rcases eq_or_ne p.1 p.2 with h_eq | hne
  · rw [h_eq, real_inner_self_eq_norm_sq, hX p.2, one_pow]
    obtain ⟨q, hq⟩ := hS
    exact (Finset.inf'_le (fun r : Fin N × Fin N ↦ ⟪X r.1, X r.2⟫_ℝ) hq).trans
      ((real_inner_le_norm _ _).trans (by rw [hX q.1, hX q.2, mul_one]))
  · exact Finset.inf'_le (fun r : Fin N × Fin N ↦ ⟪X r.1, X r.2⟫_ℝ) (by simp [S, hne])

/-- Squared sphere distance identity `‖x - y‖² = 2 * (1 - ⟪x, y⟫_ℝ)` on $\mathbb{S}^{d-1}$. -/
theorem norm_sub_sq_sphere {d : ℕ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : ‖x - y‖ ^ 2 = 2 * (1 - ⟪x, y⟫_ℝ) := by
  rw [norm_sub_sq_real, hx, hy]; ring

/-- Diameter-alignment identity `smSphereDiam X ^ 2 = 2 * (1 - smSphereAlign X)` on
$\mathbb{S}^{d-1}$. -/
theorem smSphereDiam_sq {N d : ℕ} (hN : 0 < N) {X : Fin N → EuclideanSpace ℝ (Fin d)}
    (hX : ∀ j, ‖X j‖ = 1) :
    smSphereDiam hN X ^ 2 = 2 * (1 - smSphereAlign hN X) := by
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup'
    (⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin N × Fin N)).Nonempty)
    (fun q ↦ ‖X q.1 - X q.2‖)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_inf'
    (⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin N × Fin N)).Nonempty)
    (fun r ↦ ⟪X r.1, X r.2⟫_ℝ)
  refine le_antisymm ?_ ?_
  · have hple : smSphereDiam hN X ^ 2 ≤ ‖X p.1 - X p.2‖ ^ 2 := by
      rw [smSphereDiam_def, hp]
    rw [norm_sub_sq_sphere (hX p.1) (hX p.2)] at hple
    linarith [smSphereAlign_le hN X p.1 p.2]
  · have hqle : ‖X q.1 - X q.2‖ ^ 2 ≤ smSphereDiam hN X ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (le_smSphereDiam hN X q.1 q.2) 2
    rw [norm_sub_sq_sphere (hX q.1) (hX q.2)] at hqle
    have hq' : smSphereAlign hN X = ⟪X q.1, X q.2⟫_ℝ := by rw [smSphereAlign_def, hq]
    linarith

/-- Squared Frobenius distance identity `‖U - V‖_F² = 2 * (n - tr(U Vᵀ))` on $O(n)$. -/
theorem norm_sub_sq_mat_SO {n : ℕ} {U V : Matrix (Fin n) (Fin n) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin n) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    ‖U - V‖ ^ 2 = 2 * ((n : ℝ) - (U * Vᵀ).trace) := by
  have hVtV : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 hV
  have hUUt : U * Uᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 hU
  have hVVt : V * Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 hV
  have hUV : (U * Vᵀ) * (U * Vᵀ)ᵀ = 1 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc Vᵀ V Uᵀ, hVtV, Matrix.one_mul, hUUt]
  rw [frobenius_norm_sub_eq_one_sub_mul_transpose U hVVt,
    frobenius_norm_one_sub_sq hUV, Fintype.card_fin]
  ring

/-- Diameter-alignment identity `smMatDiam U ^ 2 = 2 * (n - smMatAlign U)` on $O(n)$. -/
theorem smMatDiam_sq {N n : ℕ} (hN : 0 < N) {U : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hU : ∀ j, U j ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    smMatDiam hN U ^ 2 = 2 * ((n : ℝ) - smMatAlign hN U) := by
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup'
    (⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin N × Fin N)).Nonempty)
    (fun q ↦ ‖U q.1 - U q.2‖)
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_inf'
    (⟨(⟨0, hN⟩, ⟨0, hN⟩), Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin N × Fin N)).Nonempty)
    (fun r ↦ (U r.1 * (U r.2)ᵀ).trace)
  refine le_antisymm ?_ ?_
  · have hple : smMatDiam hN U ^ 2 ≤ ‖U p.1 - U p.2‖ ^ 2 := by
      rw [smMatDiam_def, hp]
    rw [norm_sub_sq_mat_SO (hU p.1) (hU p.2)] at hple
    linarith [smMatAlign_le hN U p.1 p.2]
  · have hqle : ‖U q.1 - U q.2‖ ^ 2 ≤ smMatDiam hN U ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (le_smMatDiam hN U q.1 q.2) 2
    rw [norm_sub_sq_mat_SO (hU q.1) (hU q.2)] at hqle
    have hq' : smMatAlign hN U = (U q.1 * (U q.2)ᵀ).trace := by rw [smMatAlign_def, hq]
    linarith

/-- Alignment-diameter identity `smMatAlign U = n - smMatDiam U ^ 2 / 2` on $O(n)$. -/
theorem smMatAlign_eq_dim_sub_half_smMatDiam_sq {N n : ℕ} (hN : 0 < N)
    {U : Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hU : ∀ j, U j ∈ Matrix.orthogonalGroup (Fin n) ℝ) :
    smMatAlign hN U = (n : ℝ) - smMatDiam hN U ^ 2 / 2 := by
  linarith [smMatDiam_sq hN hU]

/-- Trace inner-product identity `⟪U, V⟫_F = tr(U Vᵀ)` for real square matrices. -/
theorem frobenius_inner_eq_trace_mul_transpose {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℝ) :
    ⟪U, V⟫_ℝ = (U * Vᵀ).trace := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.trace_mul_comm, ← Matrix.trace_transpose,
    Matrix.transpose_mul, Matrix.transpose_transpose]

/-- General time-derivative formula `\eqref{F-17}_1` / `\eqref{F-8}_1` for
`h_{ij}(t) = ⟪x_i, x_j⟫_ℝ` along any solution of `\eqref{F-3}`. -/
theorem hasDerivAt_inner_sphereMatrix {N d n : ℕ} {κ : ℝ}
    {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hsol : IsSphereMatrixSol κ Ω A x₀ U₀ x U) (t : ℝ) (i j : Fin N) :
    HasDerivAt (fun s ↦ ⟪x s i, x s j⟫_ℝ)
      (⟪x t i, (Ω j - Ω i).toEuclideanLin (x t j)⟫_ℝ + (κ / (N : ℝ)) * ∑ k : Fin N,
        ((U t i * (U t k)ᵀ).trace * (⟪x t k, x t j⟫_ℝ - ⟪x t i, x t k⟫_ℝ * ⟪x t i, x t j⟫_ℝ) +
         (U t j * (U t k)ᵀ).trace *
           (⟪x t i, x t k⟫_ℝ - ⟪x t k, x t j⟫_ℝ * ⟪x t i, x t j⟫_ℝ))) t := by
  have hfree : ⟪(Ω i).toEuclideanLin (x t i), x t j⟫_ℝ +
      ⟪x t i, (Ω j).toEuclideanLin (x t j)⟫_ℝ =
      ⟪x t i, (Ω j - Ω i).toEuclideanLin (x t j)⟫_ℝ := by
    have h1 := inner_toEuclideanLin_skew_add (hsol.skew_omega i) (x t i) (x t j)
    rw [map_sub, LinearMap.sub_apply, inner_sub_right]
    linarith
  refine ((hsol.hasDerivAt_x t i).inner ℝ (hsol.hasDerivAt_x t j)).congr_deriv ?_
  simp only [sphereMatrixFieldX_def, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, conj_trivial, sum_inner, inner_sum, inner_sub_left, inner_sub_right,
    frobenius_inner_eq_trace_mul_transpose]
  have hre : ⟪x t i, (Ω j).toEuclideanLin (x t j)⟫_ℝ +
      (κ / (N : ℝ)) * ∑ k : Fin N, (U t j * (U t k)ᵀ).trace *
        (⟪x t i, x t k⟫_ℝ - ⟪x t k, x t j⟫_ℝ * ⟪x t i, x t j⟫_ℝ) +
      (⟪(Ω i).toEuclideanLin (x t i), x t j⟫_ℝ +
      (κ / (N : ℝ)) * ∑ k : Fin N, (U t i * (U t k)ᵀ).trace *
        (⟪x t k, x t j⟫_ℝ - ⟪x t k, x t i⟫_ℝ * ⟪x t i, x t j⟫_ℝ)) =
      (⟪(Ω i).toEuclideanLin (x t i), x t j⟫_ℝ + ⟪x t i, (Ω j).toEuclideanLin (x t j)⟫_ℝ) +
      ((κ / (N : ℝ)) * ∑ k : Fin N, (U t i * (U t k)ᵀ).trace *
        (⟪x t k, x t j⟫_ℝ - ⟪x t k, x t i⟫_ℝ * ⟪x t i, x t j⟫_ℝ) +
       (κ / (N : ℝ)) * ∑ k : Fin N, (U t j * (U t k)ᵀ).trace *
        (⟪x t i, x t k⟫_ℝ - ⟪x t k, x t j⟫_ℝ * ⟪x t i, x t j⟫_ℝ)) := by ring
  rw [hre, hfree, ← mul_add, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [real_inner_comm (x t k) (x t i)]

/-- General time-derivative formula `\eqref{F-17}_2` / `\eqref{F-8}_2` for `G_{ij}(t) = U_i U_jᵀ`
along any solution of `\eqref{F-3}`. -/
theorem hasDerivAt_relMat_sphereMatrix {N d n : ℕ} {κ : ℝ}
    {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hsol : IsSphereMatrixSol κ Ω A x₀ U₀ x U) (t : ℝ) (i j : Fin N) :
    HasDerivAt (fun s ↦ U s i * (U s j)ᵀ)
      (A i * (U t i * (U t j)ᵀ) - (U t i * (U t j)ᵀ) * A j +
        (κ / (2 * (N : ℝ))) • ∑ k : Fin N,
          (⟪x t i, x t k⟫_ℝ • (U t k * (U t j)ᵀ - (U t i * (U t k)ᵀ) * (U t i * (U t j)ᵀ)) +
           ⟪x t j, x t k⟫_ℝ •
             (U t i * (U t k)ᵀ - (U t i * (U t j)ᵀ) * (U t k * (U t j)ᵀ)))) t := by
  refine ((hasDerivAt_mul_realMat (hsol.hasDerivAt_U t i)
    (hasDerivAt_transpose_realMat (hsol.hasDerivAt_U t j)))).congr_deriv ?_
  rw [sphereMatrixFieldU_def, sphereMatrixFieldU_def, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.transpose_sum, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.transpose_mul, hsol.skew_A j, Matrix.mul_neg]
  have hc1 : (∑ k : Fin N, ⟪x t i, x t k⟫_ℝ • (U t k - U t i * (U t k)ᵀ * U t i)) * (U t j)ᵀ +
      U t i * ∑ k : Fin N, (⟪x t j, x t k⟫_ℝ • (U t k - U t j * (U t k)ᵀ * U t j))ᵀ =
      ∑ k : Fin N,
        (⟪x t i, x t k⟫_ℝ • (U t k * (U t j)ᵀ - (U t i * (U t k)ᵀ) * (U t i * (U t j)ᵀ)) +
         ⟪x t j, x t k⟫_ℝ • (U t i * (U t k)ᵀ - (U t i * (U t j)ᵀ) * (U t k * (U t j)ᵀ))) := by
    rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.transpose_sub,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.sub_mul, Matrix.mul_sub]
    congr 2 <;> simp only [Matrix.mul_assoc]
  have hre : (A i * U t i * (U t j)ᵀ + (κ / (2 * (N : ℝ))) •
        ((∑ k : Fin N, ⟪x t i, x t k⟫_ℝ • (U t k - U t i * (U t k)ᵀ * U t i)) * (U t j)ᵀ)) +
      (U t i * -((U t j)ᵀ * A j) + (κ / (2 * (N : ℝ))) •
        (U t i * ∑ k : Fin N, (⟪x t j, x t k⟫_ℝ • (U t k - U t j * (U t k)ᵀ * U t j))ᵀ)) =
      (A i * (U t i * (U t j)ᵀ) - U t i * (U t j)ᵀ * A j) + (κ / (2 * (N : ℝ))) •
        ((∑ k : Fin N, ⟪x t i, x t k⟫_ℝ • (U t k - U t i * (U t k)ᵀ * U t i)) * (U t j)ᵀ +
          U t i * ∑ k : Fin N, (⟪x t j, x t k⟫_ℝ • (U t k - U t j * (U t k)ᵀ * U t j))ᵀ) := by
    rw [Matrix.mul_neg, ← Matrix.mul_assoc (U t i) (U t j)ᵀ (A j),
      Matrix.mul_assoc (A i) (U t i) (U t j)ᵀ, smul_add]
    abel
  rw [hre, hc1]

/-- Exact Ha–Ryoo derivative formula for `‖U_i - U_j‖_F² = 2 (n - tr(G_{ij}))` along any solution
of `\eqref{F-3}`. -/
theorem hasDerivAt_norm_sub_sq_mat_sphereMatrix {N d n : ℕ} {κ : ℝ}
    {Ω : Fin N → Matrix (Fin d) (Fin d) ℝ} {A : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x₀ : Fin N → EuclideanSpace ℝ (Fin d)} {U₀ : Fin N → Matrix (Fin n) (Fin n) ℝ}
    {x : ℝ → Fin N → EuclideanSpace ℝ (Fin d)} {U : ℝ → Fin N → Matrix (Fin n) (Fin n) ℝ}
    (hsol : IsSphereMatrixSol κ Ω A x₀ U₀ x U) (t : ℝ) (i j : Fin N) :
    HasDerivAt (fun s ↦ ‖U s i - U s j‖ ^ 2)
      (-2 * (U t i * (U t j)ᵀ * (A i - A j)).trace -
        (κ / (N : ℝ)) * ∑ k : Fin N,
          (⟪x t i, x t k⟫_ℝ * (U t k * (U t j)ᵀ - (U t i * (U t k)ᵀ) * (U t i * (U t j)ᵀ)).trace +
           ⟪x t j, x t k⟫_ℝ * (U t i * (U t k)ᵀ - (U t i * (U t j)ᵀ) * (U t k * (U t j)ᵀ)).trace))
      t := by
  have hO : ∀ s k, U s k ∈ Matrix.orthogonalGroup (Fin n) ℝ := fun s k ↦
    (hsol.mem_specialOrthogonalGroup s k).1
  have h_eq : (fun s ↦ ‖U s i - U s j‖ ^ 2) = fun s ↦ 2 * ((n : ℝ) - (U s i * (U s j)ᵀ).trace) :=
    funext fun s ↦ norm_sub_sq_mat_SO (hO s i) (hO s j)
  rw [h_eq]
  have hsub : HasDerivAt (fun s ↦ (n : ℝ) - (U s i * (U s j)ᵀ).trace)
      (0 - (A i * (U t i * (U t j)ᵀ) - (U t i * (U t j)ᵀ) * A j +
        (κ / (2 * (N : ℝ))) • ∑ k : Fin N,
          (⟪x t i, x t k⟫_ℝ • (U t k * (U t j)ᵀ - (U t i * (U t k)ᵀ) * (U t i * (U t j)ᵀ)) +
           ⟪x t j, x t k⟫_ℝ •
             (U t i * (U t k)ᵀ - (U t i * (U t j)ᵀ) * (U t k * (U t j)ᵀ)))).trace) t :=
    (hasDerivAt_const t (n : ℝ)).sub
      (hasDerivAt_trace_realMat (hasDerivAt_relMat_sphereMatrix hsol t i j))
  refine (HasDerivAt.const_mul 2 hsub).congr_deriv ?_
  have htr_free : (A i * (U t i * (U t j)ᵀ) - U t i * (U t j)ᵀ * A j).trace =
      (U t i * (U t j)ᵀ * (A i - A j)).trace := by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm (A i), Matrix.mul_sub, Matrix.trace_sub]
  rw [Matrix.trace_add, htr_free, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  simp_rw [Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  ring

end Functionals

/-! ### 3. Shared Extremal Coupling Estimates for Sections 6.1–6.3 -/

section CouplingBounds

/-- Lower bound on the sphere-alignment coupling sum at a minimizing pair `(i, j)`. -/
theorem inner_homog_at_min_ge {N d n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (hN : 0 < N)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hx : ∀ k, ‖x k‖ = 1)
    {U : Fin N → Matrix (Fin n) (Fin n) ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hU_ge : ∀ p q, γ ≤ (U p * (U q)ᵀ).trace) {i j : Fin N}
    (hx_pos : 0 < ⟪x i, x j⟫_ℝ) (hx_min : ∀ p q, ⟪x i, x j⟫_ℝ ≤ ⟪x p, x q⟫_ℝ) :
    (κ * γ / 2) * ⟪x i, x j⟫_ℝ * (1 - ⟪x i, x j⟫_ℝ) ≤
      (κ / (N : ℝ)) * ∑ k : Fin N,
        ((U i * (U k)ᵀ).trace * (⟪x k, x j⟫_ℝ - ⟪x i, x k⟫_ℝ * ⟪x i, x j⟫_ℝ) +
         (U j * (U k)ᵀ).trace * (⟪x i, x k⟫_ℝ - ⟪x k, x j⟫_ℝ * ⟪x i, x j⟫_ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hterm : ∀ k : Fin N,
      γ * ⟪x i, x j⟫_ℝ * ((1 - ⟪x i, x k⟫_ℝ) + (1 - ⟪x k, x j⟫_ℝ)) ≤
        (U i * (U k)ᵀ).trace * (⟪x k, x j⟫_ℝ - ⟪x i, x k⟫_ℝ * ⟪x i, x j⟫_ℝ) +
        (U j * (U k)ᵀ).trace * (⟪x i, x k⟫_ℝ - ⟪x k, x j⟫_ℝ * ⟪x i, x j⟫_ℝ) := fun k ↦ by
    have hik_le : ⟪x i, x k⟫_ℝ ≤ 1 :=
      (real_inner_le_norm _ _).trans (by rw [hx i, hx k, mul_one])
    have hkj_le : ⟪x k, x j⟫_ℝ ≤ 1 :=
      (real_inner_le_norm _ _).trans (by rw [hx k, hx j, mul_one])
    have h1 : ⟪x i, x j⟫_ℝ * (1 - ⟪x i, x k⟫_ℝ) ≤ ⟪x k, x j⟫_ℝ - ⟪x i, x k⟫_ℝ * ⟪x i, x j⟫_ℝ := by
      linarith [hx_min k j]
    have h2 : ⟪x i, x j⟫_ℝ * (1 - ⟪x k, x j⟫_ℝ) ≤ ⟪x i, x k⟫_ℝ - ⟪x k, x j⟫_ℝ * ⟪x i, x j⟫_ℝ := by
      linarith [hx_min i k]
    have h1nn : 0 ≤ ⟪x i, x j⟫_ℝ * (1 - ⟪x i, x k⟫_ℝ) := mul_nonneg hx_pos.le (by linarith)
    have h2nn : 0 ≤ ⟪x i, x j⟫_ℝ * (1 - ⟪x k, x j⟫_ℝ) := mul_nonneg hx_pos.le (by linarith)
    calc γ * ⟪x i, x j⟫_ℝ * ((1 - ⟪x i, x k⟫_ℝ) + (1 - ⟪x k, x j⟫_ℝ))
        = γ * (⟪x i, x j⟫_ℝ * (1 - ⟪x i, x k⟫_ℝ)) +
          γ * (⟪x i, x j⟫_ℝ * (1 - ⟪x k, x j⟫_ℝ)) := by ring
      _ ≤ (U i * (U k)ᵀ).trace * (⟪x k, x j⟫_ℝ - ⟪x i, x k⟫_ℝ * ⟪x i, x j⟫_ℝ) +
          (U j * (U k)ᵀ).trace * (⟪x i, x k⟫_ℝ - ⟪x k, x j⟫_ℝ * ⟪x i, x j⟫_ℝ) :=
          add_le_add (mul_le_mul (hU_ge i k) h1 h1nn (hγ.trans (hU_ge i k)))
            (mul_le_mul (hU_ge j k) h2 h2nn (hγ.trans (hU_ge j k)))
  have hgeom : ∀ k : Fin N,
      (1 - ⟪x i, x j⟫_ℝ) / 2 ≤ (1 - ⟪x i, x k⟫_ℝ) + (1 - ⟪x k, x j⟫_ℝ) := fun k ↦ by
    have hsq1 : ‖x i - x k‖ ^ 2 = 2 * (1 - ⟪x i, x k⟫_ℝ) := norm_sub_sq_sphere (hx i) (hx k)
    have hsq2 : ‖x k - x j‖ ^ 2 = 2 * (1 - ⟪x k, x j⟫_ℝ) := norm_sub_sq_sphere (hx k) (hx j)
    have hsq12 : ‖x i - x j‖ ^ 2 = 2 * (1 - ⟪x i, x j⟫_ℝ) := norm_sub_sq_sphere (hx i) (hx j)
    have htri : ‖x i - x j‖ ≤ ‖x i - x k‖ + ‖x k - x j‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (x i - x k) (x k - x j)
    have h4 : ‖x i - x j‖ ^ 2 ≤ 2 * (‖x i - x k‖ ^ 2 + ‖x k - x j‖ ^ 2) := by
      nlinarith [sq_nonneg (‖x i - x k‖ - ‖x k - x j‖), norm_nonneg (x i - x j)]
    linarith
  have hconst : (κ * γ / 2) * ⟪x i, x j⟫_ℝ * (1 - ⟪x i, x j⟫_ℝ) =
      (κ / (N : ℝ)) * ∑ _k : Fin N, γ * ⟪x i, x j⟫_ℝ * ((1 - ⟪x i, x j⟫_ℝ) / 2) := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hN_pos.ne']
  calc (κ * γ / 2) * ⟪x i, x j⟫_ℝ * (1 - ⟪x i, x j⟫_ℝ)
      = (κ / (N : ℝ)) * ∑ _k : Fin N, γ * ⟪x i, x j⟫_ℝ * ((1 - ⟪x i, x j⟫_ℝ) / 2) := hconst
    _ ≤ (κ / (N : ℝ)) * ∑ k : Fin N,
          γ * ⟪x i, x j⟫_ℝ * ((1 - ⟪x i, x k⟫_ℝ) + (1 - ⟪x k, x j⟫_ℝ)) := by
          gcongr with k _; exact hgeom k
    _ ≤ (κ / (N : ℝ)) * ∑ k : Fin N,
          ((U i * (U k)ᵀ).trace * (⟪x k, x j⟫_ℝ - ⟪x i, x k⟫_ℝ * ⟪x i, x j⟫_ℝ) +
           (U j * (U k)ᵀ).trace * (⟪x i, x k⟫_ℝ - ⟪x k, x j⟫_ℝ * ⟪x i, x j⟫_ℝ)) := by
          gcongr with k _; exact hterm k

/-- Sharp Ha–Ryoo upper bound on the matrix-diameter coupling sum at a maximizing pair `(i, j)`. -/
theorem mat_haRyoo_coupling_le_sharp {N d n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (hN : 0 < N)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {mx : ℝ} (hmx : 0 ≤ mx)
    (hx_ge : ∀ p q, mx ≤ ⟪x p, x q⟫_ℝ)
    {U : Fin N → Matrix (Fin n) (Fin n) ℝ} (hU : ∀ k, U k ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {i j : Fin N} (hij_le2 : ‖U i - U j‖ ^ 2 ≤ 2)
    (hij_max : ∀ p q, ‖U p - U q‖ ^ 2 ≤ ‖U i - U j‖ ^ 2) :
    -(κ / (N : ℝ)) * ∑ k : Fin N,
        (⟪x i, x k⟫_ℝ * (U k * (U j)ᵀ - (U i * (U k)ᵀ) * (U i * (U j)ᵀ)).trace +
         ⟪x j, x k⟫_ℝ * (U i * (U k)ᵀ - (U i * (U j)ᵀ) * (U k * (U j)ᵀ)).trace) ≤
      -(κ * mx) * (2 - ‖U i - U j‖ ^ 2) * ‖U i - U j‖ ^ 2 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hO_rel : ∀ p q, (U p * (U q)ᵀ) * (U p * (U q)ᵀ)ᵀ = 1 := fun p q ↦ by
    have hq : (U q)ᵀ * U q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 (hU q)
    have hp : U p * (U p)ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 (hU p)
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (U q)ᵀ (U q) (U p)ᵀ, hq, Matrix.one_mul, hp]
  have hnorm_rel : ∀ p q, ‖(1 : Matrix (Fin n) (Fin n) ℝ) - U p * (U q)ᵀ‖ ^ 2 = ‖U p - U q‖ ^ 2 :=
    fun p q ↦ by
      have hq : U q * (U q)ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 (hU q)
      rw [← frobenius_norm_sub_eq_one_sub_mul_transpose (U p) hq]
  have hG_prod : ∀ k, (U i * (U k)ᵀ) * (U k * (U j)ᵀ) = U i * (U j)ᵀ := fun k ↦ by
    have hk : (U k)ᵀ * U k = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 (hU k)
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (U k)ᵀ (U k) (U j)ᵀ, hk, Matrix.one_mul]
  have hterm_x : ∀ k : Fin N,
      mx * ((2 - ‖U i - U j‖ ^ 2) * ‖U i - U j‖ ^ 2) ≤
        ⟪x i, x k⟫_ℝ * (U k * (U j)ᵀ - (U i * (U k)ᵀ) * (U i * (U j)ᵀ)).trace +
        ⟪x j, x k⟫_ℝ * (U i * (U k)ᵀ - (U i * (U j)ᵀ) * (U k * (U j)ᵀ)).trace := fun k ↦ by
    have hL := trace_sub_mul_sq_ge_haRyoo (hO_rel i k) (hO_rel k j)
    have hR := trace_sub_mul_sq_ge_haRyoo_right (hO_rel i k) (hO_rel k j)
    rw [hG_prod k, hnorm_rel i j, hnorm_rel k j, hnorm_rel i k] at hL hR
    have h1 : (‖U i - U j‖ ^ 2 - ‖U k - U j‖ ^ 2) +
        (1 - ‖U i - U j‖ ^ 2 / 2) * ‖U i - U k‖ ^ 2 ≤
        (U k * (U j)ᵀ - (U i * (U k)ᵀ) * (U i * (U j)ᵀ)).trace := hL
    have h2 : (‖U i - U j‖ ^ 2 - ‖U i - U k‖ ^ 2) +
        (1 - ‖U i - U j‖ ^ 2 / 2) * ‖U k - U j‖ ^ 2 ≤
        (U i * (U k)ᵀ - (U i * (U j)ᵀ) * (U k * (U j)ᵀ)).trace := hR
    have h1nn : 0 ≤ (‖U i - U j‖ ^ 2 - ‖U k - U j‖ ^ 2) +
        (1 - ‖U i - U j‖ ^ 2 / 2) * ‖U i - U k‖ ^ 2 :=
      add_nonneg (sub_nonneg.2 (hij_max k j)) (mul_nonneg (by linarith) (sq_nonneg _))
    have h2nn : 0 ≤ (‖U i - U j‖ ^ 2 - ‖U i - U k‖ ^ 2) +
        (1 - ‖U i - U j‖ ^ 2 / 2) * ‖U k - U j‖ ^ 2 :=
      add_nonneg (sub_nonneg.2 (hij_max i k)) (mul_nonneg (by linarith) (sq_nonneg _))
    have hmul := add_le_add
      (mul_le_mul (hx_ge i k) h1 h1nn (hmx.trans (hx_ge i k)))
      (mul_le_mul (hx_ge j k) h2 h2nn (hmx.trans (hx_ge j k)))
    have halg : (2 - ‖U i - U j‖ ^ 2) * ‖U i - U j‖ ^ 2 ≤
        ((‖U i - U j‖ ^ 2 - ‖U k - U j‖ ^ 2) + (1 - ‖U i - U j‖ ^ 2 / 2) * ‖U i - U k‖ ^ 2) +
        ((‖U i - U j‖ ^ 2 - ‖U i - U k‖ ^ 2) + (1 - ‖U i - U j‖ ^ 2 / 2) * ‖U k - U j‖ ^ 2) := by
      have hik : ‖U i - U k‖ ^ 2 ≤ ‖U i - U j‖ ^ 2 := hij_max i k
      have hkj : ‖U k - U j‖ ^ 2 ≤ ‖U i - U j‖ ^ 2 := hij_max k j
      nlinarith
    calc mx * ((2 - ‖U i - U j‖ ^ 2) * ‖U i - U j‖ ^ 2)
        ≤ mx * (((‖U i - U j‖ ^ 2 - ‖U k - U j‖ ^ 2) +
            (1 - ‖U i - U j‖ ^ 2 / 2) * ‖U i - U k‖ ^ 2) +
          ((‖U i - U j‖ ^ 2 - ‖U i - U k‖ ^ 2) +
            (1 - ‖U i - U j‖ ^ 2 / 2) * ‖U k - U j‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left halg hmx
      _ = mx * ((‖U i - U j‖ ^ 2 - ‖U k - U j‖ ^ 2) +
            (1 - ‖U i - U j‖ ^ 2 / 2) * ‖U i - U k‖ ^ 2) +
          mx * ((‖U i - U j‖ ^ 2 - ‖U i - U k‖ ^ 2) +
            (1 - ‖U i - U j‖ ^ 2 / 2) * ‖U k - U j‖ ^ 2) := by ring
      _ ≤ _ := hmul
  have hsum : (κ * mx) * (2 - ‖U i - U j‖ ^ 2) * ‖U i - U j‖ ^ 2 ≤
      (κ / (N : ℝ)) * ∑ k : Fin N,
        (⟪x i, x k⟫_ℝ * (U k * (U j)ᵀ - (U i * (U k)ᵀ) * (U i * (U j)ᵀ)).trace +
         ⟪x j, x k⟫_ℝ * (U i * (U k)ᵀ - (U i * (U j)ᵀ) * (U k * (U j)ᵀ)).trace) := by
    calc (κ * mx) * (2 - ‖U i - U j‖ ^ 2) * ‖U i - U j‖ ^ 2
        = (κ / (N : ℝ)) * ∑ _k : Fin N,
            mx * ((2 - ‖U i - U j‖ ^ 2) * ‖U i - U j‖ ^ 2) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hN_pos.ne']
      _ ≤ _ := by gcongr with k _; exact hterm_x k
  linarith

/-- Ha–Ryoo upper bound on the matrix-diameter coupling sum at a maximizing pair `(i, j)`. -/
theorem mat_haRyoo_coupling_le {N d n : ℕ} {κ : ℝ} (hκ : 0 ≤ κ) (hN : 0 < N)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {mx : ℝ} (hmx : 0 ≤ mx)
    (hx_ge : ∀ p q, mx ≤ ⟪x p, x q⟫_ℝ)
    {U : Fin N → Matrix (Fin n) (Fin n) ℝ} (hU : ∀ k, U k ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    {i j : Fin N} (hij_le2 : ‖U i - U j‖ ^ 2 ≤ 2)
    (hij_max : ∀ p q, ‖U p - U q‖ ^ 2 ≤ ‖U i - U j‖ ^ 2) :
    -(κ / (N : ℝ)) * ∑ k : Fin N,
        (⟪x i, x k⟫_ℝ * (U k * (U j)ᵀ - (U i * (U k)ᵀ) * (U i * (U j)ᵀ)).trace +
         ⟪x j, x k⟫_ℝ * (U i * (U k)ᵀ - (U i * (U j)ᵀ) * (U k * (U j)ᵀ)).trace) ≤
      -(κ * mx / 2) * (2 - ‖U i - U j‖ ^ 2) * ‖U i - U j‖ ^ 2 := by
  have h := mat_haRyoo_coupling_le_sharp hκ hN hmx hx_ge hU hij_le2 hij_max
  have hnn : 0 ≤ (κ * mx / 2) * (2 - ‖U i - U j‖ ^ 2) * ‖U i - U j‖ ^ 2 := by
    refine mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hκ hmx) zero_le_two) (by linarith))
      (sq_nonneg _)
  linarith

end CouplingBounds

end Papers.arxiv_2112_14272
