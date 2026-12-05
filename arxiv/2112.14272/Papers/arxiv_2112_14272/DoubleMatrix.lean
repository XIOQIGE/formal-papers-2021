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

public import Papers.arxiv_2112_14272.DoubleSphere
public import Papers.arxiv_2112_14272.LoheTensorModel
public import Papers.arxiv_2112_14272.MatrixComparison

import PaperLib.Analysis.ODE.BoundedLipschitzFlow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Double Matrix Model, Tensor Equivalences, and Proposition 2.2

Formalization of Section 2.1 (Proposition 2.2) and the Cauchy-problem foundations of Section 2.2
(decoupled and coupled double matrix models `\eqref{B-3-0}`–`\eqref{B-3-1}`, unitary invariance,
and global well-posedness) of Seung-Yeal Ha, Dohyun Kim, and Hansol Park, *An algebraic approach
for the weak coupling of multiple Lohe tensor models* (`arXiv:2112.14272v1`).

## Main declarations

- `Papers.arxiv_2112_14272.vecTensorMatrix`,
  `Papers.arxiv_2112_14272.IsDoubleSphereGenLoheSol`,
  `Papers.arxiv_2112_14272.doubleSphere_to_genLohe`,
  `Papers.arxiv_2112_14272.genLohe_to_doubleSphere`:
  equivalence between the double sphere model and the rank-2 generalized Lohe matrix model.
- `Papers.arxiv_2112_14272.hermitianNatFreq`,
  `Papers.arxiv_2112_14272.IsDecoupledLoheMatrixSol`,
  `Papers.arxiv_2112_14272.IsDoubleMatrixODE`, `Papers.arxiv_2112_14272.IsDoubleMatrixSol`,
  `Papers.arxiv_2112_14272.IsDoubleMatrixSol.mem_unitaryGroup`,
  `Papers.arxiv_2112_14272.existsUnique_doubleMatrixODE`,
  `Papers.arxiv_2112_14272.existsUnique_doubleMatrixSol`:
  unitary invariance and global existence and uniqueness on `ℝ` for the double matrix model.

## Source correspondence

- `main.tex`:
  - Section 2.1, Proposition 2.2 (`\label{P2.2}`, lines 270–288):
    `doubleSphere_to_genLohe`, `genLohe_to_doubleSphere`.
  - Section 2.2, Eqs. `\eqref{B-3-0}`–`\eqref{B-3-1}` (lines 296–314):
    `IsDecoupledLoheMatrixSol`, `IsDoubleMatrixODE`, `IsDoubleMatrixSol`,
    `IsDoubleMatrixSol.mem_unitaryGroup`, `existsUnique_doubleMatrixSol`.

## Source discrepancy notes

None (Propositions 2.3–2.5 and their statement notes are formalized in
`DoubleMatrixCounterexamples`, `DoubleMatrixAggregation`, `DoubleMatrixDynamics`, and
`DoubleMatrixEquivalence`).
-/

@[expose] public section

open Filter Metric Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal

noncomputable section

namespace Papers.arxiv_2112_14272

/-! ### 0. Frobenius Matrix Derivative Helpers -/

section MatDerivHelpers

private def matEntryCLM {m n : Type*} [Fintype m] [Fintype n] (i : m) (j : n) :
    Matrix m n ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl } 1
    (fun M ↦ by dsimp; rw [one_mul]; exact Matrix.norm_apply_le_frobenius_norm M i j)

private def piToMatCLM {m n : Type*} [Fintype m] [Fintype n] :
    (m → n → ℂ) →L[ℝ] Matrix m n ℂ :=
  LinearMap.mkContinuous
    { toFun := Matrix.of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl } (Fintype.card m * Fintype.card n : ℕ)
    (fun M ↦ by
      change ‖Matrix.of M‖ ≤ ((Fintype.card m * Fintype.card n : ℕ) : ℝ) * ‖M‖
      have hsq : ‖Matrix.of M‖ ^ 2 ≤
          ((Fintype.card m * Fintype.card n : ℕ) : ℝ) ^ 2 * ‖M‖ ^ 2 := by
        rw [Matrix.frobenius_norm_sq_eq_sum_normSq]
        calc ∑ i : m, ∑ j : n, Complex.normSq (M i j)
            ≤ ∑ _i : m, ∑ _j : n, ‖M‖ ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              rw [Complex.normSq_eq_norm_sq]
              gcongr
              exact (norm_le_pi_norm (M i) j).trans (norm_le_pi_norm M i)
          _ = (Fintype.card m * Fintype.card n : ℕ) * ‖M‖ ^ 2 := by
              simp [mul_assoc]
          _ ≤ ((Fintype.card m * Fintype.card n : ℕ) : ℝ) ^ 2 * ‖M‖ ^ 2 := by
              gcongr
              norm_cast
              exact Nat.le_self_pow (by decide : 2 ≠ 0) _
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (by simpa [mul_pow] using hsq))

private lemma hasDerivAt_mat_entry {m n : Type*} [Finite m] [Finite n]
    {f : ℝ → Matrix m n ℂ} {f' : Matrix m n ℂ} {t : ℝ} (hf : HasDerivAt f f' t)
    (i : m) (j : n) :
    HasDerivAt (fun s ↦ f s i j) (f' i j) t :=
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  (matEntryCLM i j).hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_mat_of_entries {m n : Type*} [Finite m] [Finite n]
    {f : ℝ → Matrix m n ℂ} {f' : Matrix m n ℂ} {t : ℝ}
    (hf : ∀ i j, HasDerivAt (fun s ↦ f s i j) (f' i j) t) :
    HasDerivAt f f' t :=
  have := Fintype.ofFinite m; have := Fintype.ofFinite n
  (piToMatCLM (m := m) (n := n)).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_pi.2 fun i ↦ hasDerivAt_pi.2 fun j ↦ hf i j)

end MatDerivHelpers

/-! ### 1. Proposition 2.2: Double Sphere and Generalized Lohe Matrix Model -/

section Prop22

/-- Outer product `u ⊗ v` of two real Euclidean vectors viewed as a `d₁ × d₂` complex matrix. -/
def vecTensorMatrix {d₁ d₂ : ℕ} (u : EuclideanSpace ℝ (Fin d₁))
    (v : EuclideanSpace ℝ (Fin d₂)) : Matrix (Fin d₁) (Fin d₂) ℂ :=
  Matrix.of fun a b ↦ (u a : ℂ) * (v b : ℂ)

@[simp]
theorem vecTensorMatrix_apply {d₁ d₂ : ℕ} (u : EuclideanSpace ℝ (Fin d₁))
    (v : EuclideanSpace ℝ (Fin d₂)) (a : Fin d₁) (b : Fin d₂) :
    vecTensorMatrix u v a b = (u a : ℂ) * (v b : ℂ) := rfl

private lemma vecTensorMatrix_conjTranspose {d₁ d₂ : ℕ}
    (u : EuclideanSpace ℝ (Fin d₁)) (v : EuclideanSpace ℝ (Fin d₂)) :
    (vecTensorMatrix u v)ᴴ = vecTensorMatrix v u := by
  ext b a; simp [Matrix.conjTranspose_apply, mul_comm]

private lemma vecTensorMatrix_mul_vecTensorMatrix {d₁ d₂ d₃ : ℕ}
    (u₁ : EuclideanSpace ℝ (Fin d₁)) (v₁ v₂ : EuclideanSpace ℝ (Fin d₂))
    (w : EuclideanSpace ℝ (Fin d₃)) :
    vecTensorMatrix u₁ v₁ * vecTensorMatrix v₂ w = (⟪v₁, v₂⟫_ℝ : ℂ) • vecTensorMatrix u₁ w := by
  ext a c
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, vecTensorMatrix_apply,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Complex.ofReal_sum,
    Complex.ofReal_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

private def realToTensorSpace {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : TensorSpace [d] :=
  (TensorSpace.rankOneEquiv d).symm (WithLp.toLp 2 fun i ↦ (x i : ℂ))

private lemma rankTwoEquiv_symm_vecTensorMatrix {d₁ d₂ : ℕ}
    (u : EuclideanSpace ℝ (Fin d₁)) (v : EuclideanSpace ℝ (Fin d₂)) :
    (TensorSpace.rankTwoEquiv d₁ d₂).symm (vecTensorMatrix u v) =
      TensorSpace.tensorProd (realToTensorSpace u) (realToTensorSpace v) := by
  ext α
  obtain ⟨⟨a, b⟩, rfl⟩ := (TensorIdx.prodFinEquiv d₁ d₂).symm.surjective α
  have h1 : (TensorIdx.appendEquiv [d₁] [d₂]).symm ((TensorIdx.prodFinEquiv d₁ d₂).symm (a, b)) =
      ((TensorIdx.finEquiv d₁).symm a, (TensorIdx.finEquiv d₂).symm b) := by
    apply Prod.ext <;> ext1 <;> rfl
  rw [TensorSpace.rankTwoEquiv_symm_apply, Equiv.apply_symm_apply, vecTensorMatrix_apply,
    TensorSpace.tensorProd_apply, h1]
  simp [realToTensorSpace]

private lemma vecTensorMatrix_add_left {d₁ d₂ : ℕ} (u₁ u₂ : EuclideanSpace ℝ (Fin d₁))
    (v : EuclideanSpace ℝ (Fin d₂)) :
    vecTensorMatrix (u₁ + u₂) v = vecTensorMatrix u₁ v + vecTensorMatrix u₂ v := by
  ext a b; simp [add_mul]

private lemma vecTensorMatrix_sub_left {d₁ d₂ : ℕ} (u₁ u₂ : EuclideanSpace ℝ (Fin d₁))
    (v : EuclideanSpace ℝ (Fin d₂)) :
    vecTensorMatrix (u₁ - u₂) v = vecTensorMatrix u₁ v - vecTensorMatrix u₂ v := by
  ext a b; simp [sub_mul]

private lemma vecTensorMatrix_smul_left {d₁ d₂ : ℕ} (r : ℝ) (u : EuclideanSpace ℝ (Fin d₁))
    (v : EuclideanSpace ℝ (Fin d₂)) :
    vecTensorMatrix (r • u) v = (r : ℂ) • vecTensorMatrix u v := by
  ext a b; simp [mul_assoc]

private lemma vecTensorMatrix_sum_left {ι : Type*} [Fintype ι] {d₁ d₂ : ℕ}
    (u : ι → EuclideanSpace ℝ (Fin d₁)) (v : EuclideanSpace ℝ (Fin d₂)) :
    vecTensorMatrix (∑ k, u k) v = ∑ k, vecTensorMatrix (u k) v := by
  ext a b; simp [Matrix.sum_apply, Finset.sum_mul]

private lemma vecTensorMatrix_toEuclideanLin_left {d₁ d₂ : ℕ} (Ω : Matrix (Fin d₁) (Fin d₁) ℝ)
    (u : EuclideanSpace ℝ (Fin d₁)) (v : EuclideanSpace ℝ (Fin d₂)) :
    vecTensorMatrix (Ω.toEuclideanLin u) v = Ω.map ((↑) : ℝ → ℂ) * vecTensorMatrix u v := by
  ext a b
  simp [Matrix.mul_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.sum_mul,
    mul_assoc]

private lemma vecTensorMatrix_add_right {d₁ d₂ : ℕ} (u : EuclideanSpace ℝ (Fin d₁))
    (v₁ v₂ : EuclideanSpace ℝ (Fin d₂)) :
    vecTensorMatrix u (v₁ + v₂) = vecTensorMatrix u v₁ + vecTensorMatrix u v₂ := by
  ext a b; simp [mul_add]

private lemma vecTensorMatrix_sub_right {d₁ d₂ : ℕ} (u : EuclideanSpace ℝ (Fin d₁))
    (v₁ v₂ : EuclideanSpace ℝ (Fin d₂)) :
    vecTensorMatrix u (v₁ - v₂) = vecTensorMatrix u v₁ - vecTensorMatrix u v₂ := by
  ext a b; simp [mul_sub]

private lemma vecTensorMatrix_smul_right {d₁ d₂ : ℕ} (r : ℝ) (u : EuclideanSpace ℝ (Fin d₁))
    (v : EuclideanSpace ℝ (Fin d₂)) :
    vecTensorMatrix u (r • v) = (r : ℂ) • vecTensorMatrix u v := by
  ext a b; simp [mul_left_comm]

private lemma vecTensorMatrix_sum_right {ι : Type*} [Fintype ι] {d₁ d₂ : ℕ}
    (u : EuclideanSpace ℝ (Fin d₁)) (v : ι → EuclideanSpace ℝ (Fin d₂)) :
    vecTensorMatrix u (∑ k, v k) = ∑ k, vecTensorMatrix u (v k) := by
  ext a b; simp [Matrix.sum_apply, Finset.mul_sum]

private lemma vecTensorMatrix_toEuclideanLin_right {d₁ d₂ : ℕ} (Λ : Matrix (Fin d₂) (Fin d₂) ℝ)
    (u : EuclideanSpace ℝ (Fin d₁)) (v : EuclideanSpace ℝ (Fin d₂)) :
    vecTensorMatrix u (Λ.toEuclideanLin v) = vecTensorMatrix u v * (Λ.map ((↑) : ℝ → ℂ))ᵀ := by
  ext a b
  simp only [vecTensorMatrix_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.map_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Rank-2 natural frequency tensor on `[d]` induced by a real skew-symmetric matrix `Ω`. -/
def realSkewNatFreq {d : ℕ} (Ω : Matrix (Fin d) (Fin d) ℝ) (hΩ : Ωᵀ = -Ω) :
    NatFreqTensor [d] where
  toMatrix := Matrix.of fun α β ↦ (Ω (TensorIdx.finEquiv d α) (TensorIdx.finEquiv d β) : ℂ)
  skewHermitian := by
    ext α β
    have h := congrFun (congrFun hΩ (TensorIdx.finEquiv d α)) (TensorIdx.finEquiv d β)
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def, Complex.conj_ofReal,
      Matrix.neg_apply]
    exact_mod_cast h

/-- Action of `realSkewNatFreq Ω hΩ` on a rank-1 tensor `T`. -/
theorem realSkewNatFreq_apply {d : ℕ} (Ω : Matrix (Fin d) (Fin d) ℝ) (hΩ : Ωᵀ = -Ω)
    (T : TensorSpace [d]) (α : TensorIdx [d]) :
    (realSkewNatFreq Ω hΩ).apply T α =
      ∑ b : Fin d, (Ω (TensorIdx.finEquiv d α) b : ℂ) * T ((TensorIdx.finEquiv d).symm b) := by
  rw [NatFreqTensor.apply_apply]
  exact Fintype.sum_equiv (TensorIdx.finEquiv d) _ _ fun β ↦ by simp [realSkewNatFreq]

/-- Rank-4 natural frequency tensor `T ↦ Ω T + T Λᵀ` for `\eqref{B-2}`–`\eqref{B-3}`. -/
def doubleSphereNatFreq {d₁ d₂ : ℕ} (Ω : Matrix (Fin d₁) (Fin d₁) ℝ)
    (Λ : Matrix (Fin d₂) (Fin d₂) ℝ) (hΩ : Ωᵀ = -Ω) (hΛ : Λᵀ = -Λ) :
    NatFreqTensor [d₁, d₂] :=
  NatFreqTensor.fuseFreq (realSkewNatFreq Ω hΩ) (realSkewNatFreq Λ hΛ)

/-- Coupling strength tensor for `\eqref{B-2}`: `κ₀₀ = κ₁₁ = 0`, `κ₀₁ = κ₁₀ = κ`. -/
def doubleSphereCoupling (κ : ℝ) : CouplingTensor 2 :=
  fun i ↦ if i 0 = i 1 then 0 else κ

@[simp] theorem doubleSphereCoupling_ff (κ : ℝ) : doubleSphereCoupling κ ![false, false] = 0 := rfl
@[simp] theorem doubleSphereCoupling_ft (κ : ℝ) : doubleSphereCoupling κ ![false, true] = κ := rfl
@[simp] theorem doubleSphereCoupling_tf (κ : ℝ) : doubleSphereCoupling κ ![true, false] = κ := rfl
@[simp] theorem doubleSphereCoupling_tt (κ : ℝ) : doubleSphereCoupling κ ![true, true] = 0 := rfl

private lemma prodFinEquiv_eq_appendEquiv {d₁ d₂ : ℕ} (a : Fin d₁) (b : Fin d₂) :
    (TensorIdx.prodFinEquiv d₁ d₂).symm (a, b) =
      TensorIdx.appendEquiv [d₁] [d₂]
        ((TensorIdx.finEquiv d₁).symm a, (TensorIdx.finEquiv d₂).symm b) := by
  ext1; rfl

private lemma prodFinEquiv_mix {d₁ d₂ : ℕ} (i : Fin ([d₁, d₂] : List ℕ).length → Bool)
    (a₀ a₁ : Fin d₁) (b₀ b₁ : Fin d₂) :
    TensorIdx.prodFinEquiv d₁ d₂
        (TensorIdx.mix (d := [d₁, d₂]) i
          ((TensorIdx.prodFinEquiv d₁ d₂).symm (a₀, b₀))
          ((TensorIdx.prodFinEquiv d₁ d₂).symm (a₁, b₁))) =
      (if i 0 then a₁ else a₀, if i 1 then b₁ else b₀) := by
  apply (TensorIdx.prodFinEquiv d₁ d₂).symm.injective
  apply TensorIdx.ext_getElem
  intro r
  rw [Equiv.symm_apply_apply, TensorIdx.getElem_mix]
  rcases r with ⟨_ | _ | _, hk⟩
  · cases h : i 0 <;> simp [h]
  · cases h : i 1 <;> simp [h]
  · simp at hk

private lemma rankTwoEquiv_doubleSphereNatFreq_apply {d₁ d₂ : ℕ}
    (Ω : Matrix (Fin d₁) (Fin d₁) ℝ) (Λ : Matrix (Fin d₂) (Fin d₂) ℝ)
    (hΩ : Ωᵀ = -Ω) (hΛ : Λᵀ = -Λ) (M : Matrix (Fin d₁) (Fin d₂) ℂ) :
    TensorSpace.rankTwoEquiv d₁ d₂
        ((doubleSphereNatFreq Ω Λ hΩ hΛ).apply ((TensorSpace.rankTwoEquiv d₁ d₂).symm M)) =
      Ω.map ((↑) : ℝ → ℂ) * M + M * (Λ.map ((↑) : ℝ → ℂ))ᵀ := by
  ext a b
  rw [TensorSpace.rankTwoEquiv_apply, NatFreqTensor.apply_apply, Matrix.add_apply,
    Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_equiv (TensorIdx.prodFinEquiv d₁ d₂) _
      (fun p : Fin d₁ × Fin d₂ ↦ ((if b = p.2 then (Ω a p.1 : ℂ) else 0) +
        (if a = p.1 then (Λ b p.2 : ℂ) else 0)) * M p.1 p.2) (fun β ↦ by
      obtain ⟨p, rfl⟩ := (TensorIdx.prodFinEquiv d₁ d₂).symm.surjective β
      simp only [TensorSpace.rankTwoEquiv_symm_apply, Equiv.apply_symm_apply]
      rw [doubleSphereNatFreq, prodFinEquiv_eq_appendEquiv, prodFinEquiv_eq_appendEquiv,
        NatFreqTensor.fuseFreq_toMatrix_appendEquiv]
      simp [realSkewNatFreq])]
  rw [Fintype.sum_prod_type]; simp_rw [add_mul, Finset.sum_add_distrib]
  congr 1
  · simp [ite_mul, Matrix.map_apply]
  · rw [Finset.sum_comm]; simp [mul_comm, Matrix.map_apply]

private lemma rankTwoEquiv_coupling_ft {d₁ d₂ : ℕ} (M K : Matrix (Fin d₁) (Fin d₂) ℂ) :
    TensorSpace.rankTwoEquiv d₁ d₂ (loheTensorCouplingTerm (d := [d₁, d₂]) ![false, true]
        ((TensorSpace.rankTwoEquiv d₁ d₂).symm M) ((TensorSpace.rankTwoEquiv d₁ d₂).symm K)) =
      K * Mᴴ * M - M * Kᴴ * M := by
  ext a₀ b₀
  rw [TensorSpace.rankTwoEquiv_apply, loheTensorCouplingTerm_apply,
    Fintype.sum_equiv (TensorIdx.prodFinEquiv d₁ d₂) _
      (fun p : Fin d₁ × Fin d₂ ↦ K a₀ p.2 * star (M p.1 p.2) * M p.1 b₀ -
        M a₀ p.2 * star (K p.1 p.2) * M p.1 b₀) (fun α₁ ↦ by
      obtain ⟨⟨a₁, b₁⟩, rfl⟩ := (TensorIdx.prodFinEquiv d₁ d₂).symm.surjective α₁
      simp only [TensorSpace.rankTwoEquiv_symm_apply, Equiv.apply_symm_apply, prodFinEquiv_mix]
      simp)]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_sub_distrib]
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  congr 1 <;>
    · refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      rw [Matrix.conjTranspose_apply]

private lemma rankTwoEquiv_coupling_tf {d₁ d₂ : ℕ} (M K : Matrix (Fin d₁) (Fin d₂) ℂ) :
    TensorSpace.rankTwoEquiv d₁ d₂ (loheTensorCouplingTerm (d := [d₁, d₂]) ![true, false]
        ((TensorSpace.rankTwoEquiv d₁ d₂).symm M) ((TensorSpace.rankTwoEquiv d₁ d₂).symm K)) =
      M * Mᴴ * K - M * Kᴴ * M := by
  ext a₀ b₀
  rw [TensorSpace.rankTwoEquiv_apply, loheTensorCouplingTerm_apply,
    Fintype.sum_equiv (TensorIdx.prodFinEquiv d₁ d₂) _
      (fun p : Fin d₁ × Fin d₂ ↦ K p.1 b₀ * star (M p.1 p.2) * M a₀ p.2 -
        M p.1 b₀ * star (K p.1 p.2) * M a₀ p.2) (fun α₁ ↦ by
      obtain ⟨⟨a₁, b₁⟩, rfl⟩ := (TensorIdx.prodFinEquiv d₁ d₂).symm.surjective α₁
      simp only [TensorSpace.rankTwoEquiv_symm_apply, Equiv.apply_symm_apply, prodFinEquiv_mix]
      simp)]
  rw [Fintype.sum_prod_type]
  simp_rw [Finset.sum_sub_distrib]
  rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  congr 1 <;>
    · refine Finset.sum_congr rfl fun a₁ _ ↦ ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b₁ _ ↦ ?_
      rw [Matrix.conjTranspose_apply]; ring

/-- Global Cauchy-problem solution predicate for `\eqref{B-2}`–`\eqref{B-3}`. -/
def IsDoubleSphereGenLoheSol {N d₁ d₂ : ℕ} (κ : ℝ)
    (Ω : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ) (Λ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ)
    (T₀ : Fin N → Matrix (Fin d₁) (Fin d₂) ℂ)
    (T : ℝ → Fin N → Matrix (Fin d₁) (Fin d₂) ℂ) : Prop :=
  (∀ j, T 0 j = T₀ j) ∧
  ∀ t j, let Tc : Matrix (Fin d₁) (Fin d₂) ℂ := ((1 / (N : ℝ) : ℝ)) • ∑ k : Fin N, T t k
    HasDerivAt (fun s ↦ T s j)
      ((Ω j).map ((↑) : ℝ → ℂ) * T t j + T t j * ((Λ j).map ((↑) : ℝ → ℂ))ᵀ +
        (κ : ℂ) • (Tc * (T t j)ᴴ * T t j - T t j * Tcᴴ * T t j) +
        (κ : ℂ) • (T t j * (T t j)ᴴ * Tc - T t j * Tcᴴ * T t j)) t

@[simp, grind =]
theorem isDoubleSphereGenLoheSol_iff {N d₁ d₂ : ℕ} (κ : ℝ)
    (Ω : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ) (Λ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ)
    (T₀ : Fin N → Matrix (Fin d₁) (Fin d₂) ℂ)
    (T : ℝ → Fin N → Matrix (Fin d₁) (Fin d₂) ℂ) :
    IsDoubleSphereGenLoheSol κ Ω Λ T₀ T ↔ (∀ j, T 0 j = T₀ j) ∧
      ∀ t j, let Tc : Matrix (Fin d₁) (Fin d₂) ℂ := ((1 / (N : ℝ) : ℝ)) • ∑ k : Fin N, T t k
        HasDerivAt (fun s ↦ T s j)
          ((Ω j).map ((↑) : ℝ → ℂ) * T t j + T t j * ((Λ j).map ((↑) : ℝ → ℂ))ᵀ +
            (κ : ℂ) • (Tc * (T t j)ᴴ * T t j - T t j * Tcᴴ * T t j) +
            (κ : ℂ) • (T t j * (T t j)ᴴ * Tc - T t j * Tcᴴ * T t j)) t :=
  Iff.rfl

private lemma fin2_bool_univ :
    (Finset.univ : Finset (Fin 2 → Bool)) =
      {![false, false], ![false, true], ![true, false], ![true, true]} := by
  ext i
  simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
  cases h0 : i 0 <;> cases h1 : i 1
  · left; ext x; fin_cases x <;> simp [h0, h1]
  · right; left; ext x; fin_cases x <;> simp [h0, h1]
  · right; right; left; ext x; fin_cases x <;> simp [h0, h1]
  · right; right; right; ext x; fin_cases x <;> simp [h0, h1]

private lemma rankTwoEquiv_loheTensorRHS_doubleSphere {N d₁ d₂ : ℕ} (κ : ℝ)
    (Ω : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ) (Λ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ)
    (hΩ : ∀ j, (Ω j)ᵀ = -Ω j) (hΛ : ∀ j, (Λ j)ᵀ = -Λ j)
    (T : Fin N → Matrix (Fin d₁) (Fin d₂) ℂ) (j : Fin N) :
    TensorSpace.rankTwoEquiv d₁ d₂ (loheTensorRHS (doubleSphereCoupling κ)
        (fun k ↦ doubleSphereNatFreq (Ω k) (Λ k) (hΩ k) (hΛ k))
        (fun k ↦ (TensorSpace.rankTwoEquiv d₁ d₂).symm (T k)) j) =
      let Tc : Matrix (Fin d₁) (Fin d₂) ℂ := ((1 / (N : ℝ) : ℝ)) • ∑ k : Fin N, T k
      (Ω j).map ((↑) : ℝ → ℂ) * T j + T j * ((Λ j).map ((↑) : ℝ → ℂ))ᵀ +
        (κ : ℂ) • (Tc * (T j)ᴴ * T j - T j * Tcᴴ * T j) +
        (κ : ℂ) • (T j * (T j)ᴴ * Tc - T j * Tcᴴ * T j) := by
  have h1 : ![false, false] ∉ ({![false, true], ![true, false], ![true, true]} :
      Finset (Fin 2 → Bool)) := by simp [funext_iff]
  have h2 : ![false, true] ∉ ({![true, false], ![true, true]} :
      Finset (Fin 2 → Bool)) := by simp [funext_iff]
  have h3 : ![true, false] ∉ ({![true, true]} : Finset (Fin 2 → Bool)) := by simp [funext_iff]
  rw [loheTensorRHS_def]
  change TensorSpace.rankTwoEquiv d₁ d₂ (_ + ∑ i ∈ (Finset.univ : Finset (Fin 2 → Bool)), _) = _
  rw [fin2_bool_univ, Finset.sum_insert h1, Finset.sum_insert h2,
    Finset.sum_insert h3, Finset.sum_singleton]
  have hsmulT : ∀ (r : ℝ) (X : TensorSpace [d₁, d₂]), r • X = (r : ℂ) • X := fun _ _ ↦ rfl
  have hsmulM : ∀ (r : ℝ) (X : Matrix (Fin d₁) (Fin d₂) ℂ), r • X = (r : ℂ) • X := fun _ _ ↦ rfl
  simp only [doubleSphereCoupling_ff, doubleSphereCoupling_ft, doubleSphereCoupling_tf,
    doubleSphereCoupling_tt, zero_div, hsmulT, map_add, map_smul, map_sum,
    rankTwoEquiv_doubleSphereNatFreq_apply, rankTwoEquiv_coupling_ft, rankTwoEquiv_coupling_tf,
    Complex.ofReal_zero, zero_smul, zero_add, add_zero]
  simp only [hsmulM, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    one_mul, Finset.sum_sub_distrib, Finset.smul_sum, smul_sub, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Complex.star_def, map_inv₀, Complex.conj_natCast, smul_smul, mul_comm (κ : ℂ)]
  abel

/-- Equivalence between `IsDoubleSphereGenLoheSol` (`\eqref{B-2}`) and `IsLoheTensorODE`. -/
theorem isDoubleSphereGenLoheSol_iff_isLoheTensorODE {N d₁ d₂ : ℕ} (κ : ℝ)
    (Ω : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ) (Λ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ)
    (hΩ : ∀ j, (Ω j)ᵀ = -Ω j) (hΛ : ∀ j, (Λ j)ᵀ = -Λ j)
    (T₀ : Fin N → Matrix (Fin d₁) (Fin d₂) ℂ)
    (T : ℝ → Fin N → Matrix (Fin d₁) (Fin d₂) ℂ) :
    IsDoubleSphereGenLoheSol κ Ω Λ T₀ T ↔
      IsLoheTensorODE (doubleSphereCoupling κ)
        (fun j ↦ doubleSphereNatFreq (Ω j) (Λ j) (hΩ j) (hΛ j))
        (fun j ↦ (TensorSpace.rankTwoEquiv d₁ d₂).symm (T₀ j))
        (fun t j ↦ (TensorSpace.rankTwoEquiv d₁ d₂).symm (T t j)) := by
  let e : TensorSpace [d₁, d₂] →L[ℝ] Matrix (Fin d₁) (Fin d₂) ℂ :=
    (TensorSpace.rankTwoEquiv d₁
      d₂).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let es : Matrix (Fin d₁) (Fin d₂) ℂ →L[ℝ] TensorSpace [d₁, d₂] :=
    (TensorSpace.rankTwoEquiv d₁
      d₂).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  constructor
  · rintro ⟨h0, hd⟩
    refine ⟨fun j ↦ by simp [h0 j], fun t j ↦ ?_⟩
    have hc := es.hasFDerivAt.comp_hasDerivAt t (by exact hd t j)
    refine hc.congr_deriv ?_
    apply (TensorSpace.rankTwoEquiv d₁ d₂).injective
    dsimp [es]
    rw [LinearIsometryEquiv.apply_symm_apply, rankTwoEquiv_loheTensorRHS_doubleSphere]
    rfl
  · rintro ⟨h0, hd⟩
    refine ⟨fun j ↦ (TensorSpace.rankTwoEquiv d₁ d₂).symm.injective (h0 j), fun t j ↦ ?_⟩
    have hc := e.hasFDerivAt.comp_hasDerivAt t (hd t j)
    have hfun : (fun s ↦ (e ((TensorSpace.rankTwoEquiv d₁ d₂).symm (T s j)))) = fun s ↦ T s j :=
      funext fun s ↦ (TensorSpace.rankTwoEquiv d₁ d₂).apply_symm_apply (T s j)
    have hval : e (loheTensorRHS (doubleSphereCoupling κ)
        (fun k ↦ doubleSphereNatFreq (Ω k) (Λ k) (hΩ k) (hΛ k))
        (fun k ↦ (TensorSpace.rankTwoEquiv d₁ d₂).symm (T t k)) j) =
        let Tc : Matrix (Fin d₁) (Fin d₂) ℂ := ((1 / (N : ℝ) : ℝ)) • ∑ k : Fin N, T t k
        (Ω j).map ((↑) : ℝ → ℂ) * T t j + T t j * ((Λ j).map ((↑) : ℝ → ℂ))ᵀ +
          (κ : ℂ) • (Tc * (T t j)ᴴ * T t j - T t j * Tcᴴ * T t j) +
          (κ : ℂ) • (T t j * (T t j)ᴴ * Tc - T t j * Tcᴴ * T t j) :=
      rankTwoEquiv_loheTensorRHS_doubleSphere κ Ω Λ hΩ hΛ (T t) j
    have hc' :=
      (hc.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ congrFun hfun s)).congr_deriv hval
    exact hc'

/-- **Proposition 2.2, Part 1**: every solution `(u, v)` of `\eqref{B-1}` yields a
solution `T t j := vecTensorMatrix (u t j) (v t j)` of `\eqref{B-2}`–`\eqref{B-3}`, and its rank-2
tensor image solves `IsLoheTensorSol`. -/
theorem doubleSphere_to_genLohe {N d₁ d₂ : ℕ} {κ : ℝ}
    {Ω : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {Λ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    (hΩ : ∀ j, (Ω j)ᵀ = -Ω j) (hΛ : ∀ j, (Λ j)ᵀ = -Λ j)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin d₁)} {v₀ : Fin N → EuclideanSpace ℝ (Fin d₂)}
    {u : ℝ → Fin N → EuclideanSpace ℝ (Fin d₁)} {v : ℝ → Fin N → EuclideanSpace ℝ (Fin d₂)}
    (hsol : IsDoubleSphereSol κ Ω Λ u₀ v₀ u v) :
    let T₀ : Fin N → Matrix (Fin d₁) (Fin d₂) ℂ := fun j ↦ vecTensorMatrix (u₀ j) (v₀ j)
    let T : ℝ → Fin N → Matrix (Fin d₁) (Fin d₂) ℂ := fun t j ↦ vecTensorMatrix (u t j) (v t j)
    IsDoubleSphereGenLoheSol κ Ω Λ T₀ T ∧
      IsLoheTensorSol
        { size := [d₁, d₂]
          coupling := doubleSphereCoupling κ
          freq := fun j ↦ doubleSphereNatFreq (Ω j) (Λ j) (hΩ j) (hΛ j)
          init := fun j ↦ (TensorSpace.rankTwoEquiv d₁ d₂).symm (T₀ j)
          init_norm := fun j ↦ by
            change ‖(TensorSpace.rankTwoEquiv d₁ d₂).symm (vecTensorMatrix (u₀ j) (v₀ j))‖ = 1
            rw [rankTwoEquiv_symm_vecTensorMatrix, TensorSpace.norm_tensorProd]
            have h1 : ‖realToTensorSpace (u₀ j)‖ = 1 := by
              rw [realToTensorSpace, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_eq]
              simpa [EuclideanSpace.norm_eq] using hsol.norm_init_u j
            have h2 : ‖realToTensorSpace (v₀ j)‖ = 1 := by
              rw [realToTensorSpace, LinearIsometryEquiv.norm_map, EuclideanSpace.norm_eq]
              simpa [EuclideanSpace.norm_eq] using hsol.norm_init_v j
            rw [h1, h2, mul_one] }
        (fun t j ↦ (TensorSpace.rankTwoEquiv d₁ d₂).symm (T t j)) := by
  intro T₀ T
  have hnorm := hsol.norm_eq_one hΩ hΛ
  have hgen : IsDoubleSphereGenLoheSol κ Ω Λ T₀ T := by
    refine ⟨fun j ↦ by simp [T, T₀, hsol.init_u j, hsol.init_v j], fun t j ↦ ?_⟩
    have hmat : HasDerivAt (fun s ↦ T s j)
        (vecTensorMatrix ((Ω j).toEuclideanLin (u t j) + (1 / (N : ℝ)) • ∑ k : Fin N,
            (κ * ⟪v t j, v t k⟫_ℝ) • (u t k - ⟪u t k, u t j⟫_ℝ • u t j)) (v t j) +
         vecTensorMatrix (u t j) ((Λ j).toEuclideanLin (v t j) + (1 / (N : ℝ)) • ∑ k : Fin N,
            (κ * ⟪u t j, u t k⟫_ℝ) • (v t k - ⟪v t k, v t j⟫_ℝ • v t j))) t := by
      refine hasDerivAt_mat_of_entries fun a b ↦ ?_
      have hua : HasDerivAt (fun s ↦ (u s j a : ℂ)) _ t :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
          ((EuclideanSpace.proj (𝕜 := ℝ) a).hasFDerivAt.comp_hasDerivAt t (hsol.hasDerivAt_u t j))
      have hvb : HasDerivAt (fun s ↦ (v s j b : ℂ)) _ t :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
          ((EuclideanSpace.proj (𝕜 := ℝ) b).hasFDerivAt.comp_hasDerivAt t (hsol.hasDerivAt_v t j))
      exact (hua.mul hvb).congr_deriv (by simp [vecTensorMatrix])
    refine hmat.congr_deriv ?_
    have hu1 : ⟪u t j, u t j⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, (hnorm t j).1, one_pow]
    have hv1 : ⟪v t j, v t j⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, (hnorm t j).2, one_pow]
    have hsmul : ∀ (r : ℝ) (M : Matrix (Fin d₁) (Fin d₂) ℂ), r • M = (r : ℂ) • M := fun _ _ ↦ rfl
    rw [vecTensorMatrix_add_left, vecTensorMatrix_toEuclideanLin_left, vecTensorMatrix_smul_left,
      vecTensorMatrix_sum_left, vecTensorMatrix_add_right, vecTensorMatrix_toEuclideanLin_right,
      vecTensorMatrix_smul_right, vecTensorMatrix_sum_right]
    simp only [vecTensorMatrix_smul_left, vecTensorMatrix_sub_left, vecTensorMatrix_smul_right,
      vecTensorMatrix_sub_right, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_sum, hsmul, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul,
      Matrix.mul_sum, T, vecTensorMatrix_conjTranspose, vecTensorMatrix_mul_vecTensorMatrix, hu1,
      hv1, Complex.ofReal_one, one_smul, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum,
      smul_smul, Complex.ofReal_mul]
    have hv_comm : ∀ x : Fin N, ⟪v t x, v t j⟫_ℝ = ⟪v t j, v t x⟫_ℝ := fun x ↦ real_inner_comm _ _
    have hu_comm : ∀ x : Fin N, ⟪u t x, u t j⟫_ℝ = ⟪u t j, u t x⟫_ℝ := fun x ↦ real_inner_comm _ _
    have hsc1 : ∀ x : Fin N,
        ((1 / (N : ℝ) : ℝ) : ℂ) * ((κ : ℂ) * (⟪v t j, v t x⟫_ℝ : ℂ)) =
        (κ : ℂ) * (((1 / (N : ℝ) : ℝ) : ℂ) * (⟪v t j, v t x⟫_ℝ : ℂ)) := fun _ ↦ by ring
    have hsc2 : ∀ x : Fin N,
        ((1 / (N : ℝ) : ℝ) : ℂ) * (((κ : ℂ) * (⟪v t j, v t x⟫_ℝ : ℂ)) * (⟪u t j, u t x⟫_ℝ : ℂ)) =
        (κ : ℂ) * (((1 / (N : ℝ) : ℝ) : ℂ) *
          ((⟪u t j, u t x⟫_ℝ : ℂ) * (⟪v t j, v t x⟫_ℝ : ℂ))) := fun _ ↦ by ring
    have hsc3 : ∀ x : Fin N,
        ((1 / (N : ℝ) : ℝ) : ℂ) * (((κ : ℂ) * (⟪u t j, u t x⟫_ℝ : ℂ)) * (⟪v t j, v t x⟫_ℝ : ℂ)) =
        (κ : ℂ) * (((1 / (N : ℝ) : ℝ) : ℂ) *
          ((⟪u t j, u t x⟫_ℝ : ℂ) * (⟪v t j, v t x⟫_ℝ : ℂ))) := fun _ ↦ by ring
    have hsc4 : ∀ x : Fin N,
        (κ : ℂ) * (((1 / (N : ℝ) : ℝ) : ℂ) * (⟪u t j, u t x⟫_ℝ : ℂ)) =
        ((1 / (N : ℝ) : ℝ) : ℂ) * ((κ : ℂ) * (⟪u t j, u t x⟫_ℝ : ℂ)) := fun _ ↦ by ring
    have hsc5 : ∀ x : Fin N,
        (κ : ℂ) * (((1 / (N : ℝ) : ℝ) : ℂ) * (⟪v t j, v t x⟫_ℝ : ℂ) * (⟪u t j, u t x⟫_ℝ : ℂ)) =
        (κ : ℂ) * (((1 / (N : ℝ) : ℝ) : ℂ) *
          ((⟪u t j, u t x⟫_ℝ : ℂ) * (⟪v t j, v t x⟫_ℝ : ℂ))) := fun _ ↦ by ring
    simp_rw [hv_comm, hu_comm, hsc1, hsc2, hsc3, hsc4, hsc5]
    abel
  exact ⟨hgen, (isDoubleSphereGenLoheSol_iff_isLoheTensorODE κ Ω Λ hΩ hΛ T₀ T).1 hgen⟩

/-- **Proposition 2.2, Part 2**: any solution `T` of `\eqref{B-2}`–`\eqref{B-3}`
with separable unit-norm initial data `T₀ j = vecTensorMatrix (u₀ j) (v₀ j)` factors along the
entire trajectory as `T t j = vecTensorMatrix (u t j) (v t j)` for a solution `(u, v)` of
`\eqref{B-1}`. -/
theorem genLohe_to_doubleSphere {N d₁ d₂ : ℕ} {κ : ℝ}
    {Ω : Fin N → Matrix (Fin d₁) (Fin d₁) ℝ} {Λ : Fin N → Matrix (Fin d₂) (Fin d₂) ℝ}
    (hΩ : ∀ j, (Ω j)ᵀ = -Ω j) (hΛ : ∀ j, (Λ j)ᵀ = -Λ j)
    {u₀ : Fin N → EuclideanSpace ℝ (Fin d₁)} {v₀ : Fin N → EuclideanSpace ℝ (Fin d₂)}
    (hu₀ : ∀ j, ‖u₀ j‖ = 1) (hv₀ : ∀ j, ‖v₀ j‖ = 1)
    {T : ℝ → Fin N → Matrix (Fin d₁) (Fin d₂) ℂ}
    (hT : IsDoubleSphereGenLoheSol κ Ω Λ (fun j ↦ vecTensorMatrix (u₀ j) (v₀ j)) T) :
    ∃ (u : ℝ → Fin N → EuclideanSpace ℝ (Fin d₁)) (v : ℝ → Fin N → EuclideanSpace ℝ (Fin d₂)),
      IsDoubleSphereSol κ Ω Λ u₀ v₀ u v ∧ ∀ t j, T t j = vecTensorMatrix (u t j) (v t j) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine ⟨fun _ j ↦ Fin.elim0 j, fun _ j ↦ Fin.elim0 j,
      ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, hu₀, hv₀,
        fun _ j ↦ Fin.elim0 j, fun _ j ↦ Fin.elim0 j⟩, fun _ j ↦ Fin.elim0 j⟩
  obtain ⟨⟨u, v⟩, hsol, -⟩ :=
    existsUnique_doubleSphereSol hN κ Ω Λ hΩ hΛ hu₀ hv₀
  have hgen := (doubleSphere_to_genLohe hΩ hΛ hsol).1
  have hode1 := (isDoubleSphereGenLoheSol_iff_isLoheTensorODE κ Ω Λ hΩ hΛ _ T).1 hT
  have hode2 := (isDoubleSphereGenLoheSol_iff_isLoheTensorODE κ Ω Λ hΩ hΛ _
    (fun t j ↦ vecTensorMatrix (u t j) (v t j))).1 hgen
  have heq := (existsUnique_loheTensorODE (doubleSphereCoupling κ)
    (fun j ↦ doubleSphereNatFreq (Ω j) (Λ j) (hΩ j) (hΛ j))
    (fun j ↦ (TensorSpace.rankTwoEquiv d₁ d₂).symm (vecTensorMatrix (u₀ j) (v₀ j)))).unique
    hode1 hode2
  refine ⟨u, v, hsol, fun t j ↦ ?_⟩
  exact (TensorSpace.rankTwoEquiv d₁ d₂).symm.injective (congrFun (congrFun heq t) j)

end Prop22

/-! ### 2. Double Matrix Model, Unitary Invariance, and Well-Posedness -/

section DoubleMatrixModel

private lemma hasDerivAt_conjTranspose_mat {m n : Type*} [Finite m] [Finite n]
    {f : ℝ → Matrix m n ℂ} {f' : Matrix m n ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ (f s)ᴴ) f'ᴴ t :=
  hasDerivAt_mat_of_entries fun i j ↦ by
    simpa [Function.comp_def, Matrix.conjTranspose_apply, Complex.conjCLE_apply] using
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_mat_entry hf j i)

private lemma hasDerivAt_mul_mat {l m n : Type*} [Finite l] [Fintype m] [Finite n]
    {f : ℝ → Matrix l m ℂ} {g : ℝ → Matrix m n ℂ} {f' : Matrix l m ℂ} {g' : Matrix m n ℂ}
    {t : ℝ} (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ f s * g s) (f' * g t + f t * g') t :=
  hasDerivAt_mat_of_entries fun i j ↦ by
    simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
    exact HasDerivAt.fun_sum fun k _ ↦
      (hasDerivAt_mat_entry hf i k).mul (hasDerivAt_mat_entry hg k j)

private lemma hasDerivAt_inner_mat {m n : Type*} [Fintype m] [Fintype n]
    {f g : ℝ → Matrix m n ℂ} {f' g' : Matrix m n ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ ⟪f s, g s⟫_ℂ) (⟪f', g t⟫_ℂ + ⟪f t, g'⟫_ℂ) t := by
  simp_rw [Matrix.frobenius_inner_eq_sum_conj_mul]
  rw [← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  have hfc := Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_mat_entry hf i j)
  exact hfc.mul (hasDerivAt_mat_entry hg i j)

private lemma hasDerivAt_norm_sq_mat {m n : Type*} [Fintype m] [Fintype n]
    {f : ℝ → Matrix m n ℂ} {f' : Matrix m n ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * (⟪f t, f'⟫_ℂ).re) t := by
  have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_inner_mat hf hf)
  refine (hre.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
  · simp only [Function.comp_def, Complex.reCLM_apply]
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]; norm_cast
  · simp only [Complex.reCLM_apply, Complex.add_re]
    rw [← inner_conj_symm (f t) f', Complex.conj_re]; ring

private lemma rankTwoEquiv_symm_inner {d₁ d₂ : ℕ} (A B : Matrix (Fin d₁) (Fin d₂) ℂ) :
    ⟪(TensorSpace.rankTwoEquiv d₁ d₂).symm A, (TensorSpace.rankTwoEquiv d₁ d₂).symm B⟫_ℂ =
      ⟪A, B⟫_ℂ := by
  rw [PiLp.inner_apply, Matrix.frobenius_inner_eq_sum_conj_mul,
    Fintype.sum_equiv (TensorIdx.prodFinEquiv d₁ d₂) _
      (fun p : Fin d₁ × Fin d₂ ↦ star (A p.1 p.2) * B p.1 p.2) (fun α ↦ by
        simp [TensorSpace.rankTwoEquiv_symm_apply, mul_comm])]
  exact Fintype.sum_prod_type _

/-- Rank-2 natural frequency tensor on `[d]` induced by a Hermitian matrix `-i H`. -/
def hermitianNatFreq {d : ℕ} (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian) :
    NatFreqTensor [d] where
  toMatrix := Matrix.of fun α β ↦ -Complex.I * H (TensorIdx.finEquiv d α) (TensorIdx.finEquiv d β)
  skewHermitian := by
    ext α β
    have h := congrFun (congrFun hH.eq (TensorIdx.finEquiv d α)) (TensorIdx.finEquiv d β)
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, Complex.star_def, map_mul, map_neg,
      Complex.conj_I, neg_neg, Matrix.neg_apply, neg_mul] at h ⊢
    rw [h]

theorem rankTwoEquiv_hermitianNatFreq_apply {d₁ d₂ : ℕ}
    (H : Matrix (Fin d₁) (Fin d₁) ℂ) (hH : H.IsHermitian) (M : Matrix (Fin d₁) (Fin d₂) ℂ) :
    TensorSpace.rankTwoEquiv d₁ d₂
        ((NatFreqTensor.fuseFreq (hermitianNatFreq H hH) (0 : NatFreqTensor [d₂])).apply
          ((TensorSpace.rankTwoEquiv d₁ d₂).symm M)) =
      -Complex.I • (H * M) := by
  ext a b
  rw [TensorSpace.rankTwoEquiv_apply, NatFreqTensor.apply_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply]
  change ∑ β : TensorIdx [d₁, d₂],
      ((NatFreqTensor.fuseFreq (hermitianNatFreq H hH) (0 : NatFreqTensor [d₂]) :
        NatFreqTensor [d₁, d₂]).toMatrix
        ((TensorIdx.prodFinEquiv d₁ d₂).symm (a, b)) β *
        ((TensorSpace.rankTwoEquiv d₁ d₂).symm M).ofLp β) = _
  rw [Fintype.sum_equiv (TensorIdx.prodFinEquiv d₁ d₂) _
      (fun p : Fin d₁ × Fin d₂ ↦ (if b = p.2 then -Complex.I * H a p.1 else 0) * M p.1 p.2)
      (fun β ↦ by
        obtain ⟨p, rfl⟩ := (TensorIdx.prodFinEquiv d₁ d₂).symm.surjective β
        simp only [TensorSpace.rankTwoEquiv_symm_apply, Equiv.apply_symm_apply]
        rw [prodFinEquiv_eq_appendEquiv, prodFinEquiv_eq_appendEquiv,
          NatFreqTensor.fuseFreq_toMatrix_appendEquiv]
        simp [hermitianNatFreq])]
  rw [Fintype.sum_prod_type]
  simp [ite_mul, Finset.mul_sum, mul_assoc]

/-- Global Cauchy-problem solution predicate for the decoupled Lohe matrix system `\eqref{B-3-0}`.
-/
def IsDecoupledLoheMatrixSol {N d₁ d₂ : ℕ} (κ : ℝ)
    (H : Fin N → Matrix (Fin d₁) (Fin d₁) ℂ) (G : Fin N → Matrix (Fin d₂) (Fin d₂) ℂ)
    (U₀ : Fin N → Matrix (Fin d₁) (Fin d₁) ℂ) (V₀ : Fin N → Matrix (Fin d₂) (Fin d₂) ℂ)
    (U : ℝ → Fin N → Matrix (Fin d₁) (Fin d₁) ℂ)
    (V : ℝ → Fin N → Matrix (Fin d₂) (Fin d₂) ℂ) : Prop :=
  (∀ j, U 0 j = U₀ j) ∧ (∀ j, V 0 j = V₀ j) ∧
  (∀ j, U₀ j ∈ Matrix.unitaryGroup (Fin d₁) ℂ) ∧
  (∀ j, V₀ j ∈ Matrix.unitaryGroup (Fin d₂) ℂ) ∧
  (∀ t j, HasDerivAt (fun s ↦ U s j)
    (-Complex.I • (H j * U t j) + (1 / (N : ℝ) : ℝ) • ∑ k : Fin N,
      (κ : ℂ) • (U t k * (U t j)ᴴ * U t j - U t j * (U t k)ᴴ * U t j)) t) ∧
  (∀ t j, HasDerivAt (fun s ↦ V s j)
    (-Complex.I • (G j * V t j) + (1 / (N : ℝ) : ℝ) • ∑ k : Fin N,
      (κ : ℂ) • (V t k * (V t j)ᴴ * V t j - V t j * (V t k)ᴴ * V t j)) t)

@[simp, grind =]
theorem isDecoupledLoheMatrixSol_iff {N d₁ d₂ : ℕ} (κ : ℝ)
    (H : Fin N → Matrix (Fin d₁) (Fin d₁) ℂ) (G : Fin N → Matrix (Fin d₂) (Fin d₂) ℂ)
    (U₀ : Fin N → Matrix (Fin d₁) (Fin d₁) ℂ) (V₀ : Fin N → Matrix (Fin d₂) (Fin d₂) ℂ)
    (U : ℝ → Fin N → Matrix (Fin d₁) (Fin d₁) ℂ)
    (V : ℝ → Fin N → Matrix (Fin d₂) (Fin d₂) ℂ) :
    IsDecoupledLoheMatrixSol κ H G U₀ V₀ U V ↔
      (∀ j, U 0 j = U₀ j) ∧ (∀ j, V 0 j = V₀ j) ∧
      (∀ j, U₀ j ∈ Matrix.unitaryGroup (Fin d₁) ℂ) ∧
      (∀ j, V₀ j ∈ Matrix.unitaryGroup (Fin d₂) ℂ) ∧
      (∀ t j, HasDerivAt (fun s ↦ U s j)
        (-Complex.I • (H j * U t j) + (1 / (N : ℝ) : ℝ) • ∑ k : Fin N,
          (κ : ℂ) • (U t k * (U t j)ᴴ * U t j - U t j * (U t k)ᴴ * U t j)) t) ∧
      (∀ t j, HasDerivAt (fun s ↦ V s j)
        (-Complex.I • (G j * V t j) + (1 / (N : ℝ) : ℝ) • ∑ k : Fin N,
          (κ : ℂ) • (V t k * (V t j)ᴴ * V t j - V t j * (V t k)ᴴ * V t j)) t) :=
  Iff.rfl

/-- Right-hand side vector field for one ensemble in the general double matrix ODE
`\eqref{B-3-1}`. -/
def doubleMatrixFieldU {N d₁ d₂ d₃ d₄ : ℕ} (κ : ℝ)
    (A : Fin N → NatFreqTensor [d₁, d₂])
    (U : Fin N → Matrix (Fin d₁) (Fin d₂) ℂ) (V : Fin N → Matrix (Fin d₃) (Fin d₄) ℂ)
    (j : Fin N) : Matrix (Fin d₁) (Fin d₂) ℂ :=
  TensorSpace.rankTwoEquiv d₁ d₂ ((A j).apply ((TensorSpace.rankTwoEquiv d₁ d₂).symm (U j))) +
    (κ / (N : ℝ) : ℝ) • ∑ k : Fin N,
      (⟪V j, V k⟫_ℂ • (U k * (U j)ᴴ * U j) - ⟪V k, V j⟫_ℂ • (U j * (U k)ᴴ * U j))

/-- General rectangular double matrix ODE predicate `\eqref{B-3-1}` with frequency tensors
`A, B`. -/
def IsDoubleMatrixODE {N d₁ d₂ d₃ d₄ : ℕ} (κ : ℝ)
    (A : Fin N → NatFreqTensor [d₁, d₂]) (B : Fin N → NatFreqTensor [d₃, d₄])
    (U₀ : Fin N → Matrix (Fin d₁) (Fin d₂) ℂ) (V₀ : Fin N → Matrix (Fin d₃) (Fin d₄) ℂ)
    (U : ℝ → Fin N → Matrix (Fin d₁) (Fin d₂) ℂ)
    (V : ℝ → Fin N → Matrix (Fin d₃) (Fin d₄) ℂ) : Prop :=
  (∀ j, U 0 j = U₀ j) ∧ (∀ j, V 0 j = V₀ j) ∧
  (∀ t j, HasDerivAt (fun s ↦ U s j) (doubleMatrixFieldU κ A (U t) (V t) j) t) ∧
  (∀ t j, HasDerivAt (fun s ↦ V s j) (doubleMatrixFieldU κ B (V t) (U t) j) t)

@[simp, grind =]
theorem isDoubleMatrixODE_iff {N d₁ d₂ d₃ d₄ : ℕ} (κ : ℝ)
    (A : Fin N → NatFreqTensor [d₁, d₂]) (B : Fin N → NatFreqTensor [d₃, d₄])
    (U₀ : Fin N → Matrix (Fin d₁) (Fin d₂) ℂ) (V₀ : Fin N → Matrix (Fin d₃) (Fin d₄) ℂ)
    (U : ℝ → Fin N → Matrix (Fin d₁) (Fin d₂) ℂ)
    (V : ℝ → Fin N → Matrix (Fin d₃) (Fin d₄) ℂ) :
    IsDoubleMatrixODE κ A B U₀ V₀ U V ↔
      (∀ j, U 0 j = U₀ j) ∧ (∀ j, V 0 j = V₀ j) ∧
      (∀ t j, HasDerivAt (fun s ↦ U s j)
        (TensorSpace.rankTwoEquiv d₁ d₂
            ((A j).apply ((TensorSpace.rankTwoEquiv d₁ d₂).symm (U t j))) +
          (κ / (N : ℝ) : ℝ) • ∑ k : Fin N,
            (⟪V t j, V t k⟫_ℂ • (U t k * (U t j)ᴴ * U t j) -
             ⟪V t k, V t j⟫_ℂ • (U t j * (U t k)ᴴ * U t j))) t) ∧
      (∀ t j, HasDerivAt (fun s ↦ V s j)
        (TensorSpace.rankTwoEquiv d₃ d₄
            ((B j).apply ((TensorSpace.rankTwoEquiv d₃ d₄).symm (V t j))) +
          (κ / (N : ℝ) : ℝ) • ∑ k : Fin N,
            (⟪U t j, U t k⟫_ℂ • (V t k * (V t j)ᴴ * V t j) -
             ⟪U t k, U t j⟫_ℂ • (V t j * (V t k)ᴴ * V t j))) t) :=
  Iff.rfl

/-- Global Cauchy-problem solution predicate for the weakly coupled double matrix model
`\eqref{B-3-1}` on `U(d₁) × U(d₂)`. -/
def IsDoubleMatrixSol {N d₁ d₂ : ℕ} (κ : ℝ)
    (H : Fin N → Matrix (Fin d₁) (Fin d₁) ℂ) (G : Fin N → Matrix (Fin d₂) (Fin d₂) ℂ)
    (U₀ : Fin N → Matrix (Fin d₁) (Fin d₁) ℂ) (V₀ : Fin N → Matrix (Fin d₂) (Fin d₂) ℂ)
    (U : ℝ → Fin N → Matrix (Fin d₁) (Fin d₁) ℂ)
    (V : ℝ → Fin N → Matrix (Fin d₂) (Fin d₂) ℂ) : Prop :=
  (∀ j, U 0 j = U₀ j) ∧ (∀ j, V 0 j = V₀ j) ∧
  (∀ j, U₀ j ∈ Matrix.unitaryGroup (Fin d₁) ℂ) ∧
  (∀ j, V₀ j ∈ Matrix.unitaryGroup (Fin d₂) ℂ) ∧
  (∀ t j, HasDerivAt (fun s ↦ U s j)
    (-Complex.I • (H j * U t j) + (κ / (N : ℝ) : ℝ) • ∑ k : Fin N,
      (⟪V t j, V t k⟫_ℂ • (U t k * (U t j)ᴴ * U t j) -
       ⟪V t k, V t j⟫_ℂ • (U t j * (U t k)ᴴ * U t j))) t) ∧
  (∀ t j, HasDerivAt (fun s ↦ V s j)
    (-Complex.I • (G j * V t j) + (κ / (N : ℝ) : ℝ) • ∑ k : Fin N,
      (⟪U t j, U t k⟫_ℂ • (V t k * (V t j)ᴴ * V t j) -
       ⟪U t k, U t j⟫_ℂ • (V t j * (V t k)ᴴ * V t j))) t)

@[simp, grind =]
theorem isDoubleMatrixSol_iff {N d₁ d₂ : ℕ} (κ : ℝ)
    (H : Fin N → Matrix (Fin d₁) (Fin d₁) ℂ) (G : Fin N → Matrix (Fin d₂) (Fin d₂) ℂ)
    (U₀ : Fin N → Matrix (Fin d₁) (Fin d₁) ℂ) (V₀ : Fin N → Matrix (Fin d₂) (Fin d₂) ℂ)
    (U : ℝ → Fin N → Matrix (Fin d₁) (Fin d₁) ℂ)
    (V : ℝ → Fin N → Matrix (Fin d₂) (Fin d₂) ℂ) :
    IsDoubleMatrixSol κ H G U₀ V₀ U V ↔
      (∀ j, U 0 j = U₀ j) ∧ (∀ j, V 0 j = V₀ j) ∧
      (∀ j, U₀ j ∈ Matrix.unitaryGroup (Fin d₁) ℂ) ∧
      (∀ j, V₀ j ∈ Matrix.unitaryGroup (Fin d₂) ℂ) ∧
      (∀ t j, HasDerivAt (fun s ↦ U s j)
        (-Complex.I • (H j * U t j) + (κ / (N : ℝ) : ℝ) • ∑ k : Fin N,
          (⟪V t j, V t k⟫_ℂ • (U t k * (U t j)ᴴ * U t j) -
           ⟪V t k, V t j⟫_ℂ • (U t j * (U t k)ᴴ * U t j))) t) ∧
      (∀ t j, HasDerivAt (fun s ↦ V s j)
        (-Complex.I • (G j * V t j) + (κ / (N : ℝ) : ℝ) • ∑ k : Fin N,
          (⟪U t j, U t k⟫_ℂ • (V t k * (V t j)ᴴ * V t j) -
           ⟪U t k, U t j⟫_ℂ • (V t j * (V t k)ᴴ * V t j))) t) :=
  Iff.rfl

theorem isDoubleMatrixSol_iff_isDoubleMatrixODE {N d₁ d₂ : ℕ} (κ : ℝ)
    (H : Fin N → Matrix (Fin d₁) (Fin d₁) ℂ) (G : Fin N → Matrix (Fin d₂) (Fin d₂) ℂ)
    (hH : ∀ j, (H j).IsHermitian) (hG : ∀ j, (G j).IsHermitian)
    (U₀ : Fin N → Matrix (Fin d₁) (Fin d₁) ℂ) (V₀ : Fin N → Matrix (Fin d₂) (Fin d₂) ℂ)
    (U : ℝ → Fin N → Matrix (Fin d₁) (Fin d₁) ℂ)
    (V : ℝ → Fin N → Matrix (Fin d₂) (Fin d₂) ℂ) :
    IsDoubleMatrixSol κ H G U₀ V₀ U V ↔
      (∀ j, U₀ j ∈ Matrix.unitaryGroup (Fin d₁) ℂ) ∧
      (∀ j, V₀ j ∈ Matrix.unitaryGroup (Fin d₂) ℂ) ∧
      IsDoubleMatrixODE κ
        (fun j ↦ NatFreqTensor.fuseFreq (hermitianNatFreq (H j) (hH j)) 0)
        (fun j ↦ NatFreqTensor.fuseFreq (hermitianNatFreq (G j) (hG j)) 0)
        U₀ V₀ U V := by
  simp only [isDoubleMatrixSol_iff, isDoubleMatrixODE_iff,
    rankTwoEquiv_hermitianNatFreq_apply]
  tauto

private lemma mem_unitaryGroup_of_hasDerivAt_skew_mul {d : ℕ} {U₀ : Matrix (Fin d) (Fin d) ℂ}
    {U K : ℝ → Matrix (Fin d) (Fin d) ℂ} (hU0 : U₀ ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (h0 : U 0 = U₀) (hK : ∀ t, (K t)ᴴ = -K t) (hd : ∀ t, HasDerivAt U (K t * U t) t) :
    ∀ t, U t ∈ Matrix.unitaryGroup (Fin d) ℂ := by
  have hderiv : ∀ t, HasDerivAt (fun s ↦ (U s)ᴴ * U s) 0 t := fun t ↦ by
    refine (hasDerivAt_mul_mat (hasDerivAt_conjTranspose_mat (hd t)) (hd t)).congr_deriv ?_
    simp [Matrix.conjTranspose_mul, hK t, Matrix.mul_assoc]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt)
    (fun s ↦ (hderiv s).deriv)
  intro t
  have heq : (U t)ᴴ * U t = 1 := by
    rw [hconst t 0, h0]
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.1 hU0)
  exact Matrix.mem_unitaryGroup_iff'.2 (by simpa [Matrix.star_eq_conjTranspose] using heq)

/-- Unitary invariance for the coupled double matrix model `\eqref{B-3-1}`. -/
theorem IsDoubleMatrixSol.mem_unitaryGroup {N d₁ d₂ : ℕ} {κ : ℝ}
    {H : Fin N → Matrix (Fin d₁) (Fin d₁) ℂ} {G : Fin N → Matrix (Fin d₂) (Fin d₂) ℂ}
    (hH : ∀ j, (H j).IsHermitian) (hG : ∀ j, (G j).IsHermitian)
    {U₀ : Fin N → Matrix (Fin d₁) (Fin d₁) ℂ} {V₀ : Fin N → Matrix (Fin d₂) (Fin d₂) ℂ}
    {U : ℝ → Fin N → Matrix (Fin d₁) (Fin d₁) ℂ}
    {V : ℝ → Fin N → Matrix (Fin d₂) (Fin d₂) ℂ}
    (hsol : IsDoubleMatrixSol κ H G U₀ V₀ U V) :
    ∀ t j, U t j ∈ Matrix.unitaryGroup (Fin d₁) ℂ ∧ V t j ∈ Matrix.unitaryGroup (Fin d₂) ℂ := by
  have hskew : ∀ {d d' : ℕ} {H₀ : Matrix (Fin d) (Fin d) ℂ} (hH₀ : H₀.IsHermitian)
      (X : ℝ → Fin N → Matrix (Fin d) (Fin d) ℂ) (Y : ℝ → Fin N → Matrix (Fin d') (Fin d') ℂ)
      (j : Fin N) (t : ℝ),
      (-Complex.I • H₀ + (κ / (N : ℝ) : ℝ) • ∑ k : Fin N,
        (⟪Y t j, Y t k⟫_ℂ • (X t k * (X t j)ᴴ) - ⟪Y t k, Y t j⟫_ℂ • (X t j * (X t k)ᴴ)))ᴴ =
        -(-Complex.I • H₀ + (κ / (N : ℝ) : ℝ) • ∑ k : Fin N,
          (⟪Y t j, Y t k⟫_ℂ • (X t k * (X t j)ᴴ) -
            ⟪Y t k, Y t j⟫_ℂ • (X t j * (X t k)ᴴ))) := by
    intro d d' H₀ hH₀ X Y j t
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def, map_neg,
      Complex.conj_I, neg_neg, hH₀.eq, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_sum]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Complex.star_def, inner_conj_symm]
    rw [neg_add, neg_smul, neg_neg, ← smul_neg, ← Finset.sum_neg_distrib]
    simp_rw [neg_sub]
  intro t j
  refine ⟨mem_unitaryGroup_of_hasDerivAt_skew_mul (hsol.2.2.1 j) (hsol.1 j) (hskew (hH j) U V j)
      (fun s ↦ (hsol.2.2.2.2.1 s j).congr_deriv ?_) t,
    mem_unitaryGroup_of_hasDerivAt_skew_mul (hsol.2.2.2.1 j) (hsol.2.1 j) (hskew (hG j) V U j)
      (fun s ↦ (hsol.2.2.2.2.2 s j).congr_deriv ?_) t⟩ <;>
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.sum_mul, Matrix.sub_mul, Matrix.mul_assoc]

/-- Unitary invariance for the decoupled Lohe matrix model `\eqref{B-3-0}`. -/
theorem IsDecoupledLoheMatrixSol.mem_unitaryGroup {N d₁ d₂ : ℕ} {κ : ℝ}
    {H : Fin N → Matrix (Fin d₁) (Fin d₁) ℂ} {G : Fin N → Matrix (Fin d₂) (Fin d₂) ℂ}
    (hH : ∀ j, (H j).IsHermitian) (hG : ∀ j, (G j).IsHermitian)
    {U₀ : Fin N → Matrix (Fin d₁) (Fin d₁) ℂ} {V₀ : Fin N → Matrix (Fin d₂) (Fin d₂) ℂ}
    {U : ℝ → Fin N → Matrix (Fin d₁) (Fin d₁) ℂ}
    {V : ℝ → Fin N → Matrix (Fin d₂) (Fin d₂) ℂ}
    (hsol : IsDecoupledLoheMatrixSol κ H G U₀ V₀ U V) :
    ∀ t j, U t j ∈ Matrix.unitaryGroup (Fin d₁) ℂ ∧ V t j ∈ Matrix.unitaryGroup (Fin d₂) ℂ := by
  have hskew : ∀ {d : ℕ} {H₀ : Matrix (Fin d) (Fin d) ℂ} (hH₀ : H₀.IsHermitian)
      (X : ℝ → Fin N → Matrix (Fin d) (Fin d) ℂ) (j : Fin N) (t : ℝ),
      (-Complex.I • H₀ + (1 / (N : ℝ) : ℝ) • ∑ k : Fin N,
        (κ : ℂ) • (X t k * (X t j)ᴴ - X t j * (X t k)ᴴ))ᴴ =
        -(-Complex.I • H₀ + (1 / (N : ℝ) : ℝ) • ∑ k : Fin N,
          (κ : ℂ) • (X t k * (X t j)ᴴ - X t j * (X t k)ᴴ)) := by
    intro d H₀ hH₀ X j t
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def, map_neg,
      Complex.conj_I, neg_neg, hH₀.eq, Matrix.conjTranspose_smul, star_trivial,
      Matrix.conjTranspose_sum]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Complex.star_def, Complex.conj_ofReal]
    rw [neg_add, neg_smul, neg_neg, ← smul_neg, ← Finset.sum_neg_distrib]
    simp_rw [← smul_neg, neg_sub]
  intro t j
  refine ⟨mem_unitaryGroup_of_hasDerivAt_skew_mul (hsol.2.2.1 j) (hsol.1 j) (hskew (hH j) U j)
      (fun s ↦ (hsol.2.2.2.2.1 s j).congr_deriv ?_) t,
    mem_unitaryGroup_of_hasDerivAt_skew_mul (hsol.2.2.2.1 j) (hsol.2.1 j) (hskew (hG j) V j)
      (fun s ↦ (hsol.2.2.2.2.2 s j).congr_deriv ?_) t⟩ <;>
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.sum_mul, Matrix.sub_mul, Matrix.mul_assoc]

private lemma re_inner_doubleMatrixFieldU_self_eq_zero {N d₁ d₂ d₃ d₄ : ℕ} (κ : ℝ)
    (A : Fin N → NatFreqTensor [d₁, d₂])
    (U : Fin N → Matrix (Fin d₁) (Fin d₂) ℂ) (V : Fin N → Matrix (Fin d₃) (Fin d₄) ℂ)
    (j : Fin N) :
    (⟪U j, doubleMatrixFieldU κ A U V j⟫_ℂ).re = 0 := by
  rw [doubleMatrixFieldU, inner_add_right, Complex.add_re]
  have h1 : (⟪U j, TensorSpace.rankTwoEquiv d₁ d₂
      ((A j).apply ((TensorSpace.rankTwoEquiv d₁ d₂).symm (U j)))⟫_ℂ).re = 0 := by
    have heq := rankTwoEquiv_symm_inner (U j)
      (TensorSpace.rankTwoEquiv d₁ d₂ ((A j).apply ((TensorSpace.rankTwoEquiv d₁ d₂).symm (U j))))
    rw [LinearIsometryEquiv.symm_apply_apply] at heq
    rw [← heq, (A j).re_inner_apply_self_eq_zero]
  have hsmul : ((κ / (N : ℝ) : ℝ) • ∑ k : Fin N,
      (⟪V j, V k⟫_ℂ • (U k * (U j)ᴴ * U j) - ⟪V k, V j⟫_ℂ • (U j * (U k)ᴴ * U j))) =
      ((κ / (N : ℝ) : ℝ) : ℂ) • ∑ k : Fin N,
      (⟪V j, V k⟫_ℂ • (U k * (U j)ᴴ * U j) - ⟪V k, V j⟫_ℂ • (U j * (U k)ᴴ * U j)) := rfl
  rw [h1, zero_add, hsmul, Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
    ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_sum, Complex.re_sum]
  refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun k _ ↦ ?_)
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.mul_sub, Matrix.trace_sub,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul]
  have hstar : ((U j)ᴴ * (U j * (U k)ᴴ * U j)).trace =
      star (((U j)ᴴ * (U k * (U j)ᴴ * U j)).trace) := by
    rw [← Matrix.trace_conjTranspose]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hstar, ← inner_conj_symm (V k) (V j)]
  simp only [Complex.star_def, Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Frobenius-norm conservation along any solution of `IsDoubleMatrixODE`. -/
theorem IsDoubleMatrixODE.norm_eq {N d₁ d₂ d₃ d₄ : ℕ} {κ : ℝ}
    {A : Fin N → NatFreqTensor [d₁, d₂]} {B : Fin N → NatFreqTensor [d₃, d₄]}
    {U₀ : Fin N → Matrix (Fin d₁) (Fin d₂) ℂ} {V₀ : Fin N → Matrix (Fin d₃) (Fin d₄) ℂ}
    {U : ℝ → Fin N → Matrix (Fin d₁) (Fin d₂) ℂ}
    {V : ℝ → Fin N → Matrix (Fin d₃) (Fin d₄) ℂ}
    (hsol : IsDoubleMatrixODE κ A B U₀ V₀ U V) (t : ℝ) (j : Fin N) :
    ‖U t j‖ = ‖U₀ j‖ ∧ ‖V t j‖ = ‖V₀ j‖ := by
  have hconst : ∀ {da db dc dd : ℕ} {X₀ : Fin N → Matrix (Fin da) (Fin db) ℂ}
      {X : ℝ → Fin N → Matrix (Fin da) (Fin db) ℂ} {Y : ℝ → Fin N → Matrix (Fin dc) (Fin dd) ℂ}
      {F : Fin N → NatFreqTensor [da, db]},
      (∀ k, X 0 k = X₀ k) →
      (∀ s k, HasDerivAt (fun r ↦ X r k) (doubleMatrixFieldU κ F (X s) (Y s) k) s) →
      ‖X t j‖ = ‖X₀ j‖ := by
    intro da db dc dd X₀ X Y F h0 hd
    have h0' : ∀ s, HasDerivAt (fun r ↦ ‖X r j‖ ^ 2) 0 s := fun s ↦ by
      have hs := hasDerivAt_norm_sq_mat (hd s j)
      rwa [re_inner_doubleMatrixFieldU_self_eq_zero, mul_zero] at hs
    have hc := is_const_of_deriv_eq_zero (fun s ↦ (h0' s).differentiableAt)
      (fun s ↦ (h0' s).deriv) t 0
    rw [h0 j] at hc
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hc
  exact ⟨hconst hsol.1 hsol.2.2.1, hconst hsol.2.1 hsol.2.2.2⟩

private lemma norm_doubleMatrixCoupling_sub_le {d₁ d₂ d₃ d₄ : ℕ} {R : ℝ}
    {u u' w₁ w₁' w₂ w₂' : Matrix (Fin d₁) (Fin d₂) ℂ}
    {v₁ v₁' v₂ v₂' : Matrix (Fin d₃) (Fin d₄) ℂ}
    (hu : ‖u‖ ≤ R) (hu' : ‖u'‖ ≤ R) (hw₁ : ‖w₁‖ ≤ R) (hw₁' : ‖w₁'‖ ≤ R)
    (hw₂ : ‖w₂‖ ≤ R) (_hw₂' : ‖w₂'‖ ≤ R)
    (hv₁ : ‖v₁‖ ≤ R) (hv₂ : ‖v₂‖ ≤ R) (hv₁' : ‖v₁'‖ ≤ R) (hv₂' : ‖v₂'‖ ≤ R)
    {δ : ℝ} (hdu : ‖u - u'‖ ≤ δ) (hdw₁ : ‖w₁ - w₁'‖ ≤ δ) (hdw₂ : ‖w₂ - w₂'‖ ≤ δ)
    (hdv₁ : ‖v₁ - v₁'‖ ≤ δ) (hdv₂ : ‖v₂ - v₂'‖ ≤ δ) :
    ‖⟪v₁, v₂⟫_ℂ • (w₁ * uᴴ * w₂) - ⟪v₁', v₂'⟫_ℂ • (w₁' * u'ᴴ * w₂')‖ ≤ 5 * R ^ 4 * δ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hdu
  have hR : 0 ≤ R := (norm_nonneg _).trans hu
  have hc1 : ‖⟪v₁, v₂⟫_ℂ‖ ≤ R ^ 2 :=
    (norm_inner_le_norm v₁ v₂).trans (by nlinarith [norm_nonneg v₁, norm_nonneg v₂])
  have hc2 : ‖⟪v₁', v₂'⟫_ℂ‖ ≤ R ^ 2 :=
    (norm_inner_le_norm v₁' v₂').trans (by nlinarith [norm_nonneg v₁', norm_nonneg v₂'])
  have hdc : ‖⟪v₁, v₂⟫_ℂ - ⟪v₁', v₂'⟫_ℂ‖ ≤ 2 * R * δ := by
    have heq : ⟪v₁, v₂⟫_ℂ - ⟪v₁', v₂'⟫_ℂ = ⟪v₁ - v₁', v₂⟫_ℂ + ⟪v₁', v₂ - v₂'⟫_ℂ := by
      rw [inner_sub_left, inner_sub_right]; ring
    calc ‖⟪v₁, v₂⟫_ℂ - ⟪v₁', v₂'⟫_ℂ‖
        ≤ ‖⟪v₁ - v₁', v₂⟫_ℂ‖ + ‖⟪v₁', v₂ - v₂'⟫_ℂ‖ := heq ▸ norm_add_le _ _
      _ ≤ ‖v₁ - v₁'‖ * ‖v₂‖ + ‖v₁'‖ * ‖v₂ - v₂'‖ :=
          add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ ≤ δ * R + R * δ := by gcongr
      _ = 2 * R * δ := by ring
  have hm : ‖w₁ * uᴴ * w₂‖ ≤ R ^ 3 := by
    calc ‖w₁ * uᴴ * w₂‖ ≤ ‖w₁ * uᴴ‖ * ‖w₂‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ (‖w₁‖ * ‖uᴴ‖) * ‖w₂‖ := mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _)
          (norm_nonneg _)
      _ = ‖w₁‖ * ‖u‖ * ‖w₂‖ := by rw [Matrix.frobenius_norm_conjTranspose]
      _ ≤ R * R * R := by gcongr
      _ = R ^ 3 := by ring
  have hdm : ‖w₁ * uᴴ * w₂ - w₁' * u'ᴴ * w₂'‖ ≤ 3 * R ^ 2 * δ := by
    have heq : w₁ * uᴴ * w₂ - w₁' * u'ᴴ * w₂' =
        (w₁ - w₁') * uᴴ * w₂ + w₁' * (u - u')ᴴ * w₂ + w₁' * u'ᴴ * (w₂ - w₂') := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.conjTranspose_sub]; abel
    calc ‖w₁ * uᴴ * w₂ - w₁' * u'ᴴ * w₂'‖
        ≤ ‖(w₁ - w₁') * uᴴ * w₂ + w₁' * (u - u')ᴴ * w₂‖ + ‖w₁' * u'ᴴ * (w₂ - w₂')‖ :=
          heq ▸ norm_add_le _ _
      _ ≤ (‖(w₁ - w₁') * uᴴ * w₂‖ + ‖w₁' * (u - u')ᴴ * w₂‖) + ‖w₁' * u'ᴴ * (w₂ - w₂')‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (‖w₁ - w₁'‖ * ‖uᴴ‖ * ‖w₂‖ + ‖w₁'‖ * ‖(u - u')ᴴ‖ * ‖w₂‖) +
            ‖w₁'‖ * ‖u'ᴴ‖ * ‖w₂ - w₂'‖ := by
          gcongr <;> exact (Matrix.frobenius_norm_mul _ _).trans
            (mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _))
      _ = ‖w₁ - w₁'‖ * ‖u‖ * ‖w₂‖ + ‖w₁'‖ * ‖u - u'‖ * ‖w₂‖ +
            ‖w₁'‖ * ‖u'‖ * ‖w₂ - w₂'‖ := by
          simp only [Matrix.frobenius_norm_conjTranspose]
      _ ≤ δ * R * R + R * δ * R + R * R * δ := by gcongr
      _ = 3 * R ^ 2 * δ := by ring
  have hsplit : ⟪v₁, v₂⟫_ℂ • (w₁ * uᴴ * w₂) - ⟪v₁', v₂'⟫_ℂ • (w₁' * u'ᴴ * w₂') =
      (⟪v₁, v₂⟫_ℂ - ⟪v₁', v₂'⟫_ℂ) • (w₁ * uᴴ * w₂) +
      ⟪v₁', v₂'⟫_ℂ • (w₁ * uᴴ * w₂ - w₁' * u'ᴴ * w₂') := by
    rw [sub_smul, smul_sub]; abel
  calc ‖⟪v₁, v₂⟫_ℂ • (w₁ * uᴴ * w₂) - ⟪v₁', v₂'⟫_ℂ • (w₁' * u'ᴴ * w₂')‖
      ≤ ‖(⟪v₁, v₂⟫_ℂ - ⟪v₁', v₂'⟫_ℂ) • (w₁ * uᴴ * w₂)‖ +
        ‖⟪v₁', v₂'⟫_ℂ • (w₁ * uᴴ * w₂ - w₁' * u'ᴴ * w₂')‖ := hsplit ▸ norm_add_le _ _
    _ = ‖⟪v₁, v₂⟫_ℂ - ⟪v₁', v₂'⟫_ℂ‖ * ‖w₁ * uᴴ * w₂‖ +
        ‖⟪v₁', v₂'⟫_ℂ‖ * ‖w₁ * uᴴ * w₂ - w₁' * u'ᴴ * w₂'‖ := by simp only [norm_smul]
    _ ≤ (2 * R * δ) * R ^ 3 + R ^ 2 * (3 * R ^ 2 * δ) := by gcongr
    _ = 5 * R ^ 4 * δ := by ring

private lemma norm_doubleMatrixFieldU_sub_le {N d₁ d₂ d₃ d₄ : ℕ} (κ : ℝ)
    (A : Fin N → NatFreqTensor [d₁, d₂]) {R : ℝ} (_hR : 0 ≤ R)
    {U U' : Fin N → Matrix (Fin d₁) (Fin d₂) ℂ}
    {V V' : Fin N → Matrix (Fin d₃) (Fin d₄) ℂ}
    (hU : ∀ k, ‖U k‖ ≤ R) (hU' : ∀ k, ‖U' k‖ ≤ R)
    (hV : ∀ k, ‖V k‖ ≤ R) (hV' : ∀ k, ‖V' k‖ ≤ R)
    {δ : ℝ} (hdU : ∀ k, ‖U k - U' k‖ ≤ δ) (hdV : ∀ k, ‖V k - V' k‖ ≤ δ) (j : Fin N) :
    ‖doubleMatrixFieldU κ A U V j - doubleMatrixFieldU κ A U' V' j‖ ≤
      (((Finset.univ.sup fun k ↦ ‖((A k).toContinuousLinearMap.restrictScalars ℝ :
        TensorSpace [d₁, d₂] →L[ℝ] TensorSpace [d₁, d₂])‖₊ : ℝ≥0) : ℝ) +
        10 * |κ| * R ^ 4) * δ := by
  have hδ : 0 ≤ δ := (norm_nonneg _).trans (hdU j)
  let cA : ℝ≥0 := Finset.univ.sup fun k ↦
    ‖((A k).toContinuousLinearMap.restrictScalars ℝ :
      TensorSpace [d₁, d₂] →L[ℝ] TensorSpace [d₁, d₂])‖₊
  have hlin : ‖TensorSpace.rankTwoEquiv d₁ d₂
        ((A j).apply ((TensorSpace.rankTwoEquiv d₁ d₂).symm (U j))) -
      TensorSpace.rankTwoEquiv d₁ d₂
        ((A j).apply ((TensorSpace.rankTwoEquiv d₁ d₂).symm (U' j)))‖ ≤ (cA : ℝ) * δ := by
    let Op : TensorSpace [d₁, d₂] →L[ℝ] TensorSpace [d₁, d₂] :=
      (A j).toContinuousLinearMap.restrictScalars ℝ
    rw [← map_sub, LinearIsometryEquiv.norm_map]
    have heq : (A j).apply ((TensorSpace.rankTwoEquiv d₁ d₂).symm (U j)) -
        (A j).apply ((TensorSpace.rankTwoEquiv d₁ d₂).symm (U' j)) =
        Op ((TensorSpace.rankTwoEquiv d₁ d₂).symm (U j - U' j)) := by
      simp [Op, map_sub]
    rw [heq]
    calc ‖Op ((TensorSpace.rankTwoEquiv d₁ d₂).symm (U j - U' j))‖
        ≤ ‖Op‖ * ‖(TensorSpace.rankTwoEquiv d₁ d₂).symm (U j - U' j)‖ := Op.le_opNorm _
      _ = ‖Op‖ * ‖U j - U' j‖ := by rw [LinearIsometryEquiv.norm_map]
      _ ≤ (cA : ℝ) * δ := by
          gcongr
          · exact_mod_cast (Finset.le_sup (f := fun k ↦
              ‖((A k).toContinuousLinearMap.restrictScalars ℝ :
                TensorSpace [d₁, d₂] →L[ℝ] TensorSpace [d₁, d₂])‖₊) (Finset.mem_univ j))
          · exact hdU j
  have hcoup : ‖((κ / (N : ℝ) : ℝ) • ∑ k : Fin N,
        (⟪V j, V k⟫_ℂ • (U k * (U j)ᴴ * U j) - ⟪V k, V j⟫_ℂ • (U j * (U k)ᴴ * U j))) -
      ((κ / (N : ℝ) : ℝ) • ∑ k : Fin N,
        (⟪V' j, V' k⟫_ℂ • (U' k * (U' j)ᴴ * U' j) -
          ⟪V' k, V' j⟫_ℂ • (U' j * (U' k)ᴴ * U' j)))‖ ≤ 10 * |κ| * R ^ 4 * δ := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, ← Finset.sum_sub_distrib]
    have hsum_le : ‖∑ k : Fin N,
        ((⟪V j, V k⟫_ℂ • (U k * (U j)ᴴ * U j) - ⟪V k, V j⟫_ℂ • (U j * (U k)ᴴ * U j)) -
         (⟪V' j, V' k⟫_ℂ • (U' k * (U' j)ᴴ * U' j) -
           ⟪V' k, V' j⟫_ℂ • (U' j * (U' k)ᴴ * U' j)))‖ ≤
        (N : ℝ) * (10 * R ^ 4 * δ) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ k : Fin N,
            ‖(⟪V j, V k⟫_ℂ • (U k * (U j)ᴴ * U j) - ⟪V k, V j⟫_ℂ • (U j * (U k)ᴴ * U j)) -
             (⟪V' j, V' k⟫_ℂ • (U' k * (U' j)ᴴ * U' j) -
               ⟪V' k, V' j⟫_ℂ • (U' j * (U' k)ᴴ * U' j))‖
          ≤ ∑ _k : Fin N, (5 * R ^ 4 * δ + 5 * R ^ 4 * δ) := by
            gcongr with k _
            have hsw : (⟪V j, V k⟫_ℂ • (U k * (U j)ᴴ * U j) -
                  ⟪V k, V j⟫_ℂ • (U j * (U k)ᴴ * U j)) -
                (⟪V' j, V' k⟫_ℂ • (U' k * (U' j)ᴴ * U' j) -
                  ⟪V' k, V' j⟫_ℂ • (U' j * (U' k)ᴴ * U' j)) =
                (⟪V j, V k⟫_ℂ • (U k * (U j)ᴴ * U j) -
                  ⟪V' j, V' k⟫_ℂ • (U' k * (U' j)ᴴ * U' j)) -
                (⟪V k, V j⟫_ℂ • (U j * (U k)ᴴ * U j) -
                  ⟪V' k, V' j⟫_ℂ • (U' j * (U' k)ᴴ * U' j)) := by abel
            rw [hsw]
            exact (norm_sub_le _ _).trans (add_le_add
              (norm_doubleMatrixCoupling_sub_le (hU j) (hU' j) (hU k) (hU' k) (hU j) (hU' j)
                (hV j) (hV k) (hV' j) (hV' k) (hdU j) (hdU k) (hdU j) (hdV j) (hdV k))
              (norm_doubleMatrixCoupling_sub_le (hU k) (hU' k) (hU j) (hU' j) (hU j) (hU' j)
                (hV k) (hV j) (hV' k) (hV' j) (hdU k) (hdU j) (hdU j) (hdV k) (hdV j)))
        _ = (N : ℝ) * (10 * R ^ 4 * δ) := by
            rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    calc |κ / (N : ℝ)| * ‖∑ k : Fin N, _‖
        ≤ |κ / (N : ℝ)| * ((N : ℝ) * (10 * R ^ 4 * δ)) :=
          mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
      _ ≤ 10 * |κ| * R ^ 4 * δ := by
          rcases Nat.eq_zero_or_pos N with rfl | hN
          · simp only [CharP.cast_eq_zero, div_zero, abs_zero, zero_mul, mul_zero]; positivity
          · have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
            rw [abs_div, Nat.abs_cast]
            calc (|κ| / (N : ℝ)) * ((N : ℝ) * (10 * R ^ 4 * δ))
                = 10 * |κ| * R ^ 4 * δ := by field_simp [hN0]
              _ ≤ 10 * |κ| * R ^ 4 * δ := le_rfl
  have hsplit : doubleMatrixFieldU κ A U V j - doubleMatrixFieldU κ A U' V' j =
      (TensorSpace.rankTwoEquiv d₁ d₂ ((A j).apply ((TensorSpace.rankTwoEquiv d₁ d₂).symm (U j))) -
       TensorSpace.rankTwoEquiv d₁ d₂
         ((A j).apply ((TensorSpace.rankTwoEquiv d₁ d₂).symm (U' j)))) +
      (((κ / (N : ℝ) : ℝ) • ∑ k : Fin N,
          (⟪V j, V k⟫_ℂ • (U k * (U j)ᴴ * U j) - ⟪V k, V j⟫_ℂ • (U j * (U k)ᴴ * U j))) -
       ((κ / (N : ℝ) : ℝ) • ∑ k : Fin N,
          (⟪V' j, V' k⟫_ℂ • (U' k * (U' j)ᴴ * U' j) -
            ⟪V' k, V' j⟫_ℂ • (U' j * (U' k)ᴴ * U' j)))) := by
    simp only [doubleMatrixFieldU]; abel
  calc ‖doubleMatrixFieldU κ A U V j - doubleMatrixFieldU κ A U' V' j‖
      ≤ _ := hsplit ▸ norm_add_le _ _
    _ ≤ (cA : ℝ) * δ + 10 * |κ| * R ^ 4 * δ := add_le_add hlin hcoup
    _ = ((cA : ℝ) + 10 * |κ| * R ^ 4) * δ := by ring

private lemma doubleMatrixFieldU_zero {N d₁ d₂ d₃ d₄ : ℕ} (κ : ℝ)
    (A : Fin N → NatFreqTensor [d₁, d₂]) :
    doubleMatrixFieldU (d₃ := d₃) (d₄ := d₄) κ A 0 0 = 0 := by
  ext j a b; simp [doubleMatrixFieldU]

/-- Global existence and uniqueness on `ℝ` for the general double matrix ODE `\eqref{B-3-1}`. -/
theorem existsUnique_doubleMatrixODE {N d₁ d₂ d₃ d₄ : ℕ} (κ : ℝ)
    (A : Fin N → NatFreqTensor [d₁, d₂]) (B : Fin N → NatFreqTensor [d₃, d₄])
    (U₀ : Fin N → Matrix (Fin d₁) (Fin d₂) ℂ) (V₀ : Fin N → Matrix (Fin d₃) (Fin d₄) ℂ) :
    ∃! p : (ℝ → Fin N → Matrix (Fin d₁) (Fin d₂) ℂ) ×
        (ℝ → Fin N → Matrix (Fin d₃) (Fin d₄) ℂ),
      IsDoubleMatrixODE κ A B U₀ V₀ p.1 p.2 := by
  let S := (Fin N → Matrix (Fin d₁) (Fin d₂) ℂ) × (Fin N → Matrix (Fin d₃) (Fin d₄) ℂ)
  let F : S → S := fun x ↦ (doubleMatrixFieldU κ A x.1 x.2, doubleMatrixFieldU κ B x.2 x.1)
  let R : ℝ := ‖(U₀, V₀)‖ + 1
  have hR_pos : 0 < R := by positivity
  let cA : ℝ≥0 := Finset.univ.sup fun k ↦
    ‖((A k).toContinuousLinearMap.restrictScalars ℝ :
      TensorSpace [d₁, d₂] →L[ℝ] TensorSpace [d₁, d₂])‖₊
  let cB : ℝ≥0 := Finset.univ.sup fun k ↦
    ‖((B k).toContinuousLinearMap.restrictScalars ℝ :
      TensorSpace [d₃, d₄] →L[ℝ] TensorSpace [d₃, d₄])‖₊
  let L : ℝ≥0 := max cA cB + ⟨10 * |κ| * R ^ 4, by positivity⟩
  have hL : LipschitzOnWith L F (Metric.closedBall (0 : S) R) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [mem_closedBall_zero_iff] at hx hy
    have hx1 : ∀ k, ‖x.1 k‖ ≤ R := fun k ↦ (norm_le_pi_norm x.1 k).trans ((norm_fst_le x).trans hx)
    have hx2 : ∀ k, ‖x.2 k‖ ≤ R := fun k ↦ (norm_le_pi_norm x.2 k).trans ((norm_snd_le x).trans hx)
    have hy1 : ∀ k, ‖y.1 k‖ ≤ R := fun k ↦ (norm_le_pi_norm y.1 k).trans ((norm_fst_le y).trans hy)
    have hy2 : ∀ k, ‖y.2 k‖ ≤ R := fun k ↦ (norm_le_pi_norm y.2 k).trans ((norm_snd_le y).trans hy)
    have hd1 : ∀ k, ‖x.1 k - y.1 k‖ ≤ dist x y := fun k ↦
      dist_eq_norm x y ▸ (norm_le_pi_norm (x.1 - y.1) k).trans (norm_fst_le (x - y))
    have hd2 : ∀ k, ‖x.2 k - y.2 k‖ ≤ dist x y := fun k ↦
      dist_eq_norm x y ▸ (norm_le_pi_norm (x.2 - y.2) k).trans (norm_snd_le (x - y))
    rw [dist_eq_norm, Prod.norm_def, max_le_iff]
    refine ⟨(pi_norm_le_iff_of_nonneg (mul_nonneg L.coe_nonneg dist_nonneg)).2 fun j ↦
      (norm_doubleMatrixFieldU_sub_le κ A hR_pos.le hx1 hy1 hx2 hy2 hd1 hd2 j).trans
        (mul_le_mul_of_nonneg_right (by change (cA : ℝ) + _ ≤ max (cA : ℝ) (cB : ℝ) + _
                                        gcongr; exact le_max_left _ _) dist_nonneg),
      (pi_norm_le_iff_of_nonneg (mul_nonneg L.coe_nonneg dist_nonneg)).2 fun j ↦
      (norm_doubleMatrixFieldU_sub_le κ B hR_pos.le hx2 hy2 hx1 hy1 hd2 hd1 j).trans
        (mul_le_mul_of_nonneg_right (by change (cB : ℝ) + _ ≤ max (cA : ℝ) (cB : ℝ) + _
                                        gcongr; exact le_max_right _ _) dist_nonneg)⟩
  let vCut : S → S := F ∘ TauCeti.centeredRadialRetraction 0 R
  have hvCut_eq : ∀ x : S, ‖x‖ ≤ R → vCut x = F x := fun x hx ↦ by
    dsimp [vCut]
    rw [TauCeti.centeredRadialRetraction_of_mem_closedBall (mem_closedBall_zero_iff.2 hx)]
  have hvCut_lip : ∀ x, ∃ r > 0, ∃ L' : ℝ≥0, LipschitzOnWith L' vCut (Metric.ball x r) :=
    fun x ↦ ⟨1, zero_lt_one, L * 2, (hL.comp_centeredRadialRetraction hR_pos.le).lipschitzOnWith⟩
  have hvCut_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x, ‖vCut x‖ ≤ M := by
    refine ⟨(L : ℝ) * R, by positivity, fun x ↦ ?_⟩
    have hmem := TauCeti.centeredRadialRetraction_mem_closedBall (x₀ := (0 : S)) hR_pos.le x
    have hdist := hL.dist_le_mul _ hmem _ (mem_closedBall_self hR_pos.le)
    have hF0 : F 0 = 0 := Prod.ext (doubleMatrixFieldU_zero κ A) (doubleMatrixFieldU_zero κ B)
    rw [dist_eq_norm, hF0, sub_zero, dist_zero_right] at hdist
    exact hdist.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hmem) L.coe_nonneg)
  let γ : ℝ → S := ODE.boundedLipschitzFlow vCut hvCut_lip hvCut_bdd (U₀, V₀)
  have hγ0 : γ 0 = (U₀, V₀) := ODE.boundedLipschitzFlow_zero vCut hvCut_lip hvCut_bdd (U₀, V₀)
  have hγ_deriv : ∀ t, HasDerivAt γ (vCut (γ t)) t :=
    ODE.hasDerivAt_boundedLipschitzFlow vCut hvCut_lip hvCut_bdd (U₀, V₀)
  have hγ_cont : Continuous γ :=
    continuous_iff_continuousAt.2 fun t ↦ (hγ_deriv t).continuousAt
  let evalU (j : Fin N) (a : Fin d₁) (b : Fin d₂) : S →L[ℝ] ℂ :=
    (matEntryCLM a b).comp ((ContinuousLinearMap.proj (R := ℝ) j).comp
      (ContinuousLinearMap.fst ℝ (Fin N → Matrix (Fin d₁) (Fin d₂) ℂ)
        (Fin N → Matrix (Fin d₃) (Fin d₄) ℂ)))
  let evalV (j : Fin N) (a : Fin d₃) (b : Fin d₄) : S →L[ℝ] ℂ :=
    (matEntryCLM a b).comp ((ContinuousLinearMap.proj (R := ℝ) j).comp
      (ContinuousLinearMap.snd ℝ (Fin N → Matrix (Fin d₁) (Fin d₂) ℂ)
        (Fin N → Matrix (Fin d₃) (Fin d₄) ℂ)))
  have hnorm_half : ∀ {κ' : ℝ} {A' : Fin N → NatFreqTensor [d₁, d₂]}
      {B' : Fin N → NatFreqTensor [d₃, d₄]} {η : ℝ → S}, Continuous η → η 0 = (U₀, V₀) →
      (∀ t ≥ 0, ‖η t‖ ≤ R →
        (∀ j, HasDerivAt (fun s ↦ (η s).1 j) (doubleMatrixFieldU κ' A' (η t).1 (η t).2 j) t) ∧
        (∀ j, HasDerivAt (fun s ↦ (η s).2 j) (doubleMatrixFieldU κ' B' (η t).2 (η t).1 j) t)) →
      ∀ t ≥ 0, ‖η t‖ ≤ ‖(U₀, V₀)‖ + 1 / 2 := by
    intro κ' A' B' η hη_cont hη0 hη_deriv
    by_contra hnot; push Not at hnot
    obtain ⟨tbad, htbad0, htbad⟩ := hnot
    let ESet : Set ℝ := {t : ℝ | 0 ≤ t ∧ ‖(U₀, V₀)‖ + 1 / 2 ≤ ‖η t‖}
    have hE_closed : IsClosed ESet := isClosed_Ici.inter (isClosed_le continuous_const hη_cont.norm)
    let t₁ := sInf ESet
    have ht₁_mem : t₁ ∈ ESet := hE_closed.csInf_mem ⟨tbad, htbad0, htbad.le⟩ ⟨0, fun _ h ↦ h.1⟩
    have ht₁_pos : 0 < t₁ := lt_of_le_of_ne ht₁_mem.1 (Ne.symm fun h0 ↦ by
      have hge := ht₁_mem.2; rw [h0, hη0] at hge; linarith)
    have hbelow : ∀ s ∈ Ico 0 t₁, ‖η s‖ < ‖(U₀, V₀)‖ + 1 / 2 := fun s hs ↦ by
      by_contra hge; exact hs.2.not_ge (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hs.1, not_lt.1 hge⟩)
    have hIcc_le : ∀ s ∈ Icc 0 t₁, ‖η s‖ ≤ R := fun s hs ↦ by
      have hle : ‖η s‖ ≤ ‖(U₀, V₀)‖ + 1 / 2 := by
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · exact le_of_tendsto (hη_cont.norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
            (Filter.mem_of_superset (Ioo_mem_nhdsLT ht₁_pos) fun r hr ↦
              (hbelow r ⟨hr.1.le, hr.2⟩).le)
        · exact (hbelow s ⟨hs.1, hlt⟩).le
      change ‖η s‖ ≤ ‖(U₀, V₀)‖ + 1
      linarith
    have hstep : ∀ {da db dc dd : ℕ} (p : ℝ → Fin N → Matrix (Fin da) (Fin db) ℂ)
        (q : ℝ → Fin N → Matrix (Fin dc) (Fin dd) ℂ) (p₀ : Fin N → Matrix (Fin da) (Fin db) ℂ)
        (F' : Fin N → NatFreqTensor [da, db]),
        (∀ j, Continuous (fun s ↦ p s j)) → (∀ j, p 0 j = p₀ j) →
        (∀ s ∈ Ioo 0 t₁, ∀ j,
          HasDerivAt (fun r ↦ p r j) (doubleMatrixFieldU κ' F' (p s) (q s) j) s) →
        ∀ j, ‖p t₁ j‖ = ‖p₀ j‖ := fun p q p₀ F' hp_cont hp0 hpd j ↦ by
      let g : ℝ → ℝ := fun s ↦ (‖p s j‖ ^ 2 - ‖p₀ j‖ ^ 2) ^ 2
      have hcont : ContinuousOn g (Icc 0 t₁) :=
        ((((hp_cont j).norm.pow 2).sub continuous_const).pow 2).continuousOn
      have hderiv : ∀ s ∈ Ioo 0 t₁, HasDerivAt g 0 s := fun s hs ↦ by
        have hsq := hasDerivAt_norm_sq_mat (hpd s hs j)
        rw [re_inner_doubleMatrixFieldU_self_eq_zero, mul_zero] at hsq
        exact ((hsq.sub_const _).fun_pow 2).congr_deriv (by ring)
      have hzero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hcont
        (fun s hs ↦ (hderiv s hs).differentiableAt) (by simp [g, hp0 j]) (fun _ _ ↦ sq_nonneg _)
        (fun s hs ↦ by rw [(hderiv s hs).deriv, zero_mul]) ⟨ht₁_mem.1, le_rfl⟩
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (sub_eq_zero.1 (sq_eq_zero_iff.1 hzero))
    have h1 := hstep (fun s ↦ (η s).1) (fun s ↦ (η s).2) U₀ A'
      (fun j ↦ (continuous_apply j).comp (continuous_fst.comp hη_cont)) (fun j ↦ by simp [hη0])
      (fun s hs j ↦ (hη_deriv s hs.1.le (hIcc_le s (Ioo_subset_Icc_self hs))).1 j)
    have h2 := hstep (fun s ↦ (η s).2) (fun s ↦ (η s).1) V₀ B'
      (fun j ↦ (continuous_apply j).comp (continuous_snd.comp hη_cont)) (fun j ↦ by simp [hη0])
      (fun s hs j ↦ (hη_deriv s hs.1.le (hIcc_le s (Ioo_subset_Icc_self hs))).2 j)
    have hle0 : ‖η t₁‖ ≤ ‖(U₀, V₀)‖ := by
      rw [Prod.norm_def, max_le_iff]
      exact ⟨(pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j ↦
          (h1 j).symm ▸ (norm_le_pi_norm U₀ j).trans (norm_fst_le (U₀, V₀)),
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j ↦
          (h2 j).symm ▸ (norm_le_pi_norm V₀ j).trans (norm_snd_le (U₀, V₀))⟩
    linarith [ht₁_mem.2]
  have hnegF : ∀ x : S, -F x = (doubleMatrixFieldU (-κ) (-A) x.1 x.2,
      doubleMatrixFieldU (-κ) (-B) x.2 x.1) := fun x ↦ by
    refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
    · change -doubleMatrixFieldU κ A x.1 x.2 j = doubleMatrixFieldU (-κ) (-A) x.1 x.2 j
      simp only [Pi.neg_apply, doubleMatrixFieldU, NatFreqTensor.apply_def,
        NatFreqTensor.toMatrix_neg, Matrix.neg_mulVec, WithLp.toLp_neg, map_neg, neg_div,
        neg_smul, neg_add]
    · change -doubleMatrixFieldU κ B x.2 x.1 j = doubleMatrixFieldU (-κ) (-B) x.2 x.1 j
      simp only [Pi.neg_apply, doubleMatrixFieldU, NatFreqTensor.apply_def,
        NatFreqTensor.toMatrix_neg, Matrix.neg_mulVec, WithLp.toLp_neg, map_neg, neg_div,
        neg_smul, neg_add]
  have hγ_fwd : ∀ t ≥ 0, ‖γ t‖ ≤ ‖(U₀, V₀)‖ + 1 / 2 :=
    hnorm_half hγ_cont hγ0 fun t _ hle ↦ by
      have hd := hγ_deriv t; rw [hvCut_eq (γ t) hle] at hd
      exact ⟨fun j ↦ hasDerivAt_mat_of_entries fun a b ↦
          (evalU j a b).hasFDerivAt.comp_hasDerivAt t hd,
        fun j ↦ hasDerivAt_mat_of_entries fun a b ↦
          (evalV j a b).hasFDerivAt.comp_hasDerivAt t hd⟩
  have hγ_bwd : ∀ t ≥ 0, ‖γ (-t)‖ ≤ ‖(U₀, V₀)‖ + 1 / 2 :=
    hnorm_half (hγ_cont.comp continuous_neg) (by simp [hγ0]) fun t _ hle ↦ by
      have hcomp := (hγ_deriv (-t)).scomp t (hasDerivAt_neg t)
      rw [hvCut_eq (γ (-t)) hle, neg_one_smul, hnegF] at hcomp
      exact ⟨fun j ↦ hasDerivAt_mat_of_entries fun a b ↦
          (evalU j a b).hasFDerivAt.comp_hasDerivAt t hcomp,
        fun j ↦ hasDerivAt_mat_of_entries fun a b ↦
          (evalV j a b).hasFDerivAt.comp_hasDerivAt t hcomp⟩
  have hγ_le : ∀ t : ℝ, ‖γ t‖ ≤ R := fun t ↦ by
    rcases le_total 0 t with ht | ht
    · exact (hγ_fwd t ht).trans (by change ‖(U₀, V₀)‖ + 1 / 2 ≤ ‖(U₀, V₀)‖ + 1; linarith)
    · have h := hγ_bwd (-t) (neg_nonneg.2 ht); rw [neg_neg] at h
      exact h.trans (by change ‖(U₀, V₀)‖ + 1 / 2 ≤ ‖(U₀, V₀)‖ + 1; linarith)
  have hγ_sol : IsDoubleMatrixODE κ A B U₀ V₀ (fun t ↦ (γ t).1) (fun t ↦ (γ t).2) :=
    ⟨fun j ↦ by simp [hγ0], fun j ↦ by simp [hγ0],
      fun t j ↦ hasDerivAt_mat_of_entries fun a b ↦ by
        have hd := hγ_deriv t; rw [hvCut_eq (γ t) (hγ_le t)] at hd
        exact (evalU j a b).hasFDerivAt.comp_hasDerivAt t hd,
      fun t j ↦ hasDerivAt_mat_of_entries fun a b ↦ by
        have hd := hγ_deriv t; rw [hvCut_eq (γ t) (hγ_le t)] at hd
        exact (evalV j a b).hasFDerivAt.comp_hasDerivAt t hd⟩
  refine ⟨(fun t ↦ (γ t).1, fun t ↦ (γ t).2), hγ_sol, ?_⟩
  rintro ⟨U', V'⟩ hsol'
  let γ' : ℝ → S := fun t ↦ (U' t, V' t)
  have hγ'0 : γ' 0 = (U₀, V₀) := Prod.ext (funext hsol'.1) (funext hsol'.2.1)
  have hγ'_deriv : ∀ t, HasDerivAt γ' (vCut (γ' t)) t := fun t ↦ by
    have hle : ‖γ' t‖ ≤ R := by
      rw [Prod.norm_def, max_le_iff]
      exact ⟨(pi_norm_le_iff_of_nonneg hR_pos.le).2 fun j ↦
          (hsol'.norm_eq t j).1.symm ▸ (norm_le_pi_norm U₀ j).trans
            ((norm_fst_le (U₀, V₀)).trans (by change ‖(U₀, V₀)‖ ≤ ‖(U₀, V₀)‖ + 1; linarith)),
        (pi_norm_le_iff_of_nonneg hR_pos.le).2 fun j ↦
          (hsol'.norm_eq t j).2.symm ▸ (norm_le_pi_norm V₀ j).trans
            ((norm_snd_le (U₀, V₀)).trans (by change ‖(U₀, V₀)‖ ≤ ‖(U₀, V₀)‖ + 1; linarith))⟩
    rw [hvCut_eq (γ' t) hle]
    exact (hasDerivAt_pi.2 (by exact hsol'.2.2.1 t)).prodMk
      (hasDerivAt_pi.2 (by exact hsol'.2.2.2 t))
  have heq := ODE.eq_boundedLipschitzFlow vCut hvCut_lip hvCut_bdd hγ'_deriv
  rw [hγ'0] at heq
  ext t j a b <;> [exact congrFun (congrFun (congrFun (congrArg Prod.fst (congrFun heq t)) j) a) b;
    exact congrFun (congrFun (congrFun (congrArg Prod.snd (congrFun heq t)) j) a) b]

/-- Global existence and uniqueness on `ℝ` for the coupled double matrix Cauchy problem
`\eqref{B-3-1}` on `U(d₁) × U(d₂)`. -/
theorem existsUnique_doubleMatrixSol {N d₁ d₂ : ℕ} (κ : ℝ)
    (H : Fin N → Matrix (Fin d₁) (Fin d₁) ℂ) (G : Fin N → Matrix (Fin d₂) (Fin d₂) ℂ)
    (hH : ∀ j, (H j).IsHermitian) (hG : ∀ j, (G j).IsHermitian)
    {U₀ : Fin N → Matrix (Fin d₁) (Fin d₁) ℂ} {V₀ : Fin N → Matrix (Fin d₂) (Fin d₂) ℂ}
    (hU₀ : ∀ j, U₀ j ∈ Matrix.unitaryGroup (Fin d₁) ℂ)
    (hV₀ : ∀ j, V₀ j ∈ Matrix.unitaryGroup (Fin d₂) ℂ) :
    ∃! p : (ℝ → Fin N → Matrix (Fin d₁) (Fin d₁) ℂ) ×
        (ℝ → Fin N → Matrix (Fin d₂) (Fin d₂) ℂ),
      IsDoubleMatrixSol κ H G U₀ V₀ p.1 p.2 := by
  obtain ⟨p, hp, huniq⟩ := existsUnique_doubleMatrixODE κ
    (fun j ↦ NatFreqTensor.fuseFreq (hermitianNatFreq (H j) (hH j)) 0)
    (fun j ↦ NatFreqTensor.fuseFreq (hermitianNatFreq (G j) (hG j)) 0) U₀ V₀
  refine ⟨p, (isDoubleMatrixSol_iff_isDoubleMatrixODE κ H G hH hG U₀ V₀ p.1 p.2).2
    ⟨hU₀, hV₀, hp⟩, fun q hq ↦ huniq q
      ((isDoubleMatrixSol_iff_isDoubleMatrixODE κ H G hH hG U₀ V₀ q.1 q.2).1 hq).2.2⟩

end DoubleMatrixModel

end Papers.arxiv_2112_14272
