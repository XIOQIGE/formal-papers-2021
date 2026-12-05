module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lyudmila Grigoryeva, Allen Hart, Juan-Pablo
   Ortega, "Learning strange attractors with reservoir systems", arXiv:2108.05024,
   https://arxiv.org/abs/2108.05024, DOI: https://doi.org/10.1088/1361-6544/ace492. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.RandomMatrix.PolynomialZeroSet
public import Mathlib.LinearAlgebra.Vandermonde
public import Papers.arxiv_2108_05024.HigherOrderGS
public import Papers.arxiv_2108_05024.SpectralRadius

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Random Matrix Reachability, Resolvents, and Linear Reservoir Embeddings

This file formalizes Section 6.2 (Lemmas 6.2 and 6.3), Section 4.2 (Proposition 4.2 and
Theorem 4.3), and the readout learnability result (`RC21.tex:149`) of Grigoryeva, Hart, and Ortega
(*Learning strange attractors with reservoir systems*, `arXiv:2108.05024`):

1. **Almost-sure nonvanishing of polynomials (Appendix Lemma 6.2, `RC21.tex:1043-1050`)**:
   - `ae_mvPolynomial_eval_complex_ne_zero` and `ae_mvPolynomial_eval_real_ne_zero`.
2. **Polynomial matrix-vector linear independence (Appendix Lemma 6.3, `RC21.tex:1067-1074`)**:
   - `IndependentAtomlessMatrixAndMask`: joint independence, measurability, and atomlessness of
     all `N^2 + N` entries of `(A, C)`.
   - `ae_linearIndependent_poly_eval_mulVec`: almost-sure `ℂ`-linear independence of
     `p_j(A(\omega)) C(\omega)` for linearly independent polynomials of degree `< n \le N`.
3. **Random matrix Krylov and resolvent properties (Proposition 4.2, `RC21.tex:785-796`)**:
   - `ae_linearIndependent_krylov`: almost-sure `ℝ`-linear independence of
     `C(\omega), A(\omega) C(\omega), \dots, A(\omega)^{N-1} C(\omega)`.
   - `ae_notMem_spectrum` and `ae_isUnit_and_linearIndependent_resolvent`: almost-sure
     invertibility of `I - A(\omega)` and `I - \lambda_j A(\omega)`, spectral avoidance
     `1, \lambda_j \notin \sigma(A(\omega))`, and `ℂ`-linear independence of
     `(I - \lambda_j A(\omega))⁻¹ (I - A(\omega))⁻¹ (I - A(\omega)^N) C(\omega)`, plus the
     counterexample `not_isUnit_one_sub_smul_of_notMem_spectrum` (`RC21.tex:806-807`).
4. **Linear reservoir embeddings and readout learnability (`RC21.tex:149, 848-856`)**:
   - `exists_readout_conjugacy_of_isSmoothEmbedding`: construction of the continuous nonlinear
     readout `h = \omega_{\mathrm{obs}} \circ \phi \circ f⁻¹` predicting future observations along
     drive-response trajectories.

## Main declarations

* `ae_mvPolynomial_eval_complex_ne_zero`, `ae_mvPolynomial_eval_real_ne_zero`.
* `IndependentAtomlessMatrixAndMask`, `exists_independentAtomlessMatrixAndMask`,
  `ae_linearIndependent_poly_eval_mulVec`.
* `ae_linearIndependent_krylov`, `ae_notMem_spectrum`,
  `ae_isUnit_and_linearIndependent_resolvent`, `not_isUnit_one_sub_smul_of_notMem_spectrum`.
* `ae_exists_pos_rescaling_krylov_and_periodic_resolvent`,
  `exists_readout_conjugacy_of_isSmoothEmbedding`.

## Source correspondence

- `RC21.tex` (compiled text up to `\end{document}`):
  - Section 1 (`RC21.tex:149`): `exists_readout_conjugacy_of_isSmoothEmbedding`.
  - Section 4.2 (`RC21.tex:785-847`, `random_matrix_lemma`): `ae_linearIndependent_krylov`,
    `ae_notMem_spectrum`, `ae_isUnit_and_linearIndependent_resolvent`,
    `not_isUnit_one_sub_smul_of_notMem_spectrum`.
  - Section 6.2 (`RC21.tex:1043-1050`, `non_zero_polynomial_lemma`):
    `ae_mvPolynomial_eval_complex_ne_zero`, `ae_mvPolynomial_eval_real_ne_zero`.
  - Section 6.2 (`RC21.tex:1067-1074`, `polynomial_lemma`):
    `IndependentAtomlessMatrixAndMask`, `ae_linearIndependent_poly_eval_mulVec`.
-/

@[expose] public section

namespace Papers.arxiv_2108_05024

noncomputable section

open Bundle Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped NNReal

/-! ### 1. Appendix Lemma 6.2: Nonvanishing of Polynomials in Atomless Random Variables -/

section NonZeroPolynomialLemma

/-- **Lemma 6.2 (`RC21.tex:1043-1050`, `non_zero_polynomial_lemma`, complex coefficients).**
For mutually independent measurable real-valued random variables `X : Fin n → Ω → ℝ` with atomless
marginal laws (`NullSingletonClass`) and any nonzero multivariate polynomial
`P : MvPolynomial (Fin n) ℂ`, `P.eval (fun i ↦ (X i ω : ℂ)) ≠ 0` almost surely. -/
theorem ae_mvPolynomial_eval_complex_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX_indep : iIndepFun X μ) (hX_meas : ∀ i, Measurable (X i))
    (hX_atom : ∀ i, NullSingletonClass (μ.map (X i)))
    (P : MvPolynomial (Fin n) ℂ) (hP : P ≠ 0) :
    ∀ᵐ ω ∂μ, P.eval (fun i ↦ (X i ω : ℂ)) ≠ 0 :=
  hX_indep.ae_mvPolynomial_eval_ne_zero hX_meas hX_atom P hP

/-- **Lemma 6.2 (`RC21.tex:1043-1050`, `non_zero_polynomial_lemma`, real coefficients).**
For mutually independent measurable real-valued random variables `X : Fin n → Ω → ℝ` with atomless
marginal laws (`NullSingletonClass`) and any nonzero multivariate polynomial
`P : MvPolynomial (Fin n) ℝ`, `P.eval (fun i ↦ X i ω) ≠ 0` almost surely. -/
theorem ae_mvPolynomial_eval_real_ne_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX_indep : iIndepFun X μ) (hX_meas : ∀ i, Measurable (X i))
    (hX_atom : ∀ i, NullSingletonClass (μ.map (X i)))
    (P : MvPolynomial (Fin n) ℝ) (hP : P ≠ 0) :
    ∀ᵐ ω ∂μ, P.eval (fun i ↦ X i ω) ≠ 0 :=
  hX_indep.ae_mvPolynomial_eval_real_ne_zero hX_meas hX_atom P hP

end NonZeroPolynomialLemma

/-! ### 2. Appendix Lemma 6.3: Polynomial Matrix-Vector Linear Independence -/

section PolynomialMatrixLemma

/-- Joint independence, measurability, and atomlessness (`NullSingletonClass`) of all `N^2 + N`
entries of a random connectivity matrix `A : Ω → Matrix (Fin N) (Fin N) ℝ` and random input mask
`C : Ω → EuclideanSpace ℝ (Fin N)` (`RC21.tex:787, 852, 1069`). -/
def IndependentAtomlessMatrixAndMask {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {N : ℕ}
    (A : Ω → Matrix (Fin N) (Fin N) ℝ) (C : Ω → EuclideanSpace ℝ (Fin N)) : Prop :=
  let X : (Fin N × Fin N) ⊕ Fin N → Ω → ℝ :=
    Sum.elim (fun ij ω ↦ A ω ij.1 ij.2) (fun i ω ↦ C ω i)
  iIndepFun X μ ∧ (∀ idx, Measurable (X idx)) ∧ (∀ idx, NullSingletonClass (μ.map (X idx)))

/-- Definitional equality for `IndependentAtomlessMatrixAndMask`. -/
theorem independentAtomlessMatrixAndMask_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (A : Ω → Matrix (Fin N) (Fin N) ℝ) (C : Ω → EuclideanSpace ℝ (Fin N)) :
    IndependentAtomlessMatrixAndMask μ A C =
      (let X : (Fin N × Fin N) ⊕ Fin N → Ω → ℝ :=
        Sum.elim (fun ij ω ↦ A ω ij.1 ij.2) (fun i ω ↦ C ω i)
      iIndepFun X μ ∧ (∀ idx, Measurable (X idx)) ∧
        (∀ idx, NullSingletonClass (μ.map (X idx)))) := rfl

/-- Unfolding equivalence for `IndependentAtomlessMatrixAndMask`. -/
theorem independentAtomlessMatrixAndMask_iff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} {A : Ω → Matrix (Fin N) (Fin N) ℝ} {C : Ω → EuclideanSpace ℝ (Fin N)} :
    IndependentAtomlessMatrixAndMask μ A C ↔
      iIndepFun (Sum.elim (fun ij : Fin N × Fin N ↦ fun ω ↦ A ω ij.1 ij.2)
          (fun i : Fin N ↦ fun ω ↦ C ω i)) μ ∧
        (∀ idx : (Fin N × Fin N) ⊕ Fin N,
          Measurable (Sum.elim (fun ij : Fin N × Fin N ↦ fun ω ↦ A ω ij.1 ij.2)
            (fun i : Fin N ↦ fun ω ↦ C ω i) idx)) ∧
        (∀ idx : (Fin N × Fin N) ⊕ Fin N,
          NullSingletonClass (μ.map (Sum.elim (fun ij : Fin N × Fin N ↦ fun ω ↦ A ω ij.1 ij.2)
            (fun i : Fin N ↦ fun ω ↦ C ω i) idx))) := Iff.rfl

/-- Non-vacuity witness for `IndependentAtomlessMatrixAndMask`: independent `[0, 1]`-uniform
entries satisfy `IndependentAtomlessMatrixAndMask` for every reservoir dimension `N`. -/
theorem exists_independentAtomlessMatrixAndMask (N : ℕ) :
    ∃ (μ : Measure (((Fin N × Fin N) ⊕ Fin N) → ℝ))
      (A : (((Fin N × Fin N) ⊕ Fin N) → ℝ) → Matrix (Fin N) (Fin N) ℝ)
      (C : (((Fin N × Fin N) ⊕ Fin N) → ℝ) → EuclideanSpace ℝ (Fin N)),
      IsProbabilityMeasure μ ∧ IndependentAtomlessMatrixAndMask μ A C := by
  let ν : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hν_prob : IsProbabilityMeasure ν := ⟨by simp [ν]⟩
  let μ : Measure (((Fin N × Fin N) ⊕ Fin N) → ℝ) := Measure.pi fun _ ↦ ν
  let A : (((Fin N × Fin N) ⊕ Fin N) → ℝ) → Matrix (Fin N) (Fin N) ℝ :=
    fun x i j ↦ x (Sum.inl (i, j))
  let C : (((Fin N × Fin N) ⊕ Fin N) → ℝ) → EuclideanSpace ℝ (Fin N) :=
    fun x ↦ WithLp.toLp 2 fun i ↦ x (Sum.inr i)
  have hX_eq : Sum.elim (fun ij : Fin N × Fin N ↦ fun x ↦ A x ij.1 ij.2)
      (fun i : Fin N ↦ fun x ↦ C x i) = fun idx x ↦ x idx := by
    ext idx x
    cases idx <;> rfl
  refine ⟨μ, A, C, inferInstance, ?_⟩
  rw [independentAtomlessMatrixAndMask_iff, hX_eq]
  refine ⟨iIndepFun_pi fun _ ↦ measurable_id.aemeasurable, fun idx ↦ measurable_pi_apply idx,
    fun idx ↦ ?_⟩
  have hmap : μ.map (fun x ↦ x idx) = ν :=
    (measurePreserving_eval (fun _ : (Fin N × Fin N) ⊕ Fin N ↦ ν) idx).map_eq
  rw [hmap]
  infer_instance

private def topPolyMulVecMatrix {R : Type*} [CommRing R] [Algebra ℂ R] {N m : ℕ} (hm : m ≤ N)
    (p : Fin m → Polynomial ℂ) (B : Matrix (Fin N) (Fin N) R) (v : Fin N → R) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j : Fin m ↦
    ((Polynomial.aeval B (p j)).mulVec v) ⟨i.1, lt_of_lt_of_le i.2 hm⟩

private theorem map_topPolyMulVecMatrix_det {R : Type*} [CommRing R] [Algebra ℂ R]
    {N m : ℕ} (hm : m ≤ N) (p : Fin m → Polynomial ℂ) (B : Matrix (Fin N) (Fin N) R)
    (v : Fin N → R) (φ : R →ₐ[ℂ] ℂ) :
    φ (topPolyMulVecMatrix hm p B v).det =
      (topPolyMulVecMatrix hm p (φ.mapMatrix B) (φ ∘ v)).det := by
  dsimp only [topPolyMulVecMatrix]
  rw [AlgHom.map_det]
  congr 1
  ext i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  have hmul := RingHom.map_mulVec φ.toRingHom (Polynomial.aeval B (p j)) v
    ⟨i.1, lt_of_lt_of_le i.2 hm⟩
  have hmul' : φ (((Polynomial.aeval B (p j)).mulVec v) ⟨i.1, lt_of_lt_of_le i.2 hm⟩) =
      (((Polynomial.aeval B (p j)).map φ.toRingHom).mulVec (φ.toRingHom ∘ v))
        ⟨i.1, lt_of_lt_of_le i.2 hm⟩ := hmul
  rw [hmul']
  have hB : (Polynomial.aeval B (p j)).map φ.toRingHom = Polynomial.aeval (φ.mapMatrix B) (p j) :=
    (Polynomial.aeval_algHom_apply φ.mapMatrix B (p j)).symm
  rw [hB]
  rfl

private def genericPolyMulVecDet {N m : ℕ} (hm : m ≤ N) (p : Fin m → Polynomial ℂ) :
    MvPolynomial ((Fin N × Fin N) ⊕ Fin N) ℂ :=
  (topPolyMulVecMatrix hm p
    (Matrix.of fun i j ↦ MvPolynomial.X (Sum.inl (i, j)))
    (fun i ↦ MvPolynomial.X (Sum.inr i))).det

private theorem eval_genericPolyMulVecDet {N m : ℕ} (hm : m ≤ N) (p : Fin m → Polynomial ℂ)
    (B : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ) :
    (genericPolyMulVecDet hm p).eval (Sum.elim (fun ij ↦ B ij.1 ij.2) v) =
      (topPolyMulVecMatrix hm p B v).det := by
  let x : (Fin N × Fin N) ⊕ Fin N → ℂ := Sum.elim (fun ij ↦ B ij.1 ij.2) v
  let φ : MvPolynomial ((Fin N × Fin N) ⊕ Fin N) ℂ →ₐ[ℂ] ℂ := MvPolynomial.aeval x
  have hev : (genericPolyMulVecDet hm p).eval x = φ (genericPolyMulVecDet hm p) := by
    rw [MvPolynomial.aeval_eq_eval]
  rw [hev, genericPolyMulVecDet, map_topPolyMulVecMatrix_det]
  have hB : φ.mapMatrix (Matrix.of fun i j : Fin N ↦ MvPolynomial.X (Sum.inl (i, j))) = B := by
    ext i j
    simp [φ, x]
  have hv : (φ ∘ fun i : Fin N ↦ MvPolynomial.X (Sum.inr i)) = v := by
    ext i
    simp [φ, x]
  rw [hB, hv]

private theorem linearIndependent_of_topPolyMulVecMatrix_det_ne_zero {N m : ℕ} (hm : m ≤ N)
    {p : Fin m → Polynomial ℂ} {B : Matrix (Fin N) (Fin N) ℂ} {v : Fin N → ℂ}
    (hdet : (topPolyMulVecMatrix hm p B v).det ≠ 0) :
    LinearIndependent ℂ (fun j : Fin m ↦ (Polynomial.aeval B (p j)).mulVec v) := by
  have hcols := Matrix.linearIndependent_cols_of_det_ne_zero hdet
  rw [Fintype.linearIndependent_iff] at hcols ⊢
  intro c hc
  refine hcols c ?_
  ext i
  have hi := congrFun hc ⟨i.1, lt_of_lt_of_le i.2 hm⟩
  simpa [topPolyMulVecMatrix, Matrix.col_apply] using hi

private theorem ae_eval_matrixMask_ne_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} {A : Ω → Matrix (Fin N) (Fin N) ℝ} {C : Ω → EuclideanSpace ℝ (Fin N)}
    (hAC : IndependentAtomlessMatrixAndMask μ A C)
    (P : MvPolynomial ((Fin N × Fin N) ⊕ Fin N) ℂ) (hP : P ≠ 0) :
    ∀ᵐ ω ∂μ, P.eval (Sum.elim (fun ij : Fin N × Fin N ↦ ((A ω).map Complex.ofRealHom) ij.1 ij.2)
      (fun i : Fin N ↦ ((C ω) i : ℂ))) ≠ 0 := by
  obtain ⟨hindep, hmeas, hatom⟩ := independentAtomlessMatrixAndMask_iff.mp hAC
  filter_upwards [hindep.ae_mvPolynomial_eval_ne_zero hmeas hatom P hP] with ω hω
  have heq : (fun idx : (Fin N × Fin N) ⊕ Fin N ↦
      ((Sum.elim (fun ij : Fin N × Fin N ↦ fun ω' ↦ A ω' ij.1 ij.2)
        (fun i : Fin N ↦ fun ω' ↦ C ω' i) idx ω : ℝ) : ℂ)) =
      Sum.elim (fun ij : Fin N × Fin N ↦ ((A ω).map Complex.ofRealHom) ij.1 ij.2)
        (fun i : Fin N ↦ ((C ω) i : ℂ)) := by
    ext idx
    cases idx <;> simp
  rwa [← heq]

private theorem ae_topPolyMulVecMatrix_det_ne_zero_of_witness {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {N m : ℕ} (hm : m ≤ N) {A : Ω → Matrix (Fin N) (Fin N) ℝ}
    {C : Ω → EuclideanSpace ℝ (Fin N)} (hAC : IndependentAtomlessMatrixAndMask μ A C)
    {p : Fin m → Polynomial ℂ} {A₀ : Matrix (Fin N) (Fin N) ℝ} {C₀ : Fin N → ℝ}
    (hwit : (topPolyMulVecMatrix hm p (A₀.map Complex.ofRealHom) (fun k ↦ (C₀ k : ℂ))).det ≠ 0) :
    ∀ᵐ ω ∂μ, (topPolyMulVecMatrix hm p ((A ω).map Complex.ofRealHom)
      (fun k ↦ ((C ω) k : ℂ))).det ≠ 0 := by
  have hP_ne : genericPolyMulVecDet hm p ≠ 0 := by
    intro h0
    apply hwit
    rw [← eval_genericPolyMulVecDet hm p (A₀.map Complex.ofRealHom) (fun k ↦ (C₀ k : ℂ)), h0]
    simp
  filter_upwards [ae_eval_matrixMask_ne_zero hAC (genericPolyMulVecDet hm p) hP_ne] with ω hω
  rwa [eval_genericPolyMulVecDet] at hω

private theorem aeval_diagonal_complex {N : ℕ} (g : Fin N → ℂ) (q : Polynomial ℂ) :
    Polynomial.aeval (Matrix.diagonal g) q =
      Matrix.diagonal (fun r ↦ Polynomial.aeval (g r) q) := by
  let diagAlg : (Fin N → ℂ) →ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ :=
    { toFun := Matrix.diagonal
      map_one' := Matrix.diagonal_one
      map_mul' := fun x y ↦ (Matrix.diagonal_mul_diagonal x y).symm
      map_zero' := Matrix.diagonal_zero
      map_add' := fun x y ↦ (Matrix.diagonal_add x y).symm
      commutes' := fun c ↦ by
        ext i j
        by_cases hij : i = j <;> simp [Matrix.diagonal, hij, Algebra.algebraMap_eq_smul_one] }
  change Polynomial.aeval (diagAlg g) q = _
  rw [Polynomial.aeval_algHom_apply]
  change Matrix.diagonal (Polynomial.aeval g q) = _
  congr 1
  ext r
  let ev_r : (Fin N → ℂ) →ₐ[ℂ] ℂ := Pi.evalAlgHom _ _ r
  change ev_r (Polynomial.aeval g q) = Polynomial.aeval (ev_r g) q
  exact (Polynomial.aeval_algHom_apply ev_r g q).symm

private theorem coeffMatrix_det_ne_zero {n : ℕ} {p : Fin n → Polynomial ℂ}
    (hp_li : LinearIndependent ℂ p) (hdeg : ∀ j, (p j).natDegree < n) :
    (Matrix.of fun k j : Fin n ↦ (p j).coeff k.1).det ≠ 0 := by
  intro hdet
  obtain ⟨c, hc_ne, hc_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hc_ne
  ext j
  refine Fintype.linearIndependent_iff.mp hp_li c ?_ j
  ext m
  rw [← Polynomial.lcoeff_apply, map_sum, Polynomial.coeff_zero]
  by_cases hm : m < n
  · have hrow := congrFun hc_zero ⟨m, hm⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hrow
    simpa [map_smul, Polynomial.lcoeff_apply, smul_eq_mul, mul_comm] using hrow
  · refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [map_smul, Polynomial.lcoeff_apply, smul_eq_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le (hdeg r) (le_of_not_gt hm)),
      mul_zero]

private theorem topPolyMulVecMatrix_diagonal_ones_det_ne_zero {N n : ℕ} (hn : n ≤ N)
    {p : Fin n → Polynomial ℂ} (hp_li : LinearIndependent ℂ p)
    (hdeg : ∀ j, (p j).natDegree < n) {d : Fin N → ℝ}
    (hd_inj : Function.Injective (fun i : Fin n ↦ d ⟨i.1, lt_of_lt_of_le i.2 hn⟩)) :
    (topPolyMulVecMatrix hn p ((Matrix.diagonal d).map Complex.ofRealHom)
      (fun _ ↦ (1 : ℂ))).det ≠ 0 := by
  let v : Fin n → ℂ := fun i ↦ ((d ⟨i.1, lt_of_lt_of_le i.2 hn⟩ : ℝ) : ℂ)
  let Γ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun k j : Fin n ↦ (p j).coeff k.1
  have hdiag : (Matrix.diagonal d).map Complex.ofRealHom =
      Matrix.diagonal (fun r : Fin N ↦ (d r : ℂ)) := by
    ext a b
    by_cases hab : a = b <;> simp [Matrix.diagonal, hab]
  have hmat : topPolyMulVecMatrix hn p ((Matrix.diagonal d).map Complex.ofRealHom)
      (fun _ ↦ (1 : ℂ)) = Matrix.vandermonde v * Γ := by
    ext i j
    simp only [topPolyMulVecMatrix, Matrix.of_apply, hdiag, aeval_diagonal_complex,
      Matrix.mulVec_diagonal, mul_one, Matrix.mul_apply, Matrix.vandermonde_apply, Γ]
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow' (p j) (hdeg j)]
    rw [map_sum, Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_range.mp hk, ↓reduceDIte, map_mul, map_pow, Polynomial.aeval_C,
      Polynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
    exact mul_comm _ _
  rw [hmat, Matrix.det_mul]
  have hv_inj : Function.Injective v := fun i₁ i₂ h ↦ hd_inj (Complex.ofReal_injective h)
  exact mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj)
    (coeffMatrix_det_ne_zero hp_li hdeg)

/-- **Lemma 6.3 (`RC21.tex:1067-1074`, `polynomial_lemma`).**
Let `n ≤ N` and let `p : Fin n → Polynomial ℂ` be `n` linearly independent complex polynomials of
degree strictly less than `n`. If `(A, C)` has mutually independent atomless real entries
(`IndependentAtomlessMatrixAndMask μ A C`), then almost surely the `n` vectors
`p_j(A(ω)) C(ω)` in `Fin N → ℂ` are linearly independent over `ℂ`. -/
theorem ae_linearIndependent_poly_eval_mulVec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N n : ℕ} (hn : n ≤ N) {A : Ω → Matrix (Fin N) (Fin N) ℝ}
    {C : Ω → EuclideanSpace ℝ (Fin N)} (hAC : IndependentAtomlessMatrixAndMask μ A C)
    {p : Fin n → Polynomial ℂ} (hp_li : LinearIndependent ℂ p)
    (hdeg : ∀ j, (p j).natDegree < n) :
    ∀ᵐ ω ∂μ, LinearIndependent ℂ (fun j : Fin n ↦
      (Polynomial.aeval ((A ω).map Complex.ofRealHom) (p j)).mulVec
        (fun i ↦ ((C ω) i : ℂ))) := by
  let d₀ : Fin N → ℝ := fun r ↦ (r.1 : ℝ)
  have hd_inj : Function.Injective (fun i : Fin n ↦ d₀ ⟨i.1, lt_of_lt_of_le i.2 hn⟩) :=
    fun _ _ h ↦ Fin.ext (Nat.cast_injective h)
  have hwit := topPolyMulVecMatrix_diagonal_ones_det_ne_zero hn hp_li hdeg hd_inj
  filter_upwards [ae_topPolyMulVecMatrix_det_ne_zero_of_witness hn hAC hwit] with ω hω
  exact linearIndependent_of_topPolyMulVecMatrix_det_ne_zero hn hω

end PolynomialMatrixLemma

/-! ### 3. Proposition 4.2: Random Matrix Reachability and Resolvent Linear Independence -/

section RandomMatrixProposition

/-- **Proposition 4.2(i) (`RC21.tex:789`, `random_matrix_lemma`).**
If `(A, C)` has mutually independent atomless real entries, then the Krylov vectors
`C(ω), A(ω) C(ω), …, A(ω)^{N-1} C(ω)` in `EuclideanSpace ℝ (Fin N)` are linearly independent over
`ℝ` almost surely. -/
theorem ae_linearIndependent_krylov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {N : ℕ}
    {A : Ω → Matrix (Fin N) (Fin N) ℝ} {C : Ω → EuclideanSpace ℝ (Fin N)}
    (hAC : IndependentAtomlessMatrixAndMask μ A C) :
    ∀ᵐ ω ∂μ, LinearIndependent ℝ (fun j : Fin N ↦ (matrixCLM (A ω) ^ (j : ℕ)) (C ω)) := by
  let p : Fin N → Polynomial ℂ := fun j ↦ Polynomial.X ^ (j : ℕ)
  have hp_li : LinearIndependent ℂ p := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have hcoeff := congrArg (Polynomial.lcoeff ℂ k.1) hc
    simpa [p, map_sum, map_smul, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, Fin.val_inj]
      using hcoeff
  have hdeg : ∀ j : Fin N, (p j).natDegree < N := fun j ↦ by simp [p]
  filter_upwards [ae_linearIndependent_poly_eval_mulVec le_rfl hAC hp_li hdeg] with ω hω
  rw [Fintype.linearIndependent_iff] at hω ⊢
  intro c hc
  have hc_complex : ∑ j : Fin N, (c j : ℂ) •
      (Polynomial.aeval ((A ω).map Complex.ofRealHom) (p j)).mulVec
        (fun i ↦ ((C ω) i : ℂ)) = 0 := by
    ext i
    rw [Pi.zero_apply]
    have hi : (∑ j : Fin N, c j • (matrixCLM (A ω) ^ (j : ℕ)) (C ω)).ofLp i = 0 := by
      rw [hc]; rfl
    have hcast : (((∑ j : Fin N, c j • (matrixCLM (A ω) ^ (j : ℕ)) (C ω)).ofLp i : ℝ) : ℂ) = 0 :=
      by rw [hi, Complex.ofReal_zero]
    rw [← hcast, WithLp.ofLp_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul, p, map_pow,
      Polynomial.aeval_X, ← matrixCLM_pow, matrixCLM_apply, Matrix.mulVec, dotProduct,
      ← Matrix.map_pow, Matrix.map_apply, Complex.ofRealHom_eq_coe]
    push_cast
    rfl
  exact fun j ↦ Complex.ofReal_eq_zero.mp (hω (fun r ↦ (c r : ℂ)) hc_complex j)

private theorem ae_isUnit_one_sub_smul_pow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} {A : Ω → Matrix (Fin N) (Fin N) ℝ} {C : Ω → EuclideanSpace ℝ (Fin N)}
    (hAC : IndependentAtomlessMatrixAndMask μ A C) (lam : ℂ) {n : ℕ} (hn : 0 < n) :
    ∀ᵐ ω ∂μ, IsUnit (1 - lam • (A ω).map Complex.ofRealHom ^ n) := by
  let M_gen : Matrix (Fin N) (Fin N) (MvPolynomial ((Fin N × Fin N) ⊕ Fin N) ℂ) :=
    Matrix.of fun i j ↦ MvPolynomial.X (Sum.inl (i, j))
  let P : MvPolynomial ((Fin N × Fin N) ⊕ Fin N) ℂ :=
    (1 - algebraMap ℂ (Matrix (Fin N) (Fin N) (MvPolynomial ((Fin N × Fin N) ⊕ Fin N) ℂ)) lam *
      M_gen ^ n).det
  have heval : ∀ (B : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ),
      P.eval (Sum.elim (fun ij ↦ B ij.1 ij.2) v) = (1 - lam • B ^ n).det := by
    intro B v
    let φ : MvPolynomial ((Fin N × Fin N) ⊕ Fin N) ℂ →ₐ[ℂ] ℂ :=
      MvPolynomial.aeval (Sum.elim (fun ij ↦ B ij.1 ij.2) v)
    have h1 : P.eval (Sum.elim (fun ij ↦ B ij.1 ij.2) v) = φ P := by rw [MvPolynomial.aeval_eq_eval]
    rw [h1]
    dsimp only [P]
    rw [AlgHom.map_det]
    congr 1
    have hM : φ.mapMatrix M_gen = B := by ext i j; simp [φ, M_gen]
    rw [map_sub, map_one, map_mul, AlgHom.commutes, map_pow, hM, Algebra.algebraMap_eq_smul_one,
      smul_one_mul]
  have hP_ne : P ≠ 0 := by
    intro h0
    have hzero := heval 0 0
    simp only [h0, map_zero, zero_pow hn.ne', smul_zero, sub_zero, Matrix.det_one] at hzero
    exact zero_ne_one hzero
  filter_upwards [ae_eval_matrixMask_ne_zero hAC P hP_ne] with ω hω
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rwa [heval ((A ω).map Complex.ofRealHom) _] at hω

private theorem ae_isUnit_one_sub_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} {A : Ω → Matrix (Fin N) (Fin N) ℝ} {C : Ω → EuclideanSpace ℝ (Fin N)}
    (hAC : IndependentAtomlessMatrixAndMask μ A C) :
    ∀ᵐ ω ∂μ, IsUnit (1 - A ω) := by
  filter_upwards [ae_isUnit_one_sub_smul_pow hAC 1 Nat.one_pos] with ω hω
  rw [one_smul, pow_one, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hω
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  apply hω
  have hmap : (1 : Matrix (Fin N) (Fin N) ℂ) - (A ω).map Complex.ofRealHom =
      Complex.ofRealHom.mapMatrix (1 - A ω) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [hmap, ← RingHom.map_det, hdet, map_zero]

/-- **Almost-sure spectrum avoidance (`RC21.tex:790, 806`).**
For any `z : ℂ`, if `(A, C)` has mutually independent atomless real entries, then almost surely
`z ∉ spectrum ℂ ((A ω).map Complex.ofRealHom)`. -/
theorem ae_notMem_spectrum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} {A : Ω → Matrix (Fin N) (Fin N) ℝ} {C : Ω → EuclideanSpace ℝ (Fin N)}
    (hAC : IndependentAtomlessMatrixAndMask μ A C) (z : ℂ) :
    ∀ᵐ ω ∂μ, z ∉ spectrum ℂ ((A ω).map Complex.ofRealHom) := by
  let M_gen : Matrix (Fin N) (Fin N) (MvPolynomial ((Fin N × Fin N) ⊕ Fin N) ℂ) :=
    Matrix.of fun i j ↦ MvPolynomial.X (Sum.inl (i, j))
  let P : MvPolynomial ((Fin N × Fin N) ⊕ Fin N) ℂ :=
    (algebraMap ℂ
      (Matrix (Fin N) (Fin N) (MvPolynomial ((Fin N × Fin N) ⊕ Fin N) ℂ)) z - M_gen).det
  have heval : ∀ (B : Matrix (Fin N) (Fin N) ℂ) (v : Fin N → ℂ),
      P.eval (Sum.elim (fun ij ↦ B ij.1 ij.2) v) =
        (algebraMap ℂ (Matrix (Fin N) (Fin N) ℂ) z - B).det := by
    intro B v
    let φ : MvPolynomial ((Fin N × Fin N) ⊕ Fin N) ℂ →ₐ[ℂ] ℂ :=
      MvPolynomial.aeval (Sum.elim (fun ij ↦ B ij.1 ij.2) v)
    have h1 : P.eval (Sum.elim (fun ij ↦ B ij.1 ij.2) v) = φ P := by
      rw [MvPolynomial.aeval_eq_eval]
    rw [h1]
    dsimp only [P]
    rw [AlgHom.map_det]
    congr 1
    have hM : φ.mapMatrix M_gen = B := by ext i j; simp [φ, M_gen]
    rw [map_sub, AlgHom.commutes, hM]
  have hP_ne : P ≠ 0 := by
    intro h0
    by_cases hz : z = 0
    · have hzero := heval (-1) 0
      rw [h0, map_zero, hz, map_zero, zero_sub, neg_neg, Matrix.det_one] at hzero
      exact zero_ne_one hzero
    · have hzero := heval 0 0
      rw [h0, map_zero, sub_zero, Algebra.algebraMap_eq_smul_one, Matrix.det_smul,
        Matrix.det_one, mul_one, Fintype.card_fin] at hzero
      exact pow_ne_zero N hz hzero.symm
  filter_upwards [ae_eval_matrixMask_ne_zero hAC P hP_ne] with ω hω
  rw [spectrum.notMem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rwa [heval ((A ω).map Complex.ofRealHom) _] at hω

private def lagrangeResolventBase {m : ℕ} (lam : Fin m → ℂ) (j : Fin m) : Polynomial ℂ :=
  ∏ i ∈ Finset.univ.erase j, (1 - Polynomial.C (lam i) * Polynomial.X)

private theorem linearIndependent_lagrangeResolventBase {m : ℕ} {lam : Fin m → ℂ}
    (hlam : Function.Injective lam) :
    LinearIndependent ℂ (lagrangeResolventBase lam) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hc_ne_zero : ∀ k : Fin m, lam k ≠ 0 → c k = 0 := by
    intro k hk0
    have hev := congrArg (Polynomial.aeval (lam k)⁻¹) hc
    rw [map_sum, map_zero, Finset.sum_eq_single k] at hev
    · rw [map_smul, smul_eq_mul] at hev
      have hprod_ne : Polynomial.aeval (lam k)⁻¹ (lagrangeResolventBase lam k) ≠ 0 := by
        simp only [lagrangeResolventBase, map_prod, map_sub, map_one, map_mul,
          Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
        rw [Finset.prod_ne_zero_iff]
        intro r hr hsub
        have hmul : lam r * (lam k)⁻¹ = 1 := (sub_eq_zero.mp hsub).symm
        exact Finset.ne_of_mem_erase hr (hlam ((mul_inv_eq_one₀ hk0).mp hmul))
      exact (mul_eq_zero.mp hev).resolve_right hprod_ne
    · intro j _ hjk
      have hk_mem : k ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩
      rw [map_smul, smul_eq_mul]
      suffices hzero : Polynomial.aeval (lam k)⁻¹ (lagrangeResolventBase lam j) = 0 by
        rw [hzero, mul_zero]
      simp only [lagrangeResolventBase, map_prod, map_sub, map_one, map_mul,
        Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
      exact Finset.prod_eq_zero hk_mem (by simp [hk0])
    · exact fun hk_abs ↦ absurd (Finset.mem_univ k) hk_abs
  intro k
  by_cases hk0 : lam k ≠ 0
  · exact hc_ne_zero k hk0
  · rw [not_not] at hk0
    have hsingle : ∑ j : Fin m, c j • lagrangeResolventBase lam j =
        c k • lagrangeResolventBase lam k :=
      Finset.sum_eq_single k
        (fun j _ hjk ↦ by
          rw [hc_ne_zero j (fun hj ↦ hjk (hlam (hj.trans hk0.symm))), zero_smul])
        (fun hk_abs ↦ absurd (Finset.mem_univ k) hk_abs)
    rw [hsingle] at hc
    simpa [lagrangeResolventBase, map_prod] using congrArg (Polynomial.aeval (0 : ℂ)) hc

private theorem natDegree_lagrangeResolventBase_lt {m : ℕ} (lam : Fin m → ℂ) (j : Fin m) :
    (lagrangeResolventBase lam j).natDegree < m := by
  dsimp only [lagrangeResolventBase]
  calc (∏ i ∈ Finset.univ.erase j, (1 - Polynomial.C (lam i) * Polynomial.X)).natDegree
      ≤ ∑ i ∈ Finset.univ.erase j, (1 - Polynomial.C (lam i) * Polynomial.X).natDegree :=
        Polynomial.natDegree_prod_le (Finset.univ.erase j) _
    _ ≤ ∑ _i ∈ Finset.univ.erase j, (1 : ℕ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        refine (Polynomial.natDegree_sub_le _ _).trans ?_
        simp only [Polynomial.natDegree_one, zero_max]
        exact Polynomial.natDegree_mul_le.trans (by simp [Polynomial.natDegree_C])
    _ = (Finset.univ.erase j).card := by simp
    _ = m - 1 := by simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
    _ < m := Nat.sub_lt (Fin.pos j) Nat.one_pos

private def clearedResolventPoly {m : ℕ} (lam : Fin m → ℂ) (n₁ n₂ : ℕ) (j : Fin m) :
    Polynomial ℂ :=
  (∏ i ∈ Finset.univ.erase j, (1 - Polynomial.C (lam i) * Polynomial.X ^ n₁)) *
    (∑ k ∈ Finset.range n₂, Polynomial.X ^ k)

private theorem topPolyMulVecMatrix_clearedResolventPoly_det_ne_zero {N m n₁ n₂ : ℕ}
    (hm : m ≤ N) (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) {lam : Fin m → ℂ}
    (hlam : Function.Injective lam) :
    (topPolyMulVecMatrix hm (clearedResolventPoly lam n₁ n₂)
      ((Matrix.diagonal (fun i : Fin N ↦ (i.1 : ℝ) + 1)).map Complex.ofRealHom)
      (fun _ ↦ (1 : ℂ))).det ≠ 0 := by
  let d : Fin N → ℝ := fun i ↦ (i.1 : ℝ) + 1
  let Φ : Fin m → ℂ := fun i ↦
    ∑ k ∈ Finset.range n₂, ((d ⟨i.1, lt_of_lt_of_le i.2 hm⟩ : ℝ) : ℂ) ^ k
  let d_pow : Fin N → ℝ := fun r ↦ (d r) ^ n₁
  have hΦ_ne : ∀ i : Fin m, Φ i ≠ 0 := fun i ↦ by
    have hreal_pos : (0 : ℝ) < ∑ k ∈ Finset.range n₂, (d ⟨i.1, lt_of_lt_of_le i.2 hm⟩) ^ k := by
      have hle := Finset.single_le_sum
        (fun k _ ↦ by dsimp [d]; positivity :
          ∀ k ∈ Finset.range n₂, 0 ≤ (d ⟨i.1, lt_of_lt_of_le i.2 hm⟩) ^ k)
        (Finset.mem_range.mpr hn₂)
      linarith [pow_zero (d ⟨i.1, lt_of_lt_of_le i.2 hm⟩)]
    have hcast : Φ i = ((∑ k ∈ Finset.range n₂,
        (d ⟨i.1, lt_of_lt_of_le i.2 hm⟩) ^ k : ℝ) : ℂ) := by simp [Φ]
    rw [hcast]
    exact Complex.ofReal_ne_zero.mpr hreal_pos.ne'
  have hb_inj : Function.Injective (fun i : Fin m ↦ d_pow ⟨i.1, lt_of_lt_of_le i.2 hm⟩) := by
    intro i₁ i₂ h
    dsimp only [d_pow, d] at h
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hlt_r : ((i₁.1 : ℝ) + 1) < (i₂.1 : ℝ) + 1 := by
        exact_mod_cast Nat.add_lt_add_right hlt 1
      exact (pow_lt_pow_left₀ hlt_r (by positivity) hn₁.ne').ne h
    · have hgt_r : ((i₂.1 : ℝ) + 1) < (i₁.1 : ℝ) + 1 := by
        exact_mod_cast Nat.add_lt_add_right hgt 1
      exact (pow_lt_pow_left₀ hgt_r (by positivity) hn₁.ne').ne' h
  have hbase_det := topPolyMulVecMatrix_diagonal_ones_det_ne_zero hm
    (linearIndependent_lagrangeResolventBase hlam) (natDegree_lagrangeResolventBase_lt lam) hb_inj
  have hdiag : ∀ f : Fin N → ℝ, (Matrix.diagonal f).map Complex.ofRealHom =
      Matrix.diagonal (fun r : Fin N ↦ (f r : ℂ)) := fun f ↦ by
    ext r s; by_cases hrs : r = s <;> simp [Matrix.diagonal, hrs]
  have hmat : topPolyMulVecMatrix hm (clearedResolventPoly lam n₁ n₂)
      ((Matrix.diagonal d).map Complex.ofRealHom) (fun _ ↦ (1 : ℂ)) =
      Matrix.diagonal Φ * topPolyMulVecMatrix hm (lagrangeResolventBase lam)
        ((Matrix.diagonal d_pow).map Complex.ofRealHom) (fun _ ↦ (1 : ℂ)) := by
    ext i j
    simp only [topPolyMulVecMatrix, Matrix.of_apply, Matrix.diagonal_mul, hdiag,
      aeval_diagonal_complex, Matrix.mulVec_diagonal, mul_one]
    have hev_eq : ∀ z : ℂ, Polynomial.aeval z (clearedResolventPoly lam n₁ n₂ j) =
        (∑ k ∈ Finset.range n₂, z ^ k) *
          Polynomial.aeval (z ^ n₁) (lagrangeResolventBase lam j) := fun z ↦ by
      dsimp only [clearedResolventPoly, lagrangeResolventBase]
      simp only [map_mul, map_prod, map_sum, map_sub, map_one, map_pow,
        Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply]
      exact mul_comm _ _
    rw [hev_eq]
    simp [Φ, d_pow]
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ hΦ_ne i) hbase_det

private theorem one_sub_mul_geom_sum_matrix {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ) (n : ℕ) :
    (1 - B) * (∑ k ∈ Finset.range n, B ^ k) = 1 - B ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ', sub_add_sub_cancel]

private theorem linearIndependent_resolvent_of_cleared {N m n₁ n₂ : ℕ}
    {lam : Fin m → ℂ} {B : Matrix (Fin N) (Fin N) ℂ} {v : Fin N → ℂ}
    (hu1 : IsUnit (1 - B)) (hul : ∀ j : Fin m, IsUnit (1 - lam j • B ^ n₁))
    (hli : LinearIndependent ℂ (fun j : Fin m ↦
      (Polynomial.aeval B (clearedResolventPoly lam n₁ n₂ j)).mulVec v)) :
    LinearIndependent ℂ (fun j : Fin m ↦
      (1 - lam j • B ^ n₁)⁻¹.mulVec ((1 - B)⁻¹.mulVec ((1 - B ^ n₂).mulVec v))) := by
  let q_fac : Fin m → Polynomial ℂ := fun i ↦ 1 - Polynomial.C (lam i) * Polynomial.X ^ n₁
  let P_all : Matrix (Fin N) (Fin N) ℂ := Polynomial.aeval B (∏ i : Fin m, q_fac i)
  have hgeom_inv : (1 - B)⁻¹ * (1 - B ^ n₂) = ∑ k ∈ Finset.range n₂, B ^ k := by
    have hdet1 : IsUnit (1 - B).det := (Matrix.isUnit_iff_isUnit_det _).mp hu1
    rw [← one_sub_mul_geom_sum_matrix B n₂, ← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hdet1, Matrix.one_mul]
  have hmul_eq : ∀ j : Fin m,
      P_all.mulVec ((1 - lam j • B ^ n₁)⁻¹.mulVec ((1 - B)⁻¹.mulVec ((1 - B ^ n₂).mulVec v))) =
        (Polynomial.aeval B (clearedResolventPoly lam n₁ n₂ j)).mulVec v := fun j ↦ by
    have hP_split : P_all =
        Polynomial.aeval B (∏ i ∈ Finset.univ.erase j, q_fac i) * (1 - lam j • B ^ n₁) := by
      dsimp only [P_all]
      rw [← Finset.mul_prod_erase Finset.univ q_fac (Finset.mem_univ j), mul_comm (q_fac j),
        map_mul]
      congr 1
      simp [q_fac, Algebra.algebraMap_eq_smul_one]
    have hdet_j : IsUnit (1 - lam j • B ^ n₁).det := (Matrix.isUnit_iff_isUnit_det _).mp (hul j)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    congr 1
    rw [hP_split,
      Matrix.mul_assoc (Polynomial.aeval B (∏ i ∈ Finset.univ.erase j, q_fac i))
        (1 - lam j • B ^ n₁) (1 - lam j • B ^ n₁)⁻¹,
      Matrix.mul_nonsing_inv _ hdet_j, Matrix.mul_one, Matrix.mul_assoc, hgeom_inv]
    simp [clearedResolventPoly, q_fac, map_mul, map_sum, map_pow]
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc
  refine hli c ?_
  have hlin := congrArg P_all.mulVecLin hc
  simpa only [map_sum, map_smul, map_zero, Matrix.mulVecLin_apply, hmul_eq] using hlin

/-- **Proposition 4.2(ii) (`RC21.tex:790-795`, `random_matrix_lemma`).**
Given `m ≤ N` and `m` distinct complex numbers `lam : Fin m → ℂ`, if `(A, C)` has mutually
independent atomless real entries, then almost surely `1 - A(ω)` is invertible,
`1, lam_j ∉ spectrum ℂ ((A ω).map Complex.ofRealHom)` (`j : Fin m`),
`1 - lam j • (A ω).map Complex.ofRealHom` (`j : Fin m`) are invertible matrices, and the `m`
vectors `(1 - lam_j A(ω))⁻¹ (1 - A(ω))⁻¹ (1 - A(ω)^N) C(ω)` are linearly independent over `ℂ`. -/
theorem ae_isUnit_and_linearIndependent_resolvent {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N m : ℕ} (hm : m ≤ N) {lam : Fin m → ℂ} (hlam : Function.Injective lam)
    {A : Ω → Matrix (Fin N) (Fin N) ℝ} {C : Ω → EuclideanSpace ℝ (Fin N)}
    (hAC : IndependentAtomlessMatrixAndMask μ A C) :
    ∀ᵐ ω ∂μ, IsUnit (1 - A ω) ∧
      (1 : ℂ) ∉ spectrum ℂ ((A ω).map Complex.ofRealHom) ∧
      (∀ j : Fin m, lam j ∉ spectrum ℂ ((A ω).map Complex.ofRealHom)) ∧
      (∀ j : Fin m, IsUnit (1 - lam j • (A ω).map Complex.ofRealHom)) ∧
      LinearIndependent ℂ (fun j : Fin m ↦
        (1 - lam j • (A ω).map Complex.ofRealHom)⁻¹.mulVec
          ((1 - (A ω).map Complex.ofRealHom)⁻¹.mulVec
            ((1 - (A ω).map Complex.ofRealHom ^ N).mulVec (fun i ↦ ((C ω) i : ℂ))))) := by
  have hae_u1 : ∀ᵐ ω ∂μ, IsUnit (1 - A ω) := ae_isUnit_one_sub_real hAC
  have hae_sp1 : ∀ᵐ ω ∂μ, (1 : ℂ) ∉ spectrum ℂ ((A ω).map Complex.ofRealHom) :=
    ae_notMem_spectrum hAC 1
  have hae_spl : ∀ᵐ ω ∂μ, ∀ j : Fin m, lam j ∉ spectrum ℂ ((A ω).map Complex.ofRealHom) := by
    rw [ae_all_iff]
    exact fun j ↦ ae_notMem_spectrum hAC (lam j)
  have hae_ul : ∀ᵐ ω ∂μ, ∀ j : Fin m, IsUnit (1 - lam j • (A ω).map Complex.ofRealHom) := by
    rw [ae_all_iff]
    exact fun j ↦ by simpa only [pow_one] using ae_isUnit_one_sub_smul_pow hAC (lam j) Nat.one_pos
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · filter_upwards [hae_u1, hae_sp1, hae_spl, hae_ul] with ω hu1 hsp1 hspl hul
    exact ⟨hu1, hsp1, hspl, hul, linearIndependent_empty_type⟩
  · have hwit := topPolyMulVecMatrix_clearedResolventPoly_det_ne_zero hm Nat.one_pos
      (lt_of_lt_of_le hm_pos hm) hlam
    filter_upwards [hae_u1, hae_sp1, hae_spl, hae_ul,
      ae_topPolyMulVecMatrix_det_ne_zero_of_witness hm hAC hwit]
      with ω hu1 hsp1 hspl hul hdet
    have hu1_c : IsUnit (1 - (A ω).map Complex.ofRealHom) := by
      have hmap : (1 : Matrix (Fin N) (Fin N) ℂ) - (A ω).map Complex.ofRealHom =
          (1 - A ω).map Complex.ofRealHom := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      exact hmap ▸ hu1.map (RingHom.mapMatrix Complex.ofRealHom)
    have hul' : ∀ j : Fin m, IsUnit (1 - lam j • (A ω).map Complex.ofRealHom ^ 1) := by
      simpa only [pow_one] using hul
    have hli := linearIndependent_resolvent_of_cleared hu1_c hul'
      (linearIndependent_of_topPolyMulVecMatrix_det_ne_zero hm hdet)
    have hli' : LinearIndependent ℂ (fun j : Fin m ↦
        (1 - lam j • (A ω).map Complex.ofRealHom)⁻¹.mulVec
          ((1 - (A ω).map Complex.ofRealHom)⁻¹.mulVec
            ((1 - (A ω).map Complex.ofRealHom ^ N).mulVec (fun i ↦ ((C ω) i : ℂ))))) := by
      simpa only [pow_one] using hli
    exact ⟨hu1, hsp1, hspl, hul, hli'⟩

/-- **Counterexample to inferring resolvent invertibility from `lam ∉ spectrum ℂ A`
(`RC21.tex:806-807`).**
For `A = !![(1 / 2 : ℝ)]` (`N = 1`) and `lam = 2`, both `1` and `lam` avoid
`spectrum ℂ (A.map Complex.ofRealHom)`, yet `1 - lam • A.map Complex.ofRealHom = 0` fails to be
a unit. Thus `IsUnit (1 - lam_j • Aℂ)` in Proposition 4.2(ii) relies on `lam_j⁻¹ ∉ spectrum ℂ Aℂ`
(proved in `ae_isUnit_and_linearIndependent_resolvent` via `ae_isUnit_one_sub_smul_pow`) rather than
`lam_j ∉ spectrum ℂ Aℂ` alone. -/
theorem not_isUnit_one_sub_smul_of_notMem_spectrum :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (lam : ℂ),
      (1 : ℂ) ∉ spectrum ℂ (A.map Complex.ofRealHom) ∧
        lam ∉ spectrum ℂ (A.map Complex.ofRealHom) ∧
        ¬ IsUnit (1 - lam • A.map Complex.ofRealHom) := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := !![(1 / 2 : ℝ)]
  let lam : ℂ := 2
  refine ⟨A, lam, ?_, ?_, ?_⟩
  · rw [spectrum.notMem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_one,
      Matrix.sub_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.map_apply, Complex.ofRealHom_eq_coe, smul_eq_mul, mul_one]
    change (1 : ℂ) - ((1 / 2 : ℝ) : ℂ) ≠ 0
    push_cast
    norm_num
  · rw [spectrum.notMem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_one,
      Matrix.sub_apply, Algebra.algebraMap_eq_smul_one, Matrix.smul_apply, Matrix.one_apply_eq,
      Matrix.map_apply, Complex.ofRealHom_eq_coe, smul_eq_mul, mul_one]
    change (2 : ℂ) - ((1 / 2 : ℝ) : ℂ) ≠ 0
    push_cast
    norm_num
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_one, not_not,
      Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply, Matrix.map_apply,
      Complex.ofRealHom_eq_coe, smul_eq_mul]
    change (1 : ℂ) - 2 * ((1 / 2 : ℝ) : ℂ) = 0
    push_cast
    norm_num

end RandomMatrixProposition

/-! ### 4. Rescaled Periodic Resolvents and Readout Learnability -/

section RescalingAndLearnability

private def scalePolyMulVecDet {N m : ℕ} (hm : m ≤ N) (p : Fin m → Polynomial ℂ)
    (B : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) : Polynomial ℂ :=
  (topPolyMulVecMatrix hm p
    (Matrix.of fun i j ↦ Polynomial.C (B i j : ℂ) * Polynomial.X)
    (fun i ↦ Polynomial.C (v i : ℂ))).det

private theorem eval_scalePolyMulVecDet {N m : ℕ} (hm : m ≤ N) (p : Fin m → Polynomial ℂ)
    (B : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) (z : ℂ) :
    (scalePolyMulVecDet hm p B v).eval z =
      (topPolyMulVecMatrix hm p (z • B.map Complex.ofRealHom) (fun k ↦ (v k : ℂ))).det := by
  let φ : Polynomial ℂ →ₐ[ℂ] ℂ := Polynomial.aeval z
  have hev : (scalePolyMulVecDet hm p B v).eval z = φ (scalePolyMulVecDet hm p B v) := by simp [φ]
  rw [hev, scalePolyMulVecDet, map_topPolyMulVecMatrix_det]
  have hB : φ.mapMatrix (Matrix.of fun a b : Fin N ↦
      Polynomial.C (B a b : ℂ) * Polynomial.X) = z • B.map Complex.ofRealHom := by
    ext a b
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, φ, map_mul,
      Polynomial.aeval_C, Polynomial.aeval_X, Algebra.algebraMap_self, RingHom.id_apply,
      Matrix.smul_apply, Complex.ofRealHom_eq_coe, smul_eq_mul]
    exact mul_comm _ _
  have hv : (φ ∘ fun k : Fin N ↦ (Polynomial.C (v k : ℂ) : Polynomial ℂ)) =
      fun k : Fin N ↦ (v k : ℂ) := by ext k; simp [φ]
  rw [hB, hv]

/-- Rescaling preserves `ℝ`-linear independence of the Krylov vectors `(matrixCLM A ^ j) C`
whenever `α ≠ 0`. -/
theorem linearIndependent_krylov_smul {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ}
    {C : EuclideanSpace ℝ (Fin N)}
    (hli : LinearIndependent ℝ (fun j : Fin N ↦ (matrixCLM A ^ (j : ℕ)) C))
    {α : ℝ} (hα : α ≠ 0) :
    LinearIndependent ℝ (fun j : Fin N ↦ (matrixCLM (α • A) ^ (j : ℕ)) C) := by
  rw [Fintype.linearIndependent_iff] at hli ⊢
  intro c hc j
  have hsum : ∑ r : Fin N, (c r * α ^ (r : ℕ)) • (matrixCLM A ^ (r : ℕ)) C = 0 := by
    have hpow : ∀ r : ℕ, (matrixCLM (α • A) ^ r) C = α ^ r • (matrixCLM A ^ r) C := fun r ↦ by
      rw [← matrixCLM_pow, smul_pow, matrixCLM_smul, matrixCLM_pow]
      rfl
    simpa only [hpow, mul_smul] using hc
  exact (mul_eq_zero.mp (hli _ hsum j)).resolve_right (pow_ne_zero _ hα)

private theorem spectralRadius_smul_pow_lt_one_of_opNorm_lt {N : ℕ}
    (B : Matrix (Fin N) (Fin N) ℝ) {α : ℝ} (hα : 0 < α) {lam : ℂ} {n : ℕ} (hn : 0 < n)
    (hbd : (‖lam‖ + 1) * (α * ‖matrixCLM B‖) < 1) :
    spectralRadius ℂ (lam • ((α • B).map Complex.ofRealHom) ^ n) < 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : Subsingleton (Matrix (Fin 0) (Fin 0) ℂ) := inferInstance
    simp [spectralRadius]
  · let Aℂ := (α • B).map Complex.ofRealHom
    let Tℂ := Matrix.toEuclideanCLM (𝕜 := ℂ) (lam • Aℂ ^ n)
    have hsp : spectrum ℂ Tℂ = spectrum ℂ (lam • Aℂ ^ n) :=
      AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (n := Fin N) (𝕜 := ℂ)).toAlgEquiv _
    have hrad_eq : spectralRadius ℂ (lam • Aℂ ^ n) = ENNReal.ofReal (gelfandRadius Tℂ) := by
      rw [← spectrum.spectralRadius_eq_gelfandRadius Tℂ]
      simp only [spectralRadius_eq_of_unital, hsp]
    rw [hrad_eq]
    refine ENNReal.ofReal_lt_one.mpr ((gelfandRadius_le_norm Tℂ).trans_lt ?_)
    have hT_eq : Tℂ = lam • (Matrix.toEuclideanCLM (𝕜 := ℂ) Aℂ) ^ n := by
      simp [Tℂ, map_smul, map_pow]
    have hαB0 : 0 ≤ α * ‖matrixCLM B‖ := mul_nonneg hα.le (norm_nonneg _)
    have hαB_lt1 : α * ‖matrixCLM B‖ < 1 := by
      have h1 : 1 * (α * ‖matrixCLM B‖) ≤ (‖lam‖ + 1) * (α * ‖matrixCLM B‖) :=
        mul_le_mul_of_nonneg_right (by linarith [norm_nonneg lam]) hαB0
      linarith
    have hnorm_A : ‖matrixCLM (α • B)‖ = α * ‖matrixCLM B‖ := by
      rw [matrixCLM_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hα]
    have hpow_le : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) Aℂ) ^ n‖ ≤ α * ‖matrixCLM B‖ := by
      rw [norm_toEuclideanCLM_pow_map_ofReal, ← hnorm_A]
      exact (norm_pow_le' _ hn).trans (pow_le_of_le_one (norm_nonneg _)
        (hnorm_A.trans_lt hαB_lt1).le hn.ne')
    rw [hT_eq, norm_smul]
    calc ‖lam‖ * ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) Aℂ) ^ n‖
        ≤ ‖lam‖ * (α * ‖matrixCLM B‖) := mul_le_mul_of_nonneg_left hpow_le (norm_nonneg lam)
      _ ≤ (‖lam‖ + 1) * (α * ‖matrixCLM B‖) :=
          mul_le_mul_of_nonneg_right (by linarith) hαB0
      _ < 1 := hbd

/-- Almost-sure existence of a positive scaling factor `α > 0` such that `A = α • A_bar ω` and
`C = C_bar ω` simultaneously satisfy `\rho(A) < 1`, `‖matrixCLM A‖ * L < 1`, Krylov reachability,
spectral radius `< 1` for all periodic-orbit products `\lambda_{s,j} A^{n_s}`, and `ℂ`-linear
independence of the periodic-orbit resolvent vectors across any finite index set `ι`. -/
theorem ae_exists_pos_rescaling_krylov_and_periodic_resolvent
    {Ω ι : Type*} [MeasurableSpace Ω] [Finite ι] {μ : Measure Ω} {N m : ℕ} (hm : m ≤ N)
    {L : ℝ} (hL : 0 ≤ L) {n : ι → ℕ} (hn : ∀ s, 0 < n s) {lam : ι → Fin m → ℂ}
    (hlam : ∀ s, Function.Injective (lam s))
    {A_bar : Ω → Matrix (Fin N) (Fin N) ℝ} {C_bar : Ω → EuclideanSpace ℝ (Fin N)}
    (hAC : IndependentAtomlessMatrixAndMask μ A_bar C_bar) :
    ∀ᵐ ω ∂μ, ∃ α : ℝ, 0 < α ∧
      let A := α • A_bar ω
      let C := C_bar ω
      spectralRadius ℂ (A.map Complex.ofRealHom) < 1 ∧
        ‖matrixCLM A‖ * L < 1 ∧
        LinearIndependent ℝ (fun j : Fin N ↦ (matrixCLM A ^ (j : ℕ)) C) ∧
        ∀ s : ι,
          (∀ j : Fin m, spectralRadius ℂ (lam s j • (A.map Complex.ofRealHom) ^ n s) < 1) ∧
          LinearIndependent ℂ (fun j : Fin m ↦
            (1 - lam s j • (A.map Complex.ofRealHom) ^ n s)⁻¹.mulVec
              ((1 - A.map Complex.ofRealHom)⁻¹.mulVec
                ((1 - (A.map Complex.ofRealHom) ^ n s).mulVec (fun i ↦ (C i : ℂ))))) := by
  have hae_det : ∀ᵐ ω ∂μ, 0 < m → ∀ s : ι,
      (topPolyMulVecMatrix hm (clearedResolventPoly (lam s) (n s) (n s))
        ((A_bar ω).map Complex.ofRealHom) (fun i ↦ ((C_bar ω) i : ℂ))).det ≠ 0 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exact Filter.Eventually.of_forall fun _ h ↦ absurd h (lt_irrefl 0)
    · have hae_s : ∀ᵐ ω ∂μ, ∀ s : ι,
          (topPolyMulVecMatrix hm (clearedResolventPoly (lam s) (n s) (n s))
            ((A_bar ω).map Complex.ofRealHom) (fun i ↦ ((C_bar ω) i : ℂ))).det ≠ 0 := by
        rw [ae_all_iff]
        exact fun s ↦ ae_topPolyMulVecMatrix_det_ne_zero_of_witness hm hAC
          (topPolyMulVecMatrix_clearedResolventPoly_det_ne_zero hm (hn s) (hn s) (hlam s))
      filter_upwards [hae_s] with ω hω _
      exact hω
  filter_upwards [ae_linearIndependent_krylov hAC, hae_det] with ω hkrylov hdet_one
  have : (𝓝[>] (0 : ℝ)).NeBot := nhdsWithin_Ioi_neBot le_rfl
  let B := A_bar ω
  let C := C_bar ω
  have hev_base : ∀ᶠ α in 𝓝[>] (0 : ℝ),
      0 < α ∧ spectralRadius ℂ ((α • B).map Complex.ofRealHom) < 1 ∧
        ‖matrixCLM (α • B)‖ * L < 1 := by
    let M₀ : ℝ := 2 * (‖matrixCLM B‖ + 1) * (L + 1)
    have hM₀_pos : 0 < M₀ := by dsimp [M₀]; positivity
    filter_upwards [Ioo_mem_nhdsGT (div_pos one_pos hM₀_pos)] with α ⟨hα_pos, hα_lt⟩
    have hprod_lt : α * M₀ < 1 := (lt_div_iff₀ hM₀_pos).mp hα_lt
    have hnorm_smul : ‖matrixCLM (α • B)‖ = α * ‖matrixCLM B‖ := by
      rw [matrixCLM_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hα_pos]
    have h2_bd : 2 * (α * ‖matrixCLM B‖) < 1 := by
      have h1 : 2 * ‖matrixCLM B‖ ≤ M₀ := by
        dsimp only [M₀]
        nlinarith [norm_nonneg (matrixCLM B), hL]
      calc 2 * (α * ‖matrixCLM B‖) = α * (2 * ‖matrixCLM B‖) := by ring
        _ ≤ α * M₀ := mul_le_mul_of_nonneg_left h1 hα_pos.le
        _ < 1 := hprod_lt
    have hρ : spectralRadius ℂ ((α • B).map Complex.ofRealHom) < 1 := by
      simpa using spectralRadius_smul_pow_lt_one_of_opNorm_lt B hα_pos (lam := 1) Nat.one_pos
        (by simpa [one_add_one_eq_two] using h2_bd)
    have hL_bd : ‖matrixCLM (α • B)‖ * L < 1 := by
      rw [hnorm_smul]
      have h1 : ‖matrixCLM B‖ * L ≤ M₀ := by
        dsimp only [M₀]
        nlinarith [norm_nonneg (matrixCLM B), hL]
      calc α * ‖matrixCLM B‖ * L = α * (‖matrixCLM B‖ * L) := by ring
        _ ≤ α * M₀ := mul_le_mul_of_nonneg_left h1 hα_pos.le
        _ < 1 := hprod_lt
    exact ⟨hα_pos, hρ, hL_bd⟩
  have hev_s : ∀ᶠ α in 𝓝[>] (0 : ℝ), ∀ s : ι,
      (∀ j : Fin m, spectralRadius ℂ (lam s j • ((α • B).map Complex.ofRealHom) ^ n s) < 1) ∧
      (IsUnit (1 - (α • B).map Complex.ofRealHom) →
        LinearIndependent ℂ (fun j : Fin m ↦
          (1 - lam s j • ((α • B).map Complex.ofRealHom) ^ n s)⁻¹.mulVec
            ((1 - (α • B).map Complex.ofRealHom)⁻¹.mulVec
              ((1 - ((α • B).map Complex.ofRealHom) ^ n s).mulVec (fun i ↦ (C i : ℂ)))))) := by
    rw [Filter.eventually_all]
    intro s
    have hev_ρ : ∀ᶠ α in 𝓝[>] (0 : ℝ),
        ∀ j : Fin m, spectralRadius ℂ (lam s j • ((α • B).map Complex.ofRealHom) ^ n s) < 1 := by
      rw [Filter.eventually_all]
      intro j
      let M_j : ℝ := (‖lam s j‖ + 1) * (‖matrixCLM B‖ + 1)
      have hMj_pos : 0 < M_j := by dsimp [M_j]; positivity
      filter_upwards [Ioo_mem_nhdsGT (div_pos one_pos hMj_pos)] with α ⟨hα_pos, hα_lt⟩
      have hprod_lt : α * M_j < 1 := (lt_div_iff₀ hMj_pos).mp hα_lt
      refine spectralRadius_smul_pow_lt_one_of_opNorm_lt B hα_pos (hn s) ?_
      have h1 : (‖lam s j‖ + 1) * ‖matrixCLM B‖ ≤ M_j := by
        dsimp only [M_j]
        nlinarith [norm_nonneg (lam s j), norm_nonneg (matrixCLM B)]
      calc (‖lam s j‖ + 1) * (α * ‖matrixCLM B‖)
          = α * ((‖lam s j‖ + 1) * ‖matrixCLM B‖) := by ring
        _ ≤ α * M_j := mul_le_mul_of_nonneg_left h1 hα_pos.le
        _ < 1 := hprod_lt
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · filter_upwards [hev_ρ] with α hρ_j
      exact ⟨hρ_j, fun _ ↦ linearIndependent_empty_type⟩
    · let Q := scalePolyMulVecDet hm (clearedResolventPoly (lam s) (n s) (n s)) B (fun i ↦ C i)
      have hQ_ne : Q ≠ 0 := by
        intro h0
        apply hdet_one hm_pos s
        have hev := eval_scalePolyMulVecDet hm (clearedResolventPoly (lam s) (n s) (n s))
          B (fun i ↦ C i) 1
        change Q.eval 1 = _ at hev
        rw [h0, Polynomial.eval_zero, one_smul] at hev
        exact hev.symm
      have hfin : {α : ℝ | Q.eval (α : ℂ) = 0}.Finite :=
        (Polynomial.finite_setOfPred_isRoot hQ_ne).preimage Complex.ofReal_injective.injOn
      have hnhds : ({α : ℝ | Q.eval (α : ℂ) = 0} \ {0})ᶜ ∈ 𝓝 (0 : ℝ) :=
        hfin.sdiff.isClosed.isOpen_compl.mem_nhds (fun h ↦ h.2 rfl)
      filter_upwards [hev_ρ, nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin]
        with α hρ_j hα_compl hα_pos
      refine ⟨hρ_j, fun hu1 ↦ ?_⟩
      have hα_ne : Q.eval (α : ℂ) ≠ 0 := fun hzero ↦
        hα_compl ⟨hzero, (Set.mem_Ioi.mp hα_pos).ne'⟩
      change (scalePolyMulVecDet hm (clearedResolventPoly (lam s) (n s) (n s))
        B (fun i ↦ C i)).eval (α : ℂ) ≠ 0 at hα_ne
      rw [eval_scalePolyMulVecDet] at hα_ne
      have hsmul_map : ((α : ℂ) • B.map Complex.ofRealHom) = (α • B).map Complex.ofRealHom := by
        ext a b; simp
      rw [hsmul_map] at hα_ne
      have hul : ∀ j : Fin m, IsUnit (1 - lam s j • ((α • B).map Complex.ofRealHom) ^ n s) :=
        fun j ↦ isUnit_one_sub_complex _ (hρ_j j)
      exact linearIndependent_resolvent_of_cleared hu1 hul
        (linearIndependent_of_topPolyMulVecMatrix_det_ne_zero hm hα_ne)
  obtain ⟨α, ⟨hα_pos, hρ, hL_bd⟩, hs⟩ := (hev_base.and hev_s).exists
  have hu1_real : IsUnit (1 - α • B) := isUnit_one_sub_of_spectralRadius_lt_one (α • B) hρ
  have hu1_c : IsUnit (1 - (α • B).map Complex.ofRealHom) := by
    have hmap : (1 : Matrix (Fin N) (Fin N) ℂ) - (α • B).map Complex.ofRealHom =
        (1 - α • B).map Complex.ofRealHom := by
      ext a b; by_cases hab : a = b <;> simp [hab]
    exact hmap ▸ hu1_real.map (RingHom.mapMatrix Complex.ofRealHom)
  exact ⟨α, hα_pos, hρ, hL_bd, linearIndependent_krylov_smul hkrylov hα_pos.ne',
    fun s ↦ ⟨(hs s).1, (hs s).2 hu1_c⟩⟩

end RescalingAndLearnability

section ReadoutLearnability

open Manifold
open scoped Bundle Manifold

/-- **Readout learnability from smooth-embedding generalized synchronizations (`RC21.tex:149`).**
Whenever `f : M → EuclideanSpace ℝ (Fin N)` is a `C^r` smooth embedding and a generalized
synchronization for `(linearStateMap A C, φ, ω_obs)` with continuous scalar observation `ω_obs`,
there exists a continuous readout `h : Set.range f → ℝ` (namely `ω_obs ∘ φ ∘ f⁻¹`) such that for
every `m ∈ M`, `t ↦ f(φ^t(m))` solves the reservoir drive-response recursion with
`h(f(φ^t(m))) = ω_obs(φ^{t+1}(m))`, and moreover every bounded drive-response solution `x`
starting at `m` takes values in `Set.range f` and satisfies `h(x t) = ω_obs(φ^{t+1}(m))` for all
`t ∈ ℤ`. -/
theorem exists_readout_conjugacy_of_isSmoothEmbedding
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {r : WithTop ℕ∞} {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} {C : EuclideanSpace ℝ (Fin N)}
    {φ : M ≃ₘ^r⟮I, I⟯ M} {ω_obs : M → ℝ} (hω : Continuous ω_obs)
    {f : M → EuclideanSpace ℝ (Fin N)}
    (hf_gs : IsGeneralizedSynchronization (linearStateMap A C) φ ω_obs f)
    (hf_emb : Manifold.IsSmoothEmbedding I 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) r f) :
    ∃ h : Set.range f → ℝ, Continuous h ∧
      (∀ m : M, IsDriveResponseSol (linearStateMap A C) φ ω_obs m
        (fun t : ℤ ↦ f ((φ.toEquiv ^ t) m))) ∧
      (∀ (m : M) (t : ℤ),
        h ⟨f ((φ.toEquiv ^ t) m), ⟨(φ.toEquiv ^ t) m, rfl⟩⟩ =
          ω_obs ((φ.toEquiv ^ (t + 1)) m)) ∧
      (∀ (m : M) (x : ℤ → EuclideanSpace ℝ (Fin N)),
        BddAbove (Set.range fun t : ℤ ↦ ‖x t‖) →
        IsDriveResponseSol (linearStateMap A C) φ ω_obs m x →
        ∀ t : ℤ, ∃ hx : x t ∈ Set.range f,
          h ⟨x t, hx⟩ = ω_obs ((φ.toEquiv ^ (t + 1)) m)) := by
  let e : M ≃ₜ Set.range f := hf_emb.isEmbedding.toHomeomorph
  let h : Set.range f → ℝ := fun y ↦ ω_obs (φ (e.symm y))
  have horb : ∀ (m : M) (t : ℤ),
      h ⟨f ((φ.toEquiv ^ t) m), ⟨(φ.toEquiv ^ t) m, rfl⟩⟩ =
        ω_obs ((φ.toEquiv ^ (t + 1)) m) := by
    intro m t
    have hsymm : e.symm ⟨f ((φ.toEquiv ^ t) m), ⟨(φ.toEquiv ^ t) m, rfl⟩⟩ =
        (φ.toEquiv ^ t) m :=
      hf_emb.isEmbedding.toHomeomorph_symm_apply ((φ.toEquiv ^ t) m)
    have hstep : φ ((φ.toEquiv ^ t) m) = (φ.toEquiv ^ (t + 1)) m := by
      have h1 : t + 1 = 1 + t := by ring
      rw [h1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      rfl
    dsimp only [h]
    rw [hsymm, hstep]
  refine ⟨h, hω.comp (φ.contMDiff.continuous.comp e.symm.continuous),
    fun m ↦ hf_gs.isDriveResponseSol m, horb, fun m x hxbdd hx t ↦ ?_⟩
  have hxt : x t = f ((φ.toEquiv ^ t) m) := hf_gs.bounded_sol_eq hxbdd hx t
  refine ⟨⟨(φ.toEquiv ^ t) m, hxt.symm⟩, ?_⟩
  exact (congrArg h (Subtype.ext hxt)).trans (horb m t)

end ReadoutLearnability

end

end Papers.arxiv_2108_05024
