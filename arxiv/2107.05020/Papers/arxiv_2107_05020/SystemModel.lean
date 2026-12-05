module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingjing Cui, Yifeng Xiong, Soon Xin Ng,
   Lajos Hanzo, "Quantum Approximate Optimization Algorithm Based Maximum Likelihood Detection",
   arXiv:2107.05020 (v1), https://arxiv.org/abs/2107.05020. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Basic
public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
public import PaperLib.LinearAlgebra.QuantumInformation.QAOA
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# MIMO System Model, Gaussian Likelihood, BPSK ML Objective, and Problem Hamiltonian

This module formalizes Sections II and III-A and Appendix A of `arXiv:2107.05020v1` under
standard Lean axioms:
1. The real $M_r \times M_t$ MIMO channel $\mathbf{y} = \mathbf{H}\mathbf{s} + \mathbf{n}$ with
   standard Gaussian noise $\mathbf{n} \sim \mathcal{N}(0, \mathbf{I}_{M_r})$, the Gaussian
   maximum likelihood (ML) density equivalence with minimizing
   $\|\mathbf{y} - \mathbf{H}\mathbf{s}\|^2$, the Gram matrix
   $\mathbf{A} = \mathbf{H}^{\mathsf{T}}\mathbf{H}$, matched-filter vector
   and $\mathbf{b} = \mathbf{H}^{\mathsf{T}}\mathbf{y} =
   (\mathbf{y}^{\mathsf{T}}\mathbf{H})^{\mathsf{T}}$,
   and quadratic / upper-triangular BPSK objective expansions (Eqs. (1)–(4)).
2. The spin-to-qubit bijection $g : \{0, 1\}^N \to \{-1, +1\}^N$ ($s_k = 1 - 2z_k$), the
   $2^N$-dimensional computational basis $\{|z\rangle\}$ of `QubitSpace N`, the Ising problem
   Hamiltonian $H_f$ (Eq. (7)), computational-basis eigenvalue verification
   $H_f|z\rangle = f(|z\rangle)|z\rangle$, and the variational ground-state equivalence for MIMO
   ML detection (Proposition 1 and Appendix A).

## Main declarations

- `Papers.arxiv_2107_05020.mimoReceivedSignal`, `Papers.arxiv_2107_05020.mimoNoiseDistribution`,
  `Papers.arxiv_2107_05020.mimoGaussianLikelihood`, `Papers.arxiv_2107_05020.IsBpskVec`,
  `Papers.arxiv_2107_05020.mlSquaredError`, `Papers.arxiv_2107_05020.gramMatrix`,
  `Papers.arxiv_2107_05020.matchedFilterVec`, `Papers.arxiv_2107_05020.receivedEnergy`,
  `Papers.arxiv_2107_05020.mlQuadExpansion`, `Papers.arxiv_2107_05020.mlBpskObjective`,
  `Papers.arxiv_2107_05020.IsMLOptimal`, `Papers.arxiv_2107_05020.exists_isMLOptimal`:
  MIMO channel model, standard Gaussian noise distribution and likelihood equivalence, BPSK
  constellation predicate, Gram / matched-filter expansions, and ML optimality.
- `Papers.arxiv_2107_05020.bitToBpsk`, `Papers.arxiv_2107_05020.bitToBpskEquiv`,
  `Papers.arxiv_2107_05020.finrank_qubitSpace`, `Papers.arxiv_2107_05020.ketBasis`,
  `Papers.arxiv_2107_05020.mlBitObjective`, `Papers.arxiv_2107_05020.mlProblemHamiltonian`,
  `Papers.arxiv_2107_05020.mlProblemHamiltonian_ket`,
  `Papers.arxiv_2107_05020.mlProblemHamiltonian_gramMatrix_ket`,
  `Papers.arxiv_2107_05020.isMLOptimal_bitToBpsk_iff_ground_ket`:
  qubit-to-BPSK encoding bijection, $2^N$-dimensional Hilbert space basis, Ising problem Hamiltonian
  $H_f$, eigenvalue verification, and ground-state equivalence for ML detection.

## Source correspondence

- `qaoa_ml.tex`:
  - Section II (`\label{sec:sysmod}`, Eqs. (1)–(4)):
    `mimoReceivedSignal`, `mimoNoiseDistribution`, `mimoGaussianLikelihood`,
    `mimoGaussianLikelihood_eq`, `mlSquaredError_le_iff_gaussianLikelihood_ge`,
    `isMLOptimal_iff_max_gaussianLikelihood`, `IsBpskVec`, `mlSquaredError`,
    `mlSquaredError_eq_euclidean_norm_sq`, `gramMatrix`, `matchedFilterVec`,
    `matchedFilterVec_eq_vecMul`, `receivedEnergy`, `mlQuadExpansion`,
    `mlQuadExpansion_eq_dotProduct`, `mlBpskObjective`, `mlSquaredError_eq_mlQuadExpansion`,
    `mlQuadExpansion_eq_mlBpskObjective`, `mlSquaredError_eq_mlBpskObjective`, `IsMLOptimal`,
    `exists_isMLOptimal`
  - Section III-A, Proposition 1, and Appendix A
    (`\label{Appdx:A}`, Eqs. (7), (A.1)–(A.2)):
    `bitToBpsk`, `bitToBpskEquiv`, `finrank_qubitSpace`, `ketBasis`, `ketBasis_apply`,
    `pauliZOp_ket_bitToBpsk`, `mlBitObjective`, `mlProblemHamiltonian`,
    `mlProblemHamiltonian_eq_diagBasisOp`, `isSymmetric_mlProblemHamiltonian`,
    `mlProblemHamiltonian_ket`, `mlProblemHamiltonian_gramMatrix_ket`,
    `expectationValue_mlProblemHamiltonian_ket`, `isMLOptimal_bitToBpsk_iff_ground_ket`

## Formalization Notes

None (in Eq. (4) and Eq. (A.1), the trailing diagonal sum is printed with a typographical subscript
$A_{k,l}$ and corrected to $A_{k,k}$ in Eq. (7) and Eq. (A.2)).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2107_05020

/-! ### Section II: MIMO System Model, Gaussian Noise, and BPSK ML Objective -/

/-- Received signal vector $\mathbf{y} = \mathbf{H}\mathbf{s} + \mathbf{n} \in \mathbb{R}^{M_r}$
for an $M_r \times M_t$ real MIMO channel matrix $\mathbf{H}$, transmitted symbol vector
$\mathbf{s} \in \mathbb{R}^{M_t}$, and additive noise vector $\mathbf{n} \in \mathbb{R}^{M_r}$. -/
def mimoReceivedSignal {M_r M_t : ℕ} (H : Matrix (Fin M_r) (Fin M_t) ℝ)
    (s : Fin M_t → ℝ) (n : Fin M_r → ℝ) : Fin M_r → ℝ :=
  H.mulVec s + n

/-- Definitional expansion of `mimoReceivedSignal`. -/
lemma mimoReceivedSignal_def {M_r M_t : ℕ} (H : Matrix (Fin M_r) (Fin M_t) ℝ)
    (s : Fin M_t → ℝ) (n : Fin M_r → ℝ) :
    mimoReceivedSignal H s n = H.mulVec s + n :=
  rfl

/-- Coordinate evaluation of `mimoReceivedSignal` at receive antenna $r$. -/
@[simp, grind =]
lemma mimoReceivedSignal_apply {M_r M_t : ℕ} (H : Matrix (Fin M_r) (Fin M_t) ℝ)
    (s : Fin M_t → ℝ) (n : Fin M_r → ℝ) (r : Fin M_r) :
    mimoReceivedSignal H s n r = H.mulVec s r + n r :=
  rfl

/-- Standard multivariate normal noise distribution $\mathcal{N}(0, \mathbf{I}_{M_r})$ on
$\mathbb{R}^{M_r}$ (`EuclideanSpace ℝ (Fin M_r)`). -/
noncomputable def mimoNoiseDistribution (M_r : ℕ) :
    MeasureTheory.Measure (EuclideanSpace ℝ (Fin M_r)) :=
  ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin M_r))

/-- Definitional expansion of `mimoNoiseDistribution`. -/
lemma mimoNoiseDistribution_def (M_r : ℕ) :
    mimoNoiseDistribution M_r = ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin M_r)) :=
  rfl

/-- Identification of `mimoNoiseDistribution M_r` with the Mathlib multivariate Gaussian
$\mathcal{N}(0, \mathbf{I}_{M_r})$. -/
theorem mimoNoiseDistribution_eq_multivariateGaussian (M_r : ℕ) :
    mimoNoiseDistribution M_r =
      ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin M_r) (Fin M_r) ℝ) :=
  ProbabilityTheory.multivariateGaussian_zero_one.symm

/-- `mimoNoiseDistribution M_r` is a probability measure. -/
theorem isProbabilityMeasure_mimoNoiseDistribution (M_r : ℕ) :
    MeasureTheory.IsProbabilityMeasure (mimoNoiseDistribution M_r) := by
  rw [mimoNoiseDistribution_def]
  infer_instance

/-- Predicate asserting that a vector $\mathbf{s} \in \mathbb{R}^N$ belongs to the binary
phase-shift keying (BPSK) constellation $\{-1, +1\}^N$. -/
def IsBpskVec {N : ℕ} (s : Fin N → ℝ) : Prop :=
  ∀ k, s k = -1 ∨ s k = 1

/-- Unfolding characterization of `IsBpskVec`. -/
@[simp, grind =]
lemma isBpskVec_iff {N : ℕ} (s : Fin N → ℝ) :
    IsBpskVec s ↔ ∀ k, s k = -1 ∨ s k = 1 :=
  Iff.rfl

/-- Every coordinate of a BPSK vector squares to $1$: $s_k^2 = 1$. -/
lemma IsBpskVec.sq_eq_one {N : ℕ} {s : Fin N → ℝ} (hs : IsBpskVec s) (k : Fin N) :
    s k ^ 2 = 1 := by
  rcases hs k with h | h <;> simp [h]

/-- Every coordinate of a BPSK vector satisfies $s_k s_k = 1$. -/
lemma IsBpskVec.mul_self_eq_one {N : ℕ} {s : Fin N → ℝ} (hs : IsBpskVec s) (k : Fin N) :
    s k * s k = 1 := by
  rw [← sq, hs.sq_eq_one k]

/-- Every coordinate of a BPSK vector has unit absolute value: $|s_k| = 1$. -/
lemma IsBpskVec.abs_eq_one {N : ℕ} {s : Fin N → ℝ} (hs : IsBpskVec s) (k : Fin N) :
    |s k| = 1 := by
  rcases hs k with h | h <;> simp [h]

/-- The all-$+1$ vector belongs to the BPSK constellation $\{-1, +1\}^N$. -/
lemma isBpskVec_one (N : ℕ) : IsBpskVec (fun _ : Fin N ↦ (1 : ℝ)) :=
  fun _ ↦ Or.inr rfl

/-- The all-$-1$ vector belongs to the BPSK constellation $\{-1, +1\}^N$. -/
lemma isBpskVec_neg_one (N : ℕ) : IsBpskVec (fun _ : Fin N ↦ (-1 : ℝ)) :=
  fun _ ↦ Or.inl rfl

/-- When $N > 0$, the zero vector $0 \in \mathbb{R}^N$ is not a BPSK vector. -/
lemma not_isBpskVec_zero {N : ℕ} (hN : 0 < N) :
    ¬ IsBpskVec (0 : Fin N → ℝ) := by
  intro h
  rcases h ⟨0, hN⟩ with h0 | h0 <;> norm_num at h0

/-- Maximum likelihood squared Euclidean distance objective
$\|\mathbf{y} - \mathbf{H}\mathbf{s}\|^2 = \sum_{r} (y_r - (\mathbf{H}\mathbf{s})_r)^2$. -/
def mlSquaredError {M_r M_t : ℕ} (H : Matrix (Fin M_r) (Fin M_t) ℝ)
    (y : Fin M_r → ℝ) (s : Fin M_t → ℝ) : ℝ :=
  ∑ r : Fin M_r, (y r - H.mulVec s r) ^ 2

/-- Definitional expansion of `mlSquaredError`. -/
lemma mlSquaredError_def {M_r M_t : ℕ} (H : Matrix (Fin M_r) (Fin M_t) ℝ)
    (y : Fin M_r → ℝ) (s : Fin M_t → ℝ) :
    mlSquaredError H y s = ∑ r : Fin M_r, (y r - H.mulVec s r) ^ 2 :=
  rfl

/-- `mlSquaredError H y s` equals the squared Euclidean norm
$\|\mathbf{y} - \mathbf{H}\mathbf{s}\|_2^2$ in `EuclideanSpace ℝ (Fin M_r)`. -/
theorem mlSquaredError_eq_euclidean_norm_sq {M_r M_t : ℕ} (H : Matrix (Fin M_r) (Fin M_t) ℝ)
    (y : Fin M_r → ℝ) (s : Fin M_t → ℝ) :
    mlSquaredError H y s = ‖WithLp.toLp 2 y - WithLp.toLp 2 (H.mulVec s)‖ ^ 2 := by
  rw [mlSquaredError_def, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [Real.norm_eq_abs, sq_abs]

/-- The ML squared Euclidean error $\|\mathbf{y} - \mathbf{H}\mathbf{s}\|^2$ is always
nonnegative. -/
lemma mlSquaredError_nonneg {M_r M_t : ℕ} (H : Matrix (Fin M_r) (Fin M_t) ℝ)
    (y : Fin M_r → ℝ) (s : Fin M_t → ℝ) :
    0 ≤ mlSquaredError H y s :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The ML squared Euclidean error vanishes if and only if $\mathbf{H}\mathbf{s} = \mathbf{y}$. -/
lemma mlSquaredError_eq_zero_iff {M_r M_t : ℕ} (H : Matrix (Fin M_r) (Fin M_t) ℝ)
    (y : Fin M_r → ℝ) (s : Fin M_t → ℝ) :
    mlSquaredError H y s = 0 ↔ H.mulVec s = y := by
  rw [mlSquaredError_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  simp only [Finset.mem_univ, sq_eq_zero_iff, sub_eq_zero, true_implies]
  exact ⟨fun h ↦ funext fun r ↦ (h r).symm, fun h r ↦ by rw [h]⟩

/-- Gaussian likelihood density $p(\mathbf{y} \mid \mathbf{s}) =
\prod_{r=1}^{M_r} \varphi(y_r - (\mathbf{H}\mathbf{s})_r)$ under additive white Gaussian noise
$\mathbf{n} \sim \mathcal{N}(0, \mathbf{I}_{M_r})$. -/
noncomputable def mimoGaussianLikelihood {M_r M_t : ℕ} (H : Matrix (Fin M_r) (Fin M_t) ℝ)
    (y : Fin M_r → ℝ) (s : Fin M_t → ℝ) : ℝ :=
  ∏ r : Fin M_r, ProbabilityTheory.gaussianPDFReal 0 1 (y r - H.mulVec s r)

/-- Definitional expansion of `mimoGaussianLikelihood`. -/
lemma mimoGaussianLikelihood_def {M_r M_t : ℕ} (H : Matrix (Fin M_r) (Fin M_t) ℝ)
    (y : Fin M_r → ℝ) (s : Fin M_t → ℝ) :
    mimoGaussianLikelihood H y s =
      ∏ r : Fin M_r, ProbabilityTheory.gaussianPDFReal 0 1 (y r - H.mulVec s r) :=
  rfl

/-- Exact closed form for the MIMO Gaussian likelihood density:
$p(\mathbf{y} \mid \mathbf{s}) =
(2\pi)^{-M_r / 2} \exp(-\|\mathbf{y} - \mathbf{H}\mathbf{s}\|^2 / 2)$. -/
theorem mimoGaussianLikelihood_eq {M_r M_t : ℕ} (H : Matrix (Fin M_r) (Fin M_t) ℝ)
    (y : Fin M_r → ℝ) (s : Fin M_t → ℝ) :
    mimoGaussianLikelihood H y s =
      (Real.sqrt (2 * Real.pi))⁻¹ ^ M_r * Real.exp (-mlSquaredError H y s / 2) := by
  rw [mimoGaussianLikelihood_def, mlSquaredError_def]
  simp_rw [ProbabilityTheory.gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum, ← Finset.sum_neg_distrib, ← Finset.sum_div]

/-- The MIMO Gaussian likelihood density is strictly positive. -/
lemma mimoGaussianLikelihood_pos {M_r M_t : ℕ} (H : Matrix (Fin M_r) (Fin M_t) ℝ)
    (y : Fin M_r → ℝ) (s : Fin M_t → ℝ) :
    0 < mimoGaussianLikelihood H y s := by
  rw [mimoGaussianLikelihood_eq]
  have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  positivity

/-- Minimizing the squared Euclidean distance $\|\mathbf{y} - \mathbf{H}\mathbf{s}\|^2$ is
equivalent to maximizing the Gaussian likelihood $p(\mathbf{y} \mid \mathbf{s})$. -/
theorem mlSquaredError_le_iff_gaussianLikelihood_ge {M_r M_t : ℕ}
    (H : Matrix (Fin M_r) (Fin M_t) ℝ) (y : Fin M_r → ℝ) (s₁ s₂ : Fin M_t → ℝ) :
    mlSquaredError H y s₁ ≤ mlSquaredError H y s₂ ↔
      mimoGaussianLikelihood H y s₂ ≤ mimoGaussianLikelihood H y s₁ := by
  rw [mimoGaussianLikelihood_eq, mimoGaussianLikelihood_eq]
  have hconst : 0 < (Real.sqrt (2 * Real.pi))⁻¹ ^ M_r := by
    have hpi : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    positivity
  rw [mul_le_mul_iff_right₀ hconst, Real.exp_le_exp]
  constructor <;> intro h <;> linarith

/-- The channel Gram matrix $\mathbf{A} = \mathbf{H}^{\mathsf{T}}\mathbf{H} \in
\mathbb{R}^{M_t \times M_t}$. -/
def gramMatrix {M_r M_t : ℕ} (H : Matrix (Fin M_r) (Fin M_t) ℝ) :
    Matrix (Fin M_t) (Fin M_t) ℝ :=
  H.transpose * H

/-- Definitional expansion of `gramMatrix`. -/
lemma gramMatrix_def {M_r M_t : ℕ} (H : Matrix (Fin M_r) (Fin M_t) ℝ) :
    gramMatrix H = H.transpose * H :=
  rfl

/-- Entrywise formula for the channel Gram matrix:
$A_{k,l} = \sum_{r} H_{r,k} H_{r,l}$. -/
@[simp, grind =]
lemma gramMatrix_apply {M_r M_t : ℕ} (H : Matrix (Fin M_r) (Fin M_t) ℝ)
    (k l : Fin M_t) :
    gramMatrix H k l = ∑ r : Fin M_r, H r k * H r l := by
  simp [gramMatrix_def, Matrix.mul_apply]

/-- The channel Gram matrix $\mathbf{A} = \mathbf{H}^{\mathsf{T}}\mathbf{H}$ is symmetric. -/
lemma isSymm_gramMatrix {M_r M_t : ℕ} (H : Matrix (Fin M_r) (Fin M_t) ℝ) :
    (gramMatrix H).IsSymm := by
  rw [Matrix.IsSymm, gramMatrix_def, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Transpose invariance of the channel Gram matrix:
$(\mathbf{H}^{\mathsf{T}}\mathbf{H})^{\mathsf{T}} = \mathbf{H}^{\mathsf{T}}\mathbf{H}$. -/
@[simp]
lemma gramMatrix_transpose {M_r M_t : ℕ} (H : Matrix (Fin M_r) (Fin M_t) ℝ) :
    (gramMatrix H).transpose = gramMatrix H :=
  isSymm_gramMatrix H

/-- Every diagonal entry $A_{k,k} = \sum_r H_{r,k}^2$ of the channel Gram matrix is nonnegative. -/
lemma gramMatrix_diag_nonneg {M_r M_t : ℕ} (H : Matrix (Fin M_r) (Fin M_t) ℝ) (k : Fin M_t) :
    0 ≤ gramMatrix H k k := by
  rw [gramMatrix_apply]
  exact Finset.sum_nonneg fun r _ ↦ mul_self_nonneg (H r k)

/-- The matched-filter correlation vector $\mathbf{b} = \mathbf{H}^{\mathsf{T}}\mathbf{y} =
(\mathbf{y}^{\mathsf{T}}\mathbf{H})^{\mathsf{T}} \in \mathbb{R}^{M_t}$. -/
def matchedFilterVec {M_r M_t : ℕ} (H : Matrix (Fin M_r) (Fin M_t) ℝ)
    (y : Fin M_r → ℝ) : Fin M_t → ℝ :=
  H.transpose.mulVec y

/-- Definitional expansion of `matchedFilterVec`. -/
lemma matchedFilterVec_def {M_r M_t : ℕ} (H : Matrix (Fin M_r) (Fin M_t) ℝ)
    (y : Fin M_r → ℝ) :
    matchedFilterVec H y = H.transpose.mulVec y :=
  rfl

/-- Coordinate evaluation of `matchedFilterVec`: $b_k = \sum_r H_{r,k} y_r$. -/
@[simp, grind =]
lemma matchedFilterVec_apply {M_r M_t : ℕ} (H : Matrix (Fin M_r) (Fin M_t) ℝ)
    (y : Fin M_r → ℝ) (k : Fin M_t) :
    matchedFilterVec H y k = ∑ r : Fin M_r, H r k * y r := by
  simp [matchedFilterVec_def, Matrix.mulVec, dotProduct]

/-- Row-vector form of the matched-filter vector:
$\mathbf{b} = \mathbf{y}^{\mathsf{T}}\mathbf{H}$. -/
lemma matchedFilterVec_eq_vecMul {M_r M_t : ℕ} (H : Matrix (Fin M_r) (Fin M_t) ℝ)
    (y : Fin M_r → ℝ) :
    matchedFilterVec H y = y ᵥ* H := by
  rw [matchedFilterVec_def, Matrix.mulVec_transpose]

/-- The received signal energy scalar $c = \mathbf{y}^{\mathsf{T}}\mathbf{y} = \sum_r y_r^2$. -/
def receivedEnergy {M_r : ℕ} (y : Fin M_r → ℝ) : ℝ :=
  y ⬝ᵥ y

/-- Definitional expansion of `receivedEnergy`. -/
lemma receivedEnergy_def {M_r : ℕ} (y : Fin M_r → ℝ) :
    receivedEnergy y = y ⬝ᵥ y :=
  rfl

/-- The received signal energy $c = \mathbf{y}^{\mathsf{T}}\mathbf{y}$ is always nonnegative. -/
lemma receivedEnergy_nonneg {M_r : ℕ} (y : Fin M_r → ℝ) :
    0 ≤ receivedEnergy y := by
  rw [receivedEnergy_def, dotProduct]
  exact Finset.sum_nonneg fun r _ ↦ mul_self_nonneg (y r)

/-- Full quadratic expansion
$f_{\mathrm{quad}}(\mathbf{s}) = \sum_{k,l=1}^N A_{k,l} s_k s_l - \sum_{k=1}^N 2 b_k s_k + c$
of the maximum likelihood detection objective. -/
def mlQuadExpansion {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (c : ℝ)
    (s : Fin N → ℝ) : ℝ :=
  (∑ k : Fin N, ∑ l : Fin N, A k l * (s k * s l)) - (∑ k : Fin N, 2 * b k * s k) + c

/-- Definitional expansion of `mlQuadExpansion`. -/
lemma mlQuadExpansion_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (c : ℝ)
    (s : Fin N → ℝ) :
    mlQuadExpansion A b c s =
      (∑ k : Fin N, ∑ l : Fin N, A k l * (s k * s l)) - (∑ k : Fin N, 2 * b k * s k) + c :=
  rfl

/-- Matrix-vector quadratic form identity
`mlQuadExpansion A b c s = s ⬝ᵥ A.mulVec s - 2 * (b ⬝ᵥ s) + c` matching Eq. (3). -/
theorem mlQuadExpansion_eq_dotProduct {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (b : Fin N → ℝ) (c : ℝ) (s : Fin N → ℝ) :
    mlQuadExpansion A b c s = s ⬝ᵥ A.mulVec s - 2 * (b ⬝ᵥ s) + c := by
  rw [mlQuadExpansion_def]
  congr 1
  congr 1
  · rw [dotProduct]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  · rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- BPSK upper-triangular objective function
$f(\mathbf{s}) = \sum_{k < l} 2 A_{k,l} s_k s_l - \sum_{k} 2 b_k s_k + c + \sum_{k} A_{k,k}$
obtained from the quadratic expansion by exploiting symmetry $A_{k,l} = A_{l,k}$ and the BPSK
unit-square identity $s_k^2 = 1$. -/
def mlBpskObjective {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (c : ℝ)
    (s : Fin N → ℝ) : ℝ :=
  (∑ k : Fin N, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l), 2 * A k l * (s k * s l)) -
    (∑ k : Fin N, 2 * b k * s k) + c + ∑ k : Fin N, A k k

/-- Definitional expansion of `mlBpskObjective`. -/
lemma mlBpskObjective_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (c : ℝ)
    (s : Fin N → ℝ) :
    mlBpskObjective A b c s =
      (∑ k : Fin N, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l), 2 * A k l * (s k * s l)) -
        (∑ k : Fin N, 2 * b k * s k) + c + ∑ k : Fin N, A k k :=
  rfl

/-- **Quadratic Expansion of the MIMO ML Squared Error**: for any channel matrix
$\mathbf{H} \in \mathbb{R}^{M_r \times M_t}$, received vector $\mathbf{y} \in \mathbb{R}^{M_r}$,
and symbol vector $\mathbf{s} \in \mathbb{R}^{M_t}$,
$\|\mathbf{y} - \mathbf{H}\mathbf{s}\|^2 =
\sum_{k,l} A_{k,l} s_k s_l - \sum_k 2 b_k s_k + c$ with
$\mathbf{A} = \mathbf{H}^{\mathsf{T}}\mathbf{H}$,
$\mathbf{b} = \mathbf{H}^{\mathsf{T}}\mathbf{y}$, and
$c = \mathbf{y}^{\mathsf{T}}\mathbf{y}$. -/
theorem mlSquaredError_eq_mlQuadExpansion {M_r M_t : ℕ}
    (H : Matrix (Fin M_r) (Fin M_t) ℝ) (y : Fin M_r → ℝ) (s : Fin M_t → ℝ) :
    mlSquaredError H y s =
      mlQuadExpansion (gramMatrix H) (matchedFilterVec H y) (receivedEnergy y) s := by
  rw [mlSquaredError_def, mlQuadExpansion_def, receivedEnergy_def, dotProduct]
  have hpoint : ∀ r : Fin M_r,
      (y r - H.mulVec s r) ^ 2 =
        (H.mulVec s r * H.mulVec s r - 2 * y r * H.mulVec s r) + y r * y r := fun r ↦ by ring
  simp_rw [hpoint, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  congr 1
  congr 1
  · simp_rw [Matrix.mulVec, dotProduct, gramMatrix_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  · simp_rw [Matrix.mulVec, dotProduct, matchedFilterVec_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    refine Finset.sum_congr rfl fun r _ ↦ by ring

private lemma sum_symm_eq_upper_add_diag {N : ℕ} (F : Fin N → Fin N → ℝ)
    (hF : ∀ k l, F k l = F l k) :
    (∑ k : Fin N, ∑ l : Fin N, F k l) =
      (∑ k : Fin N, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l), 2 * F k l) +
        ∑ k : Fin N, F k k := by
  have hsplit : ∀ k l : Fin N,
      F k l = (if k < l then F k l else 0) + (if l < k then F k l else 0) +
        (if k = l then F k l else 0) := fun k l ↦ by
    rcases lt_trichotomy k l with h | rfl | h
    · have h1 : ¬ l < k := not_lt_of_gt h
      have h2 : k ≠ l := ne_of_lt h
      simp [h, h1, h2]
    · simp
    · have h1 : ¬ k < l := not_lt_of_gt h
      have h2 : k ≠ l := ne_of_gt h
      simp [h, h1, h2]
  have hsum_eq :
      (∑ k : Fin N, ∑ l : Fin N, F k l) =
        ∑ k : Fin N, ∑ l : Fin N,
          ((if k < l then F k l else 0) + (if l < k then F k l else 0) +
            (if k = l then F k l else 0)) :=
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ hsplit k l
  rw [hsum_eq]
  simp_rw [Finset.sum_add_distrib]
  congr 1
  · have hswap :
        (∑ x : Fin N, ∑ y : Fin N, if y < x then F x y else 0) =
          ∑ k : Fin N, ∑ l : Fin N, if k < l then F k l else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hF l k]
    rw [hswap, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    split_ifs <;> ring
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp

/-- **Reduction of the Full Quadratic Expansion to the BPSK Objective**: for any symmetric matrix
$\mathbf{A} \in \mathbb{R}^{N \times N}$ ($\mathbf{A}^{\mathsf{T}} = \mathbf{A}$), vector
$\mathbf{b} \in \mathbb{R}^N$, scalar $c \in \mathbb{R}$, and BPSK vector
$\mathbf{s} \in \{-1, +1\}^N$, `mlQuadExpansion A b c s = mlBpskObjective A b c s`. -/
theorem mlQuadExpansion_eq_mlBpskObjective {N : ℕ}
    {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm) (b : Fin N → ℝ) (c : ℝ)
    {s : Fin N → ℝ} (hs : IsBpskVec s) :
    mlQuadExpansion A b c s = mlBpskObjective A b c s := by
  rw [mlQuadExpansion_def, mlBpskObjective_def]
  have hsymm : ∀ k l : Fin N, A k l * (s k * s l) = A l k * (s l * s k) := fun k l ↦ by
    have hAkl : A k l = A l k := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hA l) k
    rw [hAkl, mul_comm (s k) (s l)]
  have hsum := sum_symm_eq_upper_add_diag (fun k l ↦ A k l * (s k * s l)) hsymm
  have hdiag : (∑ k : Fin N, A k k * (s k * s k)) = ∑ k : Fin N, A k k :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hs.mul_self_eq_one k, mul_one]
  have hupper :
      (∑ k : Fin N, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l), 2 * (A k l * (s k * s l))) =
        ∑ k : Fin N, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l), 2 * A k l * (s k * s l) :=
    Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hdiag, hupper] at hsum
  linarith

/-- **BPSK Maximum Likelihood Objective Formula**: for any MIMO channel matrix
$\mathbf{H} \in \mathbb{R}^{M_r \times M_t}$, received vector $\mathbf{y} \in \mathbb{R}^{M_r}$,
and BPSK vector $\mathbf{s} \in \{-1, +1\}^{M_t}$,
$\|\mathbf{y} - \mathbf{H}\mathbf{s}\|^2 = f(\mathbf{s})$. -/
theorem mlSquaredError_eq_mlBpskObjective {M_r M_t : ℕ}
    (H : Matrix (Fin M_r) (Fin M_t) ℝ) (y : Fin M_r → ℝ)
    {s : Fin M_t → ℝ} (hs : IsBpskVec s) :
    mlSquaredError H y s =
      mlBpskObjective (gramMatrix H) (matchedFilterVec H y) (receivedEnergy y) s := by
  rw [mlSquaredError_eq_mlQuadExpansion,
    mlQuadExpansion_eq_mlBpskObjective (isSymm_gramMatrix H) _ _ hs]

/-- Predicate asserting that $\mathbf{s}^* \in \{-1, +1\}^{M_t}$ is a maximum likelihood optimal
BPSK symbol vector minimizing $\|\mathbf{y} - \mathbf{H}\mathbf{s}\|^2$ over
$\{-1, +1\}^{M_t}$. -/
def IsMLOptimal {M_r M_t : ℕ} (H : Matrix (Fin M_r) (Fin M_t) ℝ)
    (y : Fin M_r → ℝ) (sStar : Fin M_t → ℝ) : Prop :=
  IsBpskVec sStar ∧ ∀ s, IsBpskVec s → mlSquaredError H y sStar ≤ mlSquaredError H y s

/-- Unfolding characterization of `IsMLOptimal`. -/
@[simp, grind =]
lemma isMLOptimal_iff {M_r M_t : ℕ} (H : Matrix (Fin M_r) (Fin M_t) ℝ)
    (y : Fin M_r → ℝ) (sStar : Fin M_t → ℝ) :
    IsMLOptimal H y sStar ↔
      IsBpskVec sStar ∧ ∀ s, IsBpskVec s → mlSquaredError H y sStar ≤ mlSquaredError H y s :=
  Iff.rfl

/-- `IsMLOptimal` is equivalent to maximizing the Gaussian likelihood
`mimoGaussianLikelihood H y s` over $\{-1, +1\}^{M_t}$. -/
theorem isMLOptimal_iff_max_gaussianLikelihood {M_r M_t : ℕ}
    (H : Matrix (Fin M_r) (Fin M_t) ℝ) (y : Fin M_r → ℝ) (sStar : Fin M_t → ℝ) :
    IsMLOptimal H y sStar ↔
      IsBpskVec sStar ∧
        ∀ s, IsBpskVec s → mimoGaussianLikelihood H y s ≤ mimoGaussianLikelihood H y sStar := by
  simp_rw [isMLOptimal_iff, mlSquaredError_le_iff_gaussianLikelihood_ge]

/-! ### Section III-A and Appendix A: Qubit Encoding and Problem Ising Hamiltonian $H_f$ -/

/-- Qubit-to-BPSK encoding map $g : \{0, 1\}^N \to \{-1, +1\}^N$ sending a Boolean bitstring
$z : \mathrm{Fin}\,N \to \mathrm{Bool}$ to $s_k = \mathrm{bitSpin}(z_k) = 1 - 2 z_k$
($\mathrm{false} \mapsto +1$, $\mathrm{true} \mapsto -1$). -/
def bitToBpsk {N : ℕ} (z : Fin N → Bool) : Fin N → ℝ :=
  fun k ↦ QuantumInformation.bitSpin (z k)

/-- Definitional expansion of `bitToBpsk`. -/
lemma bitToBpsk_def {N : ℕ} (z : Fin N → Bool) :
    bitToBpsk z = fun k ↦ QuantumInformation.bitSpin (z k) :=
  rfl

/-- Coordinate evaluation of `bitToBpsk`. -/
@[simp, grind =]
lemma bitToBpsk_apply {N : ℕ} (z : Fin N → Bool) (k : Fin N) :
    bitToBpsk z k = QuantumInformation.bitSpin (z k) :=
  rfl

/-- Algebraic formula $s_k = 1 - 2 z_k$ for the qubit-to-BPSK coordinate mapping. -/
lemma bitToBpsk_eq_one_sub_two_ite {N : ℕ} (z : Fin N → Bool) (k : Fin N) :
    bitToBpsk z k = 1 - 2 * (if z k then 1 else 0) :=
  QuantumInformation.bitSpin_eq_one_sub_two_ite (z k)

/-- Every bitstring $z \in \{0, 1\}^N$ maps under `bitToBpsk` to a legitimate BPSK vector in
$\{-1, +1\}^N$. -/
lemma isBpskVec_bitToBpsk {N : ℕ} (z : Fin N → Bool) :
    IsBpskVec (bitToBpsk z) := by
  intro k
  cases h : z k <;> simp [h]

/-- The qubit-to-BPSK encoding map `bitToBpsk` is injective. -/
lemma bitToBpsk_injective {N : ℕ} :
    Function.Injective (bitToBpsk (N := N)) := by
  intro z₁ z₂ h
  funext k
  have hk := congrFun h k
  cases h1 : z₁ k <;> cases h2 : z₂ k <;> simp [h1, h2] at hk ⊢ <;> norm_num at hk

/-- Bijection $g : \{0, 1\}^N \simeq \{-1, +1\}^N$ between $N$-qubit computational-basis bitstrings
and $N$-antenna BPSK symbol vectors. -/
noncomputable def bitToBpskEquiv (N : ℕ) :
    (Fin N → Bool) ≃ {s : Fin N → ℝ // IsBpskVec s} where
  toFun z := ⟨bitToBpsk z, isBpskVec_bitToBpsk z⟩
  invFun s := fun k ↦ decide (s.1 k < 0)
  left_inv z := by
    funext k
    cases h : z k <;> norm_num [h]
  right_inv s := by
    ext k
    rcases s.2 k with h | h <;> norm_num [h]

/-- Underlying BPSK vector of `bitToBpskEquiv N z`. -/
@[simp, grind =]
lemma bitToBpskEquiv_apply {N : ℕ} (z : Fin N → Bool) :
    (bitToBpskEquiv N z).1 = bitToBpsk z :=
  rfl

/-- Inverse evaluation of `bitToBpskEquiv N` at index $k$. -/
@[simp, grind =]
lemma bitToBpskEquiv_symm_apply {N : ℕ} (s : {s : Fin N → ℝ // IsBpskVec s}) (k : Fin N) :
    (bitToBpskEquiv N).symm s k = decide (s.1 k < 0) :=
  rfl

/-- Applying `bitToBpsk` to `(bitToBpskEquiv N).symm s` recovers `s.1`. -/
@[simp]
lemma bitToBpsk_bitToBpskEquiv_symm {N : ℕ} (s : {s : Fin N → ℝ // IsBpskVec s}) :
    bitToBpsk ((bitToBpskEquiv N).symm s) = s.1 :=
  congrArg Subtype.val ((bitToBpskEquiv N).apply_symm_apply s)

/-- For every MIMO channel matrix $\mathbf{H}$ and received vector $\mathbf{y}$, there exists an
ML-optimal BPSK vector $\mathbf{s}^* \in \{-1, +1\}^{M_t}$. -/
theorem exists_isMLOptimal {M_r M_t : ℕ} (H : Matrix (Fin M_r) (Fin M_t) ℝ)
    (y : Fin M_r → ℝ) :
    ∃ sStar, IsMLOptimal H y sStar := by
  obtain ⟨zStar, _, hzStar⟩ :=
    Finset.exists_min_image Finset.univ
      (fun z : Fin M_t → Bool ↦ mlSquaredError H y (bitToBpsk z)) Finset.univ_nonempty
  refine ⟨bitToBpsk zStar, isBpskVec_bitToBpsk zStar, fun s hs ↦ ?_⟩
  have h1 := hzStar ((bitToBpskEquiv M_t).symm ⟨s, hs⟩) (Finset.mem_univ _)
  simpa using h1

/-- Dimension of the $N$-qubit quantum Hilbert space:
$\dim_{\mathbb{C}} \mathrm{QubitSpace}(N) = 2^N$. -/
theorem finrank_qubitSpace (N : ℕ) :
    Module.finrank ℂ (QuantumInformation.QubitSpace N) = 2 ^ N := by
  rw [finrank_euclideanSpace, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Canonical $2^N$-element computational orthonormal basis $\{|z\rangle : z \in \{0, 1\}^N\}$ of
`QuantumInformation.QubitSpace N`. -/
noncomputable def ketBasis (N : ℕ) :
    OrthonormalBasis (Fin N → Bool) ℂ (QuantumInformation.QubitSpace N) :=
  EuclideanSpace.basisFun (Fin N → Bool) ℂ

/-- Evaluation of `ketBasis N` at bitstring $z$ recovers `QuantumInformation.ket z`. -/
@[simp, grind =]
lemma ketBasis_apply (N : ℕ) (z : Fin N → Bool) :
    ketBasis N z = QuantumInformation.ket z :=
  (QuantumInformation.ket_eq_basisFun z).symm

/-- Each Pauli-$Z$ operator $\sigma_z^{(k)}$ acts on computational-basis ket $|z\rangle$ by the
BPSK spin eigenvalue $g(z)_k = 1 - 2z_k$. -/
lemma pauliZOp_ket_bitToBpsk {N : ℕ} (k : Fin N) (z : Fin N → Bool) :
    QuantumInformation.pauliZOp k (QuantumInformation.ket z) =
      (bitToBpsk z k : ℂ) • QuantumInformation.ket z := by
  rw [QuantumInformation.pauliZOp_ket, bitToBpsk_apply]

/-- Pseudo-Boolean ML objective $f(|z\rangle) = f(g(z))$ on $N$-qubit bitstrings
$z : \mathrm{Fin}\,N \to \mathrm{Bool}$. -/
def mlBitObjective {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (c : ℝ)
    (z : Fin N → Bool) : ℝ :=
  mlBpskObjective A b c (bitToBpsk z)

/-- Definitional expansion of `mlBitObjective`. -/
lemma mlBitObjective_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (c : ℝ) :
    mlBitObjective A b c = fun z ↦ mlBpskObjective A b c (bitToBpsk z) :=
  rfl

/-- Pointwise evaluation of `mlBitObjective`. -/
@[simp, grind =]
lemma mlBitObjective_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (c : ℝ)
    (z : Fin N → Bool) :
    mlBitObjective A b c z = mlBpskObjective A b c (bitToBpsk z) :=
  rfl

/-- The $N$-qubit Ising problem Hamiltonian
$H_f = \sum_{k < l} 2 A_{k,l} \sigma_z^{(k)} \sigma_z^{(l)} - \sum_{k} 2 b_k \sigma_z^{(k)} +
(c + \sum_k A_{k,k})\,\mathrm{id}$ encoding the BPSK maximum likelihood objective on
`QuantumInformation.QubitSpace N`. -/
def mlProblemHamiltonian {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (c : ℝ) :
    QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N :=
  (∑ k : Fin N, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l),
    ((2 * A k l : ℝ) : ℂ) •
      ((QuantumInformation.pauliZOp k).comp (QuantumInformation.pauliZOp l))) -
    (∑ k : Fin N, ((2 * b k : ℝ) : ℂ) • QuantumInformation.pauliZOp k) +
    ((c + ∑ k : Fin N, A k k : ℝ) : ℂ) • LinearMap.id

/-- Definitional expansion of `mlProblemHamiltonian`. -/
lemma mlProblemHamiltonian_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (c : ℝ) :
    mlProblemHamiltonian A b c =
      (∑ k : Fin N, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l),
        ((2 * A k l : ℝ) : ℂ) •
          ((QuantumInformation.pauliZOp k).comp (QuantumInformation.pauliZOp l))) -
        (∑ k : Fin N, ((2 * b k : ℝ) : ℂ) • QuantumInformation.pauliZOp k) +
        ((c + ∑ k : Fin N, A k k : ℝ) : ℂ) • LinearMap.id :=
  rfl

/-- **Diagonal Basis Operator Representation of the ML Problem Hamiltonian**:
$H_f = \mathrm{diagBasisOp}(f(|z\rangle))$. -/
theorem mlProblemHamiltonian_eq_diagBasisOp {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (c : ℝ) :
    mlProblemHamiltonian A b c =
      QuantumInformation.diagBasisOp (mlBitObjective A b c) := by
  rw [mlProblemHamiltonian_def]
  have hquad :
      (∑ k : Fin N, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l),
        ((2 * A k l : ℝ) : ℂ) •
          ((QuantumInformation.pauliZOp k).comp (QuantumInformation.pauliZOp l))) =
        QuantumInformation.diagBasisOp (fun z ↦
          ∑ k : Fin N, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l),
            2 * A k l * (bitToBpsk z k * bitToBpsk z l)) := by
    have hinner : ∀ k : Fin N,
        (∑ l ∈ Finset.univ.filter (fun l ↦ k < l),
          ((2 * A k l : ℝ) : ℂ) •
            ((QuantumInformation.pauliZOp k).comp (QuantumInformation.pauliZOp l))) =
          QuantumInformation.diagBasisOp (fun z ↦
            ∑ l ∈ Finset.univ.filter (fun l ↦ k < l),
              2 * A k l * (bitToBpsk z k * bitToBpsk z l)) := fun k ↦ by
      rw [← QuantumInformation.sum_diagBasisOp]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [QuantumInformation.pauliZOp_eq_diagBasisOp, QuantumInformation.pauliZOp_eq_diagBasisOp,
        QuantumInformation.diagBasisOp_comp, ← QuantumInformation.diagBasisOp_smul]
      rfl
    simp_rw [hinner]
    exact QuantumInformation.sum_diagBasisOp Finset.univ _
  have hlin :
      (∑ k : Fin N, ((2 * b k : ℝ) : ℂ) • QuantumInformation.pauliZOp k) =
        QuantumInformation.diagBasisOp (fun z ↦ ∑ k : Fin N, 2 * b k * bitToBpsk z k) := by
    rw [← QuantumInformation.sum_diagBasisOp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [QuantumInformation.pauliZOp_eq_diagBasisOp, ← QuantumInformation.diagBasisOp_smul]
    rfl
  have hconst :
      ((c + ∑ k : Fin N, A k k : ℝ) : ℂ) •
        (LinearMap.id : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N) =
        QuantumInformation.diagBasisOp (fun _ ↦ c + ∑ k : Fin N, A k k) := by
    rw [← QuantumInformation.diagBasisOp_one, ← QuantumInformation.diagBasisOp_smul]
    ext ψ z
    simp
  rw [hquad, hlin, hconst, ← QuantumInformation.diagBasisOp_sub,
    ← QuantumInformation.diagBasisOp_add]
  congr 1
  funext z
  simp [mlBitObjective_apply, mlBpskObjective_def, add_assoc]

/-- The ML problem Hamiltonian $H_f$ is symmetric (Hermitian) on `QubitSpace N`. -/
lemma isSymmetric_mlProblemHamiltonian {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (c : ℝ) :
    (mlProblemHamiltonian A b c).IsSymmetric := by
  rw [mlProblemHamiltonian_eq_diagBasisOp]
  exact QuantumInformation.isSymmetric_diagBasisOp _

/-- **Eigenvalue Verification for the ML Problem Hamiltonian**: every computational basis ket
$|z\rangle$ is an eigenvector of $H_f$ with eigenvalue $f(|z\rangle)$,
$H_f|z\rangle = f(|z\rangle)|z\rangle$. -/
theorem mlProblemHamiltonian_ket {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (c : ℝ) (z : Fin N → Bool) :
    mlProblemHamiltonian A b c (QuantumInformation.ket z) =
      (mlBitObjective A b c z : ℂ) • QuantumInformation.ket z := by
  rw [mlProblemHamiltonian_eq_diagBasisOp, QuantumInformation.diagBasisOp_ket]

/-- For the MIMO Gram parameters $\mathbf{A} = \mathbf{H}^{\mathsf{T}}\mathbf{H}$,
$\mathbf{b} = \mathbf{H}^{\mathsf{T}}\mathbf{y}$, and $c = \mathbf{y}^{\mathsf{T}}\mathbf{y}$,
every computational basis ket $|z\rangle$ is an eigenvector of $H_f$ whose eigenvalue is the exact
MIMO ML squared Euclidean error $\|\mathbf{y} - \mathbf{H}g(z)\|^2$. -/
theorem mlProblemHamiltonian_gramMatrix_ket {M_r M_t : ℕ}
    (H : Matrix (Fin M_r) (Fin M_t) ℝ) (y : Fin M_r → ℝ) (z : Fin M_t → Bool) :
    mlProblemHamiltonian (gramMatrix H) (matchedFilterVec H y) (receivedEnergy y)
      (QuantumInformation.ket z) =
      (mlSquaredError H y (bitToBpsk z) : ℂ) • QuantumInformation.ket z := by
  rw [mlProblemHamiltonian_ket, mlBitObjective_apply,
    ← mlSquaredError_eq_mlBpskObjective H y (isBpskVec_bitToBpsk z)]

/-- The real quantum expectation value of $H_f$ in a computational basis ket $|z\rangle$ equals
$f(|z\rangle)$. -/
theorem expectationValue_mlProblemHamiltonian_ket {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (c : ℝ) (z : Fin N → Bool) :
    QuantumInformation.expectationValue (mlProblemHamiltonian A b c) (QuantumInformation.ket z) =
      mlBitObjective A b c z := by
  rw [mlProblemHamiltonian_eq_diagBasisOp, QuantumInformation.expectationValue_diagBasisOp_ket]

/-- **Ground-State Equivalence for MIMO ML Detection**: a bitstring $z^* \in \{0, 1\}^{M_t}$ encodes
an ML-optimal BPSK vector $g(z^*) \in \{-1, +1\}^{M_t}$ if and only if $|z^*\rangle$ minimizes the
quantum expectation value $\langle \psi | H_f | \psi \rangle$ over all normalized quantum states
$\psi \in \mathrm{QubitSpace}(M_t)$. -/
theorem isMLOptimal_bitToBpsk_iff_ground_ket {M_r M_t : ℕ}
    (H : Matrix (Fin M_r) (Fin M_t) ℝ) (y : Fin M_r → ℝ) (zStar : Fin M_t → Bool) :
    IsMLOptimal H y (bitToBpsk zStar) ↔
      ∀ ψ : QuantumInformation.QubitSpace M_t, QuantumInformation.IsNormalizedState ψ →
        QuantumInformation.expectationValue
          (mlProblemHamiltonian (gramMatrix H) (matchedFilterVec H y) (receivedEnergy y))
          (QuantumInformation.ket zStar) ≤
        QuantumInformation.expectationValue
          (mlProblemHamiltonian (gramMatrix H) (matchedFilterVec H y) (receivedEnergy y)) ψ := by
  refine ⟨fun hOpt ψ hψ ↦ ?_, fun hGround ↦ ⟨isBpskVec_bitToBpsk zStar, fun s hs ↦ ?_⟩⟩
  · rw [mlProblemHamiltonian_eq_diagBasisOp, QuantumInformation.expectationValue_diagBasisOp_ket]
    refine QuantumInformation.le_expectationValue_diagBasisOp (fun z ↦ ?_) hψ
    rw [mlBitObjective_apply, mlBitObjective_apply,
      ← mlSquaredError_eq_mlBpskObjective H y (isBpskVec_bitToBpsk zStar),
      ← mlSquaredError_eq_mlBpskObjective H y (isBpskVec_bitToBpsk z)]
    exact hOpt.2 (bitToBpsk z) (isBpskVec_bitToBpsk z)
  · let z : Fin M_t → Bool := (bitToBpskEquiv M_t).symm ⟨s, hs⟩
    have hz : bitToBpsk z = s := bitToBpsk_bitToBpskEquiv_symm ⟨s, hs⟩
    have hle := hGround (QuantumInformation.ket z) (QuantumInformation.isNormalizedState_ket z)
    rw [expectationValue_mlProblemHamiltonian_ket, expectationValue_mlProblemHamiltonian_ket,
      mlBitObjective_apply, mlBitObjective_apply,
      ← mlSquaredError_eq_mlBpskObjective H y (isBpskVec_bitToBpsk zStar),
      ← mlSquaredError_eq_mlBpskObjective H y (isBpskVec_bitToBpsk z), hz] at hle
    exact hle

end Papers.arxiv_2107_05020
