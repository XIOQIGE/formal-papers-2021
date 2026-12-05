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

public import Papers.arxiv_2107_05020.SystemModel

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Multi-User Encodings and Transverse-Field Mixer Spectrum

This module formalizes Proposition 2 (Appendix B) and Section III-C of `arXiv:2107.05020v1` under
standard Lean axioms:
1. Multi-user SISO ($K$-qubit) and multi-user MIMO ($KN$-qubit) ML detection reductions to the
   Ising problem Hamiltonian $H_f$, eigenvalue identities, ground-state equivalences, and qubit
   count verification (Proposition 2, Appendix B).
2. The initial uniform superposition state $|\psi(0)\rangle = |+\rangle^{\otimes N}$ and the
   minus product eigenstate $|-\rangle^{\otimes N}$ of the transverse mixer Hamiltonian
   $H_B = \sum_{k=1}^N \sigma_x^{(k)}$, sharp Rayleigh–Ritz spectral bounds $[-N, N]$, variational
   ground-state characterizations for $+H_B$ and $-H_B$, and counterexamples to the source claim
   that $|\psi(0)\rangle$ is the ground state of $+H_B$ with two-qubit eigenvalue $-1$.

## Main declarations

- `Papers.arxiv_2107_05020.sisoReceivedSignal`, `Papers.arxiv_2107_05020.sisoSquaredError`,
  `Papers.arxiv_2107_05020.sisoGramMatrix`, `Papers.arxiv_2107_05020.sisoMatchedFilterVec`,
  `Papers.arxiv_2107_05020.IsSisoMLOptimal`, `Papers.arxiv_2107_05020.sisoProblemHamiltonian`,
  `Papers.arxiv_2107_05020.sisoSquaredError_eq_mlBpskObjective`,
  `Papers.arxiv_2107_05020.sisoProblemHamiltonian_ket`,
  `Papers.arxiv_2107_05020.isSisoMLOptimal_bitToBpsk_iff_ground_ket`:
  multi-user SISO ML detection reduction to the $K$-qubit problem Hamiltonian.
- `Papers.arxiv_2107_05020.muMimoChannel`, `Papers.arxiv_2107_05020.muMimoSignal`,
  `Papers.arxiv_2107_05020.muMimoReceivedSignal`,
  `Papers.arxiv_2107_05020.muMimoSquaredError`, `Papers.arxiv_2107_05020.IsMuMimoMLOptimal`,
  `Papers.arxiv_2107_05020.muMimoProblemHamiltonian`,
  `Papers.arxiv_2107_05020.muMimoSquaredError_eq_mlBpskObjective`,
  `Papers.arxiv_2107_05020.muMimoProblemHamiltonian_ket`,
  `Papers.arxiv_2107_05020.isMuMimoMLOptimal_iff_ground_ket`:
  $K$-user $N$-antenna multi-user MIMO reduction to the $KN$-qubit problem Hamiltonian.
- `Papers.arxiv_2107_05020.initialUniformState`, `Papers.arxiv_2107_05020.minusProductState`,
  `Papers.arxiv_2107_05020.qaoaMixerHamiltonian_initialUniformState`,
  `Papers.arxiv_2107_05020.qaoaMixerHamiltonian_minusProductState`,
  `Papers.arxiv_2107_05020.neg_nat_le_expectationValue_qaoaMixerHamiltonian`,
  `Papers.arxiv_2107_05020.expectationValue_qaoaMixerHamiltonian_le_nat`,
  `Papers.arxiv_2107_05020.isGroundState_qaoaMixerHamiltonian_minusProductState`,
  `Papers.arxiv_2107_05020.isGroundState_neg_qaoaMixerHamiltonian_initialUniformState`,
  `Papers.arxiv_2107_05020.qaoaMixerHamiltonian_initialUniformState_two_ne_neg_one`,
  `Papers.arxiv_2107_05020.expectationValue_qaoaMixerHamiltonian_minusProductState_two_lt`:
  initial uniform state, minus product state, transverse mixer spectrum $[-N, N]$, and ground-state
  resolutions.

## Source correspondence

- `qaoa_ml.tex`:
  - Section III-A Proposition 2 and Appendix B (`\label{Appdx:B}`,
    Eqs. (B.1)–(B.6)):
    `sisoReceivedSignal`, `sisoSquaredError`, `sisoGramMatrix`, `sisoMatchedFilterVec`,
    `IsSisoMLOptimal`, `sisoSquaredError_eq_mlBpskObjective`, `sisoProblemHamiltonian`,
    `sisoProblemHamiltonian_ket`, `isSisoMLOptimal_bitToBpsk_iff_ground_ket`,
    `muMimoChannel`, `muMimoSignal`, `muMimoReceivedSignal`, `muMimoReceivedSignal_eq`,
    `isBpskVec_muMimoSignal_iff`, `muMimoSquaredError`, `muMimoSquaredError_eq_mlSquaredError`,
    `muMimoSquaredError_eq_mlBpskObjective`, `IsMuMimoMLOptimal`, `muMimoProblemHamiltonian`,
    `muMimoProblemHamiltonian_ket`, `isMuMimoMLOptimal_iff_ground_ket`, `finrank_muMimoQubitSpace`
  - Section III-C and Section IV-C:
    `initialUniformState`, `initialUniformState_eq_sum_ket`, `bornProb_initialUniformState`,
    `isNormalizedState_initialUniformState`, `pauliXOp_initialUniformState`,
    `qaoaMixerHamiltonian_initialUniformState`, `minusProductState`, `bornProb_minusProductState`,
    `isNormalizedState_minusProductState`, `pauliXOp_minusProductState`,
    `qaoaMixerHamiltonian_minusProductState`,
    `expectationValue_qaoaMixerHamiltonian_initialUniformState`,
    `expectationValue_qaoaMixerHamiltonian_minusProductState`,
    `abs_expectationValue_pauliXOp_le_one`, `neg_nat_le_expectationValue_qaoaMixerHamiltonian`,
    `expectationValue_qaoaMixerHamiltonian_le_nat`,
    `isGroundState_qaoaMixerHamiltonian_minusProductState`,
    `isGroundState_neg_qaoaMixerHamiltonian_initialUniformState`,
    `qaoaMixerHamiltonian_initialUniformState_two_ne_neg_one`,
    `expectationValue_qaoaMixerHamiltonian_minusProductState_two_lt`

## Formalization Notes

- **Section III-C (lines 318–325) and Section IV-C (line 430), ground state and minimum eigenvalue
  of $H_B = \sum_{k=1}^N \sigma_x^{(k)}$**:
  Since $|x_k = 0\rangle = \frac{1}{\sqrt{2}}(|0\rangle + |1\rangle)$ satisfies
  $\sigma_x^{(k)}|x_k = 0\rangle = +1\,|x_k = 0\rangle$, $|\psi(0)\rangle = |+\rangle^{\otimes N}$
  has eigenvalue $+N$ under $H_B$ ($+2$ for $N = 2$, not $-1$) and is the ground state of $-H_B$.
  The ground state of $+H_B$ is $|-\rangle^{\otimes N}$ with minimum eigenvalue $-N$ ($-2$ for
  $N = 2$). Verified in `qaoaMixerHamiltonian_initialUniformState`,
  `qaoaMixerHamiltonian_minusProductState`,
  `qaoaMixerHamiltonian_initialUniformState_two_ne_neg_one`,
  and `expectationValue_qaoaMixerHamiltonian_minusProductState_two_lt`.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2107_05020

/-! ### Proposition 2 and Appendix B: Multi-User SISO and Multi-User MIMO Encodings -/

/-- Received scalar signal $y = \sum_{k=1}^K h_k s_k + n = \mathbf{h}^{\mathsf{T}}\mathbf{s} + n$
for a $K$-user single-input single-output (SISO) multiple-access channel. -/
def sisoReceivedSignal {K : ℕ} (h : Fin K → ℝ) (s : Fin K → ℝ) (n : ℝ) : ℝ :=
  h ⬝ᵥ s + n

/-- Definitional expansion of `sisoReceivedSignal`. -/
lemma sisoReceivedSignal_def {K : ℕ} (h : Fin K → ℝ) (s : Fin K → ℝ) (n : ℝ) :
    sisoReceivedSignal h s n = h ⬝ᵥ s + n :=
  rfl

/-- Multi-user SISO maximum likelihood squared error $(y - \mathbf{h}^{\mathsf{T}}\mathbf{s})^2$. -/
def sisoSquaredError {K : ℕ} (h : Fin K → ℝ) (y : ℝ) (s : Fin K → ℝ) : ℝ :=
  (y - h ⬝ᵥ s) ^ 2

/-- Definitional expansion of `sisoSquaredError`. -/
lemma sisoSquaredError_def {K : ℕ} (h : Fin K → ℝ) (y : ℝ) (s : Fin K → ℝ) :
    sisoSquaredError h y s = (y - h ⬝ᵥ s) ^ 2 :=
  rfl

/-- The multi-user SISO squared error is always nonnegative. -/
lemma sisoSquaredError_nonneg {K : ℕ} (h : Fin K → ℝ) (y : ℝ) (s : Fin K → ℝ) :
    0 ≤ sisoSquaredError h y s :=
  sq_nonneg _

/-- Rank-one SISO Gram matrix $\mathbf{A} = \mathbf{h}\mathbf{h}^{\mathsf{T}} \in
\mathbb{R}^{K \times K}$ with entries $A_{k,l} = h_k h_l$. -/
def sisoGramMatrix {K : ℕ} (h : Fin K → ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  Matrix.of fun k l ↦ h k * h l

/-- Definitional expansion of `sisoGramMatrix`. -/
lemma sisoGramMatrix_def {K : ℕ} (h : Fin K → ℝ) :
    sisoGramMatrix h = Matrix.of fun k l ↦ h k * h l :=
  rfl

/-- Entrywise evaluation of `sisoGramMatrix`. -/
@[simp, grind =]
lemma sisoGramMatrix_apply {K : ℕ} (h : Fin K → ℝ) (k l : Fin K) :
    sisoGramMatrix h k l = h k * h l :=
  rfl

/-- The rank-one SISO Gram matrix $\mathbf{A} = \mathbf{h}\mathbf{h}^{\mathsf{T}}$ is symmetric. -/
lemma isSymm_sisoGramMatrix {K : ℕ} (h : Fin K → ℝ) :
    (sisoGramMatrix h).IsSymm := by
  ext k l
  simp [mul_comm]

/-- SISO matched-filter vector $\mathbf{b} = y\mathbf{h} \in \mathbb{R}^K$. -/
def sisoMatchedFilterVec {K : ℕ} (h : Fin K → ℝ) (y : ℝ) : Fin K → ℝ :=
  fun k ↦ y * h k

/-- Definitional expansion of `sisoMatchedFilterVec`. -/
lemma sisoMatchedFilterVec_def {K : ℕ} (h : Fin K → ℝ) (y : ℝ) :
    sisoMatchedFilterVec h y = fun k ↦ y * h k :=
  rfl

/-- Coordinate evaluation of `sisoMatchedFilterVec`. -/
@[simp, grind =]
lemma sisoMatchedFilterVec_apply {K : ℕ} (h : Fin K → ℝ) (y : ℝ) (k : Fin K) :
    sisoMatchedFilterVec h y k = y * h k :=
  rfl

/-- Predicate asserting that $\mathbf{s}^* \in \{-1, +1\}^K$ is an ML-optimal BPSK vector for the
$K$-user SISO multiple-access channel. -/
def IsSisoMLOptimal {K : ℕ} (h : Fin K → ℝ) (y : ℝ) (sStar : Fin K → ℝ) : Prop :=
  IsBpskVec sStar ∧ ∀ s, IsBpskVec s → sisoSquaredError h y sStar ≤ sisoSquaredError h y s

/-- Unfolding characterization of `IsSisoMLOptimal`. -/
@[simp, grind =]
lemma isSisoMLOptimal_iff {K : ℕ} (h : Fin K → ℝ) (y : ℝ) (sStar : Fin K → ℝ) :
    IsSisoMLOptimal h y sStar ↔
      IsBpskVec sStar ∧ ∀ s, IsBpskVec s → sisoSquaredError h y sStar ≤ sisoSquaredError h y s :=
  Iff.rfl

/-- **Multi-User SISO Reduction to the BPSK Ising Objective**: for any $K$-user channel vector
$\mathbf{h} \in \mathbb{R}^K$, received scalar $y \in \mathbb{R}$, and BPSK symbol vector
$\mathbf{s} \in \{-1, +1\}^K$, $(y - \mathbf{h}^{\mathsf{T}}\mathbf{s})^2$ coincides with
`mlBpskObjective (sisoGramMatrix h) (sisoMatchedFilterVec h y) (y ^ 2) s`. -/
theorem sisoSquaredError_eq_mlBpskObjective {K : ℕ} (h : Fin K → ℝ) (y : ℝ)
    {s : Fin K → ℝ} (hs : IsBpskVec s) :
    sisoSquaredError h y s =
      mlBpskObjective (sisoGramMatrix h) (sisoMatchedFilterVec h y) (y ^ 2) s := by
  rw [← mlQuadExpansion_eq_mlBpskObjective (isSymm_sisoGramMatrix h) _ _ hs,
    sisoSquaredError, mlQuadExpansion_def, dotProduct]
  have hsq :
      (y - ∑ k : Fin K, h k * s k) ^ 2 =
        (∑ k : Fin K, h k * s k) * (∑ l : Fin K, h l * s l) -
          2 * y * (∑ k : Fin K, h k * s k) + y ^ 2 := by ring
  rw [hsq]
  congr 1
  congr 1
  · simp_rw [Finset.sum_mul, Finset.mul_sum, sisoGramMatrix_apply]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sisoMatchedFilterVec_apply]
    ring

/-- The $K$-qubit Ising problem Hamiltonian for multi-user SISO ML detection on `QubitSpace K`. -/
def sisoProblemHamiltonian {K : ℕ} (h : Fin K → ℝ) (y : ℝ) :
    QuantumInformation.QubitSpace K →ₗ[ℂ] QuantumInformation.QubitSpace K :=
  mlProblemHamiltonian (sisoGramMatrix h) (sisoMatchedFilterVec h y) (y ^ 2)

/-- Definitional expansion of `sisoProblemHamiltonian`. -/
lemma sisoProblemHamiltonian_def {K : ℕ} (h : Fin K → ℝ) (y : ℝ) :
    sisoProblemHamiltonian h y =
      mlProblemHamiltonian (sisoGramMatrix h) (sisoMatchedFilterVec h y) (y ^ 2) :=
  rfl

/-- Eigenvalue action of the multi-user SISO problem Hamiltonian on computational-basis ket
$|z\rangle \in \mathrm{QubitSpace}(K)$. -/
theorem sisoProblemHamiltonian_ket {K : ℕ} (h : Fin K → ℝ) (y : ℝ) (z : Fin K → Bool) :
    sisoProblemHamiltonian h y (QuantumInformation.ket z) =
      (sisoSquaredError h y (bitToBpsk z) : ℂ) • QuantumInformation.ket z := by
  rw [sisoProblemHamiltonian_def, mlProblemHamiltonian_ket, mlBitObjective_apply,
    ← sisoSquaredError_eq_mlBpskObjective h y (isBpskVec_bitToBpsk z)]

/-- **Ground-State Equivalence for Multi-User SISO ML Detection**: a bitstring
$z^* \in \{0, 1\}^K$ encodes an ML-optimal BPSK vector if and only if $|z^*\rangle$ minimizes
$\langle \psi | H_f^{\mathrm{SISO}} | \psi \rangle$ over normalized states in `QubitSpace K`. -/
theorem isSisoMLOptimal_bitToBpsk_iff_ground_ket {K : ℕ} (h : Fin K → ℝ) (y : ℝ)
    (zStar : Fin K → Bool) :
    IsSisoMLOptimal h y (bitToBpsk zStar) ↔
      ∀ ψ : QuantumInformation.QubitSpace K, QuantumInformation.IsNormalizedState ψ →
        QuantumInformation.expectationValue (sisoProblemHamiltonian h y)
          (QuantumInformation.ket zStar) ≤
        QuantumInformation.expectationValue (sisoProblemHamiltonian h y) ψ := by
  refine ⟨fun hOpt ψ hψ ↦ ?_, fun hGround ↦ ⟨isBpskVec_bitToBpsk zStar, fun s hs ↦ ?_⟩⟩
  · rw [sisoProblemHamiltonian_def, mlProblemHamiltonian_eq_diagBasisOp,
      QuantumInformation.expectationValue_diagBasisOp_ket]
    refine QuantumInformation.le_expectationValue_diagBasisOp (fun z ↦ ?_) hψ
    rw [mlBitObjective_apply, mlBitObjective_apply,
      ← sisoSquaredError_eq_mlBpskObjective h y (isBpskVec_bitToBpsk zStar),
      ← sisoSquaredError_eq_mlBpskObjective h y (isBpskVec_bitToBpsk z)]
    exact hOpt.2 (bitToBpsk z) (isBpskVec_bitToBpsk z)
  · let z : Fin K → Bool := (bitToBpskEquiv K).symm ⟨s, hs⟩
    have hz : bitToBpsk z = s := bitToBpsk_bitToBpskEquiv_symm ⟨s, hs⟩
    have hle := hGround (QuantumInformation.ket z) (QuantumInformation.isNormalizedState_ket z)
    rw [sisoProblemHamiltonian_def, expectationValue_mlProblemHamiltonian_ket,
      expectationValue_mlProblemHamiltonian_ket, mlBitObjective_apply, mlBitObjective_apply,
      ← sisoSquaredError_eq_mlBpskObjective h y (isBpskVec_bitToBpsk zStar),
      ← sisoSquaredError_eq_mlBpskObjective h y (isBpskVec_bitToBpsk z), hz] at hle
    exact hle

/-- Stacked block channel matrix $\mathbf{H}_{\mathrm{stack}} \in \mathbb{R}^{N \times (KN)}$ for a
$K$-user $N$-antenna multi-user MIMO system with per-user channel matrices
$\mathbf{H}_k \in \mathbb{R}^{N \times N}$, indexed via `finProdFinEquiv`. -/
def muMimoChannel {K N : ℕ} (H_user : Fin K → Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin (K * N)) ℝ :=
  Matrix.of fun i idx ↦
    H_user (finProdFinEquiv.symm idx).1 i (finProdFinEquiv.symm idx).2

/-- Entrywise evaluation of `muMimoChannel`. -/
@[simp, grind =]
lemma muMimoChannel_apply {K N : ℕ} (H_user : Fin K → Matrix (Fin N) (Fin N) ℝ)
    (i : Fin N) (idx : Fin (K * N)) :
    muMimoChannel H_user i idx =
      H_user (finProdFinEquiv.symm idx).1 i (finProdFinEquiv.symm idx).2 :=
  rfl

/-- Stacked transmitted signal vector $\mathbf{s}_{\mathrm{stack}} \in \mathbb{R}^{KN}$ for a
$K$-user $N$-antenna multi-user MIMO system with per-user signal vectors
$\mathbf{s}_k \in \mathbb{R}^N$, indexed via `finProdFinEquiv`. -/
def muMimoSignal {K N : ℕ} (s_user : Fin K → Fin N → ℝ) : Fin (K * N) → ℝ :=
  fun idx ↦ s_user (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2

/-- Coordinate evaluation of `muMimoSignal`. -/
@[simp, grind =]
lemma muMimoSignal_apply {K N : ℕ} (s_user : Fin K → Fin N → ℝ) (idx : Fin (K * N)) :
    muMimoSignal s_user idx =
      s_user (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 :=
  rfl

/-- Multi-user MIMO received signal $\mathbf{y} = \sum_{k=1}^K \mathbf{H}_k \mathbf{s}_k +
\mathbf{n} \in \mathbb{R}^N$. -/
def muMimoReceivedSignal {K N : ℕ} (H_user : Fin K → Matrix (Fin N) (Fin N) ℝ)
    (s_user : Fin K → Fin N → ℝ) (n : Fin N → ℝ) : Fin N → ℝ :=
  (∑ k : Fin K, (H_user k).mulVec (s_user k)) + n

/-- Definitional expansion of `muMimoReceivedSignal`. -/
lemma muMimoReceivedSignal_def {K N : ℕ} (H_user : Fin K → Matrix (Fin N) (Fin N) ℝ)
    (s_user : Fin K → Fin N → ℝ) (n : Fin N → ℝ) :
    muMimoReceivedSignal H_user s_user n =
      (∑ k : Fin K, (H_user k).mulVec (s_user k)) + n :=
  rfl

/-- Multiplying the stacked $N \times KN$ channel matrix `muMimoChannel H_user` by the stacked
$KN$-dimensional signal vector `muMimoSignal s_user` equals the sum of per-user products
$\sum_{k=1}^K \mathbf{H}_k \mathbf{s}_k$. -/
theorem muMimoChannel_mulVec_muMimoSignal {K N : ℕ}
    (H_user : Fin K → Matrix (Fin N) (Fin N) ℝ) (s_user : Fin K → Fin N → ℝ) :
    (muMimoChannel H_user).mulVec (muMimoSignal s_user) =
      ∑ k : Fin K, (H_user k).mulVec (s_user k) := by
  funext i
  rw [Matrix.mulVec, dotProduct, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp [muMimoChannel_apply, muMimoSignal_apply, Matrix.mulVec, dotProduct]

/-- **Multi-User MIMO Stacked Channel Equivalence**:
$\sum_{k=1}^K \mathbf{H}_k \mathbf{s}_k + \mathbf{n} =
\mathbf{H}_{\mathrm{stack}} \mathbf{s}_{\mathrm{stack}} + \mathbf{n}$. -/
theorem muMimoReceivedSignal_eq {K N : ℕ}
    (H_user : Fin K → Matrix (Fin N) (Fin N) ℝ) (s_user : Fin K → Fin N → ℝ)
    (n : Fin N → ℝ) :
    muMimoReceivedSignal H_user s_user n =
      mimoReceivedSignal (muMimoChannel H_user) (muMimoSignal s_user) n := by
  rw [muMimoReceivedSignal_def, mimoReceivedSignal_def, muMimoChannel_mulVec_muMimoSignal]

/-- The stacked signal vector `muMimoSignal s_user` belongs to $\{-1, +1\}^{KN}$ if and only if each
user's signal vector `s_user k` belongs to $\{-1, +1\}^N$. -/
theorem isBpskVec_muMimoSignal_iff {K N : ℕ} (s_user : Fin K → Fin N → ℝ) :
    IsBpskVec (muMimoSignal s_user) ↔ ∀ k : Fin K, IsBpskVec (s_user k) := by
  refine ⟨fun h k j ↦ ?_, fun h idx ↦ h (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2⟩
  simpa [muMimoSignal_apply] using h (finProdFinEquiv (k, j))

/-- Multi-user MIMO maximum likelihood squared Euclidean error
$\|\mathbf{y} - \sum_{k=1}^K \mathbf{H}_k \mathbf{s}_k\|^2$. -/
def muMimoSquaredError {K N : ℕ} (H_user : Fin K → Matrix (Fin N) (Fin N) ℝ)
    (y : Fin N → ℝ) (s_user : Fin K → Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (y i - (∑ k : Fin K, (H_user k).mulVec (s_user k)) i) ^ 2

/-- Definitional expansion of `muMimoSquaredError`. -/
lemma muMimoSquaredError_def {K N : ℕ} (H_user : Fin K → Matrix (Fin N) (Fin N) ℝ)
    (y : Fin N → ℝ) (s_user : Fin K → Fin N → ℝ) :
    muMimoSquaredError H_user y s_user =
      ∑ i : Fin N, (y i - (∑ k : Fin K, (H_user k).mulVec (s_user k)) i) ^ 2 :=
  rfl

/-- Predicate asserting that per-user BPSK vectors `sStar : Fin K → Fin N → ℝ` minimize the
multi-user MIMO ML squared Euclidean error. -/
def IsMuMimoMLOptimal {K N : ℕ} (H_user : Fin K → Matrix (Fin N) (Fin N) ℝ)
    (y : Fin N → ℝ) (sStar : Fin K → Fin N → ℝ) : Prop :=
  (∀ k, IsBpskVec (sStar k)) ∧
    ∀ s_user, (∀ k, IsBpskVec (s_user k)) →
      muMimoSquaredError H_user y sStar ≤ muMimoSquaredError H_user y s_user

/-- Unfolding characterization of `IsMuMimoMLOptimal`. -/
@[simp, grind =]
lemma isMuMimoMLOptimal_iff {K N : ℕ} (H_user : Fin K → Matrix (Fin N) (Fin N) ℝ)
    (y : Fin N → ℝ) (sStar : Fin K → Fin N → ℝ) :
    IsMuMimoMLOptimal H_user y sStar ↔
      (∀ k, IsBpskVec (sStar k)) ∧
        ∀ s_user, (∀ k, IsBpskVec (s_user k)) →
          muMimoSquaredError H_user y sStar ≤ muMimoSquaredError H_user y s_user :=
  Iff.rfl

/-- The multi-user MIMO ML squared error coincides with the single-user MIMO ML squared error of
the stacked channel `muMimoChannel H_user` and stacked signal `muMimoSignal s_user`. -/
theorem muMimoSquaredError_eq_mlSquaredError {K N : ℕ}
    (H_user : Fin K → Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ)
    (s_user : Fin K → Fin N → ℝ) :
    muMimoSquaredError H_user y s_user =
      mlSquaredError (muMimoChannel H_user) y (muMimoSignal s_user) := by
  rw [muMimoSquaredError_def, mlSquaredError_def, muMimoChannel_mulVec_muMimoSignal]

/-- **Multi-User MIMO Reduction to the $KN$-Qubit BPSK Ising Objective**: for any $K$-user
$N$-antenna channel matrices $\mathbf{H}_k \in \mathbb{R}^{N \times N}$, received vector
$\mathbf{y} \in \mathbb{R}^N$, and per-user BPSK symbol vectors $\mathbf{s}_k \in \{-1, +1\}^N$,
the multi-user MIMO ML squared error equals the $KN$-variable BPSK Ising objective
`mlBpskObjective` of the stacked channel `muMimoChannel H_user`. -/
theorem muMimoSquaredError_eq_mlBpskObjective {K N : ℕ}
    (H_user : Fin K → Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ)
    {s_user : Fin K → Fin N → ℝ} (hs : ∀ k, IsBpskVec (s_user k)) :
    muMimoSquaredError H_user y s_user =
      mlBpskObjective (gramMatrix (muMimoChannel H_user))
        (matchedFilterVec (muMimoChannel H_user) y) (receivedEnergy y)
        (muMimoSignal s_user) := by
  rw [muMimoSquaredError_eq_mlSquaredError,
    mlSquaredError_eq_mlBpskObjective _ _ ((isBpskVec_muMimoSignal_iff s_user).mpr hs)]

/-- The $KN$-qubit Ising problem Hamiltonian for $K$-user $N$-antenna MIMO ML detection. -/
def muMimoProblemHamiltonian {K N : ℕ} (H_user : Fin K → Matrix (Fin N) (Fin N) ℝ)
    (y : Fin N → ℝ) :
    QuantumInformation.QubitSpace (K * N) →ₗ[ℂ] QuantumInformation.QubitSpace (K * N) :=
  mlProblemHamiltonian (gramMatrix (muMimoChannel H_user))
    (matchedFilterVec (muMimoChannel H_user) y) (receivedEnergy y)

/-- Definitional expansion of `muMimoProblemHamiltonian`. -/
lemma muMimoProblemHamiltonian_def {K N : ℕ} (H_user : Fin K → Matrix (Fin N) (Fin N) ℝ)
    (y : Fin N → ℝ) :
    muMimoProblemHamiltonian H_user y =
      mlProblemHamiltonian (gramMatrix (muMimoChannel H_user))
        (matchedFilterVec (muMimoChannel H_user) y) (receivedEnergy y) :=
  rfl

/-- Hilbert-space dimension for $K$-user $N$-antenna MIMO detection requires $KN$ qubits:
$\dim_{\mathbb{C}} \mathrm{QubitSpace}(KN) = 2^{KN}$. -/
theorem finrank_muMimoQubitSpace (K N : ℕ) :
    Module.finrank ℂ (QuantumInformation.QubitSpace (K * N)) = 2 ^ (K * N) :=
  finrank_qubitSpace (K * N)

/-- Eigenvalue action of the multi-user MIMO problem Hamiltonian on computational-basis ket
$|z\rangle \in \mathrm{QubitSpace}(KN)$. -/
theorem muMimoProblemHamiltonian_ket {K N : ℕ}
    (H_user : Fin K → Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ) (z : Fin (K * N) → Bool) :
    muMimoProblemHamiltonian H_user y (QuantumInformation.ket z) =
      (muMimoSquaredError H_user y (fun k j ↦ bitToBpsk z (finProdFinEquiv (k, j))) : ℂ) •
        QuantumInformation.ket z := by
  have hsig : muMimoSignal (fun k j ↦ bitToBpsk z (finProdFinEquiv (k, j))) = bitToBpsk z := by
    funext idx
    rw [muMimoSignal_apply, Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
  rw [muMimoProblemHamiltonian_def, muMimoSquaredError_eq_mlSquaredError, hsig,
    mlProblemHamiltonian_gramMatrix_ket]

/-- **Ground-State Equivalence for Multi-User MIMO ML Detection**: a $KN$-qubit bitstring
$z^* \in \{0, 1\}^{KN}$ encodes ML-optimal per-user BPSK vectors if and only if $|z^*\rangle$
minimizes $\langle \psi | H_f^{\mathrm{MU}} | \psi \rangle$ over normalized states in
`QubitSpace (K * N)`. -/
theorem isMuMimoMLOptimal_iff_ground_ket {K N : ℕ}
    (H_user : Fin K → Matrix (Fin N) (Fin N) ℝ) (y : Fin N → ℝ)
    (zStar : Fin (K * N) → Bool) :
    IsMuMimoMLOptimal H_user y (fun k j ↦ bitToBpsk zStar (finProdFinEquiv (k, j))) ↔
      ∀ ψ : QuantumInformation.QubitSpace (K * N), QuantumInformation.IsNormalizedState ψ →
        QuantumInformation.expectationValue (muMimoProblemHamiltonian H_user y)
          (QuantumInformation.ket zStar) ≤
        QuantumInformation.expectationValue (muMimoProblemHamiltonian H_user y) ψ := by
  have hsig :
      muMimoSignal (fun k j ↦ bitToBpsk zStar (finProdFinEquiv (k, j))) = bitToBpsk zStar := by
    funext idx
    rw [muMimoSignal_apply, Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
  have hopt_iff :
      IsMuMimoMLOptimal H_user y (fun k j ↦ bitToBpsk zStar (finProdFinEquiv (k, j))) ↔
        IsMLOptimal (muMimoChannel H_user) y (bitToBpsk zStar) := by
    refine ⟨fun ⟨_, hmin⟩ ↦ ⟨isBpskVec_bitToBpsk zStar, fun s hs ↦ ?_⟩,
      fun ⟨_, hmin⟩ ↦ ⟨fun k j ↦ isBpskVec_bitToBpsk zStar _, fun s_user hs_user ↦ ?_⟩⟩
    · let s_user : Fin K → Fin N → ℝ := fun k j ↦ s (finProdFinEquiv (k, j))
      have hs_user : ∀ k, IsBpskVec (s_user k) := fun k j ↦ hs (finProdFinEquiv (k, j))
      have h1 := hmin s_user hs_user
      rw [muMimoSquaredError_eq_mlSquaredError, hsig, muMimoSquaredError_eq_mlSquaredError] at h1
      have hs_eq : muMimoSignal s_user = s := by
        funext idx
        rw [muMimoSignal_apply]
        dsimp only [s_user]
        rw [Prod.mk.eta]
        exact congrArg s (finProdFinEquiv.apply_symm_apply idx)
      rwa [hs_eq] at h1
    · rw [muMimoSquaredError_eq_mlSquaredError, hsig, muMimoSquaredError_eq_mlSquaredError]
      exact hmin (muMimoSignal s_user) ((isBpskVec_muMimoSignal_iff s_user).mpr hs_user)
  rw [hopt_iff, isMLOptimal_bitToBpsk_iff_ground_ket, muMimoProblemHamiltonian_def]

/-! ### Section III-C: Initial Uniform State, Minus Product State, and Mixer Spectrum -/

/-- The $N$-qubit initial uniform superposition state
$|\psi(0)\rangle = 2^{-N/2} \sum_{z \in \{0,1\}^N} |z\rangle \in \mathrm{QubitSpace}(N)$. -/
noncomputable def initialUniformState (N : ℕ) : QuantumInformation.QubitSpace N :=
  WithLp.toLp 2 (fun _ : Fin N → Bool ↦ ((1 / Real.sqrt (2 ^ N : ℝ) : ℝ) : ℂ))

/-- Definitional expansion of `initialUniformState`. -/
lemma initialUniformState_def (N : ℕ) :
    initialUniformState N =
      WithLp.toLp 2 (fun _ : Fin N → Bool ↦ ((1 / Real.sqrt (2 ^ N : ℝ) : ℝ) : ℂ)) :=
  rfl

/-- Coordinate amplitude of `initialUniformState N` at any bitstring $z \in \{0, 1\}^N$. -/
@[simp, grind =]
lemma initialUniformState_apply (N : ℕ) (z : Fin N → Bool) :
    (initialUniformState N).ofLp z = ((1 / Real.sqrt (2 ^ N : ℝ) : ℝ) : ℂ) :=
  rfl

private lemma ofLp_sum_qubitSpace {N : ℕ} {ι : Type*} (s : Finset ι)
    (f : ι → QuantumInformation.QubitSpace N) (z : Fin N → Bool) :
    (∑ i ∈ s, f i).ofLp z = ∑ i ∈ s, (f i).ofLp z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, PiLp.add_apply, ih, Finset.sum_insert ha]

/-- **Computational-Basis Decomposition of the Initial Uniform State**:
$|\psi(0)\rangle = \frac{1}{\sqrt{2^N}} \sum_{z \in \{0, 1\}^N} |z\rangle$. -/
theorem initialUniformState_eq_sum_ket (N : ℕ) :
    initialUniformState N =
      ((1 / Real.sqrt (2 ^ N : ℝ) : ℝ) : ℂ) • ∑ z : Fin N → Bool, QuantumInformation.ket z := by
  ext z
  rw [initialUniformState_apply, PiLp.smul_apply, ofLp_sum_qubitSpace, smul_eq_mul]
  simp [QuantumInformation.ket_apply]

/-- Every computational-basis outcome $z \in \{0, 1\}^N$ has uniform Born probability $2^{-N}$ in
the initial state $|\psi(0)\rangle$. -/
theorem bornProb_initialUniformState (N : ℕ) (z : Fin N → Bool) :
    QuantumInformation.bornProb (initialUniformState N) z = 1 / (2 ^ N : ℝ) := by
  rw [QuantumInformation.bornProb_apply, initialUniformState_apply, Complex.norm_real,
    Real.norm_eq_abs, one_div, abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt (by positivity), one_div]

/-- The $N$-qubit initial uniform superposition state $|\psi(0)\rangle$ is a normalized quantum
state ($\|\psi(0)\| = 1$). -/
theorem isNormalizedState_initialUniformState (N : ℕ) :
    QuantumInformation.IsNormalizedState (initialUniformState N) := by
  rw [← QuantumInformation.isProbDist_bornProb_iff, ProbabilityTheory.isProbDist_iff]
  refine ⟨QuantumInformation.bornProb_nonneg _, ?_⟩
  simp

/-- The initial uniform superposition state $|\psi(0)\rangle$ is invariant under every single-qubit
Pauli-$X$ operator: $\sigma_x^{(k)}|\psi(0)\rangle = |\psi(0)\rangle$. -/
@[simp]
theorem pauliXOp_initialUniformState {N : ℕ} (k : Fin N) :
    QuantumInformation.pauliXOp k (initialUniformState N) = initialUniformState N := by
  ext z
  simp

/-- The initial uniform superposition state $|\psi(0)\rangle$ is an eigenstate of the transverse
mixer Hamiltonian $H_B = \sum_{k=1}^N \sigma_x^{(k)}$ with eigenvalue $+N$. -/
theorem qaoaMixerHamiltonian_initialUniformState (N : ℕ) :
    QuantumInformation.qaoaMixerHamiltonian (initialUniformState N) =
      (N : ℂ) • initialUniformState N := by
  rw [QuantumInformation.qaoaMixerHamiltonian_apply]
  simp [Nat.cast_smul_eq_nsmul]

/-- The $N$-qubit minus product state
$|-\rangle^{\otimes N} = 2^{-N/2} \sum_{z \in \{0,1\}^N} (\prod_{k=1}^N (1 - 2 z_k)) |z\rangle \in
\mathrm{QubitSpace}(N)$, where $|-\rangle = \frac{1}{\sqrt{2}}(|0\rangle - |1\rangle)$ is the
$-1$-eigenstate of $\sigma_x$. -/
noncomputable def minusProductState (N : ℕ) : QuantumInformation.QubitSpace N :=
  WithLp.toLp 2 (fun z : Fin N → Bool ↦
    ((1 / Real.sqrt (2 ^ N : ℝ) * ∏ k : Fin N, QuantumInformation.bitSpin (z k) : ℝ) : ℂ))

/-- Definitional expansion of `minusProductState`. -/
lemma minusProductState_def (N : ℕ) :
    minusProductState N =
      WithLp.toLp 2 (fun z : Fin N → Bool ↦
        ((1 / Real.sqrt (2 ^ N : ℝ) * ∏ k : Fin N, QuantumInformation.bitSpin (z k) : ℝ) : ℂ)) :=
  rfl

/-- Coordinate amplitude of `minusProductState N` at bitstring $z \in \{0, 1\}^N$. -/
@[simp, grind =]
lemma minusProductState_apply (N : ℕ) (z : Fin N → Bool) :
    (minusProductState N).ofLp z =
      ((1 / Real.sqrt (2 ^ N : ℝ) * ∏ k : Fin N, QuantumInformation.bitSpin (z k) : ℝ) : ℂ) :=
  rfl

private lemma prod_bitSpin_sq {N : ℕ} (z : Fin N → Bool) :
    (∏ k : Fin N, QuantumInformation.bitSpin (z k)) ^ 2 = 1 := by
  rw [← Finset.prod_pow]
  simp

/-- Every computational-basis outcome $z \in \{0, 1\}^N$ has uniform Born probability $2^{-N}$ in
the minus product state $|-\rangle^{\otimes N}$. -/
theorem bornProb_minusProductState (N : ℕ) (z : Fin N → Bool) :
    QuantumInformation.bornProb (minusProductState N) z = 1 / (2 ^ N : ℝ) := by
  rw [QuantumInformation.bornProb_apply, minusProductState_apply, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, mul_pow, prod_bitSpin_sq, mul_one, one_div, inv_pow,
    Real.sq_sqrt (by positivity), one_div]

/-- The $N$-qubit minus product state $|-\rangle^{\otimes N}$ is a normalized quantum state. -/
theorem isNormalizedState_minusProductState (N : ℕ) :
    QuantumInformation.IsNormalizedState (minusProductState N) := by
  rw [← QuantumInformation.isProbDist_bornProb_iff, ProbabilityTheory.isProbDist_iff]
  refine ⟨QuantumInformation.bornProb_nonneg _, ?_⟩
  simp

private lemma prod_bitSpin_bitFlip {N : ℕ} (k : Fin N) (z : Fin N → Bool) :
    (∏ j : Fin N, QuantumInformation.bitSpin (QuantumInformation.bitFlip k z j)) =
      -(∏ j : Fin N, QuantumInformation.bitSpin (z j)) := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ QuantumInformation.bitSpin (z j))
      (Finset.mem_univ k),
    QuantumInformation.bitFlip_same, QuantumInformation.bitSpin_not, neg_mul]
  congr 2
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [QuantumInformation.bitFlip_ne z (Finset.ne_of_mem_erase hj)]

/-- Every single-qubit Pauli-$X$ operator acts by $-1$ on the minus product state:
$\sigma_x^{(k)}|-\rangle^{\otimes N} = -|-\rangle^{\otimes N}$. -/
@[simp]
theorem pauliXOp_minusProductState {N : ℕ} (k : Fin N) :
    QuantumInformation.pauliXOp k (minusProductState N) = -minusProductState N := by
  ext z
  simp [prod_bitSpin_bitFlip]

/-- The minus product state $|-\rangle^{\otimes N}$ is an eigenstate of the transverse mixer
Hamiltonian $H_B = \sum_{k=1}^N \sigma_x^{(k)}$ with eigenvalue $-N$. -/
theorem qaoaMixerHamiltonian_minusProductState (N : ℕ) :
    QuantumInformation.qaoaMixerHamiltonian (minusProductState N) =
      (-(N : ℂ)) • minusProductState N := by
  rw [QuantumInformation.qaoaMixerHamiltonian_apply]
  simp [neg_smul, Nat.cast_smul_eq_nsmul]

/-- The real quantum expectation value of $H_B = \sum_{k=1}^N \sigma_x^{(k)}$ in the initial
uniform superposition state $|\psi(0)\rangle$ equals $+N$. -/
theorem expectationValue_qaoaMixerHamiltonian_initialUniformState (N : ℕ) :
    QuantumInformation.expectationValue QuantumInformation.qaoaMixerHamiltonian
      (initialUniformState N) = (N : ℝ) := by
  rw [QuantumInformation.expectationValue_apply, qaoaMixerHamiltonian_initialUniformState,
    inner_smul_right, (isNormalizedState_initialUniformState N).inner_self_eq_one, mul_one]
  exact Complex.natCast_re N

/-- The real quantum expectation value of $H_B = \sum_{k=1}^N \sigma_x^{(k)}$ in the minus product
state $|-\rangle^{\otimes N}$ equals $-N$. -/
theorem expectationValue_qaoaMixerHamiltonian_minusProductState (N : ℕ) :
    QuantumInformation.expectationValue QuantumInformation.qaoaMixerHamiltonian
      (minusProductState N) = -(N : ℝ) := by
  rw [QuantumInformation.expectationValue_apply, qaoaMixerHamiltonian_minusProductState,
    inner_smul_right, (isNormalizedState_minusProductState N).inner_self_eq_one, mul_one,
    Complex.neg_re, Complex.natCast_re]

/-- For any normalized quantum state $\psi \in \mathrm{QubitSpace}(N)$ and qubit index $k$,
$|\langle \sigma_x^{(k)} \rangle_\psi| \le 1$. -/
theorem abs_expectationValue_pauliXOp_le_one {N : ℕ} (k : Fin N)
    {ψ : QuantumInformation.QubitSpace N} (hψ : QuantumInformation.IsNormalizedState ψ) :
    |QuantumInformation.expectationValue (QuantumInformation.pauliXOp k) ψ| ≤ 1 := by
  calc |QuantumInformation.expectationValue (QuantumInformation.pauliXOp k) ψ|
      = |(⟪ψ, QuantumInformation.pauliXOp k ψ⟫_ℂ).re| := rfl
    _ ≤ ‖⟪ψ, QuantumInformation.pauliXOp k ψ⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖ψ‖ * ‖QuantumInformation.pauliXOp k ψ‖ := norm_inner_le_norm ψ _
    _ = 1 := by rw [QuantumInformation.norm_pauliXOp, hψ.norm_eq_one, mul_one]

/-- Decomposition of $\langle H_B \rangle_\psi$ into the sum of single-qubit Pauli-$X$ expectation
values $\sum_{k=1}^N \langle \sigma_x^{(k)} \rangle_\psi$. -/
lemma expectationValue_qaoaMixerHamiltonian_eq_sum {N : ℕ}
    (ψ : QuantumInformation.QubitSpace N) :
    QuantumInformation.expectationValue QuantumInformation.qaoaMixerHamiltonian ψ =
      ∑ k : Fin N, QuantumInformation.expectationValue (QuantumInformation.pauliXOp k) ψ := by
  rw [QuantumInformation.qaoaMixerHamiltonian_def,
    ← QuantumInformation.expectationValueLinearMap_apply, map_sum]
  rfl

/-- **Sharp Rayleigh–Ritz Lower Bound for the Transverse Mixer Hamiltonian**: for every normalized
quantum state $\psi \in \mathrm{QubitSpace}(N)$, $-N \le \langle H_B \rangle_\psi$. -/
theorem neg_nat_le_expectationValue_qaoaMixerHamiltonian {N : ℕ}
    {ψ : QuantumInformation.QubitSpace N} (hψ : QuantumInformation.IsNormalizedState ψ) :
    -(N : ℝ) ≤ QuantumInformation.expectationValue QuantumInformation.qaoaMixerHamiltonian ψ := by
  rw [expectationValue_qaoaMixerHamiltonian_eq_sum]
  calc -(N : ℝ) = ∑ _k : Fin N, (-1 : ℝ) := by simp
    _ ≤ ∑ k : Fin N, QuantumInformation.expectationValue (QuantumInformation.pauliXOp k) ψ :=
      Finset.sum_le_sum fun k _ ↦ (abs_le.mp (abs_expectationValue_pauliXOp_le_one k hψ)).1

/-- **Sharp Rayleigh–Ritz Upper Bound for the Transverse Mixer Hamiltonian**: for every normalized
quantum state $\psi \in \mathrm{QubitSpace}(N)$, $\langle H_B \rangle_\psi \le N$. -/
theorem expectationValue_qaoaMixerHamiltonian_le_nat {N : ℕ}
    {ψ : QuantumInformation.QubitSpace N} (hψ : QuantumInformation.IsNormalizedState ψ) :
    QuantumInformation.expectationValue QuantumInformation.qaoaMixerHamiltonian ψ ≤ (N : ℝ) := by
  rw [expectationValue_qaoaMixerHamiltonian_eq_sum]
  calc ∑ k : Fin N, QuantumInformation.expectationValue (QuantumInformation.pauliXOp k) ψ
      ≤ ∑ _k : Fin N, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ (abs_le.mp (abs_expectationValue_pauliXOp_le_one k hψ)).2
    _ = (N : ℝ) := by simp

/-- The minus product state $|-\rangle^{\otimes N}$ minimizes $\langle H_B \rangle_\psi$ over all
normalized quantum states $\psi \in \mathrm{QubitSpace}(N)$ with ground-state energy $-N$. -/
theorem isGroundState_qaoaMixerHamiltonian_minusProductState {N : ℕ}
    {ψ : QuantumInformation.QubitSpace N} (hψ : QuantumInformation.IsNormalizedState ψ) :
    QuantumInformation.expectationValue QuantumInformation.qaoaMixerHamiltonian
      (minusProductState N) ≤
      QuantumInformation.expectationValue QuantumInformation.qaoaMixerHamiltonian ψ := by
  rw [expectationValue_qaoaMixerHamiltonian_minusProductState]
  exact neg_nat_le_expectationValue_qaoaMixerHamiltonian hψ

/-- The initial uniform superposition state $|\psi(0)\rangle = |+\rangle^{\otimes N}$ minimizes
$\langle -H_B \rangle_\psi$ over all normalized quantum states $\psi \in \mathrm{QubitSpace}(N)$
with ground-state energy $-N$. -/
theorem isGroundState_neg_qaoaMixerHamiltonian_initialUniformState {N : ℕ}
    {ψ : QuantumInformation.QubitSpace N} (hψ : QuantumInformation.IsNormalizedState ψ) :
    QuantumInformation.expectationValue (-QuantumInformation.qaoaMixerHamiltonian)
      (initialUniformState N) ≤
      QuantumInformation.expectationValue (-QuantumInformation.qaoaMixerHamiltonian) ψ := by
  rw [QuantumInformation.expectationValue_neg, QuantumInformation.expectationValue_neg,
    expectationValue_qaoaMixerHamiltonian_initialUniformState, neg_le_neg_iff]
  exact expectationValue_qaoaMixerHamiltonian_le_nat hψ

/-- For $N = 2$, the initial uniform state $|\psi(0)\rangle = |x_1 = 0\rangle|x_2 = 0\rangle$ has
$H_B$-eigenvalue $+2$, and therefore is not an eigenstate of $H_B = \sigma_x^{(1)} + \sigma_x^{(2)}$
with eigenvalue $-1$. -/
theorem qaoaMixerHamiltonian_initialUniformState_two_ne_neg_one :
    QuantumInformation.qaoaMixerHamiltonian (initialUniformState 2) ≠
      (-1 : ℂ) • initialUniformState 2 := by
  intro h
  have hexp :
      QuantumInformation.expectationValue QuantumInformation.qaoaMixerHamiltonian
        (initialUniformState 2) = -1 := by
    rw [QuantumInformation.expectationValue_apply, h, inner_smul_right,
      (isNormalizedState_initialUniformState 2).inner_self_eq_one, mul_one]
    norm_num
  rw [expectationValue_qaoaMixerHamiltonian_initialUniformState] at hexp
  norm_num at hexp

/-- For $N = 2$, the minus product state $|-\rangle^{\otimes 2}$ has strictly lower
$H_B$-expectation value ($-2$) than the initial uniform state $|\psi(0)\rangle$ ($+2$), and its
eigenvalue is $-2 \ne -1$. -/
theorem expectationValue_qaoaMixerHamiltonian_minusProductState_two_lt :
    QuantumInformation.expectationValue QuantumInformation.qaoaMixerHamiltonian
      (minusProductState 2) <
      QuantumInformation.expectationValue QuantumInformation.qaoaMixerHamiltonian
        (initialUniformState 2) := by
  rw [expectationValue_qaoaMixerHamiltonian_minusProductState,
    expectationValue_qaoaMixerHamiltonian_initialUniformState]
  norm_num

/-- For $N = 2$, the minimum eigenvalue of $H_B = \sigma_x^{(1)} + \sigma_x^{(2)}$ is
$-2 \ne -1$. -/
theorem expectationValue_qaoaMixerHamiltonian_minusProductState_two_ne_neg_one :
    QuantumInformation.expectationValue QuantumInformation.qaoaMixerHamiltonian
      (minusProductState 2) = -2 ∧
    QuantumInformation.expectationValue QuantumInformation.qaoaMixerHamiltonian
      (minusProductState 2) ≠ -1 := by
  rw [expectationValue_qaoaMixerHamiltonian_minusProductState]
  norm_num

end Papers.arxiv_2107_05020
