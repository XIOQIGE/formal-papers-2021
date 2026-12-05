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

public import Papers.arxiv_2107_05020.MultiUserEncoding
public import Papers.arxiv_2107_05020.TrotterApproximation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# QAOA Phase and Mixer Unitaries, Operator Exponentials, and Parity Symmetry

This module formalizes Section V-B (Remark 2, Eqs. (32)–(38)) and Section VII (parity symmetry of
$F_p$) of `arXiv:2107.05020v1` under standard Lean axioms:
1. The simplified Ising ML objective $f_{\mathrm{simp}}$ and Hamiltonian $H_{f,\mathrm{simp}}$
   obtained by omitting constant offsets and scaling by $1/2$ (`Remark 2`), affine equivalence with
   the full problem Hamiltonian $H_f$, and equivalence with MIMO ML optimality.
2. Exact `NormedSpace.exp` operator-exponential identifications for the phase separation unitary
   $U(H_f, \gamma) = e^{-i\gamma H_{f,\mathrm{simp}}}$, two-qubit $ZZ$ phase gates
   $U(A_{k,l}, \gamma) = e^{-i\gamma A_{k,l} \sigma_z^{(k)}\sigma_z^{(l)}}$, single-qubit $Z$
   phase gates $U(b_k, \gamma) = e^{i\gamma b_k \sigma_z^{(k)}}$, single-qubit Pauli-$X$ rotations
   $e^{-i\beta \sigma_x^{(k)}}$, and the transverse-field mixer unitary
   $U(H_B, \beta) = e^{-i\beta H_B} = \prod_{k=0}^{N-1} e^{-i\beta \sigma_x^{(k)}}$
   (Eqs. (34)–(35)), together with the commuting gate factorization of $U(H_f, \gamma)$ and a
   counterexample to the inner-loop / $N - 1$ indexing in Eq. (34b)/(34c).
3. The depth-$p$ QAOA state $|\psi_p(\boldsymbol{\gamma}, \boldsymbol{\beta})\rangle$ (Eq. (36)),
   expected energy $F_p(\boldsymbol{\gamma}, \boldsymbol{\beta})$ (Eq. (37)), Rayleigh–Ritz
   ground-state lower bound, and even parity symmetry
   $F_p(-\boldsymbol{\gamma}, -\boldsymbol{\beta}) = F_p(\boldsymbol{\gamma}, \boldsymbol{\beta})$
   (Section VII).

## Main declarations

- `Papers.arxiv_2107_05020.mlSimplifiedBpskObjective`,
  `Papers.arxiv_2107_05020.mlSimplifiedBitObjective`,
  `Papers.arxiv_2107_05020.mlSimplifiedHamiltonian`,
  `Papers.arxiv_2107_05020.mlSimplifiedHamiltonian_eq_diagBasisOp`,
  `Papers.arxiv_2107_05020.mlProblemHamiltonian_eq_two_smul_mlSimplifiedHamiltonian_add`,
  `Papers.arxiv_2107_05020.isMLOptimal_iff_min_mlSimplifiedBpskObjective`:
  simplified Ising ML objective and Hamiltonian (`Remark 2`).
- `Papers.arxiv_2107_05020.mlPhaseUnitary`,
  `Papers.arxiv_2107_05020.zzPhaseGate`,
  `Papers.arxiv_2107_05020.zPhaseGate`,
  `Papers.arxiv_2107_05020.diagPhaseUnitary_toCLM_eq_exp`,
  `Papers.arxiv_2107_05020.mlPhaseUnitary_toCLM_eq_exp`,
  `Papers.arxiv_2107_05020.zzPhaseGate_toCLM_eq_exp`,
  `Papers.arxiv_2107_05020.zPhaseGate_toCLM_eq_exp`,
  `Papers.arxiv_2107_05020.pauliXRotOp_toCLM_eq_exp`,
  `Papers.arxiv_2107_05020.qaoaMixerUnitary_toCLM_eq_exp`,
  `Papers.arxiv_2107_05020.mlPhaseUnitary_eq_comp_zz_and_z`,
  `Papers.arxiv_2107_05020.mlPhaseUnitary_eq34b_counterexample`:
  operator-exponential identities, commuting phase-gate factorization, and Eq. (34b)/(34c)
  disproof.
- `Papers.arxiv_2107_05020.mlQaoaState`,
  `Papers.arxiv_2107_05020.mlQaoaExpectation`,
  `Papers.arxiv_2107_05020.exists_ground_ket_le_mlQaoaExpectation`,
  `Papers.arxiv_2107_05020.mlQaoaState_neg_apply`,
  `Papers.arxiv_2107_05020.bornProb_mlQaoaState_neg`,
  `Papers.arxiv_2107_05020.mlQaoaExpectation_neg`:
  depth-$p$ QAOA state, expectation value, Rayleigh–Ritz lower bound, and parity symmetry.

## Source correspondence

- `qaoa_ml.tex`:
  - Section V-B (`\label{sub:imqaoa}`, Remark 2, Eqs. (32)–(38),
    `\label{eq:U_Hf1}`–`\label{eq:U_Hf3}`, lines 507–555).
  - Section VII (`\label{sec:sim}`, line 682):
    `diagPhaseUnitary_neg_conj_apply`, `pauliXRotOp_neg_conj_apply`, `mlQaoaState_neg_apply`,
    `bornProb_mlQaoaState_neg`, `mlQaoaExpectation_neg`.

## Formalization Notes

- **Section V-B Eqs. (34b)–(34c) (lines 523–524)**:
  The displayed product $\prod_{k=1}^N \prod_{l > k}^{N-1} U(A_{k,l}, \gamma) U(b_k, \gamma)$ caps
  the inner upper limit at $N - 1$ instead of $N$ and places the single-qubit factor
  $U(b_k, \gamma) = e^{i\gamma b_k \sigma_z^{(k)}}$ inside the inner loop over $l > k$. For
  $N = 2$, $k = 1$ gives $l \in \emptyset$ (omitting both $U(A_{1,2}, \gamma)$ and $U(b_1, \gamma)$)
  and $k = 2$ gives $l \in \emptyset$ (omitting $U(b_2, \gamma)$), leaving the product equal to
  $I \ne U(H_f, \gamma)$ (`mlPhaseUnitary_eq34b_counterexample`). The exact factorization splits
  the two-qubit $ZZ$ gates ($k < l$ over `Fin N`) and the single-qubit $Z$ gates
  (`mlPhaseUnitary_eq_comp_zz_and_z`).
-/

@[expose] public section

open scoped BigOperators Matrix InnerProductSpace

namespace Papers.arxiv_2107_05020

/-! ### Section V-B (Remark 2): Simplified Problem Hamiltonian -/

/-- Simplified BPSK ML objective
$f_{\mathrm{simp}}(\mathbf{s}) = \sum_{k < l} A_{k,l} s_k s_l - \sum_{k} b_k s_k$ obtained from
`mlBpskObjective` by omitting the additive constant $c + \sum_k A_{k,k}$ and dividing by $2$. -/
def mlSimplifiedBpskObjective {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (s : Fin N → ℝ) : ℝ :=
  (∑ k : Fin N, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l), A k l * (s k * s l)) -
    ∑ k : Fin N, b k * s k

/-- Definitional expansion of `mlSimplifiedBpskObjective`. -/
lemma mlSimplifiedBpskObjective_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (s : Fin N → ℝ) :
    mlSimplifiedBpskObjective A b s =
      (∑ k : Fin N, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l), A k l * (s k * s l)) -
        ∑ k : Fin N, b k * s k := rfl

/-- Simplified pseudo-Boolean ML objective $f_{\mathrm{simp}}(|z\rangle) =
f_{\mathrm{simp}}(g(z))$ on $N$-qubit bitstrings. -/
def mlSimplifiedBitObjective {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (z : Fin N → Bool) : ℝ :=
  mlSimplifiedBpskObjective A b (bitToBpsk z)

/-- Definitional expansion of `mlSimplifiedBitObjective`. -/
lemma mlSimplifiedBitObjective_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) :
    mlSimplifiedBitObjective A b = fun z ↦ mlSimplifiedBpskObjective A b (bitToBpsk z) := rfl

/-- Pointwise evaluation of `mlSimplifiedBitObjective`. -/
@[simp, grind =]
lemma mlSimplifiedBitObjective_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (z : Fin N → Bool) :
    mlSimplifiedBitObjective A b z = mlSimplifiedBpskObjective A b (bitToBpsk z) := rfl

/-- Simplified $N$-qubit Ising problem Hamiltonian
$H_{f,\mathrm{simp}} = \sum_{k < l} A_{k,l} \sigma_z^{(k)} \sigma_z^{(l)} -
\sum_{k=1}^N b_k \sigma_z^{(k)}$ used in QAOA circuit construction. -/
def mlSimplifiedHamiltonian {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) :
    QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N :=
  (∑ k : Fin N, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l),
    (A k l : ℂ) • ((QuantumInformation.pauliZOp k).comp (QuantumInformation.pauliZOp l))) -
    (∑ k : Fin N, (b k : ℂ) • QuantumInformation.pauliZOp k)

/-- Definitional expansion of `mlSimplifiedHamiltonian`. -/
lemma mlSimplifiedHamiltonian_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) :
    mlSimplifiedHamiltonian A b =
      (∑ k : Fin N, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l),
        (A k l : ℂ) • ((QuantumInformation.pauliZOp k).comp (QuantumInformation.pauliZOp l))) -
        (∑ k : Fin N, (b k : ℂ) • QuantumInformation.pauliZOp k) := rfl

/-- **Diagonal Basis Representation of the Simplified ML Hamiltonian**:
$H_{f,\mathrm{simp}} = \mathrm{diagBasisOp}(f_{\mathrm{simp}})$. -/
theorem mlSimplifiedHamiltonian_eq_diagBasisOp {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) :
    mlSimplifiedHamiltonian A b =
      QuantumInformation.diagBasisOp (mlSimplifiedBitObjective A b) := by
  rw [mlSimplifiedHamiltonian_def]
  have hquad :
      (∑ k : Fin N, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l),
        (A k l : ℂ) • ((QuantumInformation.pauliZOp k).comp (QuantumInformation.pauliZOp l))) =
        QuantumInformation.diagBasisOp (fun z ↦
          ∑ k : Fin N, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l),
            A k l * (bitToBpsk z k * bitToBpsk z l)) := by
    have hinner : ∀ k : Fin N,
        (∑ l ∈ Finset.univ.filter (fun l ↦ k < l),
          (A k l : ℂ) • ((QuantumInformation.pauliZOp k).comp (QuantumInformation.pauliZOp l))) =
          QuantumInformation.diagBasisOp (fun z ↦
            ∑ l ∈ Finset.univ.filter (fun l ↦ k < l),
              A k l * (bitToBpsk z k * bitToBpsk z l)) := fun k ↦ by
      rw [← QuantumInformation.sum_diagBasisOp]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [QuantumInformation.pauliZOp_eq_diagBasisOp, QuantumInformation.pauliZOp_eq_diagBasisOp,
        QuantumInformation.diagBasisOp_comp, ← QuantumInformation.diagBasisOp_smul]; rfl
    simp_rw [hinner]; exact QuantumInformation.sum_diagBasisOp Finset.univ _
  have hlin :
      (∑ k : Fin N, (b k : ℂ) • QuantumInformation.pauliZOp k) =
        QuantumInformation.diagBasisOp (fun z ↦ ∑ k : Fin N, b k * bitToBpsk z k) := by
    rw [← QuantumInformation.sum_diagBasisOp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [QuantumInformation.pauliZOp_eq_diagBasisOp, ← QuantumInformation.diagBasisOp_smul]; rfl
  rw [hquad, hlin, ← QuantumInformation.diagBasisOp_sub]; rfl

/-- The simplified ML problem Hamiltonian $H_{f,\mathrm{simp}}$ is symmetric (Hermitian). -/
lemma isSymmetric_mlSimplifiedHamiltonian {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) :
    (mlSimplifiedHamiltonian A b).IsSymmetric := by
  rw [mlSimplifiedHamiltonian_eq_diagBasisOp]; exact QuantumInformation.isSymmetric_diagBasisOp _

/-- Computational-basis eigenvalue identity for the simplified ML problem Hamiltonian:
$H_{f,\mathrm{simp}}|z\rangle = f_{\mathrm{simp}}(|z\rangle)|z\rangle$. -/
theorem mlSimplifiedHamiltonian_ket {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (z : Fin N → Bool) :
    mlSimplifiedHamiltonian A b (QuantumInformation.ket z) =
      (mlSimplifiedBitObjective A b z : ℂ) • QuantumInformation.ket z := by
  rw [mlSimplifiedHamiltonian_eq_diagBasisOp, QuantumInformation.diagBasisOp_ket]

/-- The real quantum expectation value of $H_{f,\mathrm{simp}}$ in $|z\rangle$ equals
$f_{\mathrm{simp}}(|z\rangle)$. -/
theorem expectationValue_mlSimplifiedHamiltonian_ket {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (z : Fin N → Bool) :
    QuantumInformation.expectationValue (mlSimplifiedHamiltonian A b)
      (QuantumInformation.ket z) = mlSimplifiedBitObjective A b z := by
  rw [mlSimplifiedHamiltonian_eq_diagBasisOp, QuantumInformation.expectationValue_diagBasisOp_ket]

/-- Affine decomposition relating the full BPSK ML objective `mlBpskObjective` to the simplified
objective `mlSimplifiedBpskObjective`:
$f(\mathbf{s}) = 2 f_{\mathrm{simp}}(\mathbf{s}) + (c + \sum_k A_{k,k})$. -/
theorem mlBpskObjective_eq_two_mul_mlSimplifiedBpskObjective_add {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (c : ℝ) (s : Fin N → ℝ) :
    mlBpskObjective A b c s =
      2 * mlSimplifiedBpskObjective A b s + (c + ∑ k : Fin N, A k k) := by
  rw [mlBpskObjective_def, mlSimplifiedBpskObjective_def]
  have h1 :
      (∑ k : Fin N, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l), 2 * A k l * (s k * s l)) =
        2 * ∑ k : Fin N, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l), A k l * (s k * s l) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  have h2 : (∑ k : Fin N, 2 * b k * s k) = 2 * ∑ k : Fin N, b k * s k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-- Affine decomposition relating `mlBitObjective` to `mlSimplifiedBitObjective`:
$f(|z\rangle) = 2 f_{\mathrm{simp}}(|z\rangle) + (c + \sum_k A_{k,k})$. -/
theorem mlBitObjective_eq_two_mul_mlSimplifiedBitObjective_add {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (c : ℝ) (z : Fin N → Bool) :
    mlBitObjective A b c z =
      2 * mlSimplifiedBitObjective A b z + (c + ∑ k : Fin N, A k k) :=
  mlBpskObjective_eq_two_mul_mlSimplifiedBpskObjective_add A b c (bitToBpsk z)

/-- Single-bit-flip difference formula for `mlSimplifiedBitObjective` when $\mathbf{A}$ is
symmetric:
$f_{\mathrm{simp}}(z) - f_{\mathrm{simp}}(\tau_k(z)) =
2 s_k (\sum_{j \ne k} A_{k,j} s_j - b_k)$. -/
lemma mlSimplifiedBitObjective_sub_bitFlip {N : ℕ} {A : Matrix (Fin N) (Fin N) ℝ} (hA : A.IsSymm)
    (b : Fin N → ℝ) (k : Fin N) (z : Fin N → Bool) :
    mlSimplifiedBitObjective A b z -
      mlSimplifiedBitObjective A b (QuantumInformation.bitFlip k z) =
      2 * bitToBpsk z k * ((∑ j ∈ Finset.univ.erase k, A k j * bitToBpsk z j) - b k) := by
  linarith [mlBitObjective_sub_bitFlip hA b 0 k z,
    mlBitObjective_eq_two_mul_mlSimplifiedBitObjective_add A b 0 z,
    mlBitObjective_eq_two_mul_mlSimplifiedBitObjective_add A b 0 (QuantumInformation.bitFlip k z)]

/-- **Operator Affine Relation Between the Full and Simplified ML Problem Hamiltonians**:
$H_f = 2 H_{f,\mathrm{simp}} + (c + \sum_k A_{k,k})\,\mathrm{id}$. -/
theorem mlProblemHamiltonian_eq_two_smul_mlSimplifiedHamiltonian_add {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (c : ℝ) :
    mlProblemHamiltonian A b c =
      (2 : ℂ) • mlSimplifiedHamiltonian A b +
        ((c + ∑ k : Fin N, A k k : ℝ) : ℂ) • LinearMap.id := by
  ext ψ z
  simp only [mlProblemHamiltonian_eq_diagBasisOp, mlSimplifiedHamiltonian_eq_diagBasisOp,
    QuantumInformation.diagBasisOp_apply, LinearMap.add_apply, LinearMap.smul_apply,
    LinearMap.id_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mlBitObjective_apply,
    mlSimplifiedBitObjective_apply, mlBpskObjective_eq_two_mul_mlSimplifiedBpskObjective_add]
  push_cast
  ring

/-- **Equivalence of MIMO ML Detection and Simplified Ising Objective Minimization**: a vector
$\mathbf{s}^* \in \mathbb{R}^{M_t}$ is an ML-optimal BPSK vector minimizing
$\|\mathbf{y} - \mathbf{H}\mathbf{s}\|^2$ if and only if $\mathbf{s}^* \in \{-1, +1\}^{M_t}$ and
$\mathbf{s}^*$ minimizes `mlSimplifiedBpskObjective (gramMatrix H) (matchedFilterVec H y)` over
$\{-1, +1\}^{M_t}$. -/
theorem isMLOptimal_iff_min_mlSimplifiedBpskObjective {M_r M_t : ℕ}
    (H : Matrix (Fin M_r) (Fin M_t) ℝ) (y : Fin M_r → ℝ) (sStar : Fin M_t → ℝ) :
    IsMLOptimal H y sStar ↔
      IsBpskVec sStar ∧
        ∀ s, IsBpskVec s →
          mlSimplifiedBpskObjective (gramMatrix H) (matchedFilterVec H y) sStar ≤
            mlSimplifiedBpskObjective (gramMatrix H) (matchedFilterVec H y) s := by
  rw [isMLOptimal_iff]
  refine and_congr_right fun hsStar ↦ ⟨fun h s hs ↦ ?_, fun h s hs ↦ ?_⟩ <;>
    have hle := h s hs
  · rw [mlSquaredError_eq_mlBpskObjective H y hsStar, mlSquaredError_eq_mlBpskObjective H y hs,
      mlBpskObjective_eq_two_mul_mlSimplifiedBpskObjective_add,
      mlBpskObjective_eq_two_mul_mlSimplifiedBpskObjective_add] at hle
    linarith
  · rw [mlSquaredError_eq_mlBpskObjective H y hsStar, mlSquaredError_eq_mlBpskObjective H y hs,
      mlBpskObjective_eq_two_mul_mlSimplifiedBpskObjective_add,
      mlBpskObjective_eq_two_mul_mlSimplifiedBpskObjective_add]
    linarith

/-! ### Phase & Mixer Unitaries, Exponential Identities (Eqs. (34)–(35)), and Factorization -/

/-- The QAOA phase separation unitary $U(H_f, \gamma) = e^{-i\gamma H_{f,\mathrm{simp}}}$
associated with the simplified ML problem Hamiltonian. -/
noncomputable def mlPhaseUnitary {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (γ : ℝ) : QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N :=
  QuantumInformation.diagPhaseUnitary γ (mlSimplifiedBitObjective A b)

/-- Definitional expansion of `mlPhaseUnitary`. -/
lemma mlPhaseUnitary_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (γ : ℝ) :
    mlPhaseUnitary A b γ =
      QuantumInformation.diagPhaseUnitary γ (mlSimplifiedBitObjective A b) := rfl

/-- Coordinate evaluation of `mlPhaseUnitary`. -/
@[simp, grind =]
lemma mlPhaseUnitary_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (γ : ℝ)
    (ψ : QuantumInformation.QubitSpace N) (z : Fin N → Bool) :
    (mlPhaseUnitary A b γ ψ).ofLp z =
      Complex.exp (-Complex.I * γ * mlSimplifiedBitObjective A b z) * ψ.ofLp z := rfl

/-- Classical two-qubit $ZZ$ interaction potential $A_{k,l} s_k s_l$ on bitstrings
$z \in \{0, 1\}^N$. -/
def zzPhasePot {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (k l : Fin N) (z : Fin N → Bool) : ℝ :=
  A k l * (bitToBpsk z k * bitToBpsk z l)

/-- Definitional expansion of `zzPhasePot`. -/
lemma zzPhasePot_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (k l : Fin N) :
    zzPhasePot A k l = fun z ↦ A k l * (bitToBpsk z k * bitToBpsk z l) := rfl

/-- Pointwise evaluation of `zzPhasePot`. -/
@[simp, grind =]
lemma zzPhasePot_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (k l : Fin N) (z : Fin N → Bool) :
    zzPhasePot A k l z = A k l * (bitToBpsk z k * bitToBpsk z l) := rfl

/-- Two-qubit entangling $ZZ$ phase gate
$U(A_{k,l}, \gamma) = e^{-i\gamma A_{k,l} \sigma_z^{(k)} \sigma_z^{(l)}}$ on `QubitSpace N`. -/
noncomputable def zzPhaseGate {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (k l : Fin N) (γ : ℝ) :
    QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N :=
  QuantumInformation.diagPhaseUnitary γ (zzPhasePot A k l)

/-- Definitional expansion of `zzPhaseGate`. -/
lemma zzPhaseGate_def {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (k l : Fin N) (γ : ℝ) :
    zzPhaseGate A k l γ = QuantumInformation.diagPhaseUnitary γ (zzPhasePot A k l) := rfl

/-- Coordinate evaluation of `zzPhaseGate`. -/
@[simp, grind =]
lemma zzPhaseGate_apply {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (k l : Fin N) (γ : ℝ)
    (ψ : QuantumInformation.QubitSpace N) (z : Fin N → Bool) :
    (zzPhaseGate A k l γ ψ).ofLp z =
      Complex.exp (-Complex.I * γ * zzPhasePot A k l z) * ψ.ofLp z := rfl

/-- Classical single-qubit $Z$ field potential $-b_k s_k$ on bitstrings $z \in \{0, 1\}^N$. -/
def zPhasePot {N : ℕ} (b : Fin N → ℝ) (k : Fin N) (z : Fin N → Bool) : ℝ :=
  -b k * bitToBpsk z k

/-- Definitional expansion of `zPhasePot`. -/
lemma zPhasePot_def {N : ℕ} (b : Fin N → ℝ) (k : Fin N) :
    zPhasePot b k = fun z ↦ -b k * bitToBpsk z k := rfl

/-- Pointwise evaluation of `zPhasePot`. -/
@[simp, grind =]
lemma zPhasePot_apply {N : ℕ} (b : Fin N → ℝ) (k : Fin N) (z : Fin N → Bool) :
    zPhasePot b k z = -b k * bitToBpsk z k := rfl

/-- Single-qubit $Z$ phase rotation gate $U(b_k, \gamma) = e^{i\gamma b_k \sigma_z^{(k)}} =
e^{-i\gamma (-b_k \sigma_z^{(k)})}$ on `QubitSpace N`. -/
noncomputable def zPhaseGate {N : ℕ} (b : Fin N → ℝ) (k : Fin N) (γ : ℝ) :
    QuantumInformation.QubitSpace N →ₗ[ℂ] QuantumInformation.QubitSpace N :=
  QuantumInformation.diagPhaseUnitary γ (zPhasePot b k)

/-- Definitional expansion of `zPhaseGate`. -/
lemma zPhaseGate_def {N : ℕ} (b : Fin N → ℝ) (k : Fin N) (γ : ℝ) :
    zPhaseGate b k γ = QuantumInformation.diagPhaseUnitary γ (zPhasePot b k) := rfl

/-- Coordinate evaluation of `zPhaseGate`. -/
@[simp, grind =]
lemma zPhaseGate_apply {N : ℕ} (b : Fin N → ℝ) (k : Fin N) (γ : ℝ)
    (ψ : QuantumInformation.QubitSpace N) (z : Fin N → Bool) :
    (zPhaseGate b k γ ψ).ofLp z =
      Complex.exp (-Complex.I * γ * zPhasePot b k z) * ψ.ofLp z := rfl

/-- **Exponential Identification for Diagonal Phase Unitaries**:
`diagPhaseUnitary γ f` coincides with the operator exponential
$e^{-i \gamma \,\mathrm{diagBasisOp}(f)} =
\mathrm{tdseConstPropagator}(\mathrm{diagBasisOp}(f), \gamma)$. -/
theorem diagPhaseUnitary_toCLM_eq_exp {N : ℕ} (f : (Fin N → Bool) → ℝ) (γ : ℝ) :
    (QuantumInformation.diagPhaseUnitary γ f).toContinuousLinearMap =
      tdseConstPropagator (QuantumInformation.diagBasisOp f) γ := by
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  rw [← (ketBasis N).sum_repr' ψ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [ketBasis_apply, map_smul, LinearMap.coe_toContinuousLinearMap',
    QuantumInformation.diagPhaseUnitary_ket, tdseConstPropagator_def]
  congr 1
  symm
  rw [Complex.exp_eq_exp_ℂ]
  refine ContinuousLinearMap.exp_apply_of_apply_eq_smul _ ?_
  rw [smul_apply, LinearMap.coe_toContinuousLinearMap',
    QuantumInformation.diagBasisOp_ket, smul_smul, mul_assoc]

/-- **Exponential Identification of `mlPhaseUnitary` (Eq. (34a))**:
$U(H_f, \gamma) = e^{-i \gamma H_{f,\mathrm{simp}}}$. -/
theorem mlPhaseUnitary_toCLM_eq_exp {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (γ : ℝ) :
    (mlPhaseUnitary A b γ).toContinuousLinearMap =
      tdseConstPropagator (mlSimplifiedHamiltonian A b) γ := by
  rw [mlPhaseUnitary_def, mlSimplifiedHamiltonian_eq_diagBasisOp, diagPhaseUnitary_toCLM_eq_exp]

/-- **Exponential Identification of `zzPhaseGate`**:
$U(A_{k,l}, \gamma) = e^{-i \gamma A_{k,l} \sigma_z^{(k)} \sigma_z^{(l)}}$. -/
theorem zzPhaseGate_toCLM_eq_exp {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (k l : Fin N) (γ : ℝ) :
    (zzPhaseGate A k l γ).toContinuousLinearMap =
      tdseConstPropagator
        ((A k l : ℂ) • ((QuantumInformation.pauliZOp k).comp (QuantumInformation.pauliZOp l)))
        γ := by
  rw [zzPhaseGate_def, diagPhaseUnitary_toCLM_eq_exp]
  congr 2
  rw [QuantumInformation.pauliZOp_eq_diagBasisOp, QuantumInformation.pauliZOp_eq_diagBasisOp,
    QuantumInformation.diagBasisOp_comp, ← QuantumInformation.diagBasisOp_smul]
  rfl

/-- **Exponential Identification of `zPhaseGate`**:
$U(b_k, \gamma) = e^{i \gamma b_k \sigma_z^{(k)}}$. -/
theorem zPhaseGate_toCLM_eq_exp {N : ℕ} (b : Fin N → ℝ) (k : Fin N) (γ : ℝ) :
    (zPhaseGate b k γ).toContinuousLinearMap =
      NormedSpace.exp ((Complex.I * (γ : ℂ) * (b k : ℂ)) •
        (QuantumInformation.pauliZOp k).toContinuousLinearMap) := by
  have heq : QuantumInformation.diagBasisOp (zPhasePot b k) =
      (-(b k : ℂ)) • QuantumInformation.pauliZOp k := by
    rw [QuantumInformation.pauliZOp_eq_diagBasisOp, ← Complex.ofReal_neg,
      ← QuantumInformation.diagBasisOp_smul]
    rfl
  rw [zPhaseGate_def, diagPhaseUnitary_toCLM_eq_exp, tdseConstPropagator_def, heq]
  congr 1
  ext ψ z
  simp only [smul_apply, LinearMap.coe_toContinuousLinearMap',
    LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- **Exponential Identification of Single-Qubit Pauli-$X$ Rotations**:
$R_{X,k}(\beta) = e^{-i \beta \sigma_x^{(k)}}$. -/
theorem pauliXRotOp_toCLM_eq_exp {N : ℕ} (β : ℝ) (k : Fin N) :
    (QuantumInformation.pauliXRotOp β k).toContinuousLinearMap =
      tdseConstPropagator (QuantumInformation.pauliXOp k) β := by
  let B : QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N :=
    (-Complex.I * (β : ℂ)) • (QuantumInformation.pauliXOp k).toContinuousLinearMap
  have hket : ∀ z : Fin N → Bool,
      QuantumInformation.pauliXRotOp β k (QuantumInformation.ket z) =
        NormedSpace.exp B (QuantumInformation.ket z) := fun z ↦ by
    let uPlus : QuantumInformation.QubitSpace N :=
      QuantumInformation.ket z + QuantumInformation.ket (QuantumInformation.bitFlip k z)
    let uMinus : QuantumInformation.QubitSpace N :=
      QuantumInformation.ket z - QuantumInformation.ket (QuantumInformation.bitFlip k z)
    have hXplus : QuantumInformation.pauliXOp k uPlus = uPlus := by
      simp only [uPlus, map_add, QuantumInformation.pauliXOp_ket,
        QuantumInformation.bitFlip_bitFlip, add_comm]
    have hXminus : QuantumInformation.pauliXOp k uMinus = -uMinus := by
      simp only [uMinus, map_sub, QuantumInformation.pauliXOp_ket,
        QuantumInformation.bitFlip_bitFlip]
      abel
    have hBplus : B uPlus = (-Complex.I * (β : ℂ)) • uPlus := by
      rw [smul_apply, LinearMap.coe_toContinuousLinearMap', hXplus]
    have hBminus : B uMinus = (Complex.I * (β : ℂ)) • uMinus := by
      rw [smul_apply, LinearMap.coe_toContinuousLinearMap', hXminus, smul_neg,
        ← neg_smul, neg_mul, neg_neg]
    have hexpPlus : NormedSpace.exp B uPlus = Complex.exp (-Complex.I * (β : ℂ)) • uPlus := by
      rw [Complex.exp_eq_exp_ℂ]
      exact ContinuousLinearMap.exp_apply_of_apply_eq_smul B hBplus
    have hexpMinus : NormedSpace.exp B uMinus = Complex.exp (Complex.I * (β : ℂ)) • uMinus := by
      rw [Complex.exp_eq_exp_ℂ]
      exact ContinuousLinearMap.exp_apply_of_apply_eq_smul B hBminus
    have hRplus : QuantumInformation.pauliXRotOp β k uPlus =
        Complex.exp (-Complex.I * (β : ℂ)) • uPlus := by
      rw [QuantumInformation.pauliXRotOp_def, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, LinearMap.id_apply, hXplus, ← sub_smul]
      congr 1
      have harg : -Complex.I * (β : ℂ) = ((-β : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I]
      simp [sub_eq_add_neg, mul_comm]
    have hRminus : QuantumInformation.pauliXRotOp β k uMinus =
        Complex.exp (Complex.I * (β : ℂ)) • uMinus := by
      rw [QuantumInformation.pauliXRotOp_def, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, LinearMap.id_apply, hXminus, smul_neg, sub_neg_eq_add, ← add_smul]
      congr 1
      have harg : Complex.I * (β : ℂ) = (β : ℂ) * Complex.I := mul_comm _ _
      rw [harg, Complex.exp_mul_I]
      simp [mul_comm]
    have hsum : uPlus + uMinus = (2 : ℂ) • QuantumInformation.ket z := by
      dsimp only [uPlus, uMinus]; rw [two_smul]; abel
    have h2 :
        (2 : ℂ) • QuantumInformation.pauliXRotOp β k (QuantumInformation.ket z) =
          (2 : ℂ) • NormedSpace.exp B (QuantumInformation.ket z) := by
      calc (2 : ℂ) • QuantumInformation.pauliXRotOp β k (QuantumInformation.ket z)
          = QuantumInformation.pauliXRotOp β k ((2 : ℂ) • QuantumInformation.ket z) :=
            (map_smul _ _ _).symm
        _ = QuantumInformation.pauliXRotOp β k uPlus +
              QuantumInformation.pauliXRotOp β k uMinus := by rw [← hsum, map_add]
        _ = NormedSpace.exp B uPlus + NormedSpace.exp B uMinus := by
            rw [hRplus, hRminus, hexpPlus, hexpMinus]
        _ = NormedSpace.exp B ((2 : ℂ) • QuantumInformation.ket z) := by
            rw [← map_add, hsum]
        _ = (2 : ℂ) • NormedSpace.exp B (QuantumInformation.ket z) := map_smul _ _ _
    ext w
    have hw := congrArg (fun ψ : QuantumInformation.QubitSpace N ↦ ψ.ofLp w) h2
    simp only [PiLp.smul_apply, smul_eq_mul] at hw
    exact mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) hw
  refine ContinuousLinearMap.ext fun ψ ↦ ?_
  rw [← (ketBasis N).sum_repr' ψ, map_sum, map_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [ketBasis_apply, map_smul, LinearMap.coe_toContinuousLinearMap',
    tdseConstPropagator_def, hket z]
  rfl

/-- **Exponential Identification of the QAOA Mixer Unitary (Eq. (35))**:
$U(H_B, \beta) = e^{-i \beta H_B} = \prod_{k=0}^{N-1} e^{-i \beta \sigma_x^{(k)}}$. -/
theorem qaoaMixerUnitary_toCLM_eq_exp {N : ℕ} (β : ℝ) :
    (QuantumInformation.qaoaMixerUnitary (n := N) β).toContinuousLinearMap =
      tdseConstPropagator (QuantumInformation.qaoaMixerHamiltonian (n := N)) β ∧
      tdseConstPropagator (QuantumInformation.qaoaMixerHamiltonian (n := N)) β =
        ((List.finRange N).map (fun k ↦
          tdseConstPropagator (QuantumInformation.pauliXOp k) β)).foldr (· * ·) 1 := by
  let T : Fin N → (QuantumInformation.QubitSpace N →L[ℂ] QuantumInformation.QubitSpace N) :=
    fun k ↦ (-Complex.I * (β : ℂ)) • (QuantumInformation.pauliXOp k).toContinuousLinearMap
  have hcomm : ∀ i j : Fin N, Commute (T i) (T j) := fun i j ↦ by
    refine ContinuousLinearMap.ext fun ψ ↦ PiLp.ext fun z ↦ ?_
    simp only [T, mul_apply_eq_comp, smul_apply, map_smul, LinearMap.coe_toContinuousLinearMap',
      PiLp.smul_apply, QuantumInformation.pauliXOp_apply, smul_eq_mul,
      QuantumInformation.bitFlip_comm i j z]
  have hlist : ∀ l : List (Fin N),
      NormedSpace.exp (l.map T).sum =
        (l.map (fun k ↦ NormedSpace.exp (T k))).foldr (· * ·) 1 := fun l ↦ by
    let +nondep : NormedAlgebra ℚ (QuantumInformation.QubitSpace N →L[ℂ]
        QuantumInformation.QubitSpace N) := .restrictScalars ℚ ℂ _
    induction l with
    | nil => simp
    | cons k l ih =>
      have hck : Commute (T k) (l.map T).sum := by
        clear ih
        induction l with
        | nil => simp
        | cons a as iha =>
          rw [List.map_cons, List.sum_cons]
          exact (hcomm k a).add_right iha
      rw [List.map_cons, List.sum_cons, NormedSpace.exp_add_of_commute hck, ih,
        List.map_cons, List.foldr_cons]
  have hsum : ((List.finRange N).map T).sum =
      (-Complex.I * (β : ℂ)) •
        (QuantumInformation.qaoaMixerHamiltonian (n := N)).toContinuousLinearMap := by
    rw [← Fin.sum_univ_def (f := T)]
    refine ContinuousLinearMap.ext fun ψ ↦ ?_
    simp only [T, sum_apply, smul_apply,
      LinearMap.coe_toContinuousLinearMap', QuantumInformation.qaoaMixerHamiltonian_apply,
      Finset.smul_sum]
  have hfold : ((List.finRange N).map (fun k ↦
      tdseConstPropagator (QuantumInformation.pauliXOp k) β)).foldr (· * ·) 1 =
      (QuantumInformation.qaoaMixerUnitary (n := N) β).toContinuousLinearMap := by
    rw [QuantumInformation.qaoaMixerUnitary_def]
    have hfold_l : ∀ l : List (Fin N),
        (l.map (fun k ↦ tdseConstPropagator (QuantumInformation.pauliXOp k) β)).foldr (· * ·) 1 =
          ((l.map (fun k ↦ QuantumInformation.pauliXRotOp β k)).foldr
            LinearMap.comp LinearMap.id).toContinuousLinearMap := fun l ↦ by
      induction l with
      | nil => ext ψ; simp
      | cons k l ih =>
        rw [List.map_cons, List.foldr_cons, ih, ← pauliXRotOp_toCLM_eq_exp, List.map_cons,
          List.foldr_cons]
        ext ψ
        rfl
    exact hfold_l (List.finRange N)
  have hmain := hlist (List.finRange N)
  rw [hsum] at hmain
  change tdseConstPropagator (QuantumInformation.qaoaMixerHamiltonian (n := N)) β =
    ((List.finRange N).map (fun k ↦
      tdseConstPropagator (QuantumInformation.pauliXOp k) β)).foldr (· * ·) 1 at hmain
  exact ⟨(hmain.trans hfold).symm, hmain⟩

private lemma list_sum_pi_apply {α ι : Type*} [AddCommMonoid α] (l : List (ι → α)) (z : ι) :
    l.sum z = (l.map (fun f ↦ f z)).sum := by
  induction l with
  | nil => simp
  | cons f fs ih => simp [ih]

/-- **Gate Factorization of the QAOA Phase Unitary $U(H_f, \gamma)$**: the phase separation
unitary `mlPhaseUnitary A b γ` decomposes into the composition of the two-qubit entangling $ZZ$
phase gates $U(A_{k,l}, \gamma)$ ($k < l$) followed by the single-qubit $Z$ phase gates
$U(b_k, \gamma)$. -/
theorem mlPhaseUnitary_eq_comp_zz_and_z {N : ℕ}
    (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ) (γ : ℝ) :
    mlPhaseUnitary A b γ =
      (((List.finRange N).map (fun k ↦
        (((List.finRange N).filter (fun l ↦ decide (k < l))).map
          (fun l ↦ zzPhaseGate A k l γ)).foldr LinearMap.comp LinearMap.id)).foldr
        LinearMap.comp LinearMap.id).comp
      (((List.finRange N).map (fun k ↦ zPhaseGate b k γ)).foldr
        LinearMap.comp LinearMap.id) := by
  rw [mlPhaseUnitary_def]
  let lZZ : List ((Fin N → Bool) → ℝ) :=
    (List.finRange N).map (fun k ↦
      (((List.finRange N).filter (fun l ↦ decide (k < l))).map (fun l ↦ zzPhasePot A k l)).sum)
  let lZ : List ((Fin N → Bool) → ℝ) :=
    (List.finRange N).map (fun k ↦ zPhasePot b k)
  have hpot : mlSimplifiedBitObjective A b = lZZ.sum + lZ.sum := by
    funext z
    rw [Pi.add_apply, mlSimplifiedBitObjective_apply, mlSimplifiedBpskObjective_def,
      list_sum_pi_apply, list_sum_pi_apply]
    have h1 :
        (∑ k : Fin N, ∑ l ∈ Finset.univ.filter (fun l ↦ k < l),
          A k l * (bitToBpsk z k * bitToBpsk z l)) =
          (lZZ.map (fun f ↦ f z)).sum := by
      simp only [lZZ, Fin.sum_univ_def, List.map_map]
      congr 1
      refine List.map_congr_left fun k _ ↦ ?_
      rw [Function.comp_apply, list_sum_pi_apply, List.map_map]
      have hfin :
          (Finset.univ.filter (fun l : Fin N ↦ k < l)).val =
            ↑((List.finRange N).filter (fun l : Fin N ↦ decide (k < l))) := rfl
      rw [Finset.sum, hfin, Multiset.map_coe, Multiset.sum_coe]; rfl
    have h2 :
        -(∑ k : Fin N, b k * bitToBpsk z k) = (lZ.map (fun f ↦ f z)).sum := by
      rw [← Finset.sum_neg_distrib, Fin.sum_univ_def]
      simp only [lZ, List.map_map]
      congr 1
      refine List.map_congr_left fun k _ ↦ ?_
      simp [zPhasePot_apply]
    linarith
  rw [hpot, QuantumInformation.diagPhaseUnitary_add_right,
    QuantumInformation.diagPhaseUnitary_list_sum, QuantumInformation.diagPhaseUnitary_list_sum]
  congr 1
  · simp only [lZZ, List.map_map]
    congr 1
    refine List.map_congr_left fun k _ ↦ ?_
    rw [Function.comp_apply, QuantumInformation.diagPhaseUnitary_list_sum, List.map_map]; rfl
  · simp only [lZ, List.map_map]; rfl

/-- **Counterexample to the Eq. (34b)/(34c) Inner-Loop and $N - 1$ Index Bounds**:
on the genuine 2-qubit MIMO system $\mathbf{H} = \mathbf{I}_2$, $\mathbf{y} = (1, 1)$
($\mathbf{A} = \mathbf{H}^{\mathsf{T}}\mathbf{H} = \mathbf{I}_2$,
$\mathbf{b} = \mathbf{H}^{\mathsf{T}}\mathbf{y} = (1, 1)$) at $\gamma = \pi / 4$, capping
$l < N - 1$ and nesting $U(b_k, \gamma)$ inside $\prod_{l > k}$ yields `LinearMap.id`, whereas
`mlPhaseUnitary A b (π / 4)` acts on $|00\rangle$ by $e^{i\pi/2} = i \ne 1$. -/
theorem mlPhaseUnitary_eq34b_counterexample :
    let H : Matrix (Fin 2) (Fin 2) ℝ := 1
    let y : Fin 2 → ℝ := ![1, 1]
    let A : Matrix (Fin 2) (Fin 2) ℝ := gramMatrix H
    let b : Fin 2 → ℝ := matchedFilterVec H y
    let γ : ℝ := Real.pi / 4
    let eq34b : QuantumInformation.QubitSpace 2 →ₗ[ℂ] QuantumInformation.QubitSpace 2 :=
      ((List.finRange 2).map (fun k ↦
        (((List.finRange 2).filter (fun l : Fin 2 ↦ decide (k < l ∧ (l : ℕ) < 2 - 1))).map
          (fun l ↦ (zzPhaseGate A k l γ).comp (zPhaseGate b k γ))).foldr
          LinearMap.comp LinearMap.id)).foldr LinearMap.comp LinearMap.id
    eq34b = LinearMap.id ∧ eq34b ≠ mlPhaseUnitary A b γ := by
  dsimp only
  set H : Matrix (Fin 2) (Fin 2) ℝ := 1
  set y : Fin 2 → ℝ := ![1, 1]
  set A : Matrix (Fin 2) (Fin 2) ℝ := gramMatrix H
  set b : Fin 2 → ℝ := matchedFilterVec H y
  have hA : A = 1 := by simp [A, gramMatrix_def, H]
  have hb : b = ![1, 1] := by simp [b, matchedFilterVec_def, H, y]
  have heq :
      ((List.finRange 2).map (fun k : Fin 2 ↦
        (((List.finRange 2).filter (fun l : Fin 2 ↦ decide (k < l ∧ (l : ℕ) < 2 - 1))).map
          (fun l ↦ (zzPhaseGate A k l (Real.pi / 4)).comp
            (zPhaseGate b k (Real.pi / 4)))).foldr
          LinearMap.comp LinearMap.id)).foldr LinearMap.comp LinearMap.id = LinearMap.id := by
    have hfilt : ∀ k : Fin 2,
        (List.finRange 2).filter (fun l : Fin 2 ↦ decide (k < l ∧ (l : ℕ) < 2 - 1)) = [] := by
      intro k; fin_cases k <;> decide
    simp only [hfilt, List.map_nil, List.foldr_nil]
    have hl : List.finRange 2 = [0, 1] := by decide
    simp only [hl, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, LinearMap.comp_id]
  refine ⟨heq, fun h ↦ ?_⟩
  have hz := congrArg
    (fun U : QuantumInformation.QubitSpace 2 →ₗ[ℂ] QuantumInformation.QubitSpace 2 ↦
      (U (QuantumInformation.ket ![false, false])).ofLp ![false, false]) (heq.symm.trans h)
  have hf : mlSimplifiedBitObjective A b ![false, false] = -2 := by
    rw [hA, hb, mlSimplifiedBitObjective_apply, mlSimplifiedBpskObjective_def, Fin.sum_univ_two]
    simp [bitToBpsk_apply, Finset.sum_filter, Fin.sum_univ_two]
    ring
  simp only [LinearMap.id_apply, mlPhaseUnitary_apply, QuantumInformation.ket_apply,
    ↓reduceIte, mul_one, hf] at hz
  have harg : -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) * ((-2 : ℝ) : ℂ) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two] at hz
  simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_add, one_mul] at hz
  have him := congrArg Complex.im hz
  simp only [Complex.one_im, Complex.I_im, zero_ne_one] at him

/-! ### Depth-$p$ QAOA State, Expectation Objective $F_p$, and Even Parity Symmetry -/

/-- The depth-$p$ QAOA trial state
$|\psi_p(\boldsymbol{\gamma}, \boldsymbol{\beta})\rangle =
U(H_B, \beta_p) U(H_f, \gamma_p) \cdots U(H_B, \beta_1) U(H_f, \gamma_1)|\psi(0)\rangle$
prepared from the uniform superposition state `initialUniformState N`. -/
noncomputable def mlQaoaState {N p : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (γ β : Fin p → ℝ) : QuantumInformation.QubitSpace N :=
  QuantumInformation.qaoaState (mlSimplifiedBitObjective A b) γ β (initialUniformState N)

/-- Definitional expansion of `mlQaoaState`. -/
lemma mlQaoaState_def {N p : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (γ β : Fin p → ℝ) :
    mlQaoaState A b γ β =
      QuantumInformation.qaoaState (mlSimplifiedBitObjective A b) γ β (initialUniformState N) :=
  rfl

/-- Every depth-$p$ ML QAOA state $|\psi_p(\boldsymbol{\gamma}, \boldsymbol{\beta})\rangle$ is a
normalized quantum state ($\|\psi_p(\boldsymbol{\gamma}, \boldsymbol{\beta})\| = 1$). -/
theorem isNormalizedState_mlQaoaState {N p : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (γ β : Fin p → ℝ) :
    QuantumInformation.IsNormalizedState (mlQaoaState A b γ β) :=
  (isNormalizedState_initialUniformState N).qaoaState (mlSimplifiedBitObjective A b) γ β

/-- The depth-$p$ QAOA expectation value objective
$F_p(\boldsymbol{\gamma}, \boldsymbol{\beta}) =
\langle \psi_p(\boldsymbol{\gamma}, \boldsymbol{\beta}) | H_{f,\mathrm{simp}} |
\psi_p(\boldsymbol{\gamma}, \boldsymbol{\beta}) \rangle$. -/
noncomputable def mlQaoaExpectation {N p : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (γ β : Fin p → ℝ) : ℝ :=
  QuantumInformation.qaoaEnergy (mlSimplifiedBitObjective A b) γ β (initialUniformState N)

/-- Definitional expansion of `mlQaoaExpectation`. -/
lemma mlQaoaExpectation_def {N p : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (γ β : Fin p → ℝ) :
    mlQaoaExpectation A b γ β =
      QuantumInformation.qaoaEnergy (mlSimplifiedBitObjective A b) γ β (initialUniformState N) :=
  rfl

/-- Expressing `mlQaoaExpectation` directly as the expectation value of `mlSimplifiedHamiltonian`
in `mlQaoaState`. -/
lemma mlQaoaExpectation_eq_expectationValue {N p : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (b : Fin N → ℝ) (γ β : Fin p → ℝ) :
    mlQaoaExpectation A b γ β =
      QuantumInformation.expectationValue (mlSimplifiedHamiltonian A b) (mlQaoaState A b γ β) := by
  rw [mlQaoaExpectation_def, QuantumInformation.qaoaEnergy_def,
    mlSimplifiedHamiltonian_eq_diagBasisOp, mlQaoaState_def]

/-- **Rayleigh–Ritz Ground-State Lower Bound for the ML QAOA Expectation**: there exists a ground
bitstring $z^* \in \{0, 1\}^N$ whose classical objective value $f_{\mathrm{simp}}(z^*)$ lower-bounds
$F_p(\boldsymbol{\gamma}, \boldsymbol{\beta})$ for all circuit depths $p$ and angle schedules
$(\boldsymbol{\gamma}, \boldsymbol{\beta})$. -/
theorem exists_ground_ket_le_mlQaoaExpectation {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ)
    (b : Fin N → ℝ) :
    ∃ zStar : Fin N → Bool, ∀ {p : ℕ} (γ β : Fin p → ℝ),
      mlSimplifiedBitObjective A b zStar ≤ mlQaoaExpectation A b γ β := by
  obtain ⟨zStar, hzStar⟩ :=
    QuantumInformation.exists_ground_ket_le_qaoaEnergy (mlSimplifiedBitObjective A b)
  exact ⟨zStar, fun γ β ↦ hzStar γ β (isNormalizedState_initialUniformState N)⟩

/-- Complex conjugation symmetry of `diagPhaseUnitary`: negating the angle $\gamma \mapsto -\gamma$
and conjugating all input amplitudes conjugates all output amplitudes. -/
theorem diagPhaseUnitary_neg_conj_apply {N : ℕ} (γ : ℝ) (f : (Fin N → Bool) → ℝ)
    (ψ : QuantumInformation.QubitSpace N) (x : Fin N → Bool) :
    (QuantumInformation.diagPhaseUnitary (-γ) f
      (WithLp.toLp 2 (fun z ↦ starRingEnd ℂ (ψ.ofLp z)))).ofLp x =
      starRingEnd ℂ ((QuantumInformation.diagPhaseUnitary γ f ψ).ofLp x) := by
  rw [QuantumInformation.diagPhaseUnitary_apply, QuantumInformation.diagPhaseUnitary_apply,
    map_mul, ← Complex.exp_conj]
  congr 1; simp

/-- Complex conjugation symmetry of `pauliXRotOp`: negating the rotation angle
$\beta \mapsto -\beta$ and conjugating all input amplitudes conjugates all output amplitudes. -/
theorem pauliXRotOp_neg_conj_apply {N : ℕ} (β : ℝ) (i : Fin N)
    (ψ : QuantumInformation.QubitSpace N) (x : Fin N → Bool) :
    (QuantumInformation.pauliXRotOp (-β) i
      (WithLp.toLp 2 (fun z ↦ starRingEnd ℂ (ψ.ofLp z)))).ofLp x =
      starRingEnd ℂ ((QuantumInformation.pauliXRotOp β i ψ).ofLp x) := by
  have hcos : starRingEnd ℂ (Complex.cos (β : ℂ)) = Complex.cos (β : ℂ) := by
    rw [← Complex.ofReal_cos, Complex.conj_ofReal]
  have hsin : starRingEnd ℂ (Complex.sin (β : ℂ)) = Complex.sin (β : ℂ) := by
    rw [← Complex.ofReal_sin, Complex.conj_ofReal]
  rw [QuantumInformation.pauliXRotOp_apply, QuantumInformation.pauliXRotOp_apply]
  simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, map_sub, map_mul,
    Complex.conj_I, hcos, hsin]
  ring

private noncomputable def conjState {N : ℕ} (ψ : QuantumInformation.QubitSpace N) :
    QuantumInformation.QubitSpace N :=
  WithLp.toLp 2 (fun z ↦ starRingEnd ℂ (ψ.ofLp z))

private lemma diagPhaseUnitary_neg_conjState {N : ℕ} (γ : ℝ) (f : (Fin N → Bool) → ℝ)
    (ψ : QuantumInformation.QubitSpace N) :
    QuantumInformation.diagPhaseUnitary (-γ) f (conjState ψ) =
      conjState (QuantumInformation.diagPhaseUnitary γ f ψ) := by
  ext x; exact diagPhaseUnitary_neg_conj_apply γ f ψ x

private lemma pauliXRotOp_neg_conjState {N : ℕ} (β : ℝ) (i : Fin N)
    (ψ : QuantumInformation.QubitSpace N) :
    QuantumInformation.pauliXRotOp (-β) i (conjState ψ) =
      conjState (QuantumInformation.pauliXRotOp β i ψ) := by
  ext x; exact pauliXRotOp_neg_conj_apply β i ψ x

private lemma qaoaMixerUnitary_neg_conjState {N : ℕ} (β : ℝ)
    (ψ : QuantumInformation.QubitSpace N) :
    QuantumInformation.qaoaMixerUnitary (-β) (conjState ψ) =
      conjState (QuantumInformation.qaoaMixerUnitary β ψ) := by
  rw [QuantumInformation.qaoaMixerUnitary_def, QuantumInformation.qaoaMixerUnitary_def]
  generalize List.finRange N = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, LinearMap.comp_apply, ih,
      pauliXRotOp_neg_conjState]

private lemma qaoaLayer_neg_conjState {N : ℕ} (f : (Fin N → Bool) → ℝ) (γ β : ℝ)
    (ψ : QuantumInformation.QubitSpace N) :
    QuantumInformation.qaoaLayer f (-γ) (-β) (conjState ψ) =
      conjState (QuantumInformation.qaoaLayer f γ β ψ) := by
  rw [QuantumInformation.qaoaLayer_apply, QuantumInformation.qaoaLayer_apply,
    diagPhaseUnitary_neg_conjState, qaoaMixerUnitary_neg_conjState]

private lemma qaoaUnitary_neg_conjState {N p : ℕ} (f : (Fin N → Bool) → ℝ) (γ β : Fin p → ℝ)
    (ψ : QuantumInformation.QubitSpace N) :
    QuantumInformation.qaoaUnitary f (-γ) (-β) (conjState ψ) =
      conjState (QuantumInformation.qaoaUnitary f γ β ψ) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [QuantumInformation.qaoaUnitary_succ, QuantumInformation.qaoaUnitary_succ,
      LinearMap.comp_apply, LinearMap.comp_apply]
    have hγ : ((-γ) ∘ Fin.castSucc) = -(γ ∘ Fin.castSucc) := rfl
    have hβ : ((-β) ∘ Fin.castSucc) = -(β ∘ Fin.castSucc) := rfl
    rw [hγ, hβ, ih, Pi.neg_apply, Pi.neg_apply, qaoaLayer_neg_conjState]

private lemma conjState_initialUniformState (N : ℕ) :
    conjState (initialUniformState N) = initialUniformState N := by
  ext z; simp [conjState, initialUniformState_apply]

/-- **Amplitude Complex-Conjugation Symmetry of the Depth-$p$ QAOA State**: negating all angle
schedules $(\boldsymbol{\gamma}, \boldsymbol{\beta}) \mapsto
(-\boldsymbol{\gamma}, -\boldsymbol{\beta})$ conjugates every computational-basis amplitude of
`mlQaoaState A b γ β`. -/
theorem mlQaoaState_neg_apply {N p : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (γ β : Fin p → ℝ) (z : Fin N → Bool) :
    (mlQaoaState A b (-γ) (-β)).ofLp z =
      starRingEnd ℂ ((mlQaoaState A b γ β).ofLp z) := by
  have h :=
    qaoaUnitary_neg_conjState (mlSimplifiedBitObjective A b) γ β (initialUniformState N)
  rw [conjState_initialUniformState] at h
  exact congrArg (fun ψ : QuantumInformation.QubitSpace N ↦ ψ.ofLp z) h

/-- Computational-basis Born probabilities of `mlQaoaState` are invariant under simultaneous angle
negation $(\boldsymbol{\gamma}, \boldsymbol{\beta}) \mapsto
(-\boldsymbol{\gamma}, -\boldsymbol{\beta})$. -/
theorem bornProb_mlQaoaState_neg {N p : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (γ β : Fin p → ℝ) (z : Fin N → Bool) :
    QuantumInformation.bornProb (mlQaoaState A b (-γ) (-β)) z =
      QuantumInformation.bornProb (mlQaoaState A b γ β) z := by
  rw [QuantumInformation.bornProb_apply, QuantumInformation.bornProb_apply,
    mlQaoaState_neg_apply, RCLike.norm_conj]

/-- **Even Parity Symmetry of the Depth-$p$ QAOA Expectation Value (Section VII)**:
$F_p(-\boldsymbol{\gamma}, -\boldsymbol{\beta}) = F_p(\boldsymbol{\gamma}, \boldsymbol{\beta})$. -/
theorem mlQaoaExpectation_neg {N p : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ)
    (γ β : Fin p → ℝ) :
    mlQaoaExpectation A b (-γ) (-β) = mlQaoaExpectation A b γ β := by
  rw [mlQaoaExpectation_def, mlQaoaExpectation_def, QuantumInformation.qaoaEnergy_def,
    QuantumInformation.qaoaEnergy_def, ← mlQaoaState_def, ← mlQaoaState_def,
    QuantumInformation.expectationValue_diagBasisOp_eq_sum,
    QuantumInformation.expectationValue_diagBasisOp_eq_sum]
  exact Finset.sum_congr rfl fun z _ ↦ by rw [bornProb_mlQaoaState_neg]

end Papers.arxiv_2107_05020
