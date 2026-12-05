module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Marwaha, "Local classical MAX-CUT
   algorithm outperforms $p=2$ QAOA on high-girth regular graphs", arXiv:2101.05513,
   https://arxiv.org/abs/2101.05513, DOI: https://doi.org/10.22331/q-2021-04-20-437. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Girth

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic.Ring

/-!
# Core Definitions for QAOA$_2$ and High-Girth Regular Graphs (`arXiv:2101.05513`)

This module defines the multi-qubit MAX-CUT QAOA operators, initial state, unitaries, expected cut
probabilities, and closed-form QAOA$_1$/QAOA$_2$ formulas from Section 2
(`\label{sec:qaoa2formula}`) of Kunal Marwaha, *"Local classical MAX-CUT algorithm outperforms
$p=2$ QAOA on high-girth regular graphs"* (`arXiv:2101.05513`, DOI `10.22331/q-2021-04-20-437`),
together with the structural neighborhood decomposition of $D$-regular graphs of girth $> 3$ and
girth $> 5$ used in both the QAOA$_2$ derivation (Appendix B) and the classical local algorithm
analyses (Section 3, Appendix D).

## Main definitions

* `Papers.«arxiv-2101.05513».sigmaX`, `sigmaY`, `sigmaZ`: single-qubit Pauli operators on
  `Matrix (V → Bool) (V → Bool) ℂ`, built from `Cslib.Quantum.pauliXPow` and `pauliZPow`.
* `Papers.«arxiv-2101.05513».mixingHamiltonian`, `edgeCutOp`, `problemHamiltonian`:
  $J = \sum_{v \in V} \sigma_v^x$, $C_{uv} = \frac{1}{2}(I - \sigma_u^z \sigma_v^z)$, and
  $C = \sum_{e \in E} C_e$.
* `Papers.«arxiv-2101.05513».initialState`: $\rho_0 = \bigotimes_{v \in V} (I/2 + \sigma_v^x / 2)$.
* `Papers.«arxiv-2101.05513».qaoaUnitary`, `qaoa1Unitary`, `qaoa2Unitary`, `qaoaEdgeCutProb`,
  `qaoaExpectedCut`, `qaoaExpectedCutFraction`: QAOA$_p$ evolution and expected MAX-CUT value.
* `Papers.«arxiv-2101.05513».qaoa1Formula`, `qaoa2Alpha`, `qaoa2Kappa`, `qaoa2Formula`:
  the graph-size-independent QAOA$_1$ and QAOA$_2$ formulas.
* `Papers.«arxiv-2101.05513».otherNeighbors`: neighbors of a vertex other than a specified adjacent
  vertex, with girth-$>3$ and girth-$>5$ disjointness lemmas.
-/

public section

noncomputable section

namespace Papers.arxiv_2101_05513

open Complex Finset Matrix SimpleGraph
open scoped BigOperators

section SingleBit

variable {V : Type*} [DecidableEq V]

/-- Indicator bitstring selecting qubit `v : V`. -/
def singleBit (v : V) : V → Bool := fun w ↦ decide (w = v)

@[simp] theorem singleBit_self (v : V) : singleBit v v = true := by
  simp [singleBit]

@[simp] theorem singleBit_of_ne {v w : V} (h : w ≠ v) : singleBit v w = false := by
  simp [singleBit, h]

end SingleBit

section InitialStateDef

/-- Initial QAOA product state $\rho_0 = \bigotimes_{v \in V} (I/2 + \sigma_v^x / 2)$,
represented in the computational basis with every entry equal to $2^{-|V|}$. -/
def initialState (V : Type*) [Fintype V] : Matrix (V → Bool) (V → Bool) ℂ :=
  Matrix.of fun _ _ ↦ ((2 : ℂ) ^ Fintype.card V)⁻¹

variable {V : Type*} [Fintype V]

@[simp] theorem initialState_apply (x y : V → Bool) :
    initialState V x y = ((2 : ℂ) ^ Fintype.card V)⁻¹ := by rfl

end InitialStateDef

section PauliOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Single-qubit Pauli-$X$ operator $\sigma_v^x$ acting on qubit `v`. -/
def sigmaX (v : V) : Matrix (V → Bool) (V → Bool) ℂ :=
  Cslib.Quantum.pauliXPow (singleBit v)

/-- Single-qubit Pauli-$Z$ operator $\sigma_v^z$ acting on qubit `v`. -/
def sigmaZ (v : V) : Matrix (V → Bool) (V → Bool) ℂ :=
  Cslib.Quantum.pauliZPow (singleBit v)

/-- Single-qubit Pauli-$Y$ operator $\sigma_v^y = i \sigma_v^x \sigma_v^z$ acting on qubit `v`. -/
def sigmaY (v : V) : Matrix (V → Bool) (V → Bool) ℂ :=
  Complex.I • (sigmaX v * sigmaZ v)

private lemma singleBit_dotProduct_eq (v : V) (y : V → Bool) :
    singleBit v ⬝ᵥ y = y v := by
  rw [dotProduct, Finset.sum_eq_single v]
  · have htrue : singleBit v v = (1 : Bool) := singleBit_self v
    rw [htrue, one_mul]
  · intro w _ hw
    have hfalse : singleBit v w = (0 : Bool) := singleBit_of_ne hw
    rw [hfalse, zero_mul]
  · intro h; exact (h (Finset.mem_univ v)).elim

private lemma singleBit_dotProduct_self (v : V) :
    singleBit v ⬝ᵥ singleBit v = true := by
  rw [singleBit_dotProduct_eq, singleBit_self]

private lemma singleBit_dotProduct_of_ne {u v : V} (h : u ≠ v) :
    singleBit u ⬝ᵥ singleBit v = false := by
  rw [singleBit_dotProduct_eq, singleBit_of_ne h]

/-- Matrix entries of `sigmaX v`. -/
theorem sigmaX_apply (v : V) (x y : V → Bool) :
    sigmaX v x y = if y = x + singleBit v then 1 else 0 :=
  Cslib.Quantum.pauliXPow_apply (singleBit v) x y

/-- Matrix entries of `sigmaZ v`. -/
theorem sigmaZ_apply (v : V) (x y : V → Bool) :
    sigmaZ v x y = if x = y then (Cslib.BitString.signVal (y v) : ℂ) else 0 := by
  rw [sigmaZ, Cslib.Quantum.pauliZPow_apply, singleBit_dotProduct_eq]

/-- Relation $\sigma_v^y = i \sigma_v^x \sigma_v^z$. -/
theorem sigmaY_eq (v : V) : sigmaY v = Complex.I • (sigmaX v * sigmaZ v) := by rfl

/-- Pauli-$X$ squares to the identity. -/
@[simp] theorem sigmaX_mul_self (v : V) : sigmaX v * sigmaX v = 1 :=
  Cslib.Quantum.pauliXPow_mul_self (singleBit v)

/-- Pauli-$Z$ squares to the identity. -/
@[simp] theorem sigmaZ_mul_self (v : V) : sigmaZ v * sigmaZ v = 1 :=
  Cslib.Quantum.pauliZPow_mul_self (singleBit v)

/-- Pauli-$X$ is Hermitian. -/
theorem sigmaX_isHermitian (v : V) : (sigmaX v).IsHermitian :=
  Cslib.Quantum.pauliXPow_isHermitian (singleBit v)

/-- Pauli-$Z$ is Hermitian. -/
theorem sigmaZ_isHermitian (v : V) : (sigmaZ v).IsHermitian :=
  Cslib.Quantum.pauliZPow_isHermitian (singleBit v)

/-- Pauli-$X$ operators on any two vertices commute. -/
theorem sigmaX_comm (u v : V) : sigmaX u * sigmaX v = sigmaX v * sigmaX u := by
  simp only [sigmaX, Cslib.Quantum.pauliXPow_mul, add_comm]

/-- Pauli-$Z$ operators on any two vertices commute. -/
theorem sigmaZ_comm (u v : V) : sigmaZ u * sigmaZ v = sigmaZ v * sigmaZ u := by
  simp only [sigmaZ, Cslib.Quantum.pauliZPow_mul, add_comm]

/-- Pauli-$Z$ and Pauli-$X$ on the same vertex anticommute. -/
theorem sigmaZ_mul_sigmaX_self (v : V) :
    sigmaZ v * sigmaX v = -(sigmaX v * sigmaZ v) := by
  have h := Cslib.Quantum.pauliZPow_mul_pauliXPow (singleBit v) (singleBit v)
  rw [singleBit_dotProduct_self, Cslib.BitString.signVal_true] at h
  simpa [sigmaX, sigmaZ] using h

/-- Pauli-$Z$ and Pauli-$X$ on distinct vertices commute. -/
theorem sigmaZ_mul_sigmaX_of_ne {u v : V} (h : u ≠ v) :
    sigmaZ u * sigmaX v = sigmaX v * sigmaZ u := by
  have h1 := Cslib.Quantum.pauliZPow_mul_pauliXPow (singleBit v) (singleBit u)
  rw [singleBit_dotProduct_of_ne h.symm, Cslib.BitString.signVal_false] at h1
  simpa [sigmaX, sigmaZ] using h1

end PauliOperators

section QAOAHamiltonians

/-- QAOA mixing Hamiltonian $J = \sum_{v \in V} \sigma_v^x$. -/
def mixingHamiltonian (V : Type*) [Fintype V] [DecidableEq V] :
    Matrix (V → Bool) (V → Bool) ℂ :=
  ∑ v : V, sigmaX v

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Expansion of `mixingHamiltonian V` as a sum over vertices. -/
theorem mixingHamiltonian_eq : mixingHamiltonian V = ∑ v : V, sigmaX v := by rfl

/-- MAX-CUT edge cut operator $C_{uv} = \frac{1}{2}(I - \sigma_u^z \sigma_v^z)$. -/
def edgeCutOp (u v : V) : Matrix (V → Bool) (V → Bool) ℂ :=
  ((1 / 2 : ℂ)) • (1 - sigmaZ u * sigmaZ v)

/-- Expansion of `edgeCutOp u v`. -/
theorem edgeCutOp_eq (u v : V) :
    edgeCutOp u v = ((1 / 2 : ℂ)) • (1 - sigmaZ u * sigmaZ v) := by rfl

/-- Symmetry of the edge cut operator $C_{uv} = C_{vu}$. -/
theorem edgeCutOp_comm (u v : V) : edgeCutOp u v = edgeCutOp v u := by
  simp only [edgeCutOp, sigmaZ_comm]

/-- Edge cut operator indexed by an unordered edge `e : Sym2 V`. -/
def edgeCutOpSym2 (e : Sym2 V) : Matrix (V → Bool) (V → Bool) ℂ :=
  Sym2.lift ⟨edgeCutOp, edgeCutOp_comm⟩ e

@[simp] theorem edgeCutOpSym2_mk (u v : V) : edgeCutOpSym2 s(u, v) = edgeCutOp u v := by rfl

/-- MAX-CUT problem Hamiltonian $C = \sum_{e \in E(G)} C_e$. -/
def problemHamiltonian (G : SimpleGraph V) [DecidableRel G.Adj] :
    Matrix (V → Bool) (V → Bool) ℂ :=
  ∑ e ∈ G.edgeFinset, edgeCutOpSym2 e

/-- Expansion of `problemHamiltonian G` as a sum over edges. -/
theorem problemHamiltonian_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    problemHamiltonian G = ∑ e ∈ G.edgeFinset, edgeCutOpSym2 e := by rfl

/-- One QAOA stage unitary $e^{-i \beta J} e^{-i \gamma C}$. -/
def qaoaStage (G : SimpleGraph V) [DecidableRel G.Adj] (γ β : ℝ) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixingHamiltonian V) *
    NormedSpace.exp ((-Complex.I * (γ : ℂ)) • problemHamiltonian G)

/-- Expansion of `qaoaStage G γ β`. -/
theorem qaoaStage_eq (G : SimpleGraph V) [DecidableRel G.Adj] (γ β : ℝ) :
    qaoaStage G γ β =
      NormedSpace.exp ((-Complex.I * (β : ℂ)) • mixingHamiltonian V) *
        NormedSpace.exp ((-Complex.I * (γ : ℂ)) • problemHamiltonian G) := by rfl

/-- General $p$-stage QAOA unitary
$U_p(\gamma, \beta) = e^{-i \beta_p J} e^{-i \gamma_p C} \cdots e^{-i \beta_1 J} e^{-i \gamma_1 C}$.
-/
def qaoaUnitary (G : SimpleGraph V) [DecidableRel G.Adj] :
    {p : ℕ} → (Fin p → ℝ) → (Fin p → ℝ) → Matrix (V → Bool) (V → Bool) ℂ
  | 0, _, _ => 1
  | _ + 1, γ, β =>
      qaoaStage G (γ (Fin.last _)) (β (Fin.last _)) *
        qaoaUnitary G (Fin.init γ) (Fin.init β)

/-- Depth-$1$ QAOA unitary $U_1(\gamma_1, \beta_1) = e^{-i \beta_1 J} e^{-i \gamma_1 C}$. -/
def qaoa1Unitary (G : SimpleGraph V) [DecidableRel G.Adj] (γ₁ β₁ : ℝ) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  qaoaStage G γ₁ β₁

/-- Expansion of `qaoa1Unitary`. -/
theorem qaoa1Unitary_eq (G : SimpleGraph V) [DecidableRel G.Adj] (γ₁ β₁ : ℝ) :
    qaoa1Unitary G γ₁ β₁ = qaoaStage G γ₁ β₁ := by rfl

/-- Depth-$2$ QAOA unitary
$U_2(\gamma_1, \beta_1, \gamma_2, \beta_2) =
e^{-i\beta_2 J} e^{-i\gamma_2 C} e^{-i\beta_1 J} e^{-i\gamma_1 C}$. -/
def qaoa2Unitary (G : SimpleGraph V) [DecidableRel G.Adj] (γ₁ β₁ γ₂ β₂ : ℝ) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  qaoaStage G γ₂ β₂ * qaoaStage G γ₁ β₁

/-- Expansion of `qaoa2Unitary`. -/
theorem qaoa2Unitary_eq (G : SimpleGraph V) [DecidableRel G.Adj] (γ₁ β₁ γ₂ β₂ : ℝ) :
    qaoa2Unitary G γ₁ β₁ γ₂ β₂ = qaoaStage G γ₂ β₂ * qaoaStage G γ₁ β₁ := by rfl

theorem qaoaUnitary_one (G : SimpleGraph V) [DecidableRel G.Adj] (γ β : Fin 1 → ℝ) :
    qaoaUnitary G γ β = qaoa1Unitary G (γ 0) (β 0) := by
  simp [qaoaUnitary, qaoa1Unitary]

theorem qaoaUnitary_two (G : SimpleGraph V) [DecidableRel G.Adj] (γ β : Fin 2 → ℝ) :
    qaoaUnitary G γ β = qaoa2Unitary G (γ 0) (β 0) (γ 1) (β 1) := by
  simp [qaoaUnitary, qaoa2Unitary, Fin.init]

/-- Probability that a unitary evolution `U` from `initialState V` cuts edge `(u, v)`:
$f_{uv} = \mathrm{Tr}[\rho_0 U^\dagger C_{uv} U]$. -/
def qaoaEdgeCutProb (U : Matrix (V → Bool) (V → Bool) ℂ) (u v : V) : ℂ :=
  (initialState V * Uᴴ * edgeCutOp u v * U).trace

/-- Expansion of `qaoaEdgeCutProb`. -/
theorem qaoaEdgeCutProb_eq (U : Matrix (V → Bool) (V → Bool) ℂ) (u v : V) :
    qaoaEdgeCutProb U u v = (initialState V * Uᴴ * edgeCutOp u v * U).trace := by rfl

/-- Symmetry of edge cut probability $f_{uv} = f_{vu}$. -/
theorem qaoaEdgeCutProb_comm (U : Matrix (V → Bool) (V → Bool) ℂ) (u v : V) :
    qaoaEdgeCutProb U u v = qaoaEdgeCutProb U v u := by
  simp only [qaoaEdgeCutProb, edgeCutOp_comm]

/-- Edge cut probability indexed by an unordered edge `e : Sym2 V`. -/
def qaoaEdgeCutProbSym2 (U : Matrix (V → Bool) (V → Bool) ℂ) (e : Sym2 V) : ℂ :=
  (initialState V * Uᴴ * edgeCutOpSym2 e * U).trace

@[simp] theorem qaoaEdgeCutProbSym2_mk (U : Matrix (V → Bool) (V → Bool) ℂ) (u v : V) :
    qaoaEdgeCutProbSym2 U s(u, v) = qaoaEdgeCutProb U u v := by rfl

/-- Total expected number of edges cut by unitary `U`:
$\mathrm{Tr}[C U \rho_0 U^\dagger]$. -/
def qaoaExpectedCut (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Matrix (V → Bool) (V → Bool) ℂ) : ℂ :=
  (problemHamiltonian G * U * initialState V * Uᴴ).trace

/-- Expected cut fraction $\frac{1}{|E(G)|}\mathrm{Tr}[C U \rho_0 U^\dagger]$. -/
def qaoaExpectedCutFraction (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Matrix (V → Bool) (V → Bool) ℂ) : ℂ :=
  qaoaExpectedCut G U / (G.edgeFinset.card : ℂ)

/-- Linearity of trace:
$\mathrm{Tr}[C U \rho_0 U^\dagger] =
\sum_{e \in E(G)} \mathrm{Tr}[\rho_0 U^\dagger C_e U]$ (Section 2, `main.tex:54`). -/
theorem qaoaExpectedCut_eq_sum_edgeCutProb (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Matrix (V → Bool) (V → Bool) ℂ) :
    qaoaExpectedCut G U = ∑ e ∈ G.edgeFinset, qaoaEdgeCutProbSym2 U e := by
  unfold qaoaExpectedCut problemHamiltonian qaoaEdgeCutProbSym2
  simp only [Finset.sum_mul, trace_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  calc
    (edgeCutOpSym2 e * U * initialState V * Uᴴ).trace
        = ((edgeCutOpSym2 e * U) * (initialState V * Uᴴ)).trace := by
            simp only [Matrix.mul_assoc]
    _ = ((initialState V * Uᴴ) * (edgeCutOpSym2 e * U)).trace := Matrix.trace_mul_comm _ _
    _ = (initialState V * Uᴴ * edgeCutOpSym2 e * U).trace := by
            simp only [Matrix.mul_assoc]

/-- If every edge of a graph with nonempty edge set has the same cut probability `val`,
then the expected cut fraction equals `val`. -/
theorem qaoaExpectedCutFraction_eq_of_const (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Matrix (V → Bool) (V → Bool) ℂ) (val : ℂ) (hE : G.edgeFinset.Nonempty)
    (hconst : ∀ u v, G.Adj u v → qaoaEdgeCutProb U u v = val) :
    qaoaExpectedCutFraction G U = val := by
  unfold qaoaExpectedCutFraction
  rw [qaoaExpectedCut_eq_sum_edgeCutProb]
  have hsum : ∑ e ∈ G.edgeFinset, qaoaEdgeCutProbSym2 U e = ∑ _e ∈ G.edgeFinset, val := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : G.Adj u v := (G.mem_edgeFinset).mp he
      exact hconst u v hadj
  rw [hsum, Finset.sum_const, nsmul_eq_mul]
  have hcard : (G.edgeFinset.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hE.card_pos.ne'
  exact mul_div_cancel_left₀ val hcard

end QAOAHamiltonians

section ClosedFormFormulas

/-- Graph-size-independent QAOA$_1$ expected cut fraction on triangle-free $D$-regular graphs:
$f_1(\gamma_1, \beta_1) =
\frac{1}{2} + \sin(2\beta_1)\cos(2\beta_1)\sin(\gamma_1)\cos^{D-1}(\gamma_1)$. -/
def qaoa1Formula (D : ℕ) (γ₁ β₁ : ℝ) : ℝ :=
  1 / 2 + Real.sin (2 * β₁) * Real.cos (2 * β₁) * Real.sin γ₁ * Real.cos γ₁ ^ (D - 1)

/-- Expansion of `qaoa1Formula`. -/
theorem qaoa1Formula_eq (D : ℕ) (γ₁ β₁ : ℝ) :
    qaoa1Formula D γ₁ β₁ =
      1 / 2 + Real.sin (2 * β₁) * Real.cos (2 * β₁) * Real.sin γ₁ * Real.cos γ₁ ^ (D - 1) := by
  rfl

/-- The $\alpha(\gamma_1, \beta_1, \gamma_2)$ term in the Main Theorem (`main.tex:84-87`). -/
def qaoa2Alpha (D : ℕ) (γ₁ β₁ γ₂ : ℝ) : ℂ :=
  let m : ℂ := Real.cos γ₂
  let n : ℂ := Real.sin γ₂
  let r : ℂ := Real.cos (2 * β₁)
  let t : ℂ := Real.sin (2 * β₁)
  let y : ℂ := Real.cos γ₁
  let z : ℂ := Real.sin γ₁
  (1 + r) * (-m * r * z - n * y) * (m * y - n * r * z) ^ (D - 1) +
    (1 - r) * (m * r * z - n * y) * (m * y + n * r * z) ^ (D - 1) +
    t * ((m * t * y ^ (D - 1) * z + Complex.I * n) *
          (m + Complex.I * n * t * y ^ (D - 1) * z) ^ (D - 1) +
        (m * t * y ^ (D - 1) * z - Complex.I * n) *
          (m - Complex.I * n * t * y ^ (D - 1) * z) ^ (D - 1))

/-- Expansion of `qaoa2Alpha`. -/
theorem qaoa2Alpha_eq (D : ℕ) (γ₁ β₁ γ₂ : ℝ) :
    qaoa2Alpha D γ₁ β₁ γ₂ =
      let m : ℂ := Real.cos γ₂
      let n : ℂ := Real.sin γ₂
      let r : ℂ := Real.cos (2 * β₁)
      let t : ℂ := Real.sin (2 * β₁)
      let y : ℂ := Real.cos γ₁
      let z : ℂ := Real.sin γ₁
      (1 + r) * (-m * r * z - n * y) * (m * y - n * r * z) ^ (D - 1) +
        (1 - r) * (m * r * z - n * y) * (m * y + n * r * z) ^ (D - 1) +
        t * ((m * t * y ^ (D - 1) * z + Complex.I * n) *
              (m + Complex.I * n * t * y ^ (D - 1) * z) ^ (D - 1) +
            (m * t * y ^ (D - 1) * z - Complex.I * n) *
              (m - Complex.I * n * t * y ^ (D - 1) * z) ^ (D - 1)) := by
  rfl

/-- The $\kappa(\gamma_1, \beta_1, \gamma_2)$ term in the Main Theorem (`main.tex:78-82`). -/
def qaoa2Kappa (D : ℕ) (γ₁ β₁ γ₂ : ℝ) : ℂ :=
  let m : ℂ := Real.cos γ₂
  let n : ℂ := Real.sin γ₂
  let r : ℂ := Real.cos (2 * β₁)
  let t : ℂ := Real.sin (2 * β₁)
  let y : ℂ := Real.cos γ₁
  let z : ℂ := Real.sin γ₁
  ((1 + r) * (m * y - n * r * z) ^ (D - 1) -
      (1 - r) * (m * y + n * r * z) ^ (D - 1)) *
    ((m + Complex.I * n * t * y ^ (D - 1) * z) ^ (D - 1) +
      (m - Complex.I * n * t * y ^ (D - 1) * z) ^ (D - 1))

/-- Expansion of `qaoa2Kappa`. -/
theorem qaoa2Kappa_eq (D : ℕ) (γ₁ β₁ γ₂ : ℝ) :
    qaoa2Kappa D γ₁ β₁ γ₂ =
      let m : ℂ := Real.cos γ₂
      let n : ℂ := Real.sin γ₂
      let r : ℂ := Real.cos (2 * β₁)
      let t : ℂ := Real.sin (2 * β₁)
      let y : ℂ := Real.cos γ₁
      let z : ℂ := Real.sin γ₁
      ((1 + r) * (m * y - n * r * z) ^ (D - 1) -
          (1 - r) * (m * y + n * r * z) ^ (D - 1)) *
        ((m + Complex.I * n * t * y ^ (D - 1) * z) ^ (D - 1) +
          (m - Complex.I * n * t * y ^ (D - 1) * z) ^ (D - 1)) := by
  rfl

/-- Graph-size-independent QAOA$_2$ expected cut fraction on $D$-regular graphs of girth $> 5$
(Main Theorem, `main.tex:69-87`). -/
def qaoa2Formula (D : ℕ) (γ₁ β₁ γ₂ β₂ : ℝ) : ℂ :=
  let c : ℂ := Real.cos (2 * β₂)
  let s : ℂ := Real.sin (2 * β₂)
  let r : ℂ := Real.cos (2 * β₁)
  let t : ℂ := Real.sin (2 * β₁)
  let y : ℂ := Real.cos γ₁
  let z : ℂ := Real.sin γ₁
  1 / 2 + c ^ 2 * r * t * y ^ (D - 1) * z -
    (c * s / 2) * qaoa2Alpha D γ₁ β₁ γ₂ -
    (s ^ 2 * t * z / 4) * qaoa2Kappa D γ₁ β₁ γ₂

/-- Expansion of `qaoa2Formula`. -/
theorem qaoa2Formula_eq (D : ℕ) (γ₁ β₁ γ₂ β₂ : ℝ) :
    qaoa2Formula D γ₁ β₁ γ₂ β₂ =
      let c : ℂ := Real.cos (2 * β₂)
      let s : ℂ := Real.sin (2 * β₂)
      let r : ℂ := Real.cos (2 * β₁)
      let t : ℂ := Real.sin (2 * β₁)
      let y : ℂ := Real.cos γ₁
      let z : ℂ := Real.sin γ₁
      1 / 2 + c ^ 2 * r * t * y ^ (D - 1) * z -
        (c * s / 2) * qaoa2Alpha D γ₁ β₁ γ₂ -
        (s ^ 2 * t * z / 4) * qaoa2Kappa D γ₁ β₁ γ₂ := by
  rfl

/-- The complex expression `qaoa2Alpha` is real-valued. -/
theorem qaoa2Alpha_im (D : ℕ) (γ₁ β₁ γ₂ : ℝ) : (qaoa2Alpha D γ₁ β₁ γ₂).im = 0 := by
  have hconj : starRingEnd ℂ (qaoa2Alpha D γ₁ β₁ γ₂) = qaoa2Alpha D γ₁ β₁ γ₂ := by
    unfold qaoa2Alpha
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_one, Complex.conj_ofReal,
      Complex.conj_I]
    ring
  exact Complex.conj_eq_iff_im.mp hconj

/-- The complex expression `qaoa2Kappa` is real-valued. -/
theorem qaoa2Kappa_im (D : ℕ) (γ₁ β₁ γ₂ : ℝ) : (qaoa2Kappa D γ₁ β₁ γ₂).im = 0 := by
  have hconj : starRingEnd ℂ (qaoa2Kappa D γ₁ β₁ γ₂) = qaoa2Kappa D γ₁ β₁ γ₂ := by
    unfold qaoa2Kappa
    simp only [map_add, map_sub, map_mul, map_pow, map_one, Complex.conj_ofReal, Complex.conj_I]
    ring
  exact Complex.conj_eq_iff_im.mp hconj

/-- The complex expression `qaoa2Formula` is real-valued. -/
theorem qaoa2Formula_im (D : ℕ) (γ₁ β₁ γ₂ β₂ : ℝ) :
    (qaoa2Formula D γ₁ β₁ γ₂ β₂).im = 0 := by
  have hconj : starRingEnd ℂ (qaoa2Formula D γ₁ β₁ γ₂ β₂) = qaoa2Formula D γ₁ β₁ γ₂ β₂ := by
    have hα : starRingEnd ℂ (qaoa2Alpha D γ₁ β₁ γ₂) = qaoa2Alpha D γ₁ β₁ γ₂ :=
      Complex.conj_eq_iff_im.mpr (qaoa2Alpha_im D γ₁ β₁ γ₂)
    have hκ : starRingEnd ℂ (qaoa2Kappa D γ₁ β₁ γ₂) = qaoa2Kappa D γ₁ β₁ γ₂ :=
      Complex.conj_eq_iff_im.mpr (qaoa2Kappa_im D γ₁ β₁ γ₂)
    unfold qaoa2Formula
    simp only [map_add, map_sub, map_mul, map_div₀, map_pow, map_one, map_ofNat,
      Complex.conj_ofReal, hα, hκ]
  exact Complex.conj_eq_iff_im.mp hconj

/-- Real-valued version of `qaoa2Formula`. -/
def qaoa2FormulaReal (D : ℕ) (γ₁ β₁ γ₂ β₂ : ℝ) : ℝ :=
  (qaoa2Formula D γ₁ β₁ γ₂ β₂).re

@[simp] theorem ofReal_qaoa2FormulaReal (D : ℕ) (γ₁ β₁ γ₂ β₂ : ℝ) :
    ((qaoa2FormulaReal D γ₁ β₁ γ₂ β₂ : ℝ) : ℂ) = qaoa2Formula D γ₁ β₁ γ₂ β₂ :=
  Complex.ext rfl (by simp [qaoa2Formula_im])

end ClosedFormFormulas

section ShortCycles

variable {V : Type*}

/-- Absence of triangles from girth $> 3$ (`(3 : ℕ∞) < G.egirth`). -/
theorem not_triangle_of_three_lt_egirth {G : SimpleGraph V} (hg : (3 : ℕ∞) < G.egirth)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) : False := by
  let p : G.Walk a a := Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))
  have hcyc : p.IsCycle := by
    refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
    · simp [p, hab.ne, hab.ne.symm, hbc.ne, hca.ne, hca.ne.symm]
    · simp [p]
    · simp [p, hab.ne.symm, hbc.ne, hca.ne]
  have hle : G.egirth ≤ (3 : ℕ∞) := by
    simpa [p] using hcyc.egirth_le_length
  exact not_lt_of_ge hle hg

/-- Absence of 4-cycles from girth $> 4$ (`(4 : ℕ∞) < G.egirth`). -/
theorem not_four_cycle_of_four_lt_egirth {G : SimpleGraph V} (hg : (4 : ℕ∞) < G.egirth)
    {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : a ≠ c) (hbd : b ≠ d) : False := by
  let p : G.Walk a a :=
    Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hda Walk.nil)))
  have hcyc : p.IsCycle := by
    refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
    · simp [p, hab.ne, hab.ne.symm, hbc.ne, hcd.ne, hda.ne, hda.ne.symm, hac, hac.symm, hbd]
    · simp [p]
    · simp [p, hab.ne.symm, hbc.ne, hcd.ne, hda.ne, hac.symm, hbd]
  have hle : G.egirth ≤ (4 : ℕ∞) := by
    simpa [p] using hcyc.egirth_le_length
  exact not_lt_of_ge hle hg

/-- Absence of 5-cycles from girth $> 5$ (`(5 : ℕ∞) < G.egirth`). -/
theorem not_five_cycle_of_five_lt_egirth {G : SimpleGraph V} (hg : (5 : ℕ∞) < G.egirth)
    {a b c d e : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hea : G.Adj e a)
    (hac : a ≠ c) (had : a ≠ d) (hbd : b ≠ d) (hbe : b ≠ e) (hce : c ≠ e) : False := by
  let p : G.Walk a a :=
    Walk.cons hab (Walk.cons hbc (Walk.cons hcd (Walk.cons hde (Walk.cons hea Walk.nil))))
  have hcyc : p.IsCycle := by
    refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
    · simp [p, hab.ne, hab.ne.symm, hbc.ne, hcd.ne, hde.ne, hea.ne, hea.ne.symm,
        hac, hac.symm, had, had.symm, hbd, hbe, hce]
    · simp [p]
    · simp [p, hab.ne.symm, hbc.ne, hcd.ne, hde.ne, hea.ne, hac.symm, had.symm, hbd, hbe, hce]
  have hle : G.egirth ≤ (5 : ℕ∞) := by
    simpa [p] using hcyc.egirth_le_length
  exact not_lt_of_ge hle hg

end ShortCycles

section HighGirthNeighborhood

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Neighbors of `u` other than `v`. -/
def otherNeighbors (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : Finset V :=
  G.neighborFinset u \ {v}

theorem mem_otherNeighbors {G : SimpleGraph V} [DecidableRel G.Adj] {u v w : V} :
    w ∈ otherNeighbors G u v ↔ G.Adj u w ∧ w ≠ v := by
  simp [otherNeighbors, G.mem_neighborFinset]

theorem card_otherNeighbors {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}
    (hreg : G.IsRegularOfDegree D) {u v : V} (huv : G.Adj u v) :
    (otherNeighbors G u v).card = D - 1 := by
  unfold otherNeighbors
  rw [Finset.card_sdiff_of_subset
      (Finset.singleton_subset_iff.mpr ((G.mem_neighborFinset u v).mpr huv)),
    Finset.card_singleton, G.card_neighborFinset_eq_degree, hreg u]

/-- For a triangle-free graph (`3 < G.egirth`) and adjacent `u ~ v`, the sets of other neighbors
`otherNeighbors G u v` and `otherNeighbors G v u` are disjoint. -/
theorem disjoint_otherNeighbors {G : SimpleGraph V} [DecidableRel G.Adj]
    (hg : (3 : ℕ∞) < G.egirth) {u v : V} (huv : G.Adj u v) :
    Disjoint (otherNeighbors G u v) (otherNeighbors G v u) := by
  rw [Finset.disjoint_left]
  intro w hwu hwv
  rw [mem_otherNeighbors] at hwu hwv
  exact not_triangle_of_three_lt_egirth hg huv hwv.1 hwu.1.symm

/-- For girth $> 3$, no two distinct vertices in `otherNeighbors G u v` are adjacent. -/
theorem not_adj_in_otherNeighbors {G : SimpleGraph V} [DecidableRel G.Adj]
    (hg : (3 : ℕ∞) < G.egirth) {u v w₁ w₂ : V}
    (hw₁ : w₁ ∈ otherNeighbors G u v) (hw₂ : w₂ ∈ otherNeighbors G u v) :
    ¬ G.Adj w₁ w₂ := by
  intro hadj
  rw [mem_otherNeighbors] at hw₁ hw₂
  exact not_triangle_of_three_lt_egirth hg hw₁.1 hadj hw₂.1.symm

/-- For girth $> 4$, no vertex in `otherNeighbors G u v` is adjacent to any vertex in
`otherNeighbors G v u`. -/
theorem not_adj_between_otherNeighbors {G : SimpleGraph V} [DecidableRel G.Adj]
    (hg : (4 : ℕ∞) < G.egirth) {u v w x : V} (huv : G.Adj u v)
    (hw : w ∈ otherNeighbors G u v) (hx : x ∈ otherNeighbors G v u) :
    ¬ G.Adj w x := by
  intro hwx
  rw [mem_otherNeighbors] at hw hx
  exact not_four_cycle_of_four_lt_egirth hg huv hx.1 hwx.symm hw.1.symm hx.2.symm hw.2.symm

/-- For girth $> 4$, if `w ∈ otherNeighbors G u v` and `y ∈ otherNeighbors G w u`, then `y` is
outside `{u, v} ∪ otherNeighbors G u v ∪ otherNeighbors G v u`. -/
theorem not_mem_radius1_of_mem_outer {G : SimpleGraph V} [DecidableRel G.Adj]
    (hg : (4 : ℕ∞) < G.egirth) {u v w y : V} (huv : G.Adj u v)
    (hw : w ∈ otherNeighbors G u v) (hy : y ∈ otherNeighbors G w u) :
    y ≠ u ∧ y ≠ v ∧ y ∉ otherNeighbors G u v ∧ y ∉ otherNeighbors G v u := by
  have hg3 : (3 : ℕ∞) < G.egirth := lt_trans (by decide : (3 : ℕ∞) < 4) hg
  rw [mem_otherNeighbors] at hw hy
  refine ⟨hy.2, ?_, ?_, ?_⟩
  · rintro rfl
    exact not_triangle_of_three_lt_egirth hg3 huv hy.1.symm hw.1.symm
  · intro hyu
    exact not_adj_in_otherNeighbors hg3 (mem_otherNeighbors.mpr hw) hyu hy.1
  · intro hyv
    exact not_adj_between_otherNeighbors hg huv (mem_otherNeighbors.mpr hw) hyv hy.1

/-- For girth $> 4$, distinct `w₁, w₂ ∈ otherNeighbors G u v` have disjoint outer neighborhoods
`otherNeighbors G w₁ u` and `otherNeighbors G w₂ u`. -/
theorem disjoint_outer_same_side {G : SimpleGraph V} [DecidableRel G.Adj]
    (hg : (4 : ℕ∞) < G.egirth) {u v w₁ w₂ : V}
    (hw₁ : w₁ ∈ otherNeighbors G u v) (hw₂ : w₂ ∈ otherNeighbors G u v) (hne : w₁ ≠ w₂) :
    Disjoint (otherNeighbors G w₁ u) (otherNeighbors G w₂ u) := by
  rw [Finset.disjoint_left]
  intro y hy₁ hy₂
  rw [mem_otherNeighbors] at hw₁ hw₂ hy₁ hy₂
  exact not_four_cycle_of_four_lt_egirth hg hw₁.1 hy₁.1 hy₂.1.symm hw₂.1.symm hy₁.2.symm hne

/-- For girth $> 5$, any `w ∈ otherNeighbors G u v` and `x ∈ otherNeighbors G v u` have disjoint
outer neighborhoods `otherNeighbors G w u` and `otherNeighbors G x v`. -/
theorem disjoint_outer_opposite_side {G : SimpleGraph V} [DecidableRel G.Adj]
    (hg : (5 : ℕ∞) < G.egirth) {u v w x : V} (huv : G.Adj u v)
    (hw : w ∈ otherNeighbors G u v) (hx : x ∈ otherNeighbors G v u) :
    Disjoint (otherNeighbors G w u) (otherNeighbors G x v) := by
  have hg3 : (3 : ℕ∞) < G.egirth := lt_trans (by decide : (3 : ℕ∞) < 5) hg
  have hg4 : (4 : ℕ∞) < G.egirth := lt_trans (by decide : (4 : ℕ∞) < 5) hg
  rw [Finset.disjoint_left]
  intro y hyw hyx
  have h1 := not_mem_radius1_of_mem_outer hg4 huv hw hyw
  have hwx : w ≠ x := fun h ↦
    Finset.disjoint_left.mp (disjoint_otherNeighbors hg3 huv) hw (h ▸ hx)
  rw [mem_otherNeighbors] at hw hx hyw hyx
  exact not_five_cycle_of_five_lt_egirth hg hw.1 hyw.1 hyx.1.symm hx.1.symm huv.symm
    h1.1.symm hx.2.symm hwx hw.2 h1.2.1

end HighGirthNeighborhood

end Papers.arxiv_2101_05513
