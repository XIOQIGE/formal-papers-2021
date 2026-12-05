module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anbang Wu, Gushu Li, Yufei Ding, Yuan Xie,
   "Mitigating Noise-Induced Gradient Vanishing in Variational Quantum Algorithm Training",
   arXiv:2111.13209, https://arxiv.org/abs/2111.13209. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_13209.NoisyVQC
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Truncated-Subspace Cost Functions `C_1`, `C_2`, and Gradient Mitigation

This module formalizes Sections 3.1–3.2 (`main.tex`, lines 320–408),
the regularized/penalized definitions (`main.tex:443-449`), and Appendices A–B
(`main.tex:662-778`) of *Mitigating Noise-Induced Gradient Vanishing in Variational Quantum
Algorithm Training* (`arXiv:2111.13209`):

* `measProb`, `subspaceObs1`, `subspaceObs2`, and **Definition 3.1** (`cost1Eig`, `cost1State`,
  `NoisyVQC.cost1`, `main.tex:325-330`).
* **Proposition 3.1** (`cost1_eq_trace_ratio`, `main.tex:335-341`).
* **Proposition 3.2** (`NoisyVQC.deriv_cost1_bound_sharp`, `NoisyVQC.deriv_cost1_bound`,
  `NoisyVQC.deriv_cost1_bound_of_grad_bound`, `main.tex:358-362`, `664-689`).
* **Proposition 3.3** (`cost1_pauli_formula`, `tendsto_deriv_cost1_zero`,
  `NoisyVQC.tendsto_deriv_cost1_zero`, `main.tex:367-371`, `691-706`).
* **Definition 3.2** (`tracelessObs`, `cost2State`, `NoisyVQC.cost2`, `main.tex:380-385`) and the
  regularized/penalized variants `cost2RegState` and `cost2PenState` (`main.tex:443-449`).
* **Proposition 3.4** (`NoisyVQC.hasDerivAt_cost2`, `NoisyVQC.deriv_cost2_eq`,
  `main.tex:392-397`, `714-723`).
* **Theorem 3.1** (`NoisyVQC.deriv_cost1_eq_deriv_cost2_add`,
  `NoisyVQC.mitigating_gradient_vanishing`,
  `NoisyVQC.mitigating_gradient_vanishing_of_grad_bound`, `main.tex:403-406`, `729-778`).
* Concrete counterexamples to the literal constants in Proposition 3.2 and Theorem 3.1 and a
  non-degenerate joint-hypothesis witness are formalized in
  `Papers.arxiv_2111_13209.GradientCounterexamples`.
-/

namespace Papers.arxiv_2111_13209

open Cslib.Quantum
open scoped ComplexOrder Matrix

public section

/-! ### Inner product helper on Pauli vectors -/

/-- The Euclidean inner product of `pauliCoeffVec M` and `pauliWeightVec O` equals
`∑_{p ≠ 0} pauliCoeff M p * pauliWeight O p`. -/
theorem inner_pauliCoeffVec_pauliWeightVec {n : ℕ}
    (M O : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    inner ℝ (pauliCoeffVec M) (pauliWeightVec O) =
      ∑ p : NonIdPauli n, pauliCoeff M p * pauliWeight O p := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, pauliCoeffVec_apply, pauliWeightVec_apply, mul_comm]

/-! ### Measurement probabilities and truncated-subspace observables -/

/-- Measurement probability `p_i = Tr(ρ |i⟩⟨i|).re` of eigenstate `|i⟩` of a Hermitian observable
`O` in quantum state `ρ` (`main.tex:328`). -/
noncomputable def measProb {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) (i : QubitBasis n) : ℝ :=
  (ρ * pureState (hO.eigenvectorBasis i)).trace.re

/-- Trace formula for `measProb`. -/
theorem measProb_eq {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) (i : QubitBasis n) :
    measProb hO ρ i = (ρ * pureState (hO.eigenvectorBasis i)).trace.re := by
  unfold measProb; rfl

/-- `Tr(ρ |v⟩⟨v|)` equals the quadratic form `⟨v, ρ v⟩`. -/
theorem trace_mul_pureState_re {ι : Type*} [Fintype ι]
    (ρ : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
    (ρ * pureState v).trace = star v.ofLp ⬝ᵥ ρ.mulVec v.ofLp := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, pureState_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  ring

/-- Measurement probabilities `p_i = Tr(ρ |i⟩⟨i|).re` are nonnegative for any density matrix `ρ`. -/
theorem measProb_nonneg {n : ℕ} {O ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (hρ : IsDensityMatrix ρ) (i : QubitBasis n) :
    0 ≤ measProb hO ρ i := by
  unfold measProb
  rw [trace_mul_pureState_re]
  have h := hρ.posSemidef.dotProduct_mulVec_nonneg (hO.eigenvectorBasis i).ofLp
  exact (Complex.nonneg_iff.mp h).1

/-- Completeness of the eigenbasis of a Hermitian matrix: `∑_i |i⟩⟨i| = 1`. -/
theorem sum_pureState_eigenvectorBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {O : Matrix ι ι ℂ} (hO : O.IsHermitian) :
    ∑ i : ι, pureState (hO.eigenvectorBasis i) = (1 : Matrix ι ι ℂ) := by
  let U : Matrix ι ι ℂ := (hO.eigenvectorUnitary : Matrix ι ι ℂ)
  have hUU : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      (Matrix.mem_unitaryGroup_iff.mp hO.eigenvectorUnitary.2)
  ext y z
  rw [Matrix.sum_apply, ← hUU, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (hO.eigenvectorBasis i).ofLp y = U y i := rfl
  have h2 : (hO.eigenvectorBasis i).ofLp z = U z i := rfl
  rw [pureState_apply, Matrix.conjTranspose_apply, h1, h2]

/-- Measurement probabilities sum to `1` over the full eigenbasis for any density matrix `ρ`. -/
theorem sum_measProb_eq_one {n : ℕ} {O ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (hρ : IsDensityMatrix ρ) :
    ∑ i : QubitBasis n, measProb hO ρ i = 1 := by
  unfold measProb
  rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum,
    sum_pureState_eigenvectorBasis hO, Matrix.mul_one, hρ.trace_eq_one, Complex.one_re]

/-- Subspace probability sum `∑_{i ∈ S} p_i` is nonnegative for any density matrix `ρ`. -/
theorem sum_measProb_nonneg {n : ℕ} {O ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (hρ : IsDensityMatrix ρ) (S : Finset (QubitBasis n)) :
    0 ≤ ∑ i ∈ S, measProb hO ρ i :=
  Finset.sum_nonneg fun i _ ↦ measProb_nonneg hO hρ i

/-- Subspace probability sum `∑_{i ∈ S} p_i` is at most `1` for any density matrix `ρ`. -/
theorem sum_measProb_le_one {n : ℕ} {O ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (hρ : IsDensityMatrix ρ) (S : Finset (QubitBasis n)) :
    ∑ i ∈ S, measProb hO ρ i ≤ 1 := by
  calc
    ∑ i ∈ S, measProb hO ρ i ≤ ∑ i : QubitBasis n, measProb hO ρ i :=
      Finset.sum_le_univ_sum_of_nonneg fun i ↦ measProb_nonneg hO hρ i
    _ = 1 := sum_measProb_eq_one hO hρ

/-- Each measurement probability satisfies `p_i ≤ 1`. -/
theorem measProb_le_one {n : ℕ} {O ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (hρ : IsDensityMatrix ρ) (i : QubitBasis n) :
    measProb hO ρ i ≤ 1 := by
  simpa using sum_measProb_le_one hO hρ {i}

/-- Truncated observable `O_1 = ∑_{i ∈ S} λ_i |i⟩⟨i|` (`main.tex:340`). -/
noncomputable def subspaceObs1 {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (S : Finset (QubitBasis n)) :
    Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  ∑ i ∈ S, (hO.eigenvalues i : ℂ) • pureState (hO.eigenvectorBasis i)

/-- Sum formula for `subspaceObs1`. -/
theorem subspaceObs1_eq_sum {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (S : Finset (QubitBasis n)) :
    subspaceObs1 hO S =
      ∑ i ∈ S, (hO.eigenvalues i : ℂ) • pureState (hO.eigenvectorBasis i) := by
  unfold subspaceObs1; rfl

/-- Truncated subspace projector `O_2 = ∑_{i ∈ S} |i⟩⟨i|` (`main.tex:340`). -/
noncomputable def subspaceObs2 {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (S : Finset (QubitBasis n)) :
    Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  ∑ i ∈ S, pureState (hO.eigenvectorBasis i)

/-- Sum formula for `subspaceObs2`. -/
theorem subspaceObs2_eq_sum {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (S : Finset (QubitBasis n)) :
    subspaceObs2 hO S = ∑ i ∈ S, pureState (hO.eigenvectorBasis i) := by
  unfold subspaceObs2; rfl

/-- `subspaceObs1 hO S` is Hermitian. -/
theorem isHermitian_subspaceObs1 {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (S : Finset (QubitBasis n)) :
    (subspaceObs1 hO S).IsHermitian := by
  unfold subspaceObs1
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (posSemidef_pureState _).isHermitian.eq]

/-- `subspaceObs2 hO S` is Hermitian. -/
theorem isHermitian_subspaceObs2 {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (S : Finset (QubitBasis n)) :
    (subspaceObs2 hO S).IsHermitian := by
  unfold subspaceObs2
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ ↦ (posSemidef_pureState _).isHermitian.eq

/-- Trace of a pure-state projector `|v⟩⟨v|` equals `‖v‖^2 = 1` for unit `v`. -/
theorem trace_pureState_of_norm_eq_one {ι : Type*} [Fintype ι]
    {v : EuclideanSpace ℂ ι} (hv : ‖v‖ = 1) :
    (pureState v).trace = 1 :=
  (isDensityMatrix_pureState hv).trace_eq_one

/-- Trace of `subspaceObs1 hO S` is `∑_{i ∈ S} λ_i`. -/
theorem trace_subspaceObs1 {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (S : Finset (QubitBasis n)) :
    (subspaceObs1 hO S).trace = ∑ i ∈ S, (hO.eigenvalues i : ℂ) := by
  unfold subspaceObs1
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.trace_smul, smul_eq_mul,
    trace_pureState_of_norm_eq_one (hO.eigenvectorBasis.orthonormal.1 i), mul_one]

/-- Real part of the trace of `subspaceObs1 hO S` is `∑_{i ∈ S} λ_i`. -/
theorem trace_subspaceObs1_re {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (S : Finset (QubitBasis n)) :
    (subspaceObs1 hO S).trace.re = ∑ i ∈ S, hO.eigenvalues i := by
  rw [trace_subspaceObs1, Complex.re_sum]
  simp

/-- Trace of `subspaceObs2 hO S` is `|S|`. -/
theorem trace_subspaceObs2 {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (S : Finset (QubitBasis n)) :
    (subspaceObs2 hO S).trace = (S.card : ℂ) := by
  unfold subspaceObs2
  rw [Matrix.trace_sum]
  calc
    ∑ i ∈ S, (pureState (hO.eigenvectorBasis i)).trace
      = ∑ _i ∈ S, (1 : ℂ) :=
        Finset.sum_congr rfl fun i _ ↦
          trace_pureState_of_norm_eq_one (hO.eigenvectorBasis.orthonormal.1 i)
    _ = (S.card : ℂ) := by simp

/-- Real part of the trace of `subspaceObs2 hO S` is `|S|`. -/
theorem trace_subspaceObs2_re {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (S : Finset (QubitBasis n)) :
    (subspaceObs2 hO S).trace.re = (S.card : ℝ) := by
  rw [trace_subspaceObs2]
  simp

/-- `Tr(ρ O_1).re = ∑_{i ∈ S} λ_i p_i` (`main.tex:342`). -/
theorem trace_mul_subspaceObs1_re {n : ℕ} {O ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (hρ : ρ.IsHermitian) (S : Finset (QubitBasis n)) :
    (ρ * subspaceObs1 hO S).trace.re = ∑ i ∈ S, hO.eigenvalues i * measProb hO ρ i := by
  unfold subspaceObs1 measProb
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    ← ofReal_trace_mul_re hρ (posSemidef_pureState _).isHermitian,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]

/-- `Tr(ρ O_2).re = ∑_{i ∈ S} p_i` (`main.tex:342`). -/
theorem trace_mul_subspaceObs2_re {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ)
    (S : Finset (QubitBasis n)) :
    (ρ * subspaceObs2 hO S).trace.re = ∑ i ∈ S, measProb hO ρ i := by
  unfold subspaceObs2 measProb
  rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]

/-- `0 ≤ Tr(ρ O_2).re` for any density matrix `ρ`. -/
theorem trace_mul_subspaceObs2_re_nonneg {n : ℕ} {O ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (hρ : IsDensityMatrix ρ) (S : Finset (QubitBasis n)) :
    0 ≤ (ρ * subspaceObs2 hO S).trace.re := by
  rw [trace_mul_subspaceObs2_re]
  exact sum_measProb_nonneg hO hρ S

/-- `Tr(ρ O_2).re ≤ 1` for any density matrix `ρ`. -/
theorem trace_mul_subspaceObs2_re_le_one {n : ℕ} {O ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (hρ : IsDensityMatrix ρ) (S : Finset (QubitBasis n)) :
    (ρ * subspaceObs2 hO S).trace.re ≤ 1 := by
  rw [trace_mul_subspaceObs2_re]
  exact sum_measProb_le_one hO hρ S

/-! ### Definition 3.1, Proposition 3.1, and Example 3.1 -/

/-- **Definition 3.1 (`def:cost1_original`, `main.tex:325-330`, Cost function of truncated
subspace)**: `C_1(ρ) = (∑_{i ∈ S} λ_i p_i) / (∑_{i ∈ S} p_i)`. -/
noncomputable def cost1Eig {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (S : Finset (QubitBasis n))
    (ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) : ℝ :=
  (∑ i ∈ S, hO.eigenvalues i * measProb hO ρ i) / (∑ i ∈ S, measProb hO ρ i)

/-- Ratio formula for `cost1Eig`. -/
theorem cost1Eig_eq_div {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (S : Finset (QubitBasis n))
    (ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    cost1Eig hO S ρ =
      (∑ i ∈ S, hO.eigenvalues i * measProb hO ρ i) / (∑ i ∈ S, measProb hO ρ i) := by
  unfold cost1Eig; rfl

/-- Observable-ratio form of `C_1` (`equ:defc1`, `main.tex:338`):
`C_1(ρ) = Tr(ρ O_1).re / Tr(ρ O_2).re`. -/
noncomputable def cost1State {n : ℕ}
    (O₁ O₂ ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) : ℝ :=
  (ρ * O₁).trace.re / (ρ * O₂).trace.re

/-- Ratio formula for `cost1State`. -/
theorem cost1State_eq_div {n : ℕ}
    (O₁ O₂ ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    cost1State O₁ O₂ ρ = (ρ * O₁).trace.re / (ρ * O₂).trace.re := by
  unfold cost1State; rfl

/-- Truncated-subspace cost function `C_1(θ) = Tr(ρ_L(θ) O_1) / Tr(ρ_L(θ) O_2)` on a noisy VQC
(`equ:defc1`, `main.tex:338`). -/
noncomputable def NoisyVQC.cost1 {n L m : ℕ} (c : NoisyVQC n L m)
    (O₁ O₂ : Matrix (QubitBasis n) (QubitBasis n) ℂ) (θ : Fin L → Fin m → ℝ) : ℝ :=
  cost1State O₁ O₂ (c.outputState θ)

/-- State-evaluation formula for `NoisyVQC.cost1`. -/
theorem NoisyVQC.cost1_eq_cost1State {n L m : ℕ} (c : NoisyVQC n L m)
    (O₁ O₂ : Matrix (QubitBasis n) (QubitBasis n) ℂ) (θ : Fin L → Fin m → ℝ) :
    c.cost1 O₁ O₂ θ = cost1State O₁ O₂ (c.outputState θ) := by
  unfold NoisyVQC.cost1; rfl

/-- **Proposition 3.1 (`prop:cost1_observable`, `main.tex:335-341`, Truncated cost function with
observables)**: `C_1 = (∑_{i ∈ S} λ_i p_i) / (∑_{i ∈ S} p_i) = Tr(ρ O_1) / Tr(ρ O_2)`. -/
theorem cost1_eq_trace_ratio {n : ℕ} {O ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (hρ : ρ.IsHermitian) (S : Finset (QubitBasis n)) :
    cost1Eig hO S ρ = cost1State (subspaceObs1 hO S) (subspaceObs2 hO S) ρ := by
  unfold cost1Eig cost1State
  rw [trace_mul_subspaceObs1_re hO hρ S, trace_mul_subspaceObs2_re hO ρ S]

/-- **Proposition 3.1 (`prop:cost1_observable`)** specialized to a noisy VQC output state. -/
theorem NoisyVQC.cost1_eq_cost1Eig {n L m : ℕ} (c : NoisyVQC n L m)
    {O : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hO : O.IsHermitian)
    (S : Finset (QubitBasis n)) (θ : Fin L → Fin m → ℝ) :
    c.cost1 (subspaceObs1 hO S) (subspaceObs2 hO S) θ =
      cost1Eig hO S (c.outputState θ) :=
  (cost1_eq_trace_ratio hO (c.isDensityMatrix_outputState θ).posSemidef.isHermitian S).symm

/-- Magnitude bound for `C_1`: when `∑_{i ∈ S} p_i > 0`, `|C_1(ρ)| ≤ max_{i ∈ S} |λ_i|`. -/
theorem abs_cost1State_le_max_abs_eigenval {n : ℕ}
    {O ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hO : O.IsHermitian) (hρ : IsDensityMatrix ρ)
    {S : Finset (QubitBasis n)} (hS : S.Nonempty)
    (hpos : 0 < (ρ * subspaceObs2 hO S).trace.re) :
    |cost1State (subspaceObs1 hO S) (subspaceObs2 hO S) ρ| ≤
      S.sup' hS (fun i ↦ |hO.eigenvalues i|) := by
  rw [← cost1_eq_trace_ratio hO hρ.posSemidef.isHermitian S]
  unfold cost1Eig
  have hden_pos : 0 < ∑ i ∈ S, measProb hO ρ i := by
    rwa [← trace_mul_subspaceObs2_re hO ρ S]
  rw [abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  calc
    |∑ i ∈ S, hO.eigenvalues i * measProb hO ρ i|
      ≤ ∑ i ∈ S, |hO.eigenvalues i * measProb hO ρ i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ i ∈ S, |hO.eigenvalues i| * measProb hO ρ i := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (measProb_nonneg hO hρ i)]
    _ ≤ ∑ i ∈ S, S.sup' hS (fun j ↦ |hO.eigenvalues j|) * measProb hO ρ i := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        exact mul_le_mul_of_nonneg_right (Finset.le_sup' (fun j ↦ |hO.eigenvalues j|) hi)
          (measProb_nonneg hO hρ i)
    _ = S.sup' hS (fun j ↦ |hO.eigenvalues j|) * ∑ i ∈ S, measProb hO ρ i :=
        (Finset.mul_sum _ _ _).symm

/-- When all eigenvalues on `S` are nonnegative, `S.sup' hS |λ_i| = S.sup' hS λ_i`. -/
theorem sup_abs_eq_sup_of_nonneg {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) {S : Finset (QubitBasis n)} (hS : S.Nonempty)
    (hnonneg : ∀ i ∈ S, 0 ≤ hO.eigenvalues i) :
    S.sup' hS (fun i ↦ |hO.eigenvalues i|) = S.sup' hS (fun i ↦ hO.eigenvalues i) := by
  refine Finset.sup'_congr hS rfl fun i hi ↦ abs_of_nonneg (hnonneg i hi)

/-- Pure-state projector of a standard basis vector `EuclideanSpace.single x 1` equals the matrix
unit `Matrix.single x x 1`. -/
theorem pureState_euclideanSingle {ι : Type*} [DecidableEq ι] (x : ι) :
    pureState (EuclideanSpace.single x (1 : ℂ)) = Matrix.single x x (1 : ℂ) := by
  ext y z
  simp only [pureState_apply, Matrix.single_apply, EuclideanSpace.single]
  by_cases hy : x = y <;> by_cases hz : x = z
  · subst hy; subst hz; simp
  · subst hy; simp [hz, Ne.symm hz]
  · subst hz; simp [hy, Ne.symm hy]
  · simp [hy, Ne.symm hy]

/-! ### Derivative of `C_1` and Proposition 3.2 -/

/-- Exact quotient-rule derivative of `C_1(θ)` in Pauli coordinates (`main.tex:673`). -/
theorem NoisyVQC.hasDerivAt_cost1 {n L m : ℕ} (c : NoisyVQC n L m)
    {O₁ O₂ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO₁ : O₁.IsHermitian) (hO₂ : O₂.IsHermitian)
    (θ : Fin L → Fin m → ℝ) (l : Fin L) (j : Fin m)
    (hden : (c.outputState θ * O₂).trace.re ≠ 0) :
    HasDerivAt (fun t ↦ c.cost1 O₁ O₂ (updateParam θ l j t))
      (inner ℝ (pauliCoeffVec (c.stateDeriv θ l j)) (pauliWeightVec O₁) /
          (c.outputState θ * O₂).trace.re -
        c.cost1 O₁ O₂ θ *
          (inner ℝ (pauliCoeffVec (c.stateDeriv θ l j)) (pauliWeightVec O₂) /
            (c.outputState θ * O₂).trace.re))
      (θ l j) := by
  have h1 := c.hasDerivAt_trace_mul_re O₁ θ l j
  have h2 := c.hasDerivAt_trace_mul_re O₂ θ l j
  have hdiv := h1.fun_div h2 (by rwa [updateParam_self])
  rw [updateParam_self] at hdiv
  have hd1 : (c.stateDeriv θ l j * O₁).trace.re =
      inner ℝ (pauliCoeffVec (c.stateDeriv θ l j)) (pauliWeightVec O₁) := by
    rw [inner_pauliCoeffVec_pauliWeightVec]
    exact trace_traceless_mul_re_eq (c.isHermitian_stateDeriv θ l j)
      (c.trace_stateDeriv θ l j) hO₁
  have hd2 : (c.stateDeriv θ l j * O₂).trace.re =
      inner ℝ (pauliCoeffVec (c.stateDeriv θ l j)) (pauliWeightVec O₂) := by
    rw [inner_pauliCoeffVec_pauliWeightVec]
    exact trace_traceless_mul_re_eq (c.isHermitian_stateDeriv θ l j)
      (c.trace_stateDeriv θ l j) hO₂
  have hval :
      ((c.stateDeriv θ l j * O₁).trace.re * (c.outputState θ * O₂).trace.re -
        (c.outputState θ * O₁).trace.re * (c.stateDeriv θ l j * O₂).trace.re) /
          (c.outputState θ * O₂).trace.re ^ 2 =
      inner ℝ (pauliCoeffVec (c.stateDeriv θ l j)) (pauliWeightVec O₁) /
          (c.outputState θ * O₂).trace.re -
        c.cost1 O₁ O₂ θ *
          (inner ℝ (pauliCoeffVec (c.stateDeriv θ l j)) (pauliWeightVec O₂) /
            (c.outputState θ * O₂).trace.re) := by
    rw [hd1, hd2, NoisyVQC.cost1, cost1State]
    field_simp [hden]
  rw [hval] at hdiv
  simpa only [NoisyVQC.cost1, cost1State] using hdiv

/-- Exact `deriv` identity for `C_1(θ)` (`main.tex:673`). -/
theorem NoisyVQC.deriv_cost1_eq {n L m : ℕ} (c : NoisyVQC n L m)
    {O₁ O₂ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO₁ : O₁.IsHermitian) (hO₂ : O₂.IsHermitian)
    (θ : Fin L → Fin m → ℝ) (l : Fin L) (j : Fin m)
    (hden : (c.outputState θ * O₂).trace.re ≠ 0) :
    deriv (fun t ↦ c.cost1 O₁ O₂ (updateParam θ l j t)) (θ l j) =
      inner ℝ (pauliCoeffVec (c.stateDeriv θ l j)) (pauliWeightVec O₁) /
          (c.outputState θ * O₂).trace.re -
        c.cost1 O₁ O₂ θ *
          (inner ℝ (pauliCoeffVec (c.stateDeriv θ l j)) (pauliWeightVec O₂) /
            (c.outputState θ * O₂).trace.re) :=
  (c.hasDerivAt_cost1 hO₁ hO₂ θ l j hden).deriv

/-- Core gradient bound for `C_1` given any upper bound `‖g^L‖_2 ≤ B_g`:
`|∂_{θ_{lj}} C_1| ≤ (‖w_1‖_2 / k_2 + (max_{i ∈ S} |λ_i|) ‖w_2‖_2 / k_2) * B_g`. -/
private theorem deriv_cost1_bound_core {n L m : ℕ} (c : NoisyVQC n L m)
    {O : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hO : O.IsHermitian)
    {S : Finset (QubitBasis n)} (hS : S.Nonempty)
    (θ : Fin L → Fin m → ℝ) (l : Fin L) (j : Fin m)
    (hden : |(subspaceObs2 hO S).trace.re / (2 ^ n : ℝ)| ≤
      |(c.outputState θ * subspaceObs2 hO S).trace.re|)
    {B_g : ℝ} (hBg : ‖pauliCoeffVec (c.stateDeriv θ l j)‖ ≤ B_g) :
    let O₁ := subspaceObs1 hO S
    let O₂ := subspaceObs2 hO S
    let k₂ := O₂.trace.re / (2 ^ n : ℝ)
    |deriv (fun t ↦ c.cost1 O₁ O₂ (updateParam θ l j t)) (θ l j)| ≤
      (‖pauliWeightVec O₁‖ / k₂ +
        S.sup' hS (fun i ↦ |hO.eigenvalues i|) * (‖pauliWeightVec O₂‖ / k₂)) * B_g := by
  intro O₁ O₂ k₂
  have hO₁ : O₁.IsHermitian := isHermitian_subspaceObs1 hO S
  have hO₂ : O₂.IsHermitian := isHermitian_subspaceObs2 hO S
  have hk₂_pos : 0 < k₂ := by
    dsimp only [k₂, O₂]
    rw [trace_subspaceObs2_re]
    have hcard : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
    positivity
  have htr_nonneg : 0 ≤ (c.outputState θ * O₂).trace.re :=
    trace_mul_subspaceObs2_re_nonneg hO (c.isDensityMatrix_outputState θ) S
  have htr_ge : k₂ ≤ (c.outputState θ * O₂).trace.re := by
    have h := hden
    rw [abs_of_pos hk₂_pos, abs_of_nonneg htr_nonneg] at h
    exact h
  have htr_pos : 0 < (c.outputState θ * O₂).trace.re := lt_of_lt_of_le hk₂_pos htr_ge
  have htr_ne : (c.outputState θ * O₂).trace.re ≠ 0 := ne_of_gt htr_pos
  rw [c.deriv_cost1_eq hO₁ hO₂ θ l j htr_ne]
  have hC1 : |c.cost1 O₁ O₂ θ| ≤ S.sup' hS (fun i ↦ |hO.eigenvalues i|) :=
    abs_cost1State_le_max_abs_eigenval hO (c.isDensityMatrix_outputState θ) hS htr_pos
  have hinv_le : ((c.outputState θ * O₂).trace.re)⁻¹ ≤ k₂⁻¹ :=
    inv_anti₀ hk₂_pos htr_ge
  have hcs1 : |inner ℝ (pauliCoeffVec (c.stateDeriv θ l j)) (pauliWeightVec O₁)| ≤
      ‖pauliCoeffVec (c.stateDeriv θ l j)‖ * ‖pauliWeightVec O₁‖ :=
    abs_real_inner_le_norm _ _
  have hcs2 : |inner ℝ (pauliCoeffVec (c.stateDeriv θ l j)) (pauliWeightVec O₂)| ≤
      ‖pauliCoeffVec (c.stateDeriv θ l j)‖ * ‖pauliWeightVec O₂‖ :=
    abs_real_inner_le_norm _ _
  have hsup_nonneg : 0 ≤ S.sup' hS (fun i ↦ |hO.eigenvalues i|) := by
    rcases hS with ⟨i₀, hi₀⟩
    exact le_trans (abs_nonneg _) (Finset.le_sup' (fun i ↦ |hO.eigenvalues i|) hi₀)
  have hterm1 :
      |inner ℝ (pauliCoeffVec (c.stateDeriv θ l j)) (pauliWeightVec O₁) /
        (c.outputState θ * O₂).trace.re| ≤
      (‖pauliWeightVec O₁‖ / k₂) * ‖pauliCoeffVec (c.stateDeriv θ l j)‖ := by
    rw [abs_div, abs_of_pos htr_pos, div_eq_mul_inv, div_eq_mul_inv]
    calc
      |inner ℝ (pauliCoeffVec (c.stateDeriv θ l j)) (pauliWeightVec O₁)| *
          ((c.outputState θ * O₂).trace.re)⁻¹
        ≤ (‖pauliCoeffVec (c.stateDeriv θ l j)‖ * ‖pauliWeightVec O₁‖) * k₂⁻¹ :=
          mul_le_mul hcs1 hinv_le (inv_nonneg.mpr (le_of_lt htr_pos)) (by positivity)
      _ = ‖pauliWeightVec O₁‖ * k₂⁻¹ * ‖pauliCoeffVec (c.stateDeriv θ l j)‖ := by ring
  have hterm2 :
      |c.cost1 O₁ O₂ θ *
        (inner ℝ (pauliCoeffVec (c.stateDeriv θ l j)) (pauliWeightVec O₂) /
          (c.outputState θ * O₂).trace.re)| ≤
      (S.sup' hS (fun i ↦ |hO.eigenvalues i|) * (‖pauliWeightVec O₂‖ / k₂)) *
        ‖pauliCoeffVec (c.stateDeriv θ l j)‖ := by
    rw [abs_mul, abs_div, abs_of_pos htr_pos, div_eq_mul_inv, div_eq_mul_inv]
    have hfrac :
        |inner ℝ (pauliCoeffVec (c.stateDeriv θ l j)) (pauliWeightVec O₂)| *
          ((c.outputState θ * O₂).trace.re)⁻¹ ≤
        ‖pauliWeightVec O₂‖ * k₂⁻¹ * ‖pauliCoeffVec (c.stateDeriv θ l j)‖ := by
      calc
        |inner ℝ (pauliCoeffVec (c.stateDeriv θ l j)) (pauliWeightVec O₂)| *
            ((c.outputState θ * O₂).trace.re)⁻¹
          ≤ (‖pauliCoeffVec (c.stateDeriv θ l j)‖ * ‖pauliWeightVec O₂‖) * k₂⁻¹ :=
            mul_le_mul hcs2 hinv_le (inv_nonneg.mpr (le_of_lt htr_pos)) (by positivity)
        _ = ‖pauliWeightVec O₂‖ * k₂⁻¹ * ‖pauliCoeffVec (c.stateDeriv θ l j)‖ := by ring
    calc
      |c.cost1 O₁ O₂ θ| *
          (|inner ℝ (pauliCoeffVec (c.stateDeriv θ l j)) (pauliWeightVec O₂)| *
            ((c.outputState θ * O₂).trace.re)⁻¹)
        ≤ S.sup' hS (fun i ↦ |hO.eigenvalues i|) *
            (‖pauliWeightVec O₂‖ * k₂⁻¹ * ‖pauliCoeffVec (c.stateDeriv θ l j)‖) :=
          mul_le_mul hC1 hfrac (by positivity) hsup_nonneg
      _ = S.sup' hS (fun i ↦ |hO.eigenvalues i|) * (‖pauliWeightVec O₂‖ * k₂⁻¹) *
            ‖pauliCoeffVec (c.stateDeriv θ l j)‖ := by ring
  calc
    |inner ℝ (pauliCoeffVec (c.stateDeriv θ l j)) (pauliWeightVec O₁) /
        (c.outputState θ * O₂).trace.re -
      c.cost1 O₁ O₂ θ *
        (inner ℝ (pauliCoeffVec (c.stateDeriv θ l j)) (pauliWeightVec O₂) /
          (c.outputState θ * O₂).trace.re)|
      ≤ |inner ℝ (pauliCoeffVec (c.stateDeriv θ l j)) (pauliWeightVec O₁) /
          (c.outputState θ * O₂).trace.re| +
        |c.cost1 O₁ O₂ θ *
          (inner ℝ (pauliCoeffVec (c.stateDeriv θ l j)) (pauliWeightVec O₂) /
            (c.outputState θ * O₂).trace.re)| := abs_sub _ _
    _ ≤ (‖pauliWeightVec O₁‖ / k₂) * ‖pauliCoeffVec (c.stateDeriv θ l j)‖ +
        (S.sup' hS (fun i ↦ |hO.eigenvalues i|) * (‖pauliWeightVec O₂‖ / k₂)) *
          ‖pauliCoeffVec (c.stateDeriv θ l j)‖ := add_le_add hterm1 hterm2
    _ = (‖pauliWeightVec O₁‖ / k₂ +
          S.sup' hS (fun i ↦ |hO.eigenvalues i|) * (‖pauliWeightVec O₂‖ / k₂)) *
          ‖pauliCoeffVec (c.stateDeriv θ l j)‖ := by ring
    _ ≤ (‖pauliWeightVec O₁‖ / k₂ +
          S.sup' hS (fun i ↦ |hO.eigenvalues i|) * (‖pauliWeightVec O₂‖ / k₂)) * B_g :=
        mul_le_mul_of_nonneg_left hBg (by positivity)

/-- **Proposition 3.2 (`prop:gradc1`, `main.tex:358-362`, `664-689`, sharp repaired bound)**:
Under physical local Pauli noise, for any nonempty `S` and parameter point with
`|Tr(O_2 ρ_L)| ≥ |Tr(O_2) / 2^n|`,
`|∂ C_1| ≤ 2 √(2^n - 1) (‖w_1‖_2 / k_2 + max |λ_i| ‖w_2‖_2 / k_2) N_{lj} ‖η_{lj}‖_∞ q^L`. -/
theorem NoisyVQC.deriv_cost1_bound_sharp {n L m : ℕ} (c : NoisyVQC n L m)
    (hphys : c.noise.IsPhysical)
    {O : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hO : O.IsHermitian)
    {S : Finset (QubitBasis n)} (hS : S.Nonempty)
    (θ : Fin L → Fin m → ℝ) (l : Fin L) (j : Fin m)
    (hden : |(subspaceObs2 hO S).trace.re / (2 ^ n : ℝ)| ≤
      |(c.outputState θ * subspaceObs2 hO S).trace.re|) :
    let O₁ := subspaceObs1 hO S
    let O₂ := subspaceObs2 hO S
    let k₂ := O₂.trace.re / (2 ^ n : ℝ)
    let h' := (‖pauliWeightVec O₁‖ / k₂ +
      S.sup' hS (fun i ↦ |hO.eigenvalues i|) * (‖pauliWeightVec O₂‖ / k₂)) *
      (observableRank ((c.layers l).H j) : ℝ) * ‖pauliWeight ((c.layers l).H j)‖
    |deriv (fun t ↦ c.cost1 O₁ O₂ (updateParam θ l j t)) (θ l j)| ≤
      2 * Real.sqrt ((2 ^ n : ℝ) - 1) * h' * c.noise.noiseParam ^ L := by
  intro O₁ O₂ k₂ h'
  have hcore := deriv_cost1_bound_core c hO hS θ l j hden
    (c.grad_van_pauli_sharp hphys θ l j).2
  simpa only [O₁, O₂, k₂, h', mul_assoc, mul_left_comm, mul_comm] using hcore

/-- **Proposition 3.2 (`prop:gradc1`, `k_2^2`-denominator repaired bound matching `main.tex:361`)**:
Since `0 < k_2 = |S| / 2^n ≤ 1`, the repaired bound also holds with `‖w_2‖_2 / k_2^2` in place of
`‖w_2‖_2 / k_2`. -/
theorem NoisyVQC.deriv_cost1_bound {n L m : ℕ} (c : NoisyVQC n L m)
    (hphys : c.noise.IsPhysical)
    {O : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hO : O.IsHermitian)
    {S : Finset (QubitBasis n)} (hS : S.Nonempty)
    (θ : Fin L → Fin m → ℝ) (l : Fin L) (j : Fin m)
    (hden : |(subspaceObs2 hO S).trace.re / (2 ^ n : ℝ)| ≤
      |(c.outputState θ * subspaceObs2 hO S).trace.re|) :
    let O₁ := subspaceObs1 hO S
    let O₂ := subspaceObs2 hO S
    let k₂ := O₂.trace.re / (2 ^ n : ℝ)
    let h := (‖pauliWeightVec O₁‖ / k₂ +
      S.sup' hS (fun i ↦ |hO.eigenvalues i|) * (‖pauliWeightVec O₂‖ / k₂ ^ 2)) *
      (observableRank ((c.layers l).H j) : ℝ) * ‖pauliWeight ((c.layers l).H j)‖
    |deriv (fun t ↦ c.cost1 O₁ O₂ (updateParam θ l j t)) (θ l j)| ≤
      2 * Real.sqrt ((2 ^ n : ℝ) - 1) * h * c.noise.noiseParam ^ L := by
  intro O₁ O₂ k₂ h
  have hsharp := c.deriv_cost1_bound_sharp hphys hO hS θ l j hden
  have hk₂_pos : 0 < k₂ := by
    dsimp only [k₂, O₂]
    rw [trace_subspaceObs2_re]
    have hcard : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
    positivity
  have hk₂_le_one : k₂ ≤ 1 := by
    dsimp only [k₂, O₂]
    rw [trace_subspaceObs2_re, div_le_one (by positivity)]
    have hle : S.card ≤ Fintype.card (QubitBasis n) := Finset.card_le_univ S
    rw [card_qubitBasis] at hle
    exact_mod_cast hle
  have hk2_sq_le : k₂ ^ 2 ≤ k₂ := by nlinarith
  have hdiv_le : ‖pauliWeightVec O₂‖ / k₂ ≤ ‖pauliWeightVec O₂‖ / k₂ ^ 2 :=
    div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hk₂_pos 2) hk2_sq_le
  have hsup_nonneg : 0 ≤ S.sup' hS (fun i ↦ |hO.eigenvalues i|) := by
    rcases hS with ⟨i₀, hi₀⟩
    exact le_trans (abs_nonneg _) (Finset.le_sup' (fun i ↦ |hO.eigenvalues i|) hi₀)
  have hq_nonneg : 0 ≤ c.noise.noiseParam := by
    rw [← c.noise.contractionParam_eq_noiseParam hphys]
    exact c.noise.contractionParam_nonneg
  have hfactor :
      (‖pauliWeightVec O₁‖ / k₂ +
        S.sup' hS (fun i ↦ |hO.eigenvalues i|) * (‖pauliWeightVec O₂‖ / k₂)) ≤
      (‖pauliWeightVec O₁‖ / k₂ +
        S.sup' hS (fun i ↦ |hO.eigenvalues i|) * (‖pauliWeightVec O₂‖ / k₂ ^ 2)) :=
    add_le_add le_rfl (mul_le_mul_of_nonneg_left hdiv_le hsup_nonneg)
  have hmono :
      2 * Real.sqrt ((2 ^ n : ℝ) - 1) *
        ((‖pauliWeightVec O₁‖ / k₂ +
          S.sup' hS (fun i ↦ |hO.eigenvalues i|) * (‖pauliWeightVec O₂‖ / k₂)) *
          (observableRank ((c.layers l).H j) : ℝ) * ‖pauliWeight ((c.layers l).H j)‖) *
        c.noise.noiseParam ^ L ≤
      2 * Real.sqrt ((2 ^ n : ℝ) - 1) * h * c.noise.noiseParam ^ L := by
    dsimp only [h]
    have hnonneg :
        0 ≤ 2 * Real.sqrt ((2 ^ n : ℝ) - 1) *
          ((observableRank ((c.layers l).H j) : ℝ) * ‖pauliWeight ((c.layers l).H j)‖) *
          c.noise.noiseParam ^ L := by positivity
    have hmul := mul_le_mul_of_nonneg_right hfactor hnonneg
    nlinarith
  exact le_trans hsharp hmono

/-- **Proposition 3.2 (`prop:gradc1`, exact literal formula conditional on the Wang et al. gradient
bound and nonnegative eigenvalues on `S`)**: matches `main.tex:360-361` verbatim. -/
theorem NoisyVQC.deriv_cost1_bound_of_grad_bound {n L m : ℕ} (c : NoisyVQC n L m)
    {O : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hO : O.IsHermitian)
    {S : Finset (QubitBasis n)} (hS : S.Nonempty)
    (hnonneg : ∀ i ∈ S, 0 ≤ hO.eigenvalues i)
    (θ : Fin L → Fin m → ℝ) (l : Fin L) (j : Fin m)
    (hden : |(subspaceObs2 hO S).trace.re / (2 ^ n : ℝ)| ≤
      |(c.outputState θ * subspaceObs2 hO S).trace.re|)
    (hg : ‖pauliCoeffVec (c.stateDeriv θ l j)‖ ≤
      Real.sqrt ((2 ^ (n + 1) : ℝ) - 2) * (observableRank ((c.layers l).H j) : ℝ) *
        ‖pauliWeight ((c.layers l).H j)‖ * c.noise.noiseParam ^ (L + 1)) :
    let O₁ := subspaceObs1 hO S
    let O₂ := subspaceObs2 hO S
    let k₂ := O₂.trace.re / (2 ^ n : ℝ)
    let h := (‖pauliWeightVec O₁‖ / k₂ +
      S.sup' hS (fun i ↦ hO.eigenvalues i) * (‖pauliWeightVec O₂‖ / k₂ ^ 2)) *
      (observableRank ((c.layers l).H j) : ℝ) * ‖pauliWeight ((c.layers l).H j)‖
    |deriv (fun t ↦ c.cost1 O₁ O₂ (updateParam θ l j t)) (θ l j)| ≤
      Real.sqrt ((2 ^ (n + 1) : ℝ) - 2) * h * c.noise.noiseParam ^ (L + 1) := by
  intro O₁ O₂ k₂ h
  have hcore := deriv_cost1_bound_core c hO hS θ l j hden hg
  have hk₂_pos : 0 < k₂ := by
    dsimp only [k₂, O₂]
    rw [trace_subspaceObs2_re]
    have hcard : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS.card_pos
    positivity
  have hk₂_le_one : k₂ ≤ 1 := by
    dsimp only [k₂, O₂]
    rw [trace_subspaceObs2_re, div_le_one (by positivity)]
    have hle : S.card ≤ Fintype.card (QubitBasis n) := Finset.card_le_univ S
    rw [card_qubitBasis] at hle
    exact_mod_cast hle
  have hdiv_le : ‖pauliWeightVec O₂‖ / k₂ ≤ ‖pauliWeightVec O₂‖ / k₂ ^ 2 :=
    div_le_div_of_nonneg_left (norm_nonneg _) (pow_pos hk₂_pos 2) (by nlinarith)
  have hsup_eq := sup_abs_eq_sup_of_nonneg hO hS hnonneg
  have hsup_nonneg : 0 ≤ S.sup' hS (fun i ↦ hO.eigenvalues i) := by
    rcases hS with ⟨i₀, hi₀⟩
    exact le_trans (hnonneg i₀ hi₀) (Finset.le_sup' (fun i ↦ hO.eigenvalues i) hi₀)
  have hB_nonneg : 0 ≤ Real.sqrt ((2 ^ (n + 1) : ℝ) - 2) *
      (observableRank ((c.layers l).H j) : ℝ) * ‖pauliWeight ((c.layers l).H j)‖ *
      c.noise.noiseParam ^ (L + 1) :=
    le_trans (norm_nonneg _) hg
  calc
    |deriv (fun t ↦ c.cost1 O₁ O₂ (updateParam θ l j t)) (θ l j)|
      ≤ (‖pauliWeightVec O₁‖ / k₂ +
          S.sup' hS (fun i ↦ |hO.eigenvalues i|) * (‖pauliWeightVec O₂‖ / k₂)) *
          (Real.sqrt ((2 ^ (n + 1) : ℝ) - 2) * (observableRank ((c.layers l).H j) : ℝ) *
            ‖pauliWeight ((c.layers l).H j)‖ * c.noise.noiseParam ^ (L + 1)) := hcore
    _ ≤ (‖pauliWeightVec O₁‖ / k₂ +
          S.sup' hS (fun i ↦ hO.eigenvalues i) * (‖pauliWeightVec O₂‖ / k₂ ^ 2)) *
          (Real.sqrt ((2 ^ (n + 1) : ℝ) - 2) * (observableRank ((c.layers l).H j) : ℝ) *
            ‖pauliWeight ((c.layers l).H j)‖ * c.noise.noiseParam ^ (L + 1)) := by
        rw [hsup_eq]
        exact mul_le_mul_of_nonneg_right
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hdiv_le hsup_nonneg)) hB_nonneg
    _ = Real.sqrt ((2 ^ (n + 1) : ℝ) - 2) * h * c.noise.noiseParam ^ (L + 1) := by
        dsimp only [h]; ring

/-! ### Proposition 3.3 (Dominating term in the observable) -/

/-- **Proposition 3.3 (`prop:dom_term`, `main.tex:367-368`, Pauli formula for `C_1`)**:
For any density matrix `ρ` and Hermitian observables `O_1, O_2`,
`C_1(ρ) = (Tr(O_1)/2^n + a · w_1) / (Tr(O_2)/2^n + a · w_2)`. -/
theorem cost1_pauli_formula {n : ℕ} {O₁ O₂ ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO₁ : O₁.IsHermitian) (hO₂ : O₂.IsHermitian) (hρ : IsDensityMatrix ρ) :
    cost1State O₁ O₂ ρ =
      (O₁.trace.re / (2 ^ n : ℝ) + inner ℝ (pauliCoeffVec ρ) (pauliWeightVec O₁)) /
        (O₂.trace.re / (2 ^ n : ℝ) + inner ℝ (pauliCoeffVec ρ) (pauliWeightVec O₂)) := by
  unfold cost1State
  rw [trace_density_mul_re_eq hρ hO₁, trace_density_mul_re_eq hρ hO₂,
    inner_pauliCoeffVec_pauliWeightVec, inner_pauliCoeffVec_pauliWeightVec]

/-- **Proposition 3.3 (`prop:dom_term`, `main.tex:370`, `702-703`, Vanishing limit of `∂_θ C_1`)**:
Whenever `k_2 = Tr(O_2)/2^n ≠ 0`, `a^L → 0`, and `g^L → 0` as `L → ∞`, the quotient derivative
`((g^L · w_1)(k_2 + a^L · w_2) - (g^L · w_2)(k_1 + a^L · w_1)) / (k_2 + a^L · w_2)^2`
converges to `0`. -/
theorem tendsto_deriv_cost1_zero {n : ℕ}
    (O₁ O₂ : Matrix (QubitBasis n) (QubitBasis n) ℂ)
    (hk₂ : O₂.trace.re / (2 ^ n : ℝ) ≠ 0)
    (a g : ℕ → EuclideanSpace ℝ (NonIdPauli n))
    (ha : Filter.Tendsto a Filter.atTop (nhds 0))
    (hg : Filter.Tendsto g Filter.atTop (nhds 0)) :
    let k₁ := O₁.trace.re / (2 ^ n : ℝ)
    let k₂ := O₂.trace.re / (2 ^ n : ℝ)
    let w₁ := pauliWeightVec O₁
    let w₂ := pauliWeightVec O₂
    Filter.Tendsto
      (fun L ↦
        (inner ℝ (g L) w₁ * (k₂ + inner ℝ (a L) w₂) -
          inner ℝ (g L) w₂ * (k₁ + inner ℝ (a L) w₁)) /
          (k₂ + inner ℝ (a L) w₂) ^ 2)
      Filter.atTop (nhds 0) := by
  intro k₁ k₂ w₁ w₂
  have hinner_cont : ∀ w : EuclideanSpace ℝ (NonIdPauli n),
      Continuous fun x : EuclideanSpace ℝ (NonIdPauli n) ↦ inner ℝ x w :=
    fun w ↦ continuous_id.inner continuous_const
  have hgw₁ : Filter.Tendsto (fun L ↦ inner ℝ (g L) w₁) Filter.atTop (nhds 0) := by
    have h := ((hinner_cont w₁).tendsto 0).comp hg
    simpa [Function.comp_def] using h
  have hgw₂ : Filter.Tendsto (fun L ↦ inner ℝ (g L) w₂) Filter.atTop (nhds 0) := by
    have h := ((hinner_cont w₂).tendsto 0).comp hg
    simpa [Function.comp_def] using h
  have haw₁ : Filter.Tendsto (fun L ↦ inner ℝ (a L) w₁) Filter.atTop (nhds 0) := by
    have h := ((hinner_cont w₁).tendsto 0).comp ha
    simpa [Function.comp_def] using h
  have haw₂ : Filter.Tendsto (fun L ↦ inner ℝ (a L) w₂) Filter.atTop (nhds 0) := by
    have h := ((hinner_cont w₂).tendsto 0).comp ha
    simpa [Function.comp_def] using h
  have hden : Filter.Tendsto (fun L ↦ k₂ + inner ℝ (a L) w₂) Filter.atTop (nhds k₂) := by
    simpa using tendsto_const_nhds.add haw₂
  have hnum1 : Filter.Tendsto (fun L ↦ k₁ + inner ℝ (a L) w₁) Filter.atTop (nhds k₁) := by
    simpa using tendsto_const_nhds.add haw₁
  have htop :
      Filter.Tendsto
        (fun L ↦ inner ℝ (g L) w₁ * (k₂ + inner ℝ (a L) w₂) -
          inner ℝ (g L) w₂ * (k₁ + inner ℝ (a L) w₁))
        Filter.atTop (nhds 0) := by
    simpa using (hgw₁.mul hden).sub (hgw₂.mul hnum1)
  have hbot : Filter.Tendsto (fun L ↦ (k₂ + inner ℝ (a L) w₂) ^ 2)
      Filter.atTop (nhds (k₂ ^ 2)) := hden.pow 2
  have hdiv := htop.div hbot (pow_ne_zero 2 hk₂)
  simpa [Pi.div_def] using hdiv

/-- **Proposition 3.3 (`prop:dom_term`)** specialized to a depth-indexed family of noisy VQCs
with fixed physical noise `q ∈ [0, 1)` and uniformly bounded `N_{lm} ‖η_{lm}‖_∞`. -/
theorem NoisyVQC.tendsto_deriv_cost1_zero {n m : ℕ}
    {O₁ O₂ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO₁ : O₁.IsHermitian) (hO₂ : O₂.IsHermitian)
    (hk₂ : O₂.trace.re / (2 ^ n : ℝ) ≠ 0)
    (p : LocalPauliParams) (hphys : p.IsPhysical) (hq : p.noiseParam < 1)
    (c : ∀ L : ℕ, NoisyVQC n (L + 1) m)
    (hnoise : ∀ L, (c L).noise = p)
    (θ : ∀ L : ℕ, Fin (L + 1) → Fin m → ℝ)
    (l : ∀ L : ℕ, Fin (L + 1)) (j : ℕ → Fin m)
    {B : ℝ}
    (hB : ∀ L, (observableRank (((c L).layers (l L)).H (j L)) : ℝ) *
      ‖pauliWeight (((c L).layers (l L)).H (j L))‖ ≤ B) :
    Filter.Tendsto
      (fun L ↦ deriv (fun t ↦ (c L).cost1 O₁ O₂ (updateParam (θ L) (l L) (j L) t))
        (θ L (l L) (j L)))
      Filter.atTop (nhds 0) := by
  have hq0 : 0 ≤ p.noiseParam := by
    rw [← p.contractionParam_eq_noiseParam hphys]
    exact p.contractionParam_nonneg
  have hpow : Filter.Tendsto (fun L : ℕ ↦ p.noiseParam ^ (L + 1)) Filter.atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq).comp (Filter.tendsto_add_atTop_nat 1)
  have ha : Filter.Tendsto (fun L ↦ pauliCoeffVec ((c L).outputState (θ L)))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun L ↦ norm_nonneg _) (fun L ↦ ?_)
      (by simpa using hpow.mul_const (Real.sqrt ((2 ^ n : ℝ) - 1)))
    have h := ((c L).exp_decay (by rw [hnoise L]; exact hphys) (θ L) (L + 1) le_rfl).2
    rw [(c L).outputState_eq_stateAt (θ L)]
    simpa [hnoise L] using h
  have hg : Filter.Tendsto (fun L ↦ pauliCoeffVec ((c L).stateDeriv (θ L) (l L) (j L)))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hB0 : 0 ≤ max B 0 := le_max_right _ _
    refine squeeze_zero (fun L ↦ norm_nonneg _) (fun L ↦ ?_)
      (by simpa using hpow.const_mul (2 * Real.sqrt ((2 ^ n : ℝ) - 1) * max B 0))
    have h := ((c L).grad_van_pauli_sharp (by rw [hnoise L]; exact hphys)
      (θ L) (l L) (j L)).2
    rw [hnoise L] at h
    calc
      ‖pauliCoeffVec ((c L).stateDeriv (θ L) (l L) (j L))‖
        ≤ 2 * Real.sqrt ((2 ^ n : ℝ) - 1) *
            ((observableRank (((c L).layers (l L)).H (j L)) : ℝ) *
              ‖pauliWeight (((c L).layers (l L)).H (j L))‖) * p.noiseParam ^ (L + 1) := by
          simpa [mul_assoc] using h
      _ ≤ 2 * Real.sqrt ((2 ^ n : ℝ) - 1) * max B 0 * p.noiseParam ^ (L + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 _)
          exact mul_le_mul_of_nonneg_left (le_trans (hB L) (le_max_left _ _)) (by positivity)
  have hlim := _root_.Papers.arxiv_2111_13209.tendsto_deriv_cost1_zero O₁ O₂ hk₂ _ _ ha hg
  have hden_lim : Filter.Tendsto
      (fun L ↦ O₂.trace.re / (2 ^ n : ℝ) +
        inner ℝ (pauliCoeffVec ((c L).outputState (θ L))) (pauliWeightVec O₂))
      Filter.atTop (nhds (O₂.trace.re / (2 ^ n : ℝ))) := by
    have haw₂ : Filter.Tendsto
        (fun L ↦ inner ℝ (pauliCoeffVec ((c L).outputState (θ L))) (pauliWeightVec O₂))
        Filter.atTop (nhds 0) := by
      have hc : Continuous fun x : EuclideanSpace ℝ (NonIdPauli n) ↦
          inner ℝ x (pauliWeightVec O₂) := continuous_id.inner continuous_const
      have h := (hc.tendsto 0).comp ha
      simpa [Function.comp_def] using h
    simpa using tendsto_const_nhds.add haw₂
  have hden_ev : ∀ᶠ L in Filter.atTop,
      ((c L).outputState (θ L) * O₂).trace.re ≠ 0 := by
    filter_upwards [hden_lim.eventually_ne hk₂] with L hL
    rwa [trace_density_mul_re_eq ((c L).isDensityMatrix_outputState (θ L)) hO₂,
      ← inner_pauliCoeffVec_pauliWeightVec]
  refine hlim.congr' ?_
  filter_upwards [hden_ev] with L hL
  rw [(c L).deriv_cost1_eq hO₁ hO₂ (θ L) (l L) (j L) hL]
  have htr1 : ((c L).outputState (θ L) * O₁).trace.re =
      O₁.trace.re / (2 ^ n : ℝ) +
        inner ℝ (pauliCoeffVec ((c L).outputState (θ L))) (pauliWeightVec O₁) := by
    rw [trace_density_mul_re_eq ((c L).isDensityMatrix_outputState (θ L)) hO₁,
      inner_pauliCoeffVec_pauliWeightVec]
  have htr2 : ((c L).outputState (θ L) * O₂).trace.re =
      O₂.trace.re / (2 ^ n : ℝ) +
        inner ℝ (pauliCoeffVec ((c L).outputState (θ L))) (pauliWeightVec O₂) := by
    rw [trace_density_mul_re_eq ((c L).isDensityMatrix_outputState (θ L)) hO₂,
      inner_pauliCoeffVec_pauliWeightVec]
  have hden_ne : O₂.trace.re / (2 ^ n : ℝ) +
      inner ℝ (pauliCoeffVec ((c L).outputState (θ L))) (pauliWeightVec O₂) ≠ 0 := by
    rwa [← htr2]
  rw [NoisyVQC.cost1, cost1State, htr1, htr2]
  field_simp [hden_ne]

/-! ### Definition 3.2 (Traceless observables and `C_2`) and Proposition 3.4 -/

/-- Traceless part of an `n`-qubit observable (`main.tex:383`):
`O' = O - (Tr(O) / 2^n) • I`. -/
noncomputable def tracelessObs {n : ℕ} (O : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  O - (O.trace / (2 ^ n : ℂ)) • (1 : Matrix (QubitBasis n) (QubitBasis n) ℂ)

/-- `tracelessObs O` is Hermitian whenever `O` is Hermitian. -/
theorem isHermitian_tracelessObs {n : ℕ} {O : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) :
    (tracelessObs O).IsHermitian := by
  unfold tracelessObs
  have htr : O.trace = (O.trace.re : ℂ) := by
    have h := ofReal_trace_mul_re hO Matrix.isHermitian_one
    simpa [Matrix.mul_one] using h.symm
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hO.eq, htr]
  have h2 : (2 ^ n : ℂ) = ((2 ^ n : ℝ) : ℂ) := by norm_cast
  rw [h2, ← Complex.ofReal_div, Complex.star_def, Complex.conj_ofReal]

/-- `tracelessObs O` has trace zero (`main.tex:389`). -/
theorem trace_tracelessObs {n : ℕ} (O : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    (tracelessObs O).trace = 0 := by
  unfold tracelessObs
  have h2ne : (2 ^ n : ℂ) ≠ 0 := by positivity
  rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, trace_one_qubitBasis,
    div_mul_cancel₀ _ h2ne, sub_self]

/-- Subtracting the identity part leaves non-identity Pauli weights unchanged. -/
theorem pauliWeight_tracelessObs {n : ℕ} (O : Matrix (QubitBasis n) (QubitBasis n) ℂ)
    (p : NonIdPauli n) :
    pauliWeight (tracelessObs O) p = pauliWeight O p := by
  unfold tracelessObs
  have htr0 : (hermPauliString n p.1).trace = 0 := by
    rw [trace_hermPauliString n p.1]
    simp [p.2]
  rw [pauliWeight_apply, pauliWeight_apply, pauliCoeff_apply, pauliCoeff_apply,
    Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, htr0, mul_zero, sub_zero]

/-- `pauliWeightVec (tracelessObs O) = pauliWeightVec O`. -/
theorem pauliWeightVec_tracelessObs {n : ℕ} (O : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    pauliWeightVec (tracelessObs O) = pauliWeightVec O := by
  ext p
  rw [pauliWeightVec_apply, pauliWeightVec_apply, pauliWeight_tracelessObs]

/-- For a density matrix `ρ` and Hermitian `O`, `Tr(ρ O').re = Tr(ρ O).re - Tr(O).re / 2^n`. -/
theorem trace_mul_tracelessObs_re_eq_sub {n : ℕ}
    {O ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hO : O.IsHermitian) (hρ : IsDensityMatrix ρ) :
    (ρ * tracelessObs O).trace.re = (ρ * O).trace.re - O.trace.re / (2 ^ n : ℝ) := by
  unfold tracelessObs
  have htr : O.trace = (O.trace.re : ℂ) := by
    have h := ofReal_trace_mul_re hO Matrix.isHermitian_one
    simpa [Matrix.mul_one] using h.symm
  have h2 : (2 ^ n : ℂ) = ((2 ^ n : ℝ) : ℂ) := by norm_cast
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, hρ.trace_eq_one, mul_one, htr, h2, ← Complex.ofReal_div, Complex.sub_re]
  simp only [Complex.ofReal_re]

/-- For a density matrix `ρ` and Hermitian `O`, `Tr(ρ O').re = a · w` (`main.tex:722`). -/
theorem trace_mul_tracelessObs_re {n : ℕ}
    {O ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hO : O.IsHermitian) (hρ : IsDensityMatrix ρ) :
    (ρ * tracelessObs O).trace.re = inner ℝ (pauliCoeffVec ρ) (pauliWeightVec O) := by
  rw [trace_mul_tracelessObs_re_eq_sub hO hρ, trace_density_mul_re_eq hρ hO,
    inner_pauliCoeffVec_pauliWeightVec]
  ring

/-- For a traceless Hermitian matrix `D` and Hermitian `O`, `Tr(D O').re = g · w`
(`main.tex:722`). -/
theorem trace_traceless_mul_tracelessObs_re {n : ℕ}
    {O D : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO : O.IsHermitian) (hD : D.IsHermitian) (htr : D.trace = 0) :
    (D * tracelessObs O).trace.re = inner ℝ (pauliCoeffVec D) (pauliWeightVec O) := by
  rw [trace_traceless_mul_re_eq hD htr (isHermitian_tracelessObs hO),
    ← inner_pauliCoeffVec_pauliWeightVec, pauliWeightVec_tracelessObs]

/-- **Definition 3.2 (`main.tex:380-385`, Truncated cost function with traceless observables)**:
`C_2(ρ) = Tr(ρ O_1') / Tr(ρ O_2')`. -/
noncomputable def cost2State {n : ℕ}
    (O₁ O₂ ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) : ℝ :=
  (ρ * tracelessObs O₁).trace.re / (ρ * tracelessObs O₂).trace.re

/-- Ratio formula for `cost2State`. -/
theorem cost2State_eq_div {n : ℕ}
    (O₁ O₂ ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    cost2State O₁ O₂ ρ = (ρ * tracelessObs O₁).trace.re / (ρ * tracelessObs O₂).trace.re := by
  unfold cost2State; rfl

/-- `C_2(θ) = Tr(ρ_L(θ) O_1') / Tr(ρ_L(θ) O_2')` on a noisy VQC (`main.tex:382`). -/
noncomputable def NoisyVQC.cost2 {n L m : ℕ} (c : NoisyVQC n L m)
    (O₁ O₂ : Matrix (QubitBasis n) (QubitBasis n) ℂ) (θ : Fin L → Fin m → ℝ) : ℝ :=
  cost2State O₁ O₂ (c.outputState θ)

/-- State-evaluation formula for `NoisyVQC.cost2`. -/
theorem NoisyVQC.cost2_eq_cost2State {n L m : ℕ} (c : NoisyVQC n L m)
    (O₁ O₂ : Matrix (QubitBasis n) (QubitBasis n) ℂ) (θ : Fin L → Fin m → ℝ) :
    c.cost2 O₁ O₂ θ = cost2State O₁ O₂ (c.outputState θ) := by
  unfold NoisyVQC.cost2; rfl

/-- Pauli-vector form of `C_2`: `C_2(ρ) = (a · w_1) / (a · w_2)`. -/
theorem cost2State_eq_pauli_ratio {n : ℕ}
    {O₁ O₂ ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO₁ : O₁.IsHermitian) (hO₂ : O₂.IsHermitian) (hρ : IsDensityMatrix ρ) :
    cost2State O₁ O₂ ρ =
      inner ℝ (pauliCoeffVec ρ) (pauliWeightVec O₁) /
        inner ℝ (pauliCoeffVec ρ) (pauliWeightVec O₂) := by
  unfold cost2State
  rw [trace_mul_tracelessObs_re hO₁ hρ, trace_mul_tracelessObs_re hO₂ hρ]

/-- Regularized `C_2` avoiding the denominator singularity (`main.tex:444`):
`C_{2,α}(ρ) = Tr(ρ O_1') / (Tr(ρ O_2') + α)`. -/
noncomputable def cost2RegState {n : ℕ}
    (O₁ O₂ ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) (α : ℝ) : ℝ :=
  (ρ * tracelessObs O₁).trace.re / ((ρ * tracelessObs O₂).trace.re + α)

/-- Ratio formula for `cost2RegState`. -/
theorem cost2RegState_eq_div {n : ℕ}
    (O₁ O₂ ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) (α : ℝ) :
    cost2RegState O₁ O₂ ρ α =
      (ρ * tracelessObs O₁).trace.re / ((ρ * tracelessObs O₂).trace.re + α) := by
  unfold cost2RegState; rfl

/-- Regularized `C_{2,α}(θ)` on a noisy VQC (`main.tex:444`). -/
noncomputable def NoisyVQC.cost2Reg {n L m : ℕ} (c : NoisyVQC n L m)
    (O₁ O₂ : Matrix (QubitBasis n) (QubitBasis n) ℂ) (α : ℝ) (θ : Fin L → Fin m → ℝ) : ℝ :=
  cost2RegState O₁ O₂ (c.outputState θ) α

/-- State-evaluation formula for `NoisyVQC.cost2Reg`. -/
theorem NoisyVQC.cost2Reg_eq_cost2RegState {n L m : ℕ} (c : NoisyVQC n L m)
    (O₁ O₂ : Matrix (QubitBasis n) (QubitBasis n) ℂ) (α : ℝ) (θ : Fin L → Fin m → ℝ) :
    c.cost2Reg O₁ O₂ α θ = cost2RegState O₁ O₂ (c.outputState θ) α := by
  unfold NoisyVQC.cost2Reg; rfl

/-- Regularized and penalized `C_2` (`main.tex:448`):
`C_{2,α,β}(ρ) = (Tr(ρ O_1') + β) / (Tr(ρ O_2') + α)`. -/
noncomputable def cost2PenState {n : ℕ}
    (O₁ O₂ ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) (α β : ℝ) : ℝ :=
  ((ρ * tracelessObs O₁).trace.re + β) / ((ρ * tracelessObs O₂).trace.re + α)

/-- Ratio formula for `cost2PenState`. -/
theorem cost2PenState_eq_div {n : ℕ}
    (O₁ O₂ ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) (α β : ℝ) :
    cost2PenState O₁ O₂ ρ α β =
      ((ρ * tracelessObs O₁).trace.re + β) / ((ρ * tracelessObs O₂).trace.re + α) := by
  unfold cost2PenState; rfl

/-- Regularized and penalized `C_{2,α,β}(θ)` on a noisy VQC (`main.tex:448`). -/
noncomputable def NoisyVQC.cost2Pen {n L m : ℕ} (c : NoisyVQC n L m)
    (O₁ O₂ : Matrix (QubitBasis n) (QubitBasis n) ℂ) (α β : ℝ) (θ : Fin L → Fin m → ℝ) : ℝ :=
  cost2PenState O₁ O₂ (c.outputState θ) α β

/-- State-evaluation formula for `NoisyVQC.cost2Pen`. -/
theorem NoisyVQC.cost2Pen_eq_cost2PenState {n L m : ℕ} (c : NoisyVQC n L m)
    (O₁ O₂ : Matrix (QubitBasis n) (QubitBasis n) ℂ) (α β : ℝ) (θ : Fin L → Fin m → ℝ) :
    c.cost2Pen O₁ O₂ α β θ = cost2PenState O₁ O₂ (c.outputState θ) α β := by
  unfold NoisyVQC.cost2Pen; rfl

/-- **Proposition 3.4 (`truncate gradient`, `main.tex:392-397`, `714-723`, Gradient of `C_2`)**:
At any non-singular parameter point (`a^L · w_2 ≠ 0`),
`∂_{θ_{lj}} C_2 = (g^L · w_1) / (a^L · w_2) - C_2 · (g^L · w_2) / (a^L · w_2)`. -/
theorem NoisyVQC.hasDerivAt_cost2 {n L m : ℕ} (c : NoisyVQC n L m)
    {O₁ O₂ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO₁ : O₁.IsHermitian) (hO₂ : O₂.IsHermitian)
    (θ : Fin L → Fin m → ℝ) (l : Fin L) (j : Fin m)
    (hden : inner ℝ (pauliCoeffVec (c.outputState θ)) (pauliWeightVec O₂) ≠ 0) :
    HasDerivAt (fun t ↦ c.cost2 O₁ O₂ (updateParam θ l j t))
      (inner ℝ (pauliCoeffVec (c.stateDeriv θ l j)) (pauliWeightVec O₁) /
          inner ℝ (pauliCoeffVec (c.outputState θ)) (pauliWeightVec O₂) -
        c.cost2 O₁ O₂ θ *
          (inner ℝ (pauliCoeffVec (c.stateDeriv θ l j)) (pauliWeightVec O₂) /
            inner ℝ (pauliCoeffVec (c.outputState θ)) (pauliWeightVec O₂)))
      (θ l j) := by
  have htr2 : (c.outputState θ * tracelessObs O₂).trace.re =
      inner ℝ (pauliCoeffVec (c.outputState θ)) (pauliWeightVec O₂) :=
    trace_mul_tracelessObs_re hO₂ (c.isDensityMatrix_outputState θ)
  have hden' : (c.outputState θ * tracelessObs O₂).trace.re ≠ 0 := by rwa [htr2]
  have h1 := c.hasDerivAt_trace_mul_re (tracelessObs O₁) θ l j
  have h2 := c.hasDerivAt_trace_mul_re (tracelessObs O₂) θ l j
  have hdiv := h1.fun_div h2 (by rwa [updateParam_self])
  rw [updateParam_self] at hdiv
  have hd1 := trace_traceless_mul_tracelessObs_re hO₁
    (c.isHermitian_stateDeriv θ l j) (c.trace_stateDeriv θ l j)
  have hd2 := trace_traceless_mul_tracelessObs_re hO₂
    (c.isHermitian_stateDeriv θ l j) (c.trace_stateDeriv θ l j)
  have hval :
      ((c.stateDeriv θ l j * tracelessObs O₁).trace.re *
          (c.outputState θ * tracelessObs O₂).trace.re -
        (c.outputState θ * tracelessObs O₁).trace.re *
          (c.stateDeriv θ l j * tracelessObs O₂).trace.re) /
        (c.outputState θ * tracelessObs O₂).trace.re ^ 2 =
      inner ℝ (pauliCoeffVec (c.stateDeriv θ l j)) (pauliWeightVec O₁) /
          inner ℝ (pauliCoeffVec (c.outputState θ)) (pauliWeightVec O₂) -
        c.cost2 O₁ O₂ θ *
          (inner ℝ (pauliCoeffVec (c.stateDeriv θ l j)) (pauliWeightVec O₂) /
            inner ℝ (pauliCoeffVec (c.outputState θ)) (pauliWeightVec O₂)) := by
    rw [hd1, hd2, NoisyVQC.cost2, cost2State, htr2]
    field_simp [hden]
  rw [hval] at hdiv
  simpa only [NoisyVQC.cost2, cost2State] using hdiv

/-- **Proposition 3.4 (`truncate gradient`)** in `deriv` form (`equ:c2grad`, `main.tex:394`). -/
theorem NoisyVQC.deriv_cost2_eq {n L m : ℕ} (c : NoisyVQC n L m)
    {O₁ O₂ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO₁ : O₁.IsHermitian) (hO₂ : O₂.IsHermitian)
    (θ : Fin L → Fin m → ℝ) (l : Fin L) (j : Fin m)
    (hden : inner ℝ (pauliCoeffVec (c.outputState θ)) (pauliWeightVec O₂) ≠ 0) :
    deriv (fun t ↦ c.cost2 O₁ O₂ (updateParam θ l j t)) (θ l j) =
      inner ℝ (pauliCoeffVec (c.stateDeriv θ l j)) (pauliWeightVec O₁) /
          inner ℝ (pauliCoeffVec (c.outputState θ)) (pauliWeightVec O₂) -
        c.cost2 O₁ O₂ θ *
          (inner ℝ (pauliCoeffVec (c.stateDeriv θ l j)) (pauliWeightVec O₂) /
            inner ℝ (pauliCoeffVec (c.outputState θ)) (pauliWeightVec O₂)) :=
  (c.hasDerivAt_cost2 hO₁ hO₂ θ l j hden).deriv

/-! ### Theorem 3.1 (Mitigating gradient vanishing) -/

/-- Exact algebraic link between `∂ C_1` and `∂ C_2` (`main.tex:748`):
`∂ C_1 = ∂ C_2 (a^L · w_2)^2 / (k_2 + a^L · w_2)^2 +`
`(g^L · (k_2 w_1 - k_1 w_2)) / (k_2 + a^L · w_2)^2`.
Valid in arbitrary dimension `4^n - 1` without restricting to 3D cross products. -/
theorem NoisyVQC.deriv_cost1_eq_deriv_cost2_add {n L m : ℕ} (c : NoisyVQC n L m)
    {O₁ O₂ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO₁ : O₁.IsHermitian) (hO₂ : O₂.IsHermitian)
    (θ : Fin L → Fin m → ℝ) (l : Fin L) (j : Fin m)
    (haw₂ : inner ℝ (pauliCoeffVec (c.outputState θ)) (pauliWeightVec O₂) ≠ 0)
    (hden1 : O₂.trace.re / (2 ^ n : ℝ) +
      inner ℝ (pauliCoeffVec (c.outputState θ)) (pauliWeightVec O₂) ≠ 0) :
    let a := pauliCoeffVec (c.outputState θ)
    let g := pauliCoeffVec (c.stateDeriv θ l j)
    let w₁ := pauliWeightVec O₁
    let w₂ := pauliWeightVec O₂
    let k₁ := O₁.trace.re / (2 ^ n : ℝ)
    let k₂ := O₂.trace.re / (2 ^ n : ℝ)
    deriv (fun t ↦ c.cost1 O₁ O₂ (updateParam θ l j t)) (θ l j) =
      deriv (fun t ↦ c.cost2 O₁ O₂ (updateParam θ l j t)) (θ l j) *
          (inner ℝ a w₂) ^ 2 / (k₂ + inner ℝ a w₂) ^ 2 +
        inner ℝ g (k₂ • w₁ - k₁ • w₂) / (k₂ + inner ℝ a w₂) ^ 2 := by
  intro a g w₁ w₂ k₁ k₂
  have htr1 : (c.outputState θ * O₁).trace.re = k₁ + inner ℝ a w₁ := by
    rw [trace_density_mul_re_eq (c.isDensityMatrix_outputState θ) hO₁,
      inner_pauliCoeffVec_pauliWeightVec]
  have htr2 : (c.outputState θ * O₂).trace.re = k₂ + inner ℝ a w₂ := by
    rw [trace_density_mul_re_eq (c.isDensityMatrix_outputState θ) hO₂,
      inner_pauliCoeffVec_pauliWeightVec]
  have htr2_ne : (c.outputState θ * O₂).trace.re ≠ 0 := by rwa [htr2]
  rw [c.deriv_cost1_eq hO₁ hO₂ θ l j htr2_ne, c.deriv_cost2_eq hO₁ hO₂ θ l j haw₂,
    NoisyVQC.cost1, cost1State, htr1, htr2,
    NoisyVQC.cost2, cost2State_eq_pauli_ratio hO₁ hO₂ (c.isDensityMatrix_outputState θ)]
  have hlin : inner ℝ g (k₂ • w₁ - k₁ • w₂) =
      k₂ * inner ℝ g w₁ - k₁ * inner ℝ g w₂ := by
    rw [inner_sub_right, inner_smul_right, inner_smul_right]
  rw [hlin]
  have hnum2 :
      (inner ℝ g w₁ / inner ℝ a w₂ -
        inner ℝ a w₁ / inner ℝ a w₂ * (inner ℝ g w₂ / inner ℝ a w₂)) *
        inner ℝ a w₂ ^ 2 =
      inner ℝ g w₁ * inner ℝ a w₂ - inner ℝ a w₁ * inner ℝ g w₂ := by
    field_simp [haw₂]
    exact mul_div_cancel_left₀ _ haw₂
  change inner ℝ g w₁ / (k₂ + inner ℝ a w₂) -
      (k₁ + inner ℝ a w₁) / (k₂ + inner ℝ a w₂) * (inner ℝ g w₂ / (k₂ + inner ℝ a w₂)) =
    (inner ℝ g w₁ / inner ℝ a w₂ -
      inner ℝ a w₁ / inner ℝ a w₂ * (inner ℝ g w₂ / inner ℝ a w₂)) *
      inner ℝ a w₂ ^ 2 / (k₂ + inner ℝ a w₂) ^ 2 +
    (k₂ * inner ℝ g w₁ - k₁ * inner ℝ g w₂) / (k₂ + inner ℝ a w₂) ^ 2
  rw [hnum2]
  field_simp [hden1]
  ring

/-- Core proof of Theorem 3.1 parametrized by any bound `‖g^L‖_2 ≤ B_g * q^e` (`e ≤ L + 1`). -/
private theorem mitigating_gradient_vanishing_core {n L m : ℕ} (c : NoisyVQC n L m)
    (hphys : c.noise.IsPhysical) (hq_pos : 0 < c.noise.noiseParam)
    {O₁ O₂ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO₁ : O₁.IsHermitian) (hO₂ : O₂.IsHermitian)
    (θ : Fin L → Fin m → ℝ) (l : Fin L) (j : Fin m)
    (haw₂ : inner ℝ (pauliCoeffVec (c.outputState θ)) (pauliWeightVec O₂) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) {L₀ : ℕ}
    (hL₀ : c.noise.noiseParam ^ L₀ * Real.sqrt ((2 ^ n : ℝ) - 1) *
      ‖pauliWeightVec O₂‖ * (1 + ε) ≤ |O₂.trace.re / (2 ^ n : ℝ)|)
    (hL : 2 * L₀ + 1 < L)
    {B_g : ℝ} {e : ℕ} (he : e ≤ L + 1)
    (hg : ‖pauliCoeffVec (c.stateDeriv θ l j)‖ ≤ B_g * c.noise.noiseParam ^ e) :
    |deriv (fun t ↦ c.cost2 O₁ O₂ (updateParam θ l j t)) (θ l j)| ≥
      min
        (ε ^ 2 * (O₂.trace.re / (2 ^ n : ℝ)) ^ 2 /
          ((1 + ε) ^ 2 * B_g *
            ‖(O₂.trace.re / (2 ^ n : ℝ)) • pauliWeightVec O₁ -
              (O₁.trace.re / (2 ^ n : ℝ)) • pauliWeightVec O₂‖))
        ((|O₂.trace.re / (2 ^ n : ℝ)| /
          (c.noise.noiseParam ^ L₀ * Real.sqrt ((2 ^ n : ℝ) - 1) * ‖pauliWeightVec O₂‖) -
          c.noise.noiseParam ^ (L₀ + 1)) ^ 2) / c.noise.noiseParam ^ e *
        |deriv (fun t ↦ c.cost1 O₁ O₂ (updateParam θ l j t)) (θ l j)| - 1 := by
  set q := c.noise.noiseParam
  set w₁ := pauliWeightVec O₁
  set w₂ := pauliWeightVec O₂
  set k₁ := O₁.trace.re / (2 ^ n : ℝ)
  set k₂ := O₂.trace.re / (2 ^ n : ℝ)
  set s := min
    (ε ^ 2 * k₂ ^ 2 / ((1 + ε) ^ 2 * B_g * ‖k₂ • w₁ - k₁ • w₂‖))
    ((|k₂| / (q ^ L₀ * Real.sqrt ((2 ^ n : ℝ) - 1) * ‖w₂‖) - q ^ (L₀ + 1)) ^ 2)
  set a := pauliCoeffVec (c.outputState θ)
  set g := pauliCoeffVec (c.stateDeriv θ l j)
  have hq_le_one : q ≤ 1 := by
    dsimp only [q]
    rw [← c.noise.contractionParam_eq_noiseParam hphys]
    exact c.noise.contractionParam_le_one
  have hw₂_pos : 0 < ‖w₂‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ haw₂ ?_
    simp [w₂, h0]
  have ha_pos : 0 < ‖a‖ := by
    refine norm_pos_iff.mpr fun h0 ↦ haw₂ ?_
    simp [a, h0]
  have ha_bound : ‖a‖ ≤ q ^ L * Real.sqrt ((2 ^ n : ℝ) - 1) := by
    have h := (c.exp_decay hphys θ L le_rfl).2
    simpa [a, q, c.outputState_eq_stateAt θ] using h
  have hsqrt_pos : 0 < Real.sqrt ((2 ^ n : ℝ) - 1) := by
    have hqL_pos : 0 < q ^ L := pow_pos hq_pos L
    by_contra hle
    push Not at hle
    have h0 : Real.sqrt ((2 ^ n : ℝ) - 1) = 0 := le_antisymm hle (Real.sqrt_nonneg _)
    rw [h0, mul_zero] at ha_bound
    linarith
  have haw₂_le_L : |inner ℝ a w₂| ≤ q ^ L * Real.sqrt ((2 ^ n : ℝ) - 1) * ‖w₂‖ := by
    calc
      |inner ℝ a w₂| ≤ ‖a‖ * ‖w₂‖ := abs_real_inner_le_norm a w₂
      _ ≤ (q ^ L * Real.sqrt ((2 ^ n : ℝ) - 1)) * ‖w₂‖ :=
          mul_le_mul_of_nonneg_right ha_bound (norm_nonneg _)
  have hqL_le_qL0 : q ^ L ≤ q ^ L₀ :=
    pow_le_pow_of_le_one (le_of_lt hq_pos) hq_le_one (by omega)
  have haw₂_le_L0 : |inner ℝ a w₂| ≤ q ^ L₀ * Real.sqrt ((2 ^ n : ℝ) - 1) * ‖w₂‖ := by
    calc
      |inner ℝ a w₂| ≤ q ^ L * Real.sqrt ((2 ^ n : ℝ) - 1) * ‖w₂‖ := haw₂_le_L
      _ ≤ q ^ L₀ * Real.sqrt ((2 ^ n : ℝ) - 1) * ‖w₂‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact mul_le_mul_of_nonneg_right hqL_le_qL0 (Real.sqrt_nonneg _)
  have hden0_pos : 0 < q ^ L₀ * Real.sqrt ((2 ^ n : ℝ) - 1) * ‖w₂‖ := by positivity
  have hk₂_pos : 0 < |k₂| := lt_of_lt_of_le (by positivity) hL₀
  have h1e_pos : 0 < 1 + ε := by linarith
  have haw₂_le_k2 : |inner ℝ a w₂| ≤ |k₂| / (1 + ε) := by
    rw [le_div_iff₀ h1e_pos]
    exact le_trans (mul_le_mul_of_nonneg_right haw₂_le_L0 (le_of_lt h1e_pos)) hL₀
  have hsum_ge : ε / (1 + ε) * |k₂| ≤ |k₂ + inner ℝ a w₂| := by
    have htri : |k₂| - |inner ℝ a w₂| ≤ |k₂ + inner ℝ a w₂| := by
      have h := abs_sub_abs_le_abs_sub k₂ (-inner ℝ a w₂)
      simpa [sub_neg_eq_add, abs_neg] using h
    have halg : ε / (1 + ε) * |k₂| = |k₂| - |k₂| / (1 + ε) := by
      field_simp [ne_of_gt h1e_pos]; ring
    linarith
  have hsum_pos : 0 < |k₂ + inner ℝ a w₂| := lt_of_lt_of_le (by positivity) hsum_ge
  have hden1 : k₂ + inner ℝ a w₂ ≠ 0 := abs_pos.mp hsum_pos
  have hlink := c.deriv_cost1_eq_deriv_cost2_add hO₁ hO₂ θ l j haw₂ hden1
  set d₁ := deriv (fun t ↦ c.cost1 O₁ O₂ (updateParam θ l j t)) (θ l j)
  set d₂ := deriv (fun t ↦ c.cost2 O₁ O₂ (updateParam θ l j t)) (θ l j)
  set D := k₂ + inner ℝ a w₂
  set A := (inner ℝ a w₂) ^ 2
  set G := |inner ℝ g (k₂ • w₁ - k₁ • w₂)|
  have hD2_pos : 0 < D ^ 2 := sq_pos_of_ne_zero hden1
  have hA_pos : 0 < A := sq_pos_of_ne_zero haw₂
  have hM_pos : 0 < max A G := lt_of_lt_of_le hA_pos (le_max_left _ _)
  have hd1_le : |d₁| ≤ (max A G / D ^ 2) * (|d₂| + 1) := by
    have htri : |d₁| ≤ |d₂| * (A / D ^ 2) + G / D ^ 2 := by
      rw [hlink]
      calc
        |d₂ * A / D ^ 2 + inner ℝ g (k₂ • w₁ - k₁ • w₂) / D ^ 2|
          ≤ |d₂ * A / D ^ 2| + |inner ℝ g (k₂ • w₁ - k₁ • w₂) / D ^ 2| := abs_add_le _ _
        _ = |d₂| * (A / D ^ 2) + G / D ^ 2 := by
            rw [abs_div, abs_mul, abs_of_pos hA_pos, abs_of_pos hD2_pos, abs_div,
              abs_of_pos hD2_pos]
            ring
    have hA_le : A / D ^ 2 ≤ max A G / D ^ 2 :=
      div_le_div_of_nonneg_right (le_max_left _ _) (le_of_lt hD2_pos)
    have hG_le : G / D ^ 2 ≤ max A G / D ^ 2 :=
      div_le_div_of_nonneg_right (le_max_right _ _) (le_of_lt hD2_pos)
    calc
      |d₁| ≤ |d₂| * (A / D ^ 2) + G / D ^ 2 := htri
      _ ≤ |d₂| * (max A G / D ^ 2) + max A G / D ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hA_le (abs_nonneg _)) hG_le
      _ = (max A G / D ^ 2) * (|d₂| + 1) := by ring
  suffices hinv : s / q ^ e ≤ D ^ 2 / max A G by
    have hmul : (s / q ^ e) * |d₁| ≤ |d₂| + 1 := by
      calc
        (s / q ^ e) * |d₁|
          ≤ (D ^ 2 / max A G) * ((max A G / D ^ 2) * (|d₂| + 1)) := by
            refine mul_le_mul hinv hd1_le (abs_nonneg _) (by positivity)
        _ = |d₂| + 1 := by field_simp [ne_of_gt hM_pos, ne_of_gt hD2_pos]
    linarith
  by_cases hcase : G ≤ A
  · have hmax : max A G = A := max_eq_left hcase
    rw [hmax]
    refine le_trans (div_le_div_of_nonneg_right (min_le_right _ _)
      (pow_nonneg (le_of_lt hq_pos) e)) ?_
    have hratio_ge : |k₂| / (q ^ L * Real.sqrt ((2 ^ n : ℝ) - 1) * ‖w₂‖) ≤
        |k₂| / |inner ℝ a w₂| :=
      div_le_div_of_nonneg_left (le_of_lt hk₂_pos) (abs_pos.mpr haw₂) haw₂_le_L
    have h1_lt : 1 ≤ |k₂| / (q ^ L * Real.sqrt ((2 ^ n : ℝ) - 1) * ‖w₂‖) := by
      rw [one_le_div (by positivity)]
      calc
        q ^ L * Real.sqrt ((2 ^ n : ℝ) - 1) * ‖w₂‖
          ≤ q ^ L₀ * Real.sqrt ((2 ^ n : ℝ) - 1) * ‖w₂‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact mul_le_mul_of_nonneg_right hqL_le_qL0 (Real.sqrt_nonneg _)
        _ ≤ q ^ L₀ * Real.sqrt ((2 ^ n : ℝ) - 1) * ‖w₂‖ * (1 + ε) :=
            le_mul_of_one_le_right (le_of_lt hden0_pos) (by linarith)
        _ ≤ |k₂| := hL₀
    have hbase_ge : |k₂| / (q ^ L * Real.sqrt ((2 ^ n : ℝ) - 1) * ‖w₂‖) - 1 ≤
        |D| / |inner ℝ a w₂| := by
      have htri : |k₂| - |inner ℝ a w₂| ≤ |D| := by
        have h := abs_sub_abs_le_abs_sub k₂ (-inner ℝ a w₂)
        simpa [D, sub_neg_eq_add, abs_neg] using h
      have hdiv_tri : (|k₂| - |inner ℝ a w₂|) / |inner ℝ a w₂| ≤ |D| / |inner ℝ a w₂| :=
        div_le_div_of_nonneg_right htri (abs_nonneg _)
      rw [sub_div, div_self (abs_ne_zero.mpr haw₂)] at hdiv_tri
      linarith
    have hsq1 : (|k₂| / (q ^ L * Real.sqrt ((2 ^ n : ℝ) - 1) * ‖w₂‖) - 1) ^ 2 ≤ D ^ 2 / A := by
      have heq : (|D| / |inner ℝ a w₂|) ^ 2 = D ^ 2 / A := by
        rw [div_pow, sq_abs, sq_abs]
      rw [← heq]
      exact pow_le_pow_left₀ (by linarith) hbase_ge 2
    have hfactor :
        (|k₂| / (q ^ L * Real.sqrt ((2 ^ n : ℝ) - 1) * ‖w₂‖) - 1) ^ 2 =
        (|k₂| / (q ^ L₀ * Real.sqrt ((2 ^ n : ℝ) - 1) * ‖w₂‖) - q ^ (L - L₀)) ^ 2 /
          q ^ (2 * (L - L₀)) := by
      have hpow_split : q ^ L = q ^ L₀ * q ^ (L - L₀) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have h2pow : q ^ (2 * (L - L₀)) = (q ^ (L - L₀)) ^ 2 := by
        rw [mul_comm, pow_mul]
      rw [hpow_split, h2pow]
      have hqne : q ^ (L - L₀) ≠ 0 := ne_of_gt (pow_pos hq_pos _)
      have hne0 : q ^ L₀ * Real.sqrt ((2 ^ n : ℝ) - 1) * ‖w₂‖ ≠ 0 := ne_of_gt hden0_pos
      field_simp [hqne, hne0]
    have hq_diff_le : q ^ (L - L₀) ≤ q ^ (L₀ + 1) :=
      pow_le_pow_of_le_one (le_of_lt hq_pos) hq_le_one (by omega)
    have hq_exp_le : q ^ (2 * (L - L₀)) ≤ q ^ e :=
      pow_le_pow_of_le_one (le_of_lt hq_pos) hq_le_one (by omega)
    have hinner_nonneg :
        0 ≤ |k₂| / (q ^ L₀ * Real.sqrt ((2 ^ n : ℝ) - 1) * ‖w₂‖) - q ^ (L₀ + 1) := by
      have hqL01_le : q ^ (L₀ + 1) ≤ 1 := pow_le_one₀ (le_of_lt hq_pos) hq_le_one
      have hge1 : 1 ≤ |k₂| / (q ^ L₀ * Real.sqrt ((2 ^ n : ℝ) - 1) * ‖w₂‖) := by
        rw [one_le_div hden0_pos]
        exact le_trans (le_mul_of_one_le_right (le_of_lt hden0_pos) (by linarith)) hL₀
      linarith
    have hsq2 :
        (|k₂| / (q ^ L₀ * Real.sqrt ((2 ^ n : ℝ) - 1) * ‖w₂‖) - q ^ (L₀ + 1)) ^ 2 ≤
        (|k₂| / (q ^ L₀ * Real.sqrt ((2 ^ n : ℝ) - 1) * ‖w₂‖) - q ^ (L - L₀)) ^ 2 :=
      pow_le_pow_left₀ hinner_nonneg (by linarith) 2
    calc
      (|k₂| / (q ^ L₀ * Real.sqrt ((2 ^ n : ℝ) - 1) * ‖w₂‖) - q ^ (L₀ + 1)) ^ 2 / q ^ e
        ≤ (|k₂| / (q ^ L₀ * Real.sqrt ((2 ^ n : ℝ) - 1) * ‖w₂‖) - q ^ (L₀ + 1)) ^ 2 /
            q ^ (2 * (L - L₀)) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos hq_pos _) hq_exp_le
      _ ≤ (|k₂| / (q ^ L₀ * Real.sqrt ((2 ^ n : ℝ) - 1) * ‖w₂‖) - q ^ (L - L₀)) ^ 2 /
            q ^ (2 * (L - L₀)) :=
          div_le_div_of_nonneg_right hsq2 (pow_nonneg (le_of_lt hq_pos) _)
      _ = (|k₂| / (q ^ L * Real.sqrt ((2 ^ n : ℝ) - 1) * ‖w₂‖) - 1) ^ 2 := hfactor.symm
      _ ≤ D ^ 2 / A := hsq1
  · have hG_gt_A : A < G := lt_of_not_ge hcase
    have hmax : max A G = G := max_eq_right (le_of_lt hG_gt_A)
    rw [hmax]
    refine le_trans (div_le_div_of_nonneg_right (min_le_left _ _)
      (pow_nonneg (le_of_lt hq_pos) e)) ?_
    have hG_pos : 0 < G := lt_trans hA_pos hG_gt_A
    have hG_le : G ≤ B_g * q ^ e * ‖k₂ • w₁ - k₁ • w₂‖ := by
      calc
        G ≤ ‖g‖ * ‖k₂ • w₁ - k₁ • w₂‖ := abs_real_inner_le_norm _ _
        _ ≤ (B_g * q ^ e) * ‖k₂ • w₁ - k₁ • w₂‖ :=
            mul_le_mul_of_nonneg_right hg (norm_nonneg _)
    have hBgW_pos : 0 < B_g * q ^ e * ‖k₂ • w₁ - k₁ • w₂‖ := lt_of_lt_of_le hG_pos hG_le
    have hD2_ge : ε ^ 2 * k₂ ^ 2 / (1 + ε) ^ 2 ≤ D ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hsum_ge 2
      rw [mul_pow, div_pow, sq_abs, sq_abs] at hsq
      simpa [mul_div_assoc, div_mul_eq_mul_div] using hsq
    have hrew :
        (ε ^ 2 * k₂ ^ 2 / ((1 + ε) ^ 2 * B_g * ‖k₂ • w₁ - k₁ • w₂‖)) / q ^ e =
        (ε ^ 2 * k₂ ^ 2 / (1 + ε) ^ 2) / (B_g * q ^ e * ‖k₂ • w₁ - k₁ • w₂‖) := by
      rw [div_div, div_div]
      congr 1
      ring
    calc
      (ε ^ 2 * k₂ ^ 2 / ((1 + ε) ^ 2 * B_g * ‖k₂ • w₁ - k₁ • w₂‖)) / q ^ e
        = (ε ^ 2 * k₂ ^ 2 / (1 + ε) ^ 2) / (B_g * q ^ e * ‖k₂ • w₁ - k₁ • w₂‖) := hrew
      _ ≤ (ε ^ 2 * k₂ ^ 2 / (1 + ε) ^ 2) / G :=
          div_le_div_of_nonneg_left (by positivity) hG_pos hG_le
      _ ≤ D ^ 2 / G := div_le_div_of_nonneg_right hD2_ge (le_of_lt hG_pos)

/-- **Theorem 3.1 (`theo:large_gradient`, `main.tex:403-406`, `729-778`, Mitigating gradient
vanishing — sharp repaired bound)**:
Under physical local Pauli noise with `q > 0`, at any non-singular point (`a^L · w_2 ≠ 0`), if
`q^{L_0} √(2^n - 1) ‖w_2‖_2 (1 + ε) ≤ |Tr(O_2)/2^n|` and `L > 2 L_0 + 1`, then
`|∂_{θ_{lj}} C_2| ≥ (s' / q^L) |∂_{θ_{lj}} C_1| - 1`,
where the first branch of `s'` uses the sharp Lemma 2.1 prefactor `2 √(2^n - 1)`. -/
theorem NoisyVQC.mitigating_gradient_vanishing {n L m : ℕ} (c : NoisyVQC n L m)
    (hphys : c.noise.IsPhysical) (hq_pos : 0 < c.noise.noiseParam)
    {O₁ O₂ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO₁ : O₁.IsHermitian) (hO₂ : O₂.IsHermitian)
    (θ : Fin L → Fin m → ℝ) (l : Fin L) (j : Fin m)
    (haw₂ : inner ℝ (pauliCoeffVec (c.outputState θ)) (pauliWeightVec O₂) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) {L₀ : ℕ}
    (hL₀ : c.noise.noiseParam ^ L₀ * Real.sqrt ((2 ^ n : ℝ) - 1) *
      ‖pauliWeightVec O₂‖ * (1 + ε) ≤ |O₂.trace.re / (2 ^ n : ℝ)|)
    (hL : 2 * L₀ + 1 < L) :
    let q := c.noise.noiseParam
    let w₁ := pauliWeightVec O₁
    let w₂ := pauliWeightVec O₂
    let k₁ := O₁.trace.re / (2 ^ n : ℝ)
    let k₂ := O₂.trace.re / (2 ^ n : ℝ)
    let s' := min
      (ε ^ 2 * k₂ ^ 2 /
        ((1 + ε) ^ 2 * (2 * Real.sqrt ((2 ^ n : ℝ) - 1) *
          (observableRank ((c.layers l).H j) : ℝ) * ‖pauliWeight ((c.layers l).H j)‖) *
          ‖k₂ • w₁ - k₁ • w₂‖))
      ((|k₂| / (q ^ L₀ * Real.sqrt ((2 ^ n : ℝ) - 1) * ‖w₂‖) - q ^ (L₀ + 1)) ^ 2)
    |deriv (fun t ↦ c.cost2 O₁ O₂ (updateParam θ l j t)) (θ l j)| ≥
      s' / q ^ L * |deriv (fun t ↦ c.cost1 O₁ O₂ (updateParam θ l j t)) (θ l j)| - 1 :=
  mitigating_gradient_vanishing_core c hphys hq_pos hO₁ hO₂ θ l j haw₂ hε hL₀ hL
    (Nat.le_succ L) (c.grad_van_pauli_sharp hphys θ l j).2

/-- **Theorem 3.1 (`theo:large_gradient`, exact literal `s / q^{L+1}` bound conditional on the
Wang et al. gradient bound `‖g^L‖_2 ≤ √(2^{n+1} - 2) N_{lj} ‖η_{lj}‖_∞ q^{L+1}`)**:
matches `main.tex:404-405` verbatim. -/
theorem NoisyVQC.mitigating_gradient_vanishing_of_grad_bound {n L m : ℕ} (c : NoisyVQC n L m)
    (hphys : c.noise.IsPhysical) (hq_pos : 0 < c.noise.noiseParam)
    {O₁ O₂ : Matrix (QubitBasis n) (QubitBasis n) ℂ}
    (hO₁ : O₁.IsHermitian) (hO₂ : O₂.IsHermitian)
    (θ : Fin L → Fin m → ℝ) (l : Fin L) (j : Fin m)
    (haw₂ : inner ℝ (pauliCoeffVec (c.outputState θ)) (pauliWeightVec O₂) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) {L₀ : ℕ}
    (hL₀ : c.noise.noiseParam ^ L₀ * Real.sqrt ((2 ^ n : ℝ) - 1) *
      ‖pauliWeightVec O₂‖ * (1 + ε) ≤ |O₂.trace.re / (2 ^ n : ℝ)|)
    (hL : 2 * L₀ + 1 < L)
    (hg : ‖pauliCoeffVec (c.stateDeriv θ l j)‖ ≤
      Real.sqrt ((2 ^ (n + 1) : ℝ) - 2) * (observableRank ((c.layers l).H j) : ℝ) *
        ‖pauliWeight ((c.layers l).H j)‖ * c.noise.noiseParam ^ (L + 1)) :
    let q := c.noise.noiseParam
    let w₁ := pauliWeightVec O₁
    let w₂ := pauliWeightVec O₂
    let k₁ := O₁.trace.re / (2 ^ n : ℝ)
    let k₂ := O₂.trace.re / (2 ^ n : ℝ)
    let s := min
      (ε ^ 2 * k₂ ^ 2 /
        ((1 + ε) ^ 2 * (Real.sqrt ((2 ^ (n + 1) : ℝ) - 2) *
          (observableRank ((c.layers l).H j) : ℝ) * ‖pauliWeight ((c.layers l).H j)‖) *
          ‖k₂ • w₁ - k₁ • w₂‖))
      ((|k₂| / (q ^ L₀ * Real.sqrt ((2 ^ n : ℝ) - 1) * ‖w₂‖) - q ^ (L₀ + 1)) ^ 2)
    |deriv (fun t ↦ c.cost2 O₁ O₂ (updateParam θ l j t)) (θ l j)| ≥
      s / q ^ (L + 1) * |deriv (fun t ↦ c.cost1 O₁ O₂ (updateParam θ l j t)) (θ l j)| - 1 :=
  mitigating_gradient_vanishing_core c hphys hq_pos hO₁ hO₂ θ l j haw₂ hε hL₀ hL le_rfl hg

/-! ### Spectral diagonalization helper for concrete observables -/

/-- For a real diagonal matrix `O = diag(d)` with injective diagonal entries `d`, the Mathlib
eigenbasis `hO.eigenvectorBasis` permutes the computational basis up to global phases, so its
pure-state projectors `|i⟩⟨i|` and eigenvalues `λ_i` agree with `|σ i⟩⟨σ i|` and `d (σ i)` for a
bijection `σ`. -/
theorem diagonal_injective_eigensystem {n : ℕ} (d : QubitBasis n → ℝ)
    (hd : Function.Injective d) :
    let O : Matrix (QubitBasis n) (QubitBasis n) ℂ := Matrix.diagonal fun x ↦ (d x : ℂ)
    have hO : O.IsHermitian := by
      dsimp only [O]
      rw [Matrix.IsHermitian, Matrix.diagonal_conjTranspose]
      ext x y
      by_cases h : x = y <;> simp [h]
    ∃ σ : QubitBasis n ≃ QubitBasis n,
      (∀ i, hO.eigenvalues i = d (σ i)) ∧
      (∀ i, pureState (hO.eigenvectorBasis i) =
        pureState (EuclideanSpace.single (σ i) (1 : ℂ))) := by
  intro O hO
  have hex : ∀ i : QubitBasis n, ∃ x : QubitBasis n,
      hO.eigenvalues i = d x ∧
      pureState (hO.eigenvectorBasis i) = pureState (EuclideanSpace.single x (1 : ℂ)) := by
    intro i
    set v := hO.eigenvectorBasis i
    have hv_norm : ‖v‖ = 1 := hO.eigenvectorBasis.orthonormal.1 i
    have hv_ne : ∃ x : QubitBasis n, v.ofLp x ≠ 0 := by
      by_contra hall
      push Not at hall
      have hv0 : v = 0 := by ext x; exact hall x
      rw [hv0, norm_zero] at hv_norm
      exact zero_ne_one hv_norm
    rcases hv_ne with ⟨x, hxv⟩
    have heig := hO.mulVec_eigenvectorBasis i
    have hcoord : ∀ y : QubitBasis n,
        (d y : ℂ) * v.ofLp y = (hO.eigenvalues i : ℂ) * v.ofLp y := by
      intro y
      have h := congrFun heig y
      simpa [O, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] using h
    have hdx : d x = hO.eigenvalues i :=
      Complex.ofReal_injective (mul_right_cancel₀ hxv (hcoord x))
    have hzero : ∀ y : QubitBasis n, y ≠ x → v.ofLp y = 0 := by
      intro y hyx
      have h := hcoord y
      rw [← hdx] at h
      have hsub : ((d y : ℂ) - (d x : ℂ)) * v.ofLp y = 0 := by linear_combination h
      have hne : (d y : ℂ) - (d x : ℂ) ≠ 0 := by
        intro heq
        have : d y = d x := Complex.ofReal_injective (sub_eq_zero.mp heq)
        exact hyx (hd this)
      exact (mul_eq_zero.mp hsub).resolve_left hne
    have hnorm_x : ‖v.ofLp x‖ ^ 2 = 1 := by
      have hsq : ‖v‖ ^ 2 = ∑ y : QubitBasis n, ‖v.ofLp y‖ ^ 2 := by
        rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      rw [hv_norm, one_pow, Finset.sum_eq_single x] at hsq
      · exact hsq.symm
      · intro y _ hyx; simp [hzero y hyx]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    have hmul_star : v.ofLp x * star (v.ofLp x) = 1 := by
      rw [Complex.star_def, Complex.mul_conj]
      have hsq : Complex.normSq (v.ofLp x) = 1 := by
        rw [Complex.normSq_eq_norm_sq, hnorm_x]
      rw [hsq, Complex.ofReal_one]
    refine ⟨x, hdx.symm, ?_⟩
    rw [pureState_euclideanSingle x]
    ext y z
    simp only [pureState_apply, Matrix.single_apply]
    by_cases hy : x = y <;> by_cases hz : x = z
    · subst hy; subst hz
      simpa [Complex.star_def] using hmul_star
    · subst hy
      simp [hzero z (Ne.symm hz), hz]
    · subst hz
      simp [hzero y (Ne.symm hy), hy]
    · simp [hzero y (Ne.symm hy), hy]
  choose f hf_val hf_pure using hex
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ hEq
    by_contra hne
    have horth := hO.eigenvectorBasis.orthonormal.2 hne
    have htr0 : (pureState (hO.eigenvectorBasis i₁) * pureState (hO.eigenvectorBasis i₂)).trace =
        0 := by
      rw [trace_mul_pureState_re]
      have hdot :
          star (hO.eigenvectorBasis i₂).ofLp ⬝ᵥ
            (pureState (hO.eigenvectorBasis i₁)).mulVec (hO.eigenvectorBasis i₂).ofLp =
          (inner ℂ (hO.eigenvectorBasis i₂) (hO.eigenvectorBasis i₁)) *
            (inner ℂ (hO.eigenvectorBasis i₁) (hO.eigenvectorBasis i₂)) := by
        simp only [dotProduct, Matrix.mulVec, pureState_apply, Pi.star_apply, PiLp.inner_apply,
          RCLike.inner_apply, Complex.star_def]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        ring
      rw [hdot, horth, mul_zero]
    rw [hf_pure i₁, hf_pure i₂, hEq, pureState_euclideanSingle,
      Matrix.single_mul_single_same, one_mul, Matrix.trace_single_eq_same] at htr0
    exact one_ne_zero htr0
  let σ : QubitBasis n ≃ QubitBasis n := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  exact ⟨σ, hf_val, hf_pure⟩

end

end Papers.arxiv_2111_13209
