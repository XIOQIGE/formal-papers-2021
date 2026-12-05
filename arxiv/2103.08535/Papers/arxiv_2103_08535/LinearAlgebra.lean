module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mnacho Echenim, Mehdi Mhalla, "Quantum
   projective measurements and the CHSH inequality in Isabelle/HOL", arXiv:2103.08535,
   https://arxiv.org/abs/2103.08535. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bell
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Linear algebra and quantum state preliminaries (`arXiv:2103.08535`, Section 2)

This module formalizes the finite-dimensional Hilbert space, operator, density matrix,
separability, and Bell state preliminaries from Section 2 of Mnacho Echenim and Mehdi Mhalla,
"Quantum projective measurements and the CHSH inequality in Isabelle/HOL" (`arXiv:2103.08535`).

## Main definitions

* `Papers.arxiv_2103_08535.IsOrthogonalProjector`: Hermitian idempotent matrix
  (`P.IsHermitian ∧ P * P = P`).
* `Papers.arxiv_2103_08535.rankOneProj`: rank-1 outer product `|v⟩⟨v|`
  (reusing `Cslib.Quantum.pureState`).
* `Papers.arxiv_2103_08535.IsDensityOperator`: positive semidefinite matrix of trace `1`
  (reusing `Cslib.Quantum.IsDensityMatrix`).
* `Papers.arxiv_2103_08535.maxMixDensity`: the maximally mixed state `(card ι)⁻¹ • I`.
* `Papers.arxiv_2103_08535.IsMeasurementOps`: completeness equation `∑ α, M αᴴ * M α = 1`.
* `Papers.arxiv_2103_08535.IsSeparable`, `Papers.arxiv_2103_08535.IsEntangled`: bipartite
  separable and entangled states.
* `Papers.arxiv_2103_08535.bellPhiPlus`, `bellPhiMinus`, `bellPsiPlus`, `bellPsiMinus`:
  the four two-qubit Bell states.

## Main results

* `tensor_mat_hermitian`, `tensor_mat_unitary`: Kronecker products preserve Hermiticity and
  unitarity (`main.tex:275-284`).
* `rankOneProj_adjoint`, `rankOneProj_isOrthogonalProjector`, `rankOneProj_trace`:
  self-adjointness, projector property, and trace `1` of rank-1 projectors (`main.tex:300-308`).
* `rankOneProj_sum_isDensityOperator`: convex mixtures of normalized rank-1 projectors are density
  operators (`main.tex:317-321`).
* `isDensityOperator_maxMixDensity`, `isDensityOperator_kronecker`,
  `isDensityOperator_measurementCollapse`: maximally mixed, composite, and collapsed states.
* `isEntangled_pureState_bellPhiPlus`, `isEntangled_pureState_bellPhiMinus`,
  `isEntangled_pureState_bellPsiPlus`, `isEntangled_pureState_bellPsiMinus`: all four Bell states
  are entangled pure states (`main.tex:367-374`).
-/

public section

namespace Papers.arxiv_2103_08535

open Matrix Finset Cslib.Quantum
open scoped Kronecker ComplexOrder

/-! ### Orthogonal projectors -/

/-- A square complex matrix `P` is an **orthogonal projector** if it is Hermitian (`Pᴴ = P`) and
idempotent (`P * P = P`). -/
def IsOrthogonalProjector {ι : Type*} [Fintype ι] (P : Matrix ι ι ℂ) : Prop :=
  P.IsHermitian ∧ P * P = P

/-- An orthogonal projector is Hermitian. -/
theorem IsOrthogonalProjector.isHermitian {ι : Type*} [Fintype ι] {P : Matrix ι ι ℂ}
    (hP : IsOrthogonalProjector P) : P.IsHermitian :=
  hP.1

/-- An orthogonal projector is idempotent (`P * P = P`). -/
theorem IsOrthogonalProjector.mul_self {ι : Type*} [Fintype ι] {P : Matrix ι ι ℂ}
    (hP : IsOrthogonalProjector P) : P * P = P :=
  hP.2

/-- An orthogonal projector is positive semidefinite since `P = Pᴴ * P`. -/
theorem IsOrthogonalProjector.posSemidef {ι : Type*} [Fintype ι] {P : Matrix ι ι ℂ}
    (hP : IsOrthogonalProjector P) : P.PosSemidef := by
  have h : Pᴴ * P = P := by rw [hP.1.eq, hP.2]
  rw [← h]
  exact posSemidef_conjTranspose_mul_self P

/-- The zero matrix is an orthogonal projector. -/
theorem isOrthogonalProjector_zero {ι : Type*} [Fintype ι] :
    IsOrthogonalProjector (0 : Matrix ι ι ℂ) :=
  ⟨isHermitian_zero, Matrix.zero_mul 0⟩

/-- The identity matrix is an orthogonal projector. -/
theorem isOrthogonalProjector_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsOrthogonalProjector (1 : Matrix ι ι ℂ) :=
  ⟨isHermitian_one, Matrix.one_mul 1⟩

/-- The complement `1 - P` of an orthogonal projector `P` is an orthogonal projector. -/
theorem IsOrthogonalProjector.one_sub {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℂ}
    (hP : IsOrthogonalProjector P) : IsOrthogonalProjector (1 - P) := by
  refine ⟨isHermitian_one.sub hP.1, ?_⟩
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hP.2]
  abel

/-- A finite sum of pairwise orthogonal projectors is an orthogonal projector. -/
theorem isOrthogonalProjector_sum {α ι : Type*} [Fintype ι] {s : Finset α}
    {P : α → Matrix ι ι ℂ} (hP : ∀ i ∈ s, IsOrthogonalProjector (P i))
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i * P j = 0) :
    IsOrthogonalProjector (∑ i ∈ s, P i) := by
  classical
  refine ⟨?_, ?_⟩
  · simpa [Matrix.IsHermitian, Matrix.conjTranspose_sum] using
      Finset.sum_congr rfl fun i hi => (hP i hi).1.eq
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single i]
    · exact (hP i hi).2
    · intro j hj hji
      exact horth i hi j hj (Ne.symm hji)
    · intro hi'
      exact absurd hi hi'

/-! ### Kronecker products of Hermitian and unitary matrices (`main.tex:275-284`) -/

/-- Lemma `tensor-mat-hermitian` (`main.tex:275-279`): the Kronecker product of two Hermitian
matrices is Hermitian. -/
theorem tensor_mat_hermitian {m n : Type*} {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A ⊗ₖ B).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, hA.eq, hB.eq]

/-- Lemma `tensor-mat-unitary` (`main.tex:280-283`): the Kronecker product of two unitary
matrices is unitary. -/
theorem tensor_mat_unitary {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A ∈ Matrix.unitaryGroup m ℂ) (hB : B ∈ Matrix.unitaryGroup n ℂ) :
    A ⊗ₖ B ∈ Matrix.unitaryGroup (m × n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA hB ⊢
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, hA, hB,
    Matrix.one_kronecker_one]

/-- The Kronecker product of two orthogonal projectors is an orthogonal projector. -/
theorem IsOrthogonalProjector.kronecker {m n : Type*} [Fintype m] [Fintype n]
    {P : Matrix m m ℂ} {Q : Matrix n n ℂ}
    (hP : IsOrthogonalProjector P) (hQ : IsOrthogonalProjector Q) :
    IsOrthogonalProjector (P ⊗ₖ Q) :=
  ⟨tensor_mat_hermitian hP.1 hQ.1, by rw [← Matrix.mul_kronecker_mul, hP.2, hQ.2]⟩

/-! ### Rank-1 projectors and density operators (`main.tex:298-330`) -/

/-- The rank-1 outer product `|v⟩⟨v|` (`rank-1-proj` in `main.tex:298-308`), reusing
`Cslib.Quantum.pureState`. -/
noncomputable abbrev rankOneProj {ι : Type*} (v : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Cslib.Quantum.pureState v

/-- Lemma `rank-1-proj-adjoint` (`main.tex:300-301`): the adjoint of `|v⟩⟨v|` is `|v⟩⟨v|`. -/
theorem rankOneProj_adjoint {ι : Type*} (v : EuclideanSpace ℂ ι) :
    (rankOneProj v)ᴴ = rankOneProj v :=
  (posSemidef_pureState v).isHermitian.eq

/-- The rank-1 outer product `|v⟩⟨v|` is Hermitian. -/
theorem rankOneProj_isHermitian {ι : Type*} (v : EuclideanSpace ℂ ι) :
    (rankOneProj v).IsHermitian :=
  (posSemidef_pureState v).isHermitian

/-- Lemma `rank-1-proj-unitary` (`main.tex:302-304`): for a normalized vector `v`, `|v⟩⟨v|` is
an orthogonal projector. -/
theorem rankOneProj_isOrthogonalProjector {ι : Type*} [Fintype ι] {v : EuclideanSpace ℂ ι}
    (hv : ‖v‖ = 1) : IsOrthogonalProjector (rankOneProj v) :=
  ⟨rankOneProj_isHermitian v, pureState_mul_self_of_norm_eq_one v hv⟩

/-- Lemma `rank-1-proj-trace` (`main.tex:305-307`): for a normalized vector `v`,
`Tr(|v⟩⟨v|) = 1`. -/
theorem rankOneProj_trace {ι : Type*} [Fintype ι] {v : EuclideanSpace ℂ ι} (hv : ‖v‖ = 1) :
    (rankOneProj v).trace = 1 := by
  rw [rankOneProj, trace_pureState, hv]
  norm_num

/-- Product of two rank-1 outer products: `|u⟩⟨u| * |v⟩⟨v| = ⟨u | v⟩ • |u⟩⟨v|`. -/
theorem rankOneProj_mul_rankOneProj {ι : Type*} [Fintype ι] (u v : EuclideanSpace ℂ ι) :
    rankOneProj u * rankOneProj v =
      (inner ℂ u v) • Matrix.vecMulVec u.ofLp (star v.ofLp) := by
  ext i j
  simp only [rankOneProj, Matrix.mul_apply, pureState_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, smul_eq_mul, Pi.star_apply, Complex.star_def,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Two orthogonal vectors produce orthogonal rank-1 projectors (`|u⟩⟨u| * |v⟩⟨v| = 0`). -/
theorem rankOneProj_mul_eq_zero_of_inner_eq_zero {ι : Type*} [Fintype ι]
    {u v : EuclideanSpace ℂ ι} (huv : inner ℂ u v = 0) :
    rankOneProj u * rankOneProj v = 0 := by
  rw [rankOneProj_mul_rankOneProj, huv, zero_smul]

/-- A **density operator** (`density-operator` in `main.tex:312-315`) is a positive semidefinite
matrix of trace `1`, reusing `Cslib.Quantum.IsDensityMatrix`. -/
abbrev IsDensityOperator {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  Cslib.Quantum.IsDensityMatrix ρ

/-- Evolution postulate (`main.tex:348`): unitary conjugation preserves density operators. -/
theorem isDensityOperator_conj_unitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ U : Matrix ι ι ℂ} (hρ : IsDensityOperator ρ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) :
    IsDensityOperator (U * ρ * Uᴴ) :=
  hρ.conj_unitary hU

/-- Composite postulate (`main.tex:353`): the Kronecker product of two density operators is a
density operator. -/
theorem isDensityOperator_kronecker {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ₁ : Matrix ι ι ℂ} {ρ₂ : Matrix κ κ ℂ}
    (hρ₁ : IsDensityOperator ρ₁) (hρ₂ : IsDensityOperator ρ₂) :
    IsDensityOperator (ρ₁ ⊗ₖ ρ₂) :=
  ⟨hρ₁.posSemidef.kronecker hρ₂.posSemidef,
    by rw [Matrix.trace_kronecker, hρ₁.trace_eq_one, hρ₂.trace_eq_one, mul_one]⟩

/-- Convex mixtures of density operators are density operators. -/
theorem isDensityOperator_sum {α ι : Type*} [Fintype ι] {s : Finset α}
    {p : α → ℝ} {ρ : α → Matrix ι ι ℂ}
    (hp_nonneg : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1)
    (hρ : ∀ i ∈ s, IsDensityOperator (ρ i)) :
    IsDensityOperator (∑ i ∈ s, (p i : ℂ) • ρ i) := by
  refine ⟨Matrix.posSemidef_sum s fun i hi => ?_, ?_⟩
  · have hpC : (0 : ℂ) ≤ (p i : ℂ) := Complex.nonneg_iff.mpr ⟨hp_nonneg i hi, rfl⟩
    exact (hρ i hi).posSemidef.smul hpC
  · rw [Matrix.trace_sum]
    have hterm : ∀ i ∈ s, ((p i : ℂ) • ρ i).trace = (p i : ℂ) := fun i hi => by
      rw [Matrix.trace_smul, (hρ i hi).trace_eq_one, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, hp_sum, Complex.ofReal_one]

/-- Example and lemma `rank-1-proj-sum-density` (`main.tex:317-321`): a convex combination of
rank-1 projectors onto normalized vectors is a density operator. -/
theorem rankOneProj_sum_isDensityOperator {α ι : Type*} [Fintype ι] {s : Finset α}
    {p : α → ℝ} {u : α → EuclideanSpace ℂ ι}
    (hp_nonneg : ∀ i ∈ s, 0 ≤ p i) (hp_sum : ∑ i ∈ s, p i = 1)
    (hu : ∀ i ∈ s, ‖u i‖ = 1) :
    IsDensityOperator (∑ i ∈ s, (p i : ℂ) • rankOneProj (u i)) :=
  isDensityOperator_sum hp_nonneg hp_sum fun i hi => isDensityMatrix_pureState (hu i hi)

/-- The **maximally mixed state** `(card ι)⁻¹ • I` (`max-mix-density` in `main.tex:326-329`). -/
noncomputable def maxMixDensity (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix ι ι ℂ :=
  ((Fintype.card ι : ℂ)⁻¹) • (1 : Matrix ι ι ℂ)

/-- The maximally mixed state on a nonempty finite-dimensional space is a density operator. -/
theorem isDensityOperator_maxMixDensity (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    IsDensityOperator (maxMixDensity ι) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨?_, ?_⟩
  · have hinv : (0 : ℂ) ≤ ((Fintype.card ι : ℂ)⁻¹) := by
      have : ((Fintype.card ι : ℂ)⁻¹) = (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [this]
      exact Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr hcard_pos.le, rfl⟩
    exact Matrix.PosSemidef.one.smul hinv
  · rw [maxMixDensity, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, inv_mul_cancel₀ hcard_ne]

/-! ### General quantum measurement postulate (`main.tex:349-352`) -/

/-- A collection of measurement operators `{M_α}_{α ∈ I}` satisfies the completeness equation
`∑ α, M_αᴴ * M_α = I` (`main.tex:349-350`). -/
def IsMeasurementOps {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    (M : α → Matrix ι ι ℂ) : Prop :=
  ∑ i, (M i)ᴴ * M i = 1

/-- Characterization of `IsMeasurementOps`. -/
theorem isMeasurementOps_iff {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    {M : α → Matrix ι ι ℂ} :
    IsMeasurementOps M ↔ ∑ i, (M i)ᴴ * M i = 1 := by
  rfl

/-- Measurement outcome probability `Tr(M_iᴴ * M_i * ρ)` (`main.tex:351`). -/
def measurementOpProb {α ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) (M : α → Matrix ι ι ℂ)
    (i : α) : ℂ :=
  ((M i)ᴴ * M i * ρ).trace

/-- Explicit trace formula for `measurementOpProb`. -/
theorem measurementOpProb_eq {α ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) (M : α → Matrix ι ι ℂ)
    (i : α) : measurementOpProb ρ M i = ((M i)ᴴ * M i * ρ).trace := by
  rfl

/-- Measurement outcome probabilities are nonnegative (hence real) for density operators. -/
theorem measurementOpProb_nonneg {α ι : Type*} [Fintype ι] {ρ : Matrix ι ι ℂ}
    (hρ : IsDensityOperator ρ) (M : α → Matrix ι ι ℂ) (i : α) :
    0 ≤ measurementOpProb ρ M i :=
  (posSemidef_conjTranspose_mul_self (M i)).trace_mul_nonneg hρ.posSemidef

/-- Measurement outcome probabilities sum to `1` under the completeness equation. -/
theorem measurementOpProb_sum {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]
    {ρ : Matrix ι ι ℂ} (hρ : IsDensityOperator ρ) {M : α → Matrix ι ι ℂ}
    (hM : IsMeasurementOps M) : ∑ i, measurementOpProb ρ M i = 1 := by
  simp only [measurementOpProb, ← Matrix.trace_sum, ← Finset.sum_mul]
  rw [hM, Matrix.one_mul, hρ.trace_eq_one]

/-- Post-measurement collapsed state `M_i * ρ * M_iᴴ / Tr(M_iᴴ * M_i * ρ)` (`main.tex:352`). -/
noncomputable def measurementCollapse {ι : Type*} [Fintype ι] (ρ M : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  ((Mᴴ * M * ρ).trace)⁻¹ • (M * ρ * Mᴴ)

/-- Explicit formula for `measurementCollapse`. -/
theorem measurementCollapse_eq {ι : Type*} [Fintype ι] (ρ M : Matrix ι ι ℂ) :
    measurementCollapse ρ M = ((Mᴴ * M * ρ).trace)⁻¹ • (M * ρ * Mᴴ) := by
  rfl

/-- When outcome `i` has nonzero probability, the post-measurement collapsed state is a density
operator (`main.tex:351-352`). -/
theorem isDensityOperator_measurementCollapse {ι : Type*} [Fintype ι]
    {ρ M : Matrix ι ι ℂ} (hρ : IsDensityOperator ρ) (hpos : (Mᴴ * M * ρ).trace ≠ 0) :
    IsDensityOperator (measurementCollapse ρ M) := by
  have hnn : (0 : ℂ) ≤ (Mᴴ * M * ρ).trace :=
    (posSemidef_conjTranspose_mul_self M).trace_mul_nonneg hρ.posSemidef
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.mp hnn
  have hinv_nn : (0 : ℂ) ≤ ((Mᴴ * M * ρ).trace)⁻¹ := by
    have hcast : (Mᴴ * M * ρ).trace = ((Mᴴ * M * ρ).trace.re : ℂ) :=
      Complex.ext rfl him.symm
    rw [hcast, ← Complex.ofReal_inv]
    exact Complex.nonneg_iff.mpr ⟨inv_nonneg.mpr hre, rfl⟩
  refine ⟨(hρ.posSemidef.mul_mul_conjTranspose_same M).smul hinv_nn, ?_⟩
  rw [measurementCollapse, Matrix.trace_smul, smul_eq_mul]
  have hcyc : (M * ρ * Mᴴ).trace = (Mᴴ * M * ρ).trace := by
    rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
  rw [hcyc, inv_mul_cancel₀ hpos]

/-! ### Qubits, separability, and Bell states (`main.tex:356-375`) -/

/-- A single-qubit state vector `a |0⟩ + b |1⟩` on `ℂ^Bool` (`main.tex:356-358`). -/
noncomputable def qubitVec (a b : ℂ) : EuclideanSpace ℂ Bool :=
  WithLp.toLp 2 (fun x => if x then b else a)

/-- Example (`main.tex:356-358`): when `‖a‖^2 + ‖b‖^2 = 1`, `|φ⟩⟨φ|` is a density operator. -/
theorem isDensityOperator_pureState_qubitVec {a b : ℂ} (h : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1) :
    IsDensityOperator (pureState (qubitVec a b)) := by
  apply isDensityMatrix_pureState
  have hsq : ‖qubitVec a b‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simpa [qubitVec, add_comm] using h
  nlinarith [norm_nonneg (qubitVec a b)]

/-- Definition (`main.tex:361-365`): a bipartite matrix `ρ` on `ι × κ` is **separable** if it is
a convex combination of product density operators `ρ_A^i ⊗ ρ_B^i`. -/
def IsSeparable {ι κ : Type*} [Fintype ι] [Fintype κ] (ρ : Matrix (ι × κ) (ι × κ) ℂ) : Prop :=
  ∃ (n : ℕ) (p : Fin n → ℝ) (ρA : Fin n → Matrix ι ι ℂ) (ρB : Fin n → Matrix κ κ ℂ),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i = 1) ∧
    (∀ i, IsDensityOperator (ρA i)) ∧ (∀ i, IsDensityOperator (ρB i)) ∧
    ρ = ∑ i, (p i : ℂ) • (ρA i ⊗ₖ ρB i)

/-- Definition (`main.tex:364`): a bipartite density operator is **entangled** if it is not
separable. -/
def IsEntangled {ι κ : Type*} [Fintype ι] [Fintype κ] (ρ : Matrix (ι × κ) (ι × κ) ℂ) : Prop :=
  IsDensityOperator ρ ∧ ¬ IsSeparable ρ

/-- Every separable matrix is a density operator. -/
theorem IsSeparable.isDensityOperator {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : IsSeparable ρ) : IsDensityOperator ρ := by
  obtain ⟨_, _, _, _, hp_nn, hp_sum, hA, hB, rfl⟩ := hρ
  exact isDensityOperator_sum (fun i _ => hp_nn i) hp_sum fun i _ =>
    isDensityOperator_kronecker (hA i) (hB i)

/-- Every product of density operators is separable. -/
theorem isSeparable_kronecker {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ρA : Matrix ι ι ℂ} {ρB : Matrix κ κ ℂ}
    (hA : IsDensityOperator ρA) (hB : IsDensityOperator ρB) :
    IsSeparable (ρA ⊗ₖ ρB) :=
  ⟨1, fun _ => 1, fun _ => ρA, fun _ => ρB, fun _ => zero_le_one, by simp, fun _ => hA,
    fun _ => hB, by simp⟩

/-- A pure bipartite state `|ψ⟩⟨ψ|` that is separable must factor as the Kronecker product of its
reduced states `Tr_B(|ψ⟩⟨ψ|) ⊗ Tr_A(|ψ⟩⟨ψ|)`. -/
theorem pureState_eq_kronecker_partialTrace_of_isSeparable {ι κ : Type*} [Fintype ι] [Fintype κ]
    {ψ : EuclideanSpace ℂ (ι × κ)} (hψ : ‖ψ‖ = 1) (hsep : IsSeparable (pureState ψ)) :
    pureState ψ =
      partialTraceRight (pureState ψ) ⊗ₖ partialTraceLeft (pureState ψ) := by
  classical
  obtain ⟨n, p, ρA, ρB, hp_nn, hp_sum, hA, hB, hdecomp⟩ := hsep
  have hex : ∃ i : Fin n, 0 < p i := by
    by_contra hnone
    push Not at hnone
    have hzero : ∑ i : Fin n, p i = 0 :=
      Finset.sum_eq_zero fun i _ => le_antisymm (hnone i) (hp_nn i)
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  set P := pureState ψ
  set Q := (1 : Matrix (ι × κ) (ι × κ) ℂ) - P
  have hP : IsOrthogonalProjector P := rankOneProj_isOrthogonalProjector hψ
  have hQ_psd : Q.PosSemidef := hP.one_sub.posSemidef
  have hQP : Q * P = 0 := by
    simp [Q, Matrix.sub_mul, hP.2]
  have hsum_zero : ∑ i : Fin n, p i * (Q * (ρA i ⊗ₖ ρB i)).trace.re = 0 := by
    have h0 : (Q * P).trace = 0 := by rw [hQP, Matrix.trace_zero]
    rw [hdecomp, Finset.mul_sum, Matrix.trace_sum] at h0
    have hre := congrArg Complex.re h0
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_sum,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.zero_re] at hre
    exact hre
  have hterm_nn : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ p i * (Q * (ρA i ⊗ₖ ρB i)).trace.re := fun i _ =>
    mul_nonneg (hp_nn i)
      (Complex.nonneg_iff.mp (hQ_psd.trace_mul_nonneg
        ((hA i).posSemidef.kronecker (hB i).posSemidef))).1
  have hi₀_re : p i₀ * (Q * (ρA i₀ ⊗ₖ ρB i₀)).trace.re = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero i₀ (Finset.mem_univ i₀)
  have htr_re : (Q * (ρA i₀ ⊗ₖ ρB i₀)).trace.re = 0 :=
    (mul_eq_zero.mp hi₀_re).resolve_left (ne_of_gt hi₀)
  have htr_im : (Q * (ρA i₀ ⊗ₖ ρB i₀)).trace.im = 0 :=
    (Complex.nonneg_iff.mp (hQ_psd.trace_mul_nonneg
      ((hA i₀).posSemidef.kronecker (hB i₀).posSemidef))).2.symm
  have htr_zero : (Q * (ρA i₀ ⊗ₖ ρB i₀)).trace = 0 := Complex.ext htr_re htr_im
  set σ := ρA i₀ ⊗ₖ ρB i₀
  have hσ_dens : IsDensityOperator σ := isDensityOperator_kronecker (hA i₀) (hB i₀)
  have hQσ : Q * σ = 0 := (hQ_psd.trace_mul_eq_zero_iff hσ_dens.posSemidef).mp htr_zero
  have hPσ : P * σ = σ := by
    have : σ - P * σ = 0 := by simpa [Q, Matrix.sub_mul, Matrix.one_mul] using hQσ
    exact (sub_eq_zero.mp this).symm
  have hσP : σ * P = σ := by
    have h := congrArg Matrix.conjTranspose hPσ
    rw [Matrix.conjTranspose_mul, hP.1.eq, hσ_dens.posSemidef.isHermitian.eq] at h
    exact h
  have hPσP : P * σ * P = (star ψ.ofLp ⬝ᵥ (σ *ᵥ ψ.ofLp)) • P := by
    ext x y
    simp only [P, Matrix.mul_apply, pureState_apply, Matrix.smul_apply, smul_eq_mul,
      dotProduct, mulVec, Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hσ_eq : σ = (star ψ.ofLp ⬝ᵥ (σ *ᵥ ψ.ofLp)) • P := by
    calc
      σ = P * σ := hPσ.symm
      _ = P * (σ * P) := by rw [hσP]
      _ = P * σ * P := by rw [Matrix.mul_assoc]
      _ = (star ψ.ofLp ⬝ᵥ (σ *ᵥ ψ.ofLp)) • P := hPσP
  have hcoeff : star ψ.ofLp ⬝ᵥ (σ *ᵥ ψ.ofLp) = 1 := by
    have htr := congrArg Matrix.trace hσ_eq
    rw [hσ_dens.trace_eq_one, Matrix.trace_smul, smul_eq_mul,
      rankOneProj_trace hψ, mul_one] at htr
    exact htr.symm
  have hP_eq_σ : P = σ := by rw [hσ_eq, hcoeff, one_smul]
  rw [hP_eq_σ, partialTraceRight_kronecker, partialTraceLeft_kronecker,
    (hA i₀).trace_eq_one, (hB i₀).trace_eq_one, one_smul, one_smul]

/-- The Bell state `|Φ⁺⟩ = (|00⟩ + |11⟩) / √2` (`main.tex:369`). -/
noncomputable def bellPhiPlus : EuclideanSpace ℂ (Bool × Bool) :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (ket (false, false) + ket (true, true))

/-- The Bell state `|Φ⁻⟩ = (|00⟩ - |11⟩) / √2` (`main.tex:370`). -/
noncomputable def bellPhiMinus : EuclideanSpace ℂ (Bool × Bool) :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (ket (false, false) - ket (true, true))

/-- The Bell state `|Ψ⁺⟩ = (|01⟩ + |10⟩) / √2` (`main.tex:371`). -/
noncomputable def bellPsiPlus : EuclideanSpace ℂ (Bool × Bool) :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (ket (false, true) + ket (true, false))

/-- The Bell state `|Ψ⁻⟩ = (|01⟩ - |10⟩) / √2` (`main.tex:372`). -/
noncomputable def bellPsiMinus : EuclideanSpace ℂ (Bool × Bool) :=
  ((Real.sqrt 2 : ℂ)⁻¹) • (ket (false, true) - ket (true, false))

/-- Coordinate formula for `|Φ⁺⟩`. -/
theorem bellPhiPlus_apply (b c : Bool) :
    bellPhiPlus.ofLp (b, c) = if b = c then ((Real.sqrt 2 : ℂ)⁻¹) else 0 := by
  cases b <;> cases c <;> simp [bellPhiPlus, ket_apply]

/-- Coordinate formula for `|Φ⁻⟩`. -/
theorem bellPhiMinus_apply (b c : Bool) :
    bellPhiMinus.ofLp (b, c) =
      if b = c then (if b then -((Real.sqrt 2 : ℂ)⁻¹) else ((Real.sqrt 2 : ℂ)⁻¹)) else 0 := by
  cases b <;> cases c <;> simp [bellPhiMinus, ket_apply]

/-- Coordinate formula for `|Ψ⁺⟩`. -/
theorem bellPsiPlus_apply (b c : Bool) :
    bellPsiPlus.ofLp (b, c) = if b ≠ c then ((Real.sqrt 2 : ℂ)⁻¹) else 0 := by
  cases b <;> cases c <;> simp [bellPsiPlus, ket_apply]

/-- Coordinate formula for `|Ψ⁻⟩`. -/
theorem bellPsiMinus_apply (b c : Bool) :
    bellPsiMinus.ofLp (b, c) =
      if b ≠ c then (if b then -((Real.sqrt 2 : ℂ)⁻¹) else ((Real.sqrt 2 : ℂ)⁻¹)) else 0 := by
  cases b <;> cases c <;> simp [bellPsiMinus, ket_apply]

/-- `|Φ⁺⟩` agrees with `Cslib.Quantum.bell`. -/
theorem bellPhiPlus_eq_bell : bellPhiPlus = Cslib.Quantum.bell := by
  ext p
  rcases p with ⟨b, c⟩
  cases b <;> cases c <;> simp [bellPhiPlus_apply, bell_apply]

/-- Norm of `|Φ⁺⟩` is `1`. -/
theorem norm_bellPhiPlus : ‖bellPhiPlus‖ = 1 := by
  rw [bellPhiPlus_eq_bell]
  exact norm_bell

private theorem norm_bell_aux (ψ : EuclideanSpace ℂ (Bool × Bool))
    (h : ∑ p : Bool × Bool, ‖ψ.ofLp p‖ ^ 2 = 1) : ‖ψ‖ = 1 := by
  have hsq : ‖ψ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    exact h
  nlinarith [norm_nonneg ψ]

/-- Norm of `|Φ⁻⟩` is `1`. -/
theorem norm_bellPhiMinus : ‖bellPhiMinus‖ = 1 := by
  apply norm_bell_aux
  simp [bellPhiMinus_apply, Fintype.sum_prod_type]
  norm_num

/-- Norm of `|Ψ⁺⟩` is `1`. -/
theorem norm_bellPsiPlus : ‖bellPsiPlus‖ = 1 := by
  apply norm_bell_aux
  simp [bellPsiPlus_apply, Fintype.sum_prod_type]
  norm_num

/-- Norm of `|Ψ⁻⟩` is `1`. -/
theorem norm_bellPsiMinus : ‖bellPsiMinus‖ = 1 := by
  apply norm_bell_aux
  simp [bellPsiMinus_apply, Fintype.sum_prod_type]
  norm_num

private theorem inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  rfl

private theorem star_inv_sqrt_two : star ((Real.sqrt 2 : ℂ)⁻¹) = ((Real.sqrt 2 : ℂ)⁻¹) := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]

/-- The Bell state `|Φ⁺⟩⟨Φ⁺|` is entangled (`main.tex:367-369`). -/
theorem isEntangled_pureState_bellPhiPlus : IsEntangled (pureState bellPhiPlus) := by
  refine ⟨isDensityMatrix_pureState norm_bellPhiPlus, fun hsep => ?_⟩
  have h := congrFun (congrFun
    (pureState_eq_kronecker_partialTrace_of_isSeparable norm_bellPhiPlus hsep)
    (false, false)) (false, false)
  simp only [kroneckerMap_apply, partialTraceRight_apply, partialTraceLeft_apply, pureState_apply,
    Fintype.sum_bool, bellPhiPlus_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
    star_inv_sqrt_two, inv_sqrt_two_mul_self] at h
  norm_num at h

/-- The Bell state `|Φ⁻⟩⟨Φ⁻|` is entangled (`main.tex:367-370`). -/
theorem isEntangled_pureState_bellPhiMinus : IsEntangled (pureState bellPhiMinus) := by
  refine ⟨isDensityMatrix_pureState norm_bellPhiMinus, fun hsep => ?_⟩
  have h := congrFun (congrFun
    (pureState_eq_kronecker_partialTrace_of_isSeparable norm_bellPhiMinus hsep)
    (false, false)) (false, false)
  simp only [kroneckerMap_apply, partialTraceRight_apply, partialTraceLeft_apply, pureState_apply,
    Fintype.sum_bool, bellPhiMinus_apply, ↓reduceIte, Bool.false_eq_true, Bool.true_eq_false,
    star_inv_sqrt_two, inv_sqrt_two_mul_self] at h
  norm_num at h

/-- The Bell state `|Ψ⁺⟩⟨Ψ⁺|` is entangled (`main.tex:367-371`). -/
theorem isEntangled_pureState_bellPsiPlus : IsEntangled (pureState bellPsiPlus) := by
  refine ⟨isDensityMatrix_pureState norm_bellPsiPlus, fun hsep => ?_⟩
  have h := congrFun (congrFun
    (pureState_eq_kronecker_partialTrace_of_isSeparable norm_bellPsiPlus hsep)
    (false, true)) (false, true)
  simp only [kroneckerMap_apply, partialTraceRight_apply, partialTraceLeft_apply, pureState_apply,
    Fintype.sum_bool, bellPsiPlus_apply, ne_eq, Bool.false_eq_true, not_false_eq_true,
    not_true_eq_false, ↓reduceIte, star_inv_sqrt_two, inv_sqrt_two_mul_self] at h
  norm_num at h

/-- The Bell state `|Ψ⁻⟩⟨Ψ⁻|` is entangled (`main.tex:367-372`). -/
theorem isEntangled_pureState_bellPsiMinus : IsEntangled (pureState bellPsiMinus) := by
  refine ⟨isDensityMatrix_pureState norm_bellPsiMinus, fun hsep => ?_⟩
  have h := congrFun (congrFun
    (pureState_eq_kronecker_partialTrace_of_isSeparable norm_bellPsiMinus hsep)
    (false, true)) (false, true)
  simp only [kroneckerMap_apply, partialTraceRight_apply, partialTraceLeft_apply, pureState_apply,
    Fintype.sum_bool, bellPsiMinus_apply, ne_eq, Bool.false_eq_true, not_false_eq_true,
    not_true_eq_false, ↓reduceIte, star_inv_sqrt_two, inv_sqrt_two_mul_self] at h
  norm_num at h

end Papers.arxiv_2103_08535
