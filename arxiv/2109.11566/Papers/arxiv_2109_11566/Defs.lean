module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Rabinovich, R. Sengupta, E. Campos, V.
   Akshay, J. Biamonte, "Progress towards analytically optimal angles in quantum approximate
   optimisation", arXiv:2109.11566 (v1), https://arxiv.org/abs/2109.11566, DOI:
   https://doi.org/10.3390/math10152601. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.QAOA
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Basic.Real.Basic

import PaperLib.LinearAlgebra.QuantumInformation.Basic
import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Core QAOA State-Preparation Definitions and Operator Exponential Bridges

This module defines the $n$-qubit QAOA state-preparation setup from Section 2 of
`arXiv:2109.11566v1` (`QAOA.tex`) directly on the canonical
`QuantumInformation.QubitSpace n` and `QuantumInformation.qaoaUnitary` carriers, and establishes
operator-exponential identities connecting `diagPhaseUnitary` and `qaoaMixerUnitary` to
`NormedSpace.exp`.

## Main declarations

- `Papers.arxiv_2109_11566.zeroBitstring`: the all-zeros bitstring $|0\rangle^{\otimes n}$.
- `Papers.arxiv_2109_11566.targetIndicator`, `targetProjector`, `targetPerpProjector`:
  the rank-one target projector $P = |t\rangle\langle t|$ and its orthogonal complement
  $P^\perp = \mathbb{1} - |t\rangle\langle t|$.
- `Papers.arxiv_2109_11566.plusState`: the equal superposition state
  $|+\rangle^{\otimes n} = 2^{-n/2} \sum_x |x\rangle$.
- `Papers.arxiv_2109_11566.qaoaOverlap`, `qaoaOverlapOne`: the depth-$p$ and depth-$1$ QAOA
  overlap functions $g_p^{(t)}(\gamma, \beta) = \langle t | \psi_p(\gamma, \beta)\rangle$.
- `Papers.arxiv_2109_11566.IsGlobalOpt`, `IsGlobalOptOne`, `IsRestrictedOptOne`,
  `IsUnrestrictedOptOne`: global, symmetry-reduced, and unrestricted optimality predicates.
- `Papers.arxiv_2109_11566.bitFlipTargetUnitary`: the involution $U_t = \prod_{j : t_j} X_j$.
- `Papers.arxiv_2109_11566.toContinuousLinearMap_diagPhaseUnitary`,
  `toContinuousLinearMap_pauliXRotOp`, `toContinuousLinearMap_qaoaMixerUnitary`: exact
  operator-exponential identities for $e^{-i\gamma H_f}$ and $e^{-i\beta H_x}$ via
  `NormedSpace.exp`.

## Source correspondence

- `QAOA.tex:L78-105` (`\label{description}`, Eqs. (2)--(5), `\eqref{ansatz}`, `\eqref{argmax}`,
  `\eqref{equival}`): `targetProjector`, `targetPerpProjector`, `plusState`, `qaoaOverlap`,
  `IsGlobalOpt`.
- `QAOA.tex:L106-131` (Remark 1 `\eqref{affine}` Eq. (6), Proposition 2 `\label{invar}` Eq. (7)):
  `IsRestrictedOptOne`, `bitFlipTargetUnitary`.
- `QAOA.tex:L215-216` (Eq. (18)): `inner_ket_zero_mixer_sub_exp_ket_zero`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators InnerProductSpace
open QuantumInformation

namespace Papers.arxiv_2109_11566

section BitstringsAndProjectors

variable {n : ℕ}

/-- The all-zeros bitstring $0^n : \mathrm{Fin}\,n \to \mathrm{Bool}$. -/
def zeroBitstring : Fin n → Bool := fun _ ↦ false

/-- Definitional expansion of `zeroBitstring`. -/
lemma zeroBitstring_def : (zeroBitstring : Fin n → Bool) = fun _ ↦ false := by rfl

/-- Coordinate evaluation of `zeroBitstring`. -/
@[simp, grind =]
lemma zeroBitstring_apply (i : Fin n) : (zeroBitstring : Fin n → Bool) i = false := by rfl

/-- Indicator function $1_{\{x = t\}}$ for a target bitstring
$t : \mathrm{Fin}\,n \to \mathrm{Bool}$. -/
def targetIndicator (t : Fin n → Bool) (x : Fin n → Bool) : ℝ :=
  if x = t then 1 else 0

/-- Definitional expansion of `targetIndicator`. -/
lemma targetIndicator_def (t : Fin n → Bool) :
    targetIndicator t = fun x ↦ if x = t then 1 else 0 := by rfl

/-- Pointwise evaluation of `targetIndicator`. -/
@[simp, grind =]
lemma targetIndicator_apply (t x : Fin n → Bool) :
    targetIndicator t x = if x = t then 1 else 0 := by rfl

/-- The target indicator evaluates to $1$ at $t$. -/
lemma targetIndicator_self (t : Fin n → Bool) : targetIndicator t t = 1 := by
  simp [targetIndicator_apply]

/-- The target indicator evaluates to $0$ away from $t$. -/
lemma targetIndicator_of_ne {t x : Fin n → Bool} (h : x ≠ t) : targetIndicator t x = 0 := by
  simp [targetIndicator_apply, h]

/-- The rank-one orthogonal projector $P = |t\rangle\langle t|$ on `QubitSpace n`. -/
def targetProjector (t : Fin n → Bool) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  diagBasisOp (targetIndicator t)

/-- Definitional expansion of `targetProjector`. -/
lemma targetProjector_def (t : Fin n → Bool) :
    targetProjector t = diagBasisOp (targetIndicator t) := by rfl

/-- Coordinate evaluation of `targetProjector t`. -/
@[simp, grind =]
lemma targetProjector_apply (t : Fin n → Bool) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (targetProjector t ψ).ofLp x = if x = t then ψ.ofLp x else 0 := by
  rw [targetProjector_def, diagBasisOp_apply, targetIndicator_apply]
  split_ifs <;> simp

/-- Action of `targetProjector t` as a ket-bra projection $\langle t | \psi\rangle |t\rangle$. -/
lemma targetProjector_eq_inner_smul_ket (t : Fin n → Bool) (ψ : QubitSpace n) :
    targetProjector t ψ = ⟪ket t, ψ⟫_ℂ • ket t := by
  ext x
  rw [targetProjector_apply, PiLp.smul_apply, smul_eq_mul, ket_apply, inner_ket_left]
  split_ifs with h
  · rw [h, mul_one]
  · rw [mul_zero]

/-- `targetProjector t` is symmetric (Hermitian). -/
lemma isSymmetric_targetProjector (t : Fin n → Bool) : (targetProjector t).IsSymmetric := by
  rw [targetProjector_def]
  exact isSymmetric_diagBasisOp _

/-- `targetProjector t` is idempotent: $P^2 = P$. -/
@[simp]
lemma targetProjector_comp_self (t : Fin n → Bool) :
    targetProjector t ∘ₗ targetProjector t = targetProjector t := by
  ext ψ x
  simp only [LinearMap.comp_apply, targetProjector_apply]
  split_ifs <;> simp

/-- Action of `targetProjector t` on a basis ket $|x\rangle$. -/
lemma targetProjector_ket (t x : Fin n → Bool) :
    targetProjector t (ket x) = if x = t then ket t else 0 := by
  ext y
  rw [targetProjector_apply, ket_apply]
  by_cases hxt : x = t
  · subst hxt; by_cases hyt : y = x <;> simp [hyt, ket_apply]
  · by_cases hyt : y = t <;> simp [hxt, hyt, ne_comm.mp hxt]

/-- `targetProjector t` fixes $|t\rangle$. -/
@[simp]
lemma targetProjector_ket_self (t : Fin n → Bool) : targetProjector t (ket t) = ket t := by
  simp [targetProjector_ket]

/-- The orthogonal complement projector $P^\perp = \mathbb{1} - |t\rangle\langle t|$. -/
def targetPerpProjector (t : Fin n → Bool) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  LinearMap.id - targetProjector t

/-- Definitional expansion of `targetPerpProjector`. -/
lemma targetPerpProjector_def (t : Fin n → Bool) :
    targetPerpProjector t = LinearMap.id - targetProjector t := by rfl

/-- Coordinate evaluation of `targetPerpProjector t`. -/
@[simp, grind =]
lemma targetPerpProjector_apply (t : Fin n → Bool) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (targetPerpProjector t ψ).ofLp x = if x = t then 0 else ψ.ofLp x := by
  rw [targetPerpProjector_def, LinearMap.sub_apply, LinearMap.id_apply, PiLp.sub_apply,
    targetProjector_apply]
  split_ifs <;> simp

end BitstringsAndProjectors

section PlusStateAndOverlap

variable {n : ℕ}

/-- The $n$-qubit equal superposition state $|+\rangle^{\otimes n} = 2^{-n/2}\sum_x |x\rangle$. -/
noncomputable def plusState (n : ℕ) : QubitSpace n :=
  WithLp.toLp 2 (fun _ : Fin n → Bool ↦ ((Real.sqrt (2 ^ n) : ℝ)⁻¹ : ℂ))

/-- Definitional expansion of `plusState n`. -/
lemma plusState_def (n : ℕ) :
    plusState n = WithLp.toLp 2 (fun _ : Fin n → Bool ↦ ((Real.sqrt (2 ^ n) : ℝ)⁻¹ : ℂ)) := by
  rfl

/-- Coordinate evaluation of `plusState n`. -/
@[simp, grind =]
lemma plusState_apply (n : ℕ) (x : Fin n → Bool) :
    (plusState n).ofLp x = ((Real.sqrt (2 ^ n) : ℝ)⁻¹ : ℂ) := by
  rfl

/-- Expansion of `plusState n` as a uniform sum over computational basis kets. -/
lemma plusState_eq_smul_sum_ket (n : ℕ) :
    plusState n = ((Real.sqrt (2 ^ n) : ℝ)⁻¹ : ℂ) • ∑ x : Fin n → Bool, ket x := by
  ext y
  have hsum : (∑ x : Fin n → Bool, ket x).ofLp y = ∑ x : Fin n → Bool, (ket x).ofLp y := by
    simp
  rw [plusState_apply, PiLp.smul_apply, smul_eq_mul, hsum]
  simp [ket_apply]

/-- The equal superposition state $|+\rangle^{\otimes n}$ is normalized:
$\|{|+\rangle^{\otimes n}}\| = 1$. -/
lemma isNormalizedState_plusState (n : ℕ) : IsNormalizedState (plusState n) := by
  rw [isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ)]
  simp only [PiLp.inner_apply, plusState_apply, RCLike.inner_apply, map_inv₀, Complex.conj_ofReal]
  have h2 : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  have hsq : (Real.sqrt ((2 ^ n : ℕ) : ℝ)) ^ 2 = ((2 ^ n : ℕ) : ℝ) := Real.sq_sqrt h2.le
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hcalc : (((Real.sqrt (2 ^ n) : ℝ)⁻¹ : ℂ) * ((Real.sqrt (2 ^ n) : ℝ)⁻¹ : ℂ)) =
      ((((2 ^ n : ℕ) : ℝ)⁻¹) : ℂ) := by
    norm_cast
    rw [← mul_inv, ← sq, hsq]
  rw [nsmul_eq_mul, hcalc]
  norm_cast
  exact mul_inv_cancel₀ h2.ne'

/-- Inner product of a computational basis ket with `plusState n`:
$\langle x | {+}\rangle^{\otimes n} = 2^{-n/2}$. -/
@[simp]
lemma inner_ket_plusState (x : Fin n → Bool) :
    ⟪ket x, plusState n⟫_ℂ = ((Real.sqrt (2 ^ n) : ℝ)⁻¹ : ℂ) := by
  rw [inner_ket_left, plusState_apply]

/-- Inner product of `plusState n` with a computational basis ket:
$\langle {+}^{\otimes n} | x\rangle = 2^{-n/2}$. -/
@[simp]
lemma inner_plusState_ket (x : Fin n → Bool) :
    ⟪plusState n, ket x⟫_ℂ = ((Real.sqrt (2 ^ n) : ℝ)⁻¹ : ℂ) := by
  rw [inner_ket_right, plusState_apply]
  simp

/-- The equal superposition state is an eigenvector of `pauliXOp i` with eigenvalue $+1$. -/
@[simp]
lemma pauliXOp_plusState (i : Fin n) : pauliXOp i (plusState n) = plusState n := by
  ext x
  simp

/-- The equal superposition state is an eigenvector of the mixer Hamiltonian $H_x$ with eigenvalue
$n$: $H_x |+\rangle^{\otimes n} = n |+\rangle^{\otimes n}$. -/
lemma qaoaMixerHamiltonian_plusState (n : ℕ) :
    qaoaMixerHamiltonian (plusState n) = (n : ℂ) • plusState n := by
  ext x
  have hsum : (∑ i : Fin n, pauliXOp i (plusState n)).ofLp x =
      ∑ i : Fin n, (pauliXOp i (plusState n)).ofLp x := by
    simp
  rw [qaoaMixerHamiltonian_apply, hsum]
  simp

/-- The single-qubit Pauli-$X$ rotation fixes `plusState n` up to phase $e^{-i\beta}$. -/
lemma pauliXRotOp_plusState (β : ℝ) (i : Fin n) :
    pauliXRotOp β i (plusState n) = Complex.exp (-Complex.I * β) • plusState n := by
  ext x
  simp only [pauliXRotOp_apply, plusState_apply, PiLp.smul_apply, smul_eq_mul]
  rw [show (-Complex.I * (β : ℂ)) = ((-β : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  ring

/-- The mixer unitary acts on `plusState n` by scalar phase $e^{-in\beta}$:
$U_M(\beta)|+\rangle^{\otimes n} = e^{-in\beta}|+\rangle^{\otimes n}$. -/
lemma qaoaMixerUnitary_plusState (n : ℕ) (β : ℝ) :
    qaoaMixerUnitary β (plusState n) = Complex.exp (-Complex.I * n * β) • plusState n := by
  suffices h : ∀ l : List (Fin n),
      (l.map (fun i ↦ pauliXRotOp β i)).foldr LinearMap.comp LinearMap.id (plusState n) =
        Complex.exp (-Complex.I * (l.length : ℂ) * β) • plusState n by
    simpa [qaoaMixerUnitary_def, List.length_finRange] using h (List.finRange n)
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, LinearMap.comp_apply, ih, map_smul,
      pauliXRotOp_plusState, smul_smul, List.length_cons, Nat.cast_add, Nat.cast_one]
    congr 1
    rw [← Complex.exp_add]
    congr 1
    ring

/-- The depth-$p$ QAOA state prepared for target $t$:
$|\psi_p(\gamma, \beta)\rangle =
\prod_{k=1}^p [U_M(\beta_k) V_t(\gamma_k)] |+\rangle^{\otimes n}$. -/
noncomputable def qaoaTargetState (t : Fin n → Bool) {p : ℕ} (γ β : Fin p → ℝ) : QubitSpace n :=
  qaoaState (targetIndicator t) γ β (plusState n)

/-- Definitional expansion of `qaoaTargetState`. -/
lemma qaoaTargetState_def (t : Fin n → Bool) {p : ℕ} (γ β : Fin p → ℝ) :
    qaoaTargetState t γ β = qaoaState (targetIndicator t) γ β (plusState n) := by
  rfl

/-- Every QAOA target state is normalized. -/
lemma isNormalizedState_qaoaTargetState (t : Fin n → Bool) {p : ℕ} (γ β : Fin p → ℝ) :
    IsNormalizedState (qaoaTargetState t γ β) := by
  rw [qaoaTargetState_def]
  exact (isNormalizedState_plusState n).qaoaState (targetIndicator t) γ β

/-- The depth-$p$ QAOA target overlap $g_p^{(t)}(\gamma, \beta) = \langle t | \psi_p(\gamma, \beta)
\rangle$. -/
noncomputable def qaoaOverlap (t : Fin n → Bool) {p : ℕ} (γ β : Fin p → ℝ) : ℂ :=
  ⟪ket t, qaoaTargetState t γ β⟫_ℂ

/-- Definitional expansion of `qaoaOverlap`. -/
lemma qaoaOverlap_def (t : Fin n → Bool) {p : ℕ} (γ β : Fin p → ℝ) :
    qaoaOverlap t γ β = ⟪ket t, qaoaTargetState t γ β⟫_ℂ := by
  rfl

/-- Coordinate evaluation of `qaoaOverlap`. -/
@[simp, grind =]
lemma qaoaOverlap_apply (t : Fin n → Bool) {p : ℕ} (γ β : Fin p → ℝ) :
    qaoaOverlap t γ β = (qaoaTargetState t γ β).ofLp t := by
  rw [qaoaOverlap_def, inner_ket_left]

/-- Depth-$0$ QAOA overlap equals $2^{-n/2}$. -/
lemma qaoaOverlap_zero (t : Fin n → Bool) (γ β : Fin 0 → ℝ) :
    qaoaOverlap t γ β = ((Real.sqrt (2 ^ n) : ℝ)⁻¹ : ℂ) := by
  rw [qaoaOverlap_def, qaoaTargetState_def, qaoaState_def, qaoaUnitary_zero, LinearMap.id_apply,
    inner_ket_plusState]

/-- The single-layer ($p = 1$) QAOA overlap $g_1^{(t)}(\gamma, \beta)$. -/
noncomputable def qaoaOverlapOne (t : Fin n → Bool) (γ β : ℝ) : ℂ :=
  qaoaOverlap t ![γ] ![β]

/-- Definitional expansion of `qaoaOverlapOne`. -/
lemma qaoaOverlapOne_def (t : Fin n → Bool) (γ β : ℝ) :
    qaoaOverlapOne t γ β = qaoaOverlap t ![γ] ![β] := by
  rfl

/-- Direct operator expression for `qaoaOverlapOne`:
$g_1^{(t)}(\gamma, \beta) = \langle t | U_M(\beta) V_t(\gamma) |+\rangle^{\otimes n}$. -/
lemma qaoaOverlapOne_eq_inner (t : Fin n → Bool) (γ β : ℝ) :
    qaoaOverlapOne t γ β =
      ⟪ket t, qaoaMixerUnitary β (diagPhaseUnitary γ (targetIndicator t) (plusState n))⟫_ℂ := by
  rw [qaoaOverlapOne_def, qaoaOverlap_def, qaoaTargetState_def, qaoaState_def, qaoaUnitary_succ,
    qaoaUnitary_zero, LinearMap.comp_id, qaoaLayer_apply]
  rfl

/-- At zero angles $(\gamma, \beta) = (0, 0)$, the single-layer overlap equals $2^{-n/2}$. -/
@[simp]
lemma qaoaOverlapOne_zero (t : Fin n → Bool) :
    qaoaOverlapOne t 0 0 = ((Real.sqrt (2 ^ n) : ℝ)⁻¹ : ℂ) := by
  simp [qaoaOverlapOne_eq_inner]

/-- Global optimality of depth-$p$ QAOA parameters $(\gamma, \beta)$ in $[0, 2\pi)^p \times
[0, \pi)^p$ for target $t$. -/
def IsGlobalOpt (t : Fin n → Bool) {p : ℕ} (γ β : Fin p → ℝ) : Prop :=
  (∀ k, γ k ∈ Set.Ico 0 (2 * Real.pi)) ∧
  (∀ k, β k ∈ Set.Ico 0 Real.pi) ∧
  ∀ γ' β' : Fin p → ℝ,
    (∀ k, γ' k ∈ Set.Ico 0 (2 * Real.pi)) →
    (∀ k, β' k ∈ Set.Ico 0 Real.pi) →
    ‖qaoaOverlap t γ' β'‖ ≤ ‖qaoaOverlap t γ β‖

/-- Unfolding lemma for `IsGlobalOpt`. -/
@[simp]
lemma isGlobalOpt_iff (t : Fin n → Bool) {p : ℕ} (γ β : Fin p → ℝ) :
    IsGlobalOpt t γ β ↔
      (∀ k, γ k ∈ Set.Ico 0 (2 * Real.pi)) ∧
      (∀ k, β k ∈ Set.Ico 0 Real.pi) ∧
      ∀ γ' β' : Fin p → ℝ,
        (∀ k, γ' k ∈ Set.Ico 0 (2 * Real.pi)) →
        (∀ k, β' k ∈ Set.Ico 0 Real.pi) →
        ‖qaoaOverlap t γ' β'‖ ≤ ‖qaoaOverlap t γ β‖ :=
  Iff.rfl

/-- Global optimality of single-layer QAOA parameters $(\gamma, \beta)$ in
$[0, 2\pi) \times [0, \pi)$. -/
def IsGlobalOptOne (t : Fin n → Bool) (γ β : ℝ) : Prop :=
  γ ∈ Set.Ico 0 (2 * Real.pi) ∧
  β ∈ Set.Ico 0 Real.pi ∧
  ∀ γ' ∈ Set.Ico 0 (2 * Real.pi), ∀ β' ∈ Set.Ico 0 Real.pi,
    ‖qaoaOverlapOne t γ' β'‖ ≤ ‖qaoaOverlapOne t γ β‖

/-- Unfolding lemma for `IsGlobalOptOne`. -/
@[simp]
lemma isGlobalOptOne_iff (t : Fin n → Bool) (γ β : ℝ) :
    IsGlobalOptOne t γ β ↔
      γ ∈ Set.Ico 0 (2 * Real.pi) ∧
      β ∈ Set.Ico 0 Real.pi ∧
      ∀ γ' ∈ Set.Ico 0 (2 * Real.pi), ∀ β' ∈ Set.Ico 0 Real.pi,
        ‖qaoaOverlapOne t γ' β'‖ ≤ ‖qaoaOverlapOne t γ β‖ :=
  Iff.rfl

/-- Symmetry-reduced optimality of single-layer QAOA parameters $(\gamma, \beta)$ in
$[0, \pi) \times [0, \pi)$. -/
def IsRestrictedOptOne (t : Fin n → Bool) (γ β : ℝ) : Prop :=
  γ ∈ Set.Ico 0 Real.pi ∧
  β ∈ Set.Ico 0 Real.pi ∧
  ∀ γ' ∈ Set.Ico 0 Real.pi, ∀ β' ∈ Set.Ico 0 Real.pi,
    ‖qaoaOverlapOne t γ' β'‖ ≤ ‖qaoaOverlapOne t γ β‖

/-- Unfolding lemma for `IsRestrictedOptOne`. -/
@[simp]
lemma isRestrictedOptOne_iff (t : Fin n → Bool) (γ β : ℝ) :
    IsRestrictedOptOne t γ β ↔
      γ ∈ Set.Ico 0 Real.pi ∧
      β ∈ Set.Ico 0 Real.pi ∧
      ∀ γ' ∈ Set.Ico 0 Real.pi, ∀ β' ∈ Set.Ico 0 Real.pi,
        ‖qaoaOverlapOne t γ' β'‖ ≤ ‖qaoaOverlapOne t γ β‖ :=
  Iff.rfl

/-- Unrestricted global optimality of single-layer QAOA parameters
$(\gamma, \beta) \in \mathbb{R}^2$. -/
def IsUnrestrictedOptOne (t : Fin n → Bool) (γ β : ℝ) : Prop :=
  ∀ γ' β' : ℝ, ‖qaoaOverlapOne t γ' β'‖ ≤ ‖qaoaOverlapOne t γ β‖

/-- Unfolding lemma for `IsUnrestrictedOptOne`. -/
@[simp]
lemma isUnrestrictedOptOne_iff (t : Fin n → Bool) (γ β : ℝ) :
    IsUnrestrictedOptOne t γ β ↔
      ∀ γ' β' : ℝ, ‖qaoaOverlapOne t γ' β'‖ ≤ ‖qaoaOverlapOne t γ β‖ :=
  Iff.rfl

end PlusStateAndOverlap

section OperatorActionLemmas

variable {n : ℕ}

/-- Single-qubit bit-flip operator $U_t = \prod_{j : t_j = \mathrm{true}} X_j$ mapping
$|0\rangle^{\otimes n}$ to $|t\rangle$. -/
def bitFlipTargetUnitary (t : Fin n → Bool) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x : Fin n → Bool ↦ ψ.ofLp (fun i ↦ xor (x i) (t i)))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional expansion of `bitFlipTargetUnitary t`. -/
lemma bitFlipTargetUnitary_def (t : Fin n → Bool) (ψ : QubitSpace n) :
    bitFlipTargetUnitary t ψ =
      WithLp.toLp 2 (fun x : Fin n → Bool ↦ ψ.ofLp (fun i ↦ xor (x i) (t i))) := by
  rfl

/-- Coordinate evaluation of `bitFlipTargetUnitary t`. -/
@[simp, grind =]
lemma bitFlipTargetUnitary_apply (t : Fin n → Bool) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (bitFlipTargetUnitary t ψ).ofLp x = ψ.ofLp (fun i ↦ xor (x i) (t i)) := by
  rfl

/-- Explicit matrix formula for the target phase unitary:
$e^{-i\gamma P_t} = \mathbb{1} + (e^{-i\gamma} - 1) P_t$. -/
lemma diagPhaseUnitary_targetIndicator_eq (γ : ℝ) (t : Fin n → Bool) :
    diagPhaseUnitary γ (targetIndicator t) =
      LinearMap.id + (Complex.exp (-Complex.I * γ) - 1) • targetProjector t := by
  ext ψ x
  rw [diagPhaseUnitary_apply, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, targetProjector_apply, targetIndicator_apply]
  split_ifs with hx
  · simp [mul_one]; ring
  · simp

private lemma foldr_pauliXRotOp_eq_zero_of_ne (β : ℝ) :
    ∀ (l : List (Fin n)) (x y : Fin n → Bool),
      (∃ i, i ∉ l ∧ x i ≠ y i) →
      ((l.map (fun i ↦ pauliXRotOp β i)).foldr LinearMap.comp LinearMap.id (ket y)).ofLp x = 0 := by
  intro l
  induction l with
  | nil =>
    intro x y ⟨i, _, hi⟩
    have hxy : x ≠ y := fun h ↦ hi (congrFun h i)
    simp [ket_apply, hxy]
  | cons a l ih =>
    intro x y ⟨i, hi_not, hi_ne⟩
    simp only [List.mem_cons, not_or] at hi_not
    obtain ⟨hia, hil⟩ := hi_not
    simp only [List.map_cons, List.foldr_cons, LinearMap.comp_apply, pauliXRotOp_apply]
    have h1 := ih x y ⟨i, hil, hi_ne⟩
    have h2 := ih (bitFlip a x) y ⟨i, hil, by simpa [bitFlip_ne x hia] using hi_ne⟩
    rw [h1, h2]
    ring

/-- Explicit inner product of computational basis kets across a list of `pauliXRotOp` factors. -/
private lemma foldr_pauliXRotOp_ket (β : ℝ) :
    ∀ (l : List (Fin n)), l.Nodup → ∀ (x y : Fin n → Bool),
      (∀ i, i ∉ l → x i = y i) →
      ⟪ket x, (l.map (fun i ↦ pauliXRotOp β i)).foldr LinearMap.comp LinearMap.id (ket y)⟫_ℂ =
        ∏ i ∈ l.toFinset,
          if x i = y i then Complex.cos β else -Complex.I * Complex.sin β := by
  intro l
  induction l with
  | nil =>
    intro _ x y hdiff
    have hxy : x = y := funext fun i ↦ hdiff i (by simp)
    subst hxy
    simp
  | cons a l ih =>
    intro hl x y hdiff
    rw [List.nodup_cons] at hl
    obtain ⟨ha_not, hl_nodup⟩ := hl
    rw [List.toFinset_cons, Finset.prod_insert (by simpa using ha_not)]
    simp only [List.map_cons, List.foldr_cons, LinearMap.comp_apply, inner_ket_left,
      pauliXRotOp_apply]
    by_cases hxa : x a = y a
    · have hzero : ((l.map (fun i ↦ pauliXRotOp β i)).foldr LinearMap.comp LinearMap.id
          (ket y)).ofLp (bitFlip a x) = 0 := by
        refine foldr_pauliXRotOp_eq_zero_of_ne β l (bitFlip a x) y ⟨a, ha_not, ?_⟩
        simp [bitFlip_same, hxa]
      have hdiff_l : ∀ i, i ∉ l → x i = y i := by
        intro i hi
        by_cases hia : i = a
        · exact hia ▸ hxa
        · exact hdiff i (by simp [hia, hi])
      have hrec := ih hl_nodup x y hdiff_l
      rw [inner_ket_left] at hrec
      rw [hzero, mul_zero, sub_zero, hrec, ite_eq_left_iff.mpr (fun h ↦ absurd hxa h)]
    · have hzero : ((l.map (fun i ↦ pauliXRotOp β i)).foldr LinearMap.comp LinearMap.id
          (ket y)).ofLp x = 0 :=
        foldr_pauliXRotOp_eq_zero_of_ne β l x y ⟨a, ha_not, hxa⟩
      have hflip_a : bitFlip a x a = y a := by
        cases hxa_val : x a <;> cases hya_val : y a <;> simp_all [bitFlip_same]
      have hdiff_l : ∀ i, i ∉ l → bitFlip a x i = y i := by
        intro i hi
        by_cases hia : i = a
        · exact hia ▸ hflip_a
        · rw [bitFlip_ne x hia]
          exact hdiff i (by simp [hia, hi])
      have hrec := ih hl_nodup (bitFlip a x) y hdiff_l
      rw [inner_ket_left] at hrec
      have hprod : (∏ i ∈ l.toFinset,
            if bitFlip a x i = y i then Complex.cos β else -Complex.I * Complex.sin β) =
          ∏ i ∈ l.toFinset,
            if x i = y i then Complex.cos β else -Complex.I * Complex.sin β := by
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hia : i ≠ a := fun h ↦ ha_not (h ▸ List.mem_toFinset.mp hi)
        rw [bitFlip_ne x hia]
      rw [hzero, mul_zero, zero_sub, hrec, hprod, ite_eq_right_iff.mpr (fun h ↦ absurd h hxa)]
      ring

/-- Exact transition amplitude $\langle x | U_M(\beta) | y \rangle$ in the computational basis:
$\prod_{i=0}^{n-1} (\cos\beta \text{ if } x_i = y_i \text{ else } -i\sin\beta)$. -/
theorem inner_ket_qaoaMixerUnitary_ket (β : ℝ) (x y : Fin n → Bool) :
    ⟪ket x, qaoaMixerUnitary β (ket y)⟫_ℂ =
      ∏ i : Fin n, if x i = y i then Complex.cos β else -Complex.I * Complex.sin β := by
  have h := foldr_pauliXRotOp_ket β (List.finRange n) (List.nodup_finRange n) x y
    (fun i hi ↦ absurd (List.mem_finRange i) hi)
  rw [qaoaMixerUnitary_def]
  have hfin : (List.finRange n).toFinset = Finset.univ := by
    ext i; simp
  simpa [hfin] using h

/-- Diagonal transition amplitude $\langle x | U_M(\beta) | x \rangle = \cos^n \beta$. -/
@[scoped simp]
theorem inner_ket_qaoaMixerUnitary_self (β : ℝ) (x : Fin n → Bool) :
    ⟪ket x, qaoaMixerUnitary β (ket x)⟫_ℂ = (Complex.cos β) ^ n := by
  simp [inner_ket_qaoaMixerUnitary_ket]

/-- Off-diagonal single-bit-flip transition amplitude
$\langle \tau_j(x) | U_M(\beta) | x \rangle = -i\sin\beta \cos^{n-1}\beta$. -/
theorem inner_bitFlip_qaoaMixerUnitary_ket (β : ℝ) (j : Fin n) (x : Fin n → Bool) :
    ⟪ket (bitFlip j x), qaoaMixerUnitary β (ket x)⟫_ℂ =
      -Complex.I * Complex.sin β * (Complex.cos β) ^ (n - 1) := by
  rw [inner_ket_qaoaMixerUnitary_ket]
  have hj : (if bitFlip j x j = x j then Complex.cos (β : ℂ)
      else -Complex.I * Complex.sin β) = -Complex.I * Complex.sin β := by
    have hne : bitFlip j x j ≠ x j := by simp [bitFlip_same]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  have hrest : ∀ i ∈ Finset.univ.erase j,
      (if bitFlip j x i = x i then Complex.cos (β : ℂ) else -Complex.I * Complex.sin β) =
        Complex.cos β := by
    intro i hi
    have hij : i ≠ j := Finset.ne_of_mem_erase hi
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd (bitFlip_ne x hij) h)]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), hj,
    Finset.prod_congr rfl hrest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j),
    Finset.card_fin]

/-- Matrix element $\langle 0^n | (H_x - n) e^{i\beta H_x} | 0^n \rangle =
-n \cos^{n-1}\beta e^{-i\beta}$ for $n \ge 1$. -/
theorem inner_ket_zero_mixer_sub_exp_ket_zero (hn : 1 ≤ n) (β : ℝ) :
    ⟪ket (zeroBitstring (n := n)),
        (qaoaMixerHamiltonian (n := n) -
            (n : ℂ) • (LinearMap.id : QubitSpace n →ₗ[ℂ] QubitSpace n))
          (qaoaMixerUnitary (-β) (ket zeroBitstring))⟫_ℂ =
      -(n : ℂ) * (Complex.cos β) ^ (n - 1) * Complex.exp (-Complex.I * β) := by
  rw [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_right,
    inner_smul_right, inner_ket_qaoaMixerUnitary_self, Complex.ofReal_neg, Complex.cos_neg]
  rw [qaoaMixerHamiltonian_apply, inner_sum]
  have hterm : ∀ j : Fin n,
      ⟪ket (zeroBitstring (n := n)),
          pauliXOp j (qaoaMixerUnitary (-β) (ket zeroBitstring))⟫_ℂ =
        Complex.I * Complex.sin β * (Complex.cos β) ^ (n - 1) := by
    intro j
    rw [← (isSymmetric_pauliXOp j) (ket zeroBitstring), pauliXOp_ket]
    simpa [Complex.ofReal_neg, Complex.sin_neg, Complex.cos_neg] using
      inner_bitFlip_qaoaMixerUnitary_ket (-β) j zeroBitstring
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hpow : (Complex.cos (β : ℂ)) ^ n =
      Complex.cos (β : ℂ) * (Complex.cos (β : ℂ)) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  rw [hpow, show (-Complex.I * (β : ℂ)) = ((-β : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  ring

/-- `bitFlipTargetUnitary t` is an involution: $U_t \circ U_t = \mathrm{id}$. -/
@[simp]
lemma bitFlipTargetUnitary_comp_self (t : Fin n → Bool) :
    bitFlipTargetUnitary t ∘ₗ bitFlipTargetUnitary t = LinearMap.id := by
  ext ψ x
  simp [bitFlipTargetUnitary_apply]

/-- `bitFlipTargetUnitary t` is Hermitian (self-adjoint). -/
lemma isSymmetric_bitFlipTargetUnitary (t : Fin n → Bool) :
    (bitFlipTargetUnitary t).IsSymmetric := by
  intro ψ φ
  simp only [PiLp.inner_apply, bitFlipTargetUnitary_apply]
  let e : Equiv.Perm (Fin n → Bool) :=
    Function.Involutive.toPerm (f := fun x i ↦ xor (x i) (t i))
      (fun x ↦ funext fun i ↦ by dsimp; rw [Bool.xor_assoc]; simp)
  refine Fintype.sum_equiv e _ _ fun x ↦ ?_
  have hee : (fun i ↦ xor ((e x) i) (t i)) = x := by
    ext i
    change xor (xor (x i) (t i)) (t i) = x i
    rw [Bool.xor_assoc]
    simp
  simp only [RCLike.inner_apply, hee]
  rfl

/-- `bitFlipTargetUnitary t` maps $|0^n\rangle$ to $|t\rangle$. -/
@[simp]
lemma bitFlipTargetUnitary_ket_zero (t : Fin n → Bool) :
    bitFlipTargetUnitary t (ket zeroBitstring) = ket t := by
  ext x
  simp only [bitFlipTargetUnitary_apply, ket_apply]
  have hiff : ((fun i ↦ xor (x i) (t i)) = zeroBitstring) ↔ x = t := by
    constructor
    · intro h
      ext i
      have hi := congrFun h i
      simpa [zeroBitstring_apply] using hi
    · intro h
      subst h
      ext i
      simp
  by_cases hxt : x = t
  · simp [hxt, zeroBitstring_def]
  · have hne : (fun i ↦ xor (x i) (t i)) ≠ zeroBitstring := fun h ↦ hxt (hiff.mp h)
    simp [hxt, hne]

/-- `bitFlipTargetUnitary t` fixes `plusState n`. -/
@[simp]
lemma bitFlipTargetUnitary_plusState (t : Fin n → Bool) :
    bitFlipTargetUnitary t (plusState n) = plusState n := by
  ext x
  simp

/-- `bitFlipTargetUnitary t` commutes with `pauliXOp j`. -/
lemma bitFlipTargetUnitary_comm_pauliXOp (t : Fin n → Bool) (j : Fin n) :
    bitFlipTargetUnitary t ∘ₗ pauliXOp j = pauliXOp j ∘ₗ bitFlipTargetUnitary t := by
  ext ψ x
  simp only [LinearMap.comp_apply, bitFlipTargetUnitary_apply, pauliXOp_apply]
  refine congrArg ψ.ofLp (funext fun i ↦ ?_)
  by_cases hij : i = j
  · subst hij
    simp [bitFlip_same]
  · simp [bitFlip_ne _ hij]

/-- `bitFlipTargetUnitary t` commutes with `pauliXRotOp β j`. -/
lemma bitFlipTargetUnitary_comm_pauliXRotOp (t : Fin n → Bool) (β : ℝ) (j : Fin n) :
    bitFlipTargetUnitary t ∘ₗ pauliXRotOp β j = pauliXRotOp β j ∘ₗ bitFlipTargetUnitary t := by
  rw [pauliXRotOp_def]
  ext ψ x
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    map_sub, map_smul]
  have hcomm := LinearMap.congr_fun (bitFlipTargetUnitary_comm_pauliXOp t j) ψ
  simp only [LinearMap.comp_apply] at hcomm
  rw [hcomm]

/-- `bitFlipTargetUnitary t` commutes with `qaoaMixerUnitary β`. -/
lemma bitFlipTargetUnitary_comm_qaoaMixerUnitary (t : Fin n → Bool) (β : ℝ) :
    bitFlipTargetUnitary t ∘ₗ qaoaMixerUnitary β =
      qaoaMixerUnitary β ∘ₗ bitFlipTargetUnitary t := by
  rw [qaoaMixerUnitary_def]
  suffices h : ∀ l : List (Fin n),
      bitFlipTargetUnitary t ∘ₗ
          (l.map (fun i ↦ pauliXRotOp β i)).foldr LinearMap.comp LinearMap.id =
        (l.map (fun i ↦ pauliXRotOp β i)).foldr LinearMap.comp LinearMap.id ∘ₗ
          bitFlipTargetUnitary t from h (List.finRange n)
  intro l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    calc bitFlipTargetUnitary t ∘ₗ (pauliXRotOp β a ∘ₗ _)
        = (bitFlipTargetUnitary t ∘ₗ pauliXRotOp β a) ∘ₗ _ := (LinearMap.comp_assoc _ _ _).symm
      _ = (pauliXRotOp β a ∘ₗ bitFlipTargetUnitary t) ∘ₗ _ := by
          rw [bitFlipTargetUnitary_comm_pauliXRotOp]
      _ = pauliXRotOp β a ∘ₗ (bitFlipTargetUnitary t ∘ₗ _) := LinearMap.comp_assoc _ _ _
      _ = pauliXRotOp β a ∘ₗ (_ ∘ₗ bitFlipTargetUnitary t) := by rw [ih]
      _ = (pauliXRotOp β a ∘ₗ _) ∘ₗ bitFlipTargetUnitary t := (LinearMap.comp_assoc _ _ _).symm

/-- Conjugation by `bitFlipTargetUnitary t` transforms the $|0^n\rangle\langle 0^n|$ phase unitary
into the $|t\rangle\langle t|$ phase unitary. -/
lemma bitFlipTargetUnitary_conj_diagPhaseUnitary (t : Fin n → Bool) (γ : ℝ) :
    bitFlipTargetUnitary t ∘ₗ diagPhaseUnitary γ (targetIndicator zeroBitstring) ∘ₗ
        bitFlipTargetUnitary t =
      diagPhaseUnitary γ (targetIndicator t) := by
  ext ψ x
  simp only [LinearMap.comp_apply, bitFlipTargetUnitary_apply, diagPhaseUnitary_apply,
    targetIndicator_apply]
  have hiff : ((fun i ↦ xor (x i) (t i)) = zeroBitstring) ↔ x = t := by
    constructor
    · intro h
      ext i
      have hi := congrFun h i
      simpa [zeroBitstring_apply] using hi
    · intro h
      subst h
      ext i
      simp
  have hxx : (fun i ↦ xor (xor (x i) (t i)) (t i)) = x := by
    ext i; rw [Bool.xor_assoc]; simp
  rw [hxx]
  by_cases hxt : x = t
  · simp [hxt, zeroBitstring_def]
  · have hne : (fun i ↦ xor (x i) (t i)) ≠ zeroBitstring := fun h ↦ hxt (hiff.mp h)
    simp [hxt, hne]

end OperatorActionLemmas

section ExponentialBridge

variable {n : ℕ}

private lemma toContinuousLinearMap_comp {A B : QubitSpace n →ₗ[ℂ] QubitSpace n} :
    (A ∘ₗ B).toContinuousLinearMap = A.toContinuousLinearMap * B.toContinuousLinearMap := rfl

private lemma toContinuousLinearMap_id :
    (LinearMap.id : QubitSpace n →ₗ[ℂ] QubitSpace n).toContinuousLinearMap = 1 := rfl

private lemma exp_eq_of_hasDerivAt {A : QubitSpace n →L[ℂ] QubitSpace n}
    {U : ℝ → QubitSpace n →L[ℂ] QubitSpace n}
    (hU0 : U 0 = 1)
    (hU_deriv : ∀ t : ℝ, HasDerivAt U (A * U t) t) (t : ℝ) :
    U t = NormedSpace.exp ((t : ℂ) • A) := by
  let +nondep : NormedAlgebra ℚ (QubitSpace n →L[ℂ] QubitSpace n) := .restrictScalars ℚ ℂ _
  let g : ℝ → QubitSpace n →L[ℂ] QubitSpace n := fun s ↦ NormedSpace.exp ((-(s : ℂ)) • A) * U s
  have hg : ∀ s : ℝ, HasDerivAt g 0 s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-(s : ℂ)) • A))
        (NormedSpace.exp ((-(s : ℂ)) • A) * (-A)) s := by
      have hexp : HasDerivAt (fun z : ℂ ↦ NormedSpace.exp (z • A))
          (NormedSpace.exp ((-(s : ℂ)) • A) * A) (-(s : ℂ)) :=
        hasDerivAt_exp_smul_const (𝕂 := ℂ) A (-(s : ℂ))
      have hneg : HasDerivAt (fun r : ℝ ↦ -(r : ℂ)) (-1 : ℂ) s :=
        (hasDerivAt_id s).ofReal_comp.neg.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun _ ↦ rfl)
      exact (hexp.scomp s hneg).congr_deriv (by rw [neg_one_smul, ← mul_neg])
    have hmul := h1.mul (hU_deriv s)
    refine hmul.congr_deriv ?_
    simp [mul_assoc]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hg s).differentiableAt)
    (fun s ↦ (hg s).deriv) t 0
  simp only [g, Complex.ofReal_zero, neg_zero, zero_smul, NormedSpace.exp_zero, one_mul,
    hU0] at hconst
  have hinv : NormedSpace.exp ((t : ℂ) • A) * NormedSpace.exp ((-(t : ℂ)) • A) = 1 := by
    rw [← NormedSpace.exp_add_of_commute
      (Commute.smul_right (Commute.smul_left (Commute.refl A) _) _), ← add_smul]
    simp
  calc U t = (NormedSpace.exp ((t : ℂ) • A) * NormedSpace.exp ((-(t : ℂ)) • A)) * U t := by
        rw [hinv, one_mul]
    _ = NormedSpace.exp ((t : ℂ) • A) * (NormedSpace.exp ((-(t : ℂ)) • A) * U t) := by
        rw [mul_assoc]
    _ = NormedSpace.exp ((t : ℂ) • A) := by rw [hconst, mul_one]

/-- Exact operator exponential identity for the diagonal phase unitary:
`diagPhaseUnitary γ f = exp (-i γ H_f)` in `QubitSpace n →L[ℂ] QubitSpace n`. -/
theorem toContinuousLinearMap_diagPhaseUnitary (γ : ℝ) (f : (Fin n → Bool) → ℝ) :
    (diagPhaseUnitary γ f).toContinuousLinearMap =
      NormedSpace.exp ((-Complex.I * (γ : ℂ)) • (diagBasisOp f).toContinuousLinearMap) := by
  let P : (Fin n → Bool) → QubitSpace n →L[ℂ] QubitSpace n := fun x ↦
    (diagBasisOp (fun y ↦ if y = x then (1 : ℝ) else 0)).toContinuousLinearMap
  let U : ℝ → QubitSpace n →L[ℂ] QubitSpace n :=
    fun t ↦ (diagPhaseUnitary t f).toContinuousLinearMap
  have hU_eq : ∀ t : ℝ,
      U t = ∑ x : Fin n → Bool, Complex.exp (-Complex.I * (t : ℂ) * (f x : ℂ)) • P x := by
    intro t
    ext ψ y
    have hP_eval (x : Fin n → Bool) : (P x ψ).ofLp y = if y = x then ψ.ofLp y else 0 := by
      by_cases hyx : y = x <;> simp [P, diagBasisOp_apply, hyx]
    have hsum : ((∑ x, Complex.exp (-Complex.I * (t : ℂ) * (f x : ℂ)) • P x) ψ).ofLp y =
        ∑ x, Complex.exp (-Complex.I * (t : ℂ) * (f x : ℂ)) * (P x ψ).ofLp y := by
      simp
    change (diagPhaseUnitary t f ψ).ofLp y =
      ((∑ x, Complex.exp (-Complex.I * (t : ℂ) * (f x : ℂ)) • P x) ψ).ofLp y
    rw [diagPhaseUnitary_apply, hsum]
    simp_rw [hP_eval]
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hxy; simp [hxy.symm]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  have hA_eq : (diagBasisOp f).toContinuousLinearMap = ∑ x : Fin n → Bool, (f x : ℂ) • P x := by
    ext ψ y
    have hP_eval (x : Fin n → Bool) : (P x ψ).ofLp y = if y = x then ψ.ofLp y else 0 := by
      by_cases hyx : y = x <;> simp [P, diagBasisOp_apply, hyx]
    have hsum : ((∑ x, (f x : ℂ) • P x) ψ).ofLp y =
        ∑ x, (f x : ℂ) * (P x ψ).ofLp y := by
      simp
    change (diagBasisOp f ψ).ofLp y = ((∑ x, (f x : ℂ) • P x) ψ).ofLp y
    rw [diagBasisOp_apply, hsum]
    simp_rw [hP_eval]
    rw [Finset.sum_eq_single y]
    · simp
    · intro x _ hxy; simp [hxy.symm]
    · intro hy; exact absurd (Finset.mem_univ y) hy
  have hP_mul : ∀ x y : Fin n → Bool, P x * P y = if x = y then P x else 0 := by
    intro x y
    ext ψ z
    change (P x (P y ψ)).ofLp z = ((if x = y then P x else 0) ψ).ofLp z
    by_cases hxy : x = y
    · subst hxy
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      by_cases hzx : z = x <;> simp [P, diagBasisOp_apply, hzx]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxy)]
      by_cases hzx : z = x <;> by_cases hzy : z = y <;> simp_all [P, diagBasisOp_apply]
  have hU_deriv : ∀ t : ℝ, HasDerivAt U
      ((-Complex.I • (diagBasisOp f).toContinuousLinearMap) * U t) t := by
    intro t
    have hterm : ∀ x : Fin n → Bool,
        HasDerivAt (fun s : ℝ ↦ Complex.exp (-Complex.I * (s : ℂ) * (f x : ℂ)) • P x)
          ((-Complex.I * (f x : ℂ) *
            Complex.exp (-Complex.I * (t : ℂ) * (f x : ℂ))) • P x) t := by
      intro x
      have hlin : HasDerivAt (fun s : ℝ ↦ -Complex.I * (s : ℂ) * (f x : ℂ))
          (-Complex.I * (f x : ℂ)) t := by
        have hid : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t :=
          (hasDerivAt_id (t : ℂ)).comp_ofReal
        simpa [mul_comm, mul_assoc] using (hid.const_mul (-Complex.I)).mul_const (f x : ℂ)
      exact (hlin.cexp.congr_deriv (by ring)).smul_const (P x)
    have hsum : HasDerivAt U
        (∑ x : Fin n → Bool,
          (-Complex.I * (f x : ℂ) *
            Complex.exp (-Complex.I * (t : ℂ) * (f x : ℂ))) • P x) t := by
      have hs := HasDerivAt.sum fun x (_ : x ∈ (Finset.univ : Finset (Fin n → Bool))) ↦ hterm x
      exact hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        simp [hU_eq s])
    refine hsum.congr_deriv ?_
    rw [hU_eq t, hA_eq, Finset.smul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_eq_single x]
    · rw [smul_smul, smul_mul_smul_comm, hP_mul x x, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    · intro y _ hyx
      rw [smul_smul, smul_mul_smul_comm, hP_mul x y,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hyx.symm), smul_zero]
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have h := exp_eq_of_hasDerivAt (A := -Complex.I • (diagBasisOp f).toContinuousLinearMap)
    (by simp [U, toContinuousLinearMap_id]) hU_deriv γ
  simpa [U, smul_smul, mul_comm] using h

/-- Exact operator exponential identity for a single-qubit Pauli-$X$ rotation:
`pauliXRotOp β i = exp (-i β X_i)` in `QubitSpace n →L[ℂ] QubitSpace n`. -/
theorem toContinuousLinearMap_pauliXRotOp (β : ℝ) (i : Fin n) :
    (pauliXRotOp β i).toContinuousLinearMap =
      NormedSpace.exp ((-Complex.I * (β : ℂ)) • (pauliXOp i).toContinuousLinearMap) := by
  let X : QubitSpace n →L[ℂ] QubitSpace n := (pauliXOp i).toContinuousLinearMap
  have hX_sq : X * X = 1 := by
    ext ψ x
    change (X (X ψ)).ofLp x = ψ.ofLp x
    simp [X]
  let U : ℝ → QubitSpace n →L[ℂ] QubitSpace n := fun t ↦ (pauliXRotOp t i).toContinuousLinearMap
  have hU_eq : ∀ t : ℝ,
      U t = Complex.cos (t : ℂ) • (1 : QubitSpace n →L[ℂ] QubitSpace n) -
        (Complex.I * Complex.sin (t : ℂ)) • X := by
    intro t
    ext ψ x
    simp [U, X, pauliXRotOp_apply, pauliXOp_apply]
  have hU_deriv : ∀ t : ℝ, HasDerivAt U ((-Complex.I • X) * U t) t := by
    intro t
    have hcos : HasDerivAt (fun s : ℝ ↦ Complex.cos (s : ℂ)) (-Complex.sin (t : ℂ)) t :=
      (Complex.hasDerivAt_cos (t : ℂ)).comp_ofReal
    have hsin : HasDerivAt (fun s : ℝ ↦ Complex.I * Complex.sin (s : ℂ))
        (Complex.I * Complex.cos (t : ℂ)) t :=
      ((Complex.hasDerivAt_sin (t : ℂ)).comp_ofReal).const_mul Complex.I
    have hsub : HasDerivAt U
        ((-Complex.sin (t : ℂ)) • (1 : QubitSpace n →L[ℂ] QubitSpace n) -
          (Complex.I * Complex.cos (t : ℂ)) • X) t := by
      have hs := (hcos.smul_const (1 : QubitSpace n →L[ℂ] QubitSpace n)).sub (hsin.smul_const X)
      exact hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by
        simp [hU_eq s])
    refine hsub.congr_deriv ?_
    rw [hU_eq t, mul_sub, smul_mul_smul_comm, mul_one, smul_mul_smul_comm, hX_sq]
    have hcoeff : -Complex.I * (Complex.I * Complex.sin (t : ℂ)) = Complex.sin (t : ℂ) := by
      calc -Complex.I * (Complex.I * Complex.sin (t : ℂ))
          = -(Complex.I ^ 2) * Complex.sin (t : ℂ) := by ring
        _ = Complex.sin (t : ℂ) := by rw [Complex.I_sq]; ring
    rw [hcoeff, neg_mul, neg_smul, neg_smul]
    abel
  have h := exp_eq_of_hasDerivAt (A := -Complex.I • X) (by simp [U, toContinuousLinearMap_id])
    hU_deriv β
  simpa [U, X, smul_smul, mul_comm] using h

/-- Exact operator exponential identity for the multi-qubit QAOA mixer unitary:
`qaoaMixerUnitary β = exp (-i β H_x)` in `QubitSpace n →L[ℂ] QubitSpace n`. -/
theorem toContinuousLinearMap_qaoaMixerUnitary (β : ℝ) :
    (qaoaMixerUnitary (n := n) β).toContinuousLinearMap =
      NormedSpace.exp
        ((-Complex.I * (β : ℂ)) • (qaoaMixerHamiltonian (n := n)).toContinuousLinearMap) := by
  let +nondep : NormedAlgebra ℚ (QubitSpace n →L[ℂ] QubitSpace n) := .restrictScalars ℚ ℂ _
  let f : Fin n → QubitSpace n →L[ℂ] QubitSpace n :=
    fun i ↦ (-Complex.I * (β : ℂ)) • (pauliXOp i).toContinuousLinearMap
  have hcomm : ∀ i j : Fin n, Commute (f i) (f j) := by
    intro i j
    refine Commute.smul_left (Commute.smul_right ?_ _) _
    ext ψ x
    change (pauliXOp i (pauliXOp j ψ)).ofLp x = (pauliXOp j (pauliXOp i ψ)).ofLp x
    simp [pauliXOp_apply, bitFlip_comm i j x]
  have hsum : (-Complex.I * (β : ℂ)) • (qaoaMixerHamiltonian (n := n)).toContinuousLinearMap =
      ∑ i : Fin n, f i := by
    rw [← Finset.smul_sum]
    congr 1
    ext ψ x
    simp [qaoaMixerHamiltonian_apply]
  have hlist_exp : ∀ l : List (Fin n),
      NormedSpace.exp (l.map f).sum = (l.map (fun i ↦ NormedSpace.exp (f i))).prod := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.prod_cons, ← ih]
      refine NormedSpace.exp_add_of_commute ?_
      have hcomm_sum : ∀ m : List (Fin n), Commute (f a) (m.map f).sum := by
        intro m
        induction m with
        | nil => simp
        | cons b m ihm =>
          simp only [List.map_cons, List.sum_cons]
          exact (hcomm a b).add_right ihm
      exact hcomm_sum l
  have hlist_rot : ∀ l : List (Fin n),
      ((l.map (fun i ↦ pauliXRotOp β i)).foldr LinearMap.comp LinearMap.id).toContinuousLinearMap =
        (l.map (fun i ↦ (pauliXRotOp β i).toContinuousLinearMap)).prod := by
    intro l
    induction l with
    | nil => simp [toContinuousLinearMap_id]
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, toContinuousLinearMap_comp, List.prod_cons, ih]
  have hfin_sum : ∑ i : Fin n, f i = ((List.finRange n).map f).sum := by
    rw [Fin.sum_univ_def]
  rw [qaoaMixerUnitary_def, hsum, hfin_sum, hlist_exp, hlist_rot]
  congr 1
  exact List.map_congr_left fun i _ ↦ toContinuousLinearMap_pauliXRotOp β i

end ExponentialBridge

end Papers.arxiv_2109_11566
