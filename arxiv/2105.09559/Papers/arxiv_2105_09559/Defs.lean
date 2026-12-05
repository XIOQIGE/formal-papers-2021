module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyeokjea Kwon, Joonwoo Bae, "Quantum
   Amplitude Amplification Operators", arXiv:2105.09559, https://arxiv.org/abs/2105.09559, DOI:
   https://doi.org/10.1103/PhysRevA.104.062438. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.QueryComplexity.Quantum.Grover
public import CslibFrontier.Foundations.Quantum.Measurement
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Amplitude Amplification Operators — Core Definitions and Identities

Core Hilbert-space definitions, `n`-qubit instantiations on `Cslib.Quantum.Qubits n`, exact
operator exponentials, and the trigonometric increment decomposition from Section "Method" of
Hyeokjea Kwon and Joonwoo Bae, *Quantum Amplitude Amplification Operators* (`arXiv:2105.09559`).

## Main definitions

* `twoDimState`: the two-dimensional pure state `|s(θ, φ)⟩` in Eq. (`eq:state`).
* `phaseShiftOp`, `oracleOp`, `diffusionOp`, `qaaoOp`: the unitary phase shifts
  `R(γ) = exp(-i γ |t⟩⟨t|)`, `D(β) = exp(-i β |s₀⟩⟨s₀|)`, and iteration `G(β, γ) = D(β) R(γ)`
  in Eq. (`eq:io`).
* `targetProb`, `increment`: target detection probability and single-step increment `Δ(β, γ)` in
  Eq. (`eq:inc`).
* `coeffA`, `coeffC`, `coeffB`: the trigonometric coefficients `A(β)`, `C(β, γ)`, `B(β, γ)` in
  Eq. (`eq:sim`).
* `IsQAAO`, `IsAmplitudeAmplifying`, `IsQAAOSequence`: quantitative and qualitative QAAO predicates
  (Definition, `main.tex:206`).
* `uniformQubitState`, `hadamardLayerCircuit`, `targetOrthCompl`, `uniformInitAngle`: concrete
  `n`-qubit uniform superposition `H^{⊗ n} |0⟩^{⊗ n}` on `Cslib.Quantum.Qubits n`.
* `optimalGamma`, `optimalBeta`, `groverExactCount`, `groverPaperCount`: optimal QAAO parameters
  and iteration counts from Proposition 2 (`eq:opt`, `eq:optal`).

## Main results

* `phaseShiftOp_eq_one_add`: closed form `exp(-i α |u⟩⟨u|) = 1 + (exp(-i α) - 1) |u⟩⟨u|`.
* `norm_qaaoOp`, `qaaoOp_lipschitz`: exact unitarity and Lipschitz dependence on `(β, γ)`.
* `hadamardLayerCircuit_run_zero`, `uniformQubitState_eq_twoDimState`: `H^{⊗ n}|0⟩^{⊗ n}` equals
  `|s(θ₀, 0)⟩` with `θ₀ = 2 arcsin(1 / √(2^n))`.
* `qaaoOp_grover_pow_apply`, `targetProb_grover_pow`: `G(π, π)` reproduces Grover's rotation by
  `2 θ₀` per step.
* `increment_eq_sim`: exact identity `Δ(β, γ) = A(β) cos θ + B(β, γ) sin θ` (Eq. (`eq:sim`)).
* `coeffA_le_four_div`, `abs_coeffB_lt_two_div_sqrt`: `O(N⁻¹)` and `O(N⁻¹/²)` bounds.
-/

public section

namespace Papers.arxiv_2105_09559

open scoped Real InnerProductSpace

section HilbertSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The two-dimensional state
`|s(θ, φ)⟩ = exp(i φ) sin(θ / 2) |t⟩ + cos(θ / 2) |t^⊥⟩` from Eq. (`eq:state`). -/
noncomputable def twoDimState (t tPerp : E) (θ φ : ℝ) : E :=
  (Complex.exp (Complex.I * φ) * Real.sin (θ / 2)) • t +
    (Real.cos (θ / 2) : ℂ) • tPerp

/-- Target detection probability `|⟨t | ψ⟩|²` of a state vector `ψ`. -/
noncomputable def targetProb (t ψ : E) : ℝ :=
  ‖⟪t, ψ⟫_ℂ‖ ^ 2

/-- The rank-one phase-shift operator `exp(-i α |u⟩⟨u|)` on a complex inner product space
(Eq. (`eq:io`)). -/
noncomputable def phaseShiftOp (u : E) (α : ℝ) : E →L[ℂ] E :=
  NormedSpace.exp ((-Complex.I * α) • InnerProductSpace.rankOne ℂ u u)

/-- The oracular phase operation `R(γ) = exp(-i γ |t⟩⟨t|)` (Eq. (`eq:io`)). -/
noncomputable def oracleOp (t : E) (γ : ℝ) : E →L[ℂ] E :=
  phaseShiftOp t γ

/-- The diffusion operation `D(β) = exp(-i β |s₀⟩⟨s₀|)` (Eq. (`eq:io`)). -/
noncomputable def diffusionOp (s₀ : E) (β : ℝ) : E →L[ℂ] E :=
  phaseShiftOp s₀ β

/-- The generalized amplitude amplification iteration `G(β, γ) = D(β) R(γ)` (Eq. (`eq:io`)). -/
noncomputable def qaaoOp (s₀ t : E) (β γ : ℝ) : E →L[ℂ] E :=
  (diffusionOp s₀ β).comp (oracleOp t γ)

/-- Sequential application `G(β_L, γ_L) ⋯ G(β_1, γ_1) |ψ⟩` of a list of parameter pairs
`[(β_1, γ_1), …, (β_L, γ_L)]` (Eq. (`eq:id`), Algorithm 2). -/
noncomputable def applyQAAOSeq (s₀ t : E) (params : List (ℝ × ℝ)) (ψ : E) : E :=
  params.foldl (fun v p ↦ qaaoOp s₀ t p.1 p.2 v) ψ

/-- The single-iteration target-probability increment
`Δ(β, γ) = |⟨t | G(β, γ) | s(θ, φ)⟩|² - |⟨t | s(θ, φ)⟩|²` (Eq. (`eq:inc`)). -/
noncomputable def increment (t tPerp : E) (θ₀ θ φ β γ : ℝ) : ℝ :=
  targetProb t (qaaoOp (twoDimState t tPerp θ₀ 0) t β γ (twoDimState t tPerp θ φ)) -
    targetProb t (twoDimState t tPerp θ φ)

/-- Qualitative amplitude amplification predicate: a single iteration strictly increases target
probability (`Δ > 0`). -/
def IsAmplitudeAmplifying (t : E) (G : E →L[ℂ] E) (ψ : E) : Prop :=
  targetProb t (G ψ) - targetProb t ψ > 0

/-- Quantitative QAAO predicate (Definition, `main.tex:206`): a single iteration increases target
probability by at least `c * N⁻¹/²` for a positive constant `c > 0` and search-space size `N`. -/
def IsQAAO (t : E) (G : E →L[ℂ] E) (ψ : E) (N : ℕ) (c : ℝ) : Prop :=
  0 < c ∧ c / Real.sqrt N ≤ targetProb t (G ψ) - targetProb t ψ

/-- A sequence of parameter pairs `[(β_1, γ_1), …, (β_L, γ_L)]` is a sequence of amplitude
amplification operators from initial state `ψ` if every intermediate step strictly increases target
probability. -/
def IsQAAOSequence (s₀ t : E) : List (ℝ × ℝ) → E → Prop
  | [], _ => True
  | (β, γ) :: rest, ψ =>
      IsAmplitudeAmplifying t (qaaoOp s₀ t β γ) ψ ∧
        IsQAAOSequence s₀ t rest (qaaoOp s₀ t β γ ψ)

/-- Closed-form coefficient `A(β) = sin²(β / 2) sin²(θ₀)` from Eq. (`eq:sim`). -/
noncomputable def coeffA (θ₀ β : ℝ) : ℝ :=
  Real.sin (β / 2) ^ 2 * Real.sin θ₀ ^ 2

/-- Closed-form auxiliary coefficient
`C(β, γ) = cos(β / 2) sin(φ - γ) + sin(β / 2) cos(φ - γ) cos(θ₀)` from Eq. (`eq:sim`). -/
noncomputable def coeffC (θ₀ φ β γ : ℝ) : ℝ :=
  Real.cos (β / 2) * Real.sin (φ - γ) +
    Real.sin (β / 2) * Real.cos (φ - γ) * Real.cos θ₀

/-- Closed-form leading coefficient `B(β, γ) = -C(β, γ) sin(β / 2) sin(θ₀)` from Eq. (`eq:sim`). -/
noncomputable def coeffB (θ₀ φ β γ : ℝ) : ℝ :=
  -coeffC θ₀ φ β γ * Real.sin (β / 2) * Real.sin θ₀

/-- Optimal oracle phase `γ* = φ + π - arctan(cot(β / 2) sec(θ₀))` for a given diffusion angle `β`
and state phase `φ` (Eqs. (`eq:opt`), (`eq:opt_gamma`)). -/
noncomputable def optimalGamma (θ₀ φ β : ℝ) : ℝ :=
  φ + Real.pi - Real.arctan (Real.cot (β / 2) * (Real.cos θ₀)⁻¹)

/-- Optimal diffusion phase `β* = 2 arcsin(cos(θ / 2) csc(θ₀))` in the near-target regime
`θ ∈ [π - 2 θ₀, π]` (Eq. (`eq:opt`), positive branch; `-optimalBeta θ₀ θ` is the negative
branch). -/
noncomputable def optimalBeta (θ₀ θ : ℝ) : ℝ :=
  2 * Real.arcsin (Real.cos (θ / 2) * (Real.sin θ₀)⁻¹)

/-- Initial angle `θ₀ = 2 arcsin(1 / √N) = 2 * Cslib.Quantum.groverAngle N` for a uniform
superposition over `N` items. -/
noncomputable def uniformInitAngle (N : ℕ) : ℝ :=
  2 * Cslib.Quantum.groverAngle N

/-- Exact optimal number of Grover iterations `⌊π / (2 θ₀) - 1 / 2⌋` prior to the final exact
QAAO step. -/
noncomputable def groverExactCount (θ₀ : ℝ) : ℕ :=
  ⌊Real.pi / (2 * θ₀) - 1 / 2⌋₊

/-- Asymptotic Grover iteration count `K* = ⌊π √N / 4 - 1 / 2⌋` stated in Proposition 2
(Eq. (`eq:optal`)). -/
noncomputable def groverPaperCount (N : ℕ) : ℕ :=
  ⌊Real.pi * Real.sqrt N / 4 - 1 / 2⌋₊

/-! ### Semantic API lemmas for core definitions -/

/-- Formula for `twoDimState t tPerp θ φ`. -/
theorem twoDimState_eq (t tPerp : E) (θ φ : ℝ) :
    twoDimState t tPerp θ φ =
      (Complex.exp (Complex.I * φ) * Real.sin (θ / 2)) • t +
        (Real.cos (θ / 2) : ℂ) • tPerp := by rfl

/-- Formula for `oracleOp t γ`. -/
theorem oracleOp_eq (t : E) (γ : ℝ) :
    oracleOp t γ = phaseShiftOp t γ := by rfl

/-- Formula for `diffusionOp s₀ β`. -/
theorem diffusionOp_eq (s₀ : E) (β : ℝ) :
    diffusionOp s₀ β = phaseShiftOp s₀ β := by rfl

/-- Action of `qaaoOp s₀ t β γ` as `D(β) (R(γ) ψ)`. -/
theorem qaaoOp_apply (s₀ t : E) (β γ : ℝ) (ψ : E) :
    qaaoOp s₀ t β γ ψ = diffusionOp s₀ β (oracleOp t γ ψ) := by rfl

/-- Formula for `coeffA θ₀ β`. -/
theorem coeffA_eq (θ₀ β : ℝ) : coeffA θ₀ β = Real.sin (β / 2) ^ 2 * Real.sin θ₀ ^ 2 := by rfl

/-- Formula for `coeffC θ₀ φ β γ`. -/
theorem coeffC_eq (θ₀ φ β γ : ℝ) :
    coeffC θ₀ φ β γ =
      Real.cos (β / 2) * Real.sin (φ - γ) +
        Real.sin (β / 2) * Real.cos (φ - γ) * Real.cos θ₀ := by rfl

/-- Formula for `coeffB θ₀ φ β γ`. -/
theorem coeffB_eq (θ₀ φ β γ : ℝ) :
    coeffB θ₀ φ β γ = -coeffC θ₀ φ β γ * Real.sin (β / 2) * Real.sin θ₀ := by rfl

/-- Formula for `optimalGamma θ₀ φ β`. -/
theorem optimalGamma_eq (θ₀ φ β : ℝ) :
    optimalGamma θ₀ φ β = φ + Real.pi - Real.arctan (Real.cot (β / 2) * (Real.cos θ₀)⁻¹) := by rfl

/-- Formula for `optimalBeta θ₀ θ`. -/
theorem optimalBeta_eq (θ₀ θ : ℝ) :
    optimalBeta θ₀ θ = 2 * Real.arcsin (Real.cos (θ / 2) * (Real.sin θ₀)⁻¹) := by rfl

/-- Formula for `uniformInitAngle N`. -/
theorem uniformInitAngle_eq (N : ℕ) :
    uniformInitAngle N = 2 * Real.arcsin (Real.sqrt N)⁻¹ := by rfl

/-- Formula for `groverExactCount θ₀`. -/
theorem groverExactCount_eq (θ₀ : ℝ) :
    groverExactCount θ₀ = ⌊Real.pi / (2 * θ₀) - 1 / 2⌋₊ := by rfl

/-- Formula for `groverPaperCount N`. -/
theorem groverPaperCount_eq (N : ℕ) :
    groverPaperCount N = ⌊Real.pi * Real.sqrt N / 4 - 1 / 2⌋₊ := by rfl

/-- Formula for `targetProb t ψ`. -/
theorem targetProb_eq (t ψ : E) : targetProb t ψ = ‖⟪t, ψ⟫_ℂ‖ ^ 2 := by rfl

/-- Target probability is always nonnegative. -/
theorem targetProb_nonneg (t ψ : E) : 0 ≤ targetProb t ψ := sq_nonneg _

/-- Target probability of a unit vector against a unit target is at most `1`. -/
theorem targetProb_le_one {t ψ : E} (ht : ‖t‖ = 1) (hψ : ‖ψ‖ = 1) : targetProb t ψ ≤ 1 := by
  rw [targetProb_eq]
  have hip : ‖⟪t, ψ⟫_ℂ‖ ≤ 1 := by
    calc ‖⟪t, ψ⟫_ℂ‖ ≤ ‖t‖ * ‖ψ‖ := norm_inner_le_norm t ψ
      _ = 1 := by rw [ht, hψ, mul_one]
  nlinarith [norm_nonneg (⟪t, ψ⟫_ℂ)]

/-- Target probability is invariant under unit-modulus global phase factors. -/
theorem targetProb_smul_exp_I (t ψ : E) (α : ℝ) :
    targetProb t (Complex.exp (Complex.I * α) • ψ) = targetProb t ψ := by
  simp [targetProb, inner_smul_right, Complex.norm_exp_I_mul_ofReal]

/-- Target probability is invariant under negation. -/
theorem targetProb_neg (t ψ : E) : targetProb t (-ψ) = targetProb t ψ := by
  simp [targetProb]

/-- Continuity of `β ↦ coeffA θ₀ β`. -/
@[fun_prop]
theorem continuous_coeffA (θ₀ : ℝ) : Continuous (fun β : ℝ ↦ coeffA θ₀ β) := by
  unfold coeffA; fun_prop

/-- Continuity of `(β, γ) ↦ coeffC θ₀ φ β γ`. -/
@[fun_prop]
theorem continuous_coeffC (θ₀ φ : ℝ) : Continuous (fun p : ℝ × ℝ ↦ coeffC θ₀ φ p.1 p.2) := by
  unfold coeffC; fun_prop

/-- Continuity of `(β, γ) ↦ coeffB θ₀ φ β γ`. -/
@[fun_prop]
theorem continuous_coeffB (θ₀ φ : ℝ) : Continuous (fun p : ℝ × ℝ ↦ coeffB θ₀ φ p.1 p.2) := by
  unfold coeffB coeffC; fun_prop

/-- Formula for `increment`. -/
theorem increment_eq (t tPerp : E) (θ₀ θ φ β γ : ℝ) :
    increment t tPerp θ₀ θ φ β γ =
      targetProb t (qaaoOp (twoDimState t tPerp θ₀ 0) t β γ (twoDimState t tPerp θ φ)) -
        targetProb t (twoDimState t tPerp θ φ) := by rfl

/-- Characterization of `IsAmplitudeAmplifying`. -/
theorem isAmplitudeAmplifying_iff (t : E) (G : E →L[ℂ] E) (ψ : E) :
    IsAmplitudeAmplifying t G ψ ↔ targetProb t (G ψ) - targetProb t ψ > 0 := by rfl

/-- Characterization of `IsQAAO`. -/
theorem isQAAO_iff (t : E) (G : E →L[ℂ] E) (ψ : E) (N : ℕ) (c : ℝ) :
    IsQAAO t G ψ N c ↔ 0 < c ∧ c / Real.sqrt N ≤ targetProb t (G ψ) - targetProb t ψ := by rfl

/-- Empty-sequence evaluation `applyQAAOSeq s₀ t [] ψ = ψ`. -/
@[simp]
theorem applyQAAOSeq_nil (s₀ t : E) (ψ : E) :
    applyQAAOSeq s₀ t [] ψ = ψ := by rfl

/-- Step-wise evaluation `applyQAAOSeq s₀ t (p :: ps) ψ`. -/
@[simp]
theorem applyQAAOSeq_cons (s₀ t : E) (p : ℝ × ℝ) (ps : List (ℝ × ℝ)) (ψ : E) :
    applyQAAOSeq s₀ t (p :: ps) ψ = applyQAAOSeq s₀ t ps (qaaoOp s₀ t p.1 p.2 ψ) := by rfl

/-- Concatenation law `applyQAAOSeq s₀ t (ps ++ qs) ψ`. -/
theorem applyQAAOSeq_append (s₀ t : E) (ps qs : List (ℝ × ℝ)) (ψ : E) :
    applyQAAOSeq s₀ t (ps ++ qs) ψ = applyQAAOSeq s₀ t qs (applyQAAOSeq s₀ t ps ψ) := by
  simp [applyQAAOSeq]

/-- Empty parameter list is trivially a QAAO sequence. -/
@[simp]
theorem isQAAOSequence_nil (s₀ t : E) (ψ : E) :
    IsQAAOSequence s₀ t [] ψ ↔ True := by rfl

/-- Recursive characterization of `IsQAAOSequence` on a nonempty parameter list. -/
theorem isQAAOSequence_cons (s₀ t : E) (β γ : ℝ) (rest : List (ℝ × ℝ))
    (ψ : E) :
    IsQAAOSequence s₀ t ((β, γ) :: rest) ψ ↔
      IsAmplitudeAmplifying t (qaaoOp s₀ t β γ) ψ ∧
        IsQAAOSequence s₀ t rest (qaaoOp s₀ t β γ ψ) := by rfl

/-! ### Basic properties of two-dimensional states -/

/-- `|s(θ, φ)⟩` has inner product `exp(i φ) sin(θ / 2)` with `|t⟩`. -/
theorem inner_target_twoDimState {t tPerp : E} (ht : ‖t‖ = 1) (hperp : ⟪t, tPerp⟫_ℂ = 0)
    (θ φ : ℝ) :
    ⟪t, twoDimState t tPerp θ φ⟫_ℂ = Complex.exp (Complex.I * φ) * Real.sin (θ / 2) := by
  simp only [twoDimState, inner_add_right, inner_smul_right, hperp, mul_zero, add_zero]
  have htt : ⟪t, t⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, ht]
    simp
  rw [htt, mul_one]

/-- `|s(θ, φ)⟩` has inner product `cos(θ / 2)` with `|t^⊥⟩`. -/
theorem inner_orth_twoDimState {t tPerp : E} (htp : ‖tPerp‖ = 1) (hperp : ⟪t, tPerp⟫_ℂ = 0)
    (θ φ : ℝ) :
    ⟪tPerp, twoDimState t tPerp θ φ⟫_ℂ = (Real.cos (θ / 2) : ℂ) := by
  have hperp' : ⟪tPerp, t⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hperp, map_zero]
  have htpp : ⟪tPerp, tPerp⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, htp]
    simp
  simp only [twoDimState, inner_add_right, inner_smul_right, hperp', htpp, mul_zero, zero_add,
    mul_one]

/-- Every state `|s(θ, φ)⟩` built from orthonormal `|t⟩, |t^⊥⟩` is a unit vector. -/
theorem norm_twoDimState {t tPerp : E} (ht : ‖t‖ = 1) (htp : ‖tPerp‖ = 1)
    (hperp : ⟪t, tPerp⟫_ℂ = 0) (θ φ : ℝ) :
    ‖twoDimState t tPerp θ φ‖ = 1 := by
  have hsq : ‖twoDimState t tPerp θ φ‖ ^ 2 = 1 := by
    rw [← Complex.ofReal_inj]
    have hnorm : ((‖twoDimState t tPerp θ φ‖ ^ 2 : ℝ) : ℂ) =
        ⟪twoDimState t tPerp θ φ, twoDimState t tPerp θ φ⟫_ℂ := by
      simp
    rw [hnorm, Complex.ofReal_one]
    simp only [twoDimState, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
    have hperp' : ⟪tPerp, t⟫_ℂ = 0 := by rw [← inner_conj_symm, hperp, map_zero]
    have htt : ⟪t, t⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, ht]; simp
    have htpp : ⟪tPerp, tPerp⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, htp]; simp
    rw [hperp, hperp', htt, htpp]
    simp only [mul_zero, add_zero, zero_add, mul_one, map_mul, Complex.conj_ofReal]
    have hexp : (starRingEnd ℂ) (Complex.exp (Complex.I * ↑φ)) *
        Complex.exp (Complex.I * ↑φ) = 1 := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
      simp
    calc
      Complex.exp (Complex.I * ↑φ) * ↑(Real.sin (θ / 2)) *
          ((starRingEnd ℂ) (Complex.exp (Complex.I * ↑φ)) * ↑(Real.sin (θ / 2))) +
          ↑(Real.cos (θ / 2)) * ↑(Real.cos (θ / 2))
        = (Real.sin (θ / 2) : ℂ) ^ 2 *
            ((starRingEnd ℂ) (Complex.exp (Complex.I * ↑φ)) * Complex.exp (Complex.I * ↑φ)) +
            (Real.cos (θ / 2) : ℂ) ^ 2 := by ring
      _ = ((Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) := by
          rw [hexp]; push_cast; ring
      _ = 1 := by rw [Real.sin_sq_add_cos_sq]; simp
  nlinarith [norm_nonneg (twoDimState t tPerp θ φ)]

/-- Target probability of `|s(θ, φ)⟩` is `sin²(θ / 2)`. -/
theorem targetProb_twoDimState {t tPerp : E} (ht : ‖t‖ = 1) (hperp : ⟪t, tPerp⟫_ℂ = 0)
    (θ φ : ℝ) :
    targetProb t (twoDimState t tPerp θ φ) = Real.sin (θ / 2) ^ 2 := by
  rw [targetProb, inner_target_twoDimState ht hperp, norm_mul,
    Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- Target probability `sin²(θ / 2)` rewritten as `(1 - cos θ) / 2`. -/
theorem targetProb_twoDimState_eq_half {t tPerp : E} (ht : ‖t‖ = 1) (hperp : ⟪t, tPerp⟫_ℂ = 0)
    (θ φ : ℝ) :
    targetProb t (twoDimState t tPerp θ φ) = (1 - Real.cos θ) / 2 := by
  rw [targetProb_twoDimState ht hperp]
  have h := Real.cos_two_mul (θ / 2)
  rw [show 2 * (θ / 2) = θ by ring] at h
  have hsc := Real.sin_sq_add_cos_sq (θ / 2)
  nlinarith

/-- The inner product `⟨s(θ₀, 0) | s(θ, φ)⟩ = sin(θ₀/2) e^{iφ} sin(θ/2) + cos(θ₀/2) cos(θ/2)`. -/
theorem inner_twoDimState_zero {t tPerp : E} (ht : ‖t‖ = 1) (htp : ‖tPerp‖ = 1)
    (hperp : ⟪t, tPerp⟫_ℂ = 0) (θ₀ θ φ : ℝ) :
    ⟪twoDimState t tPerp θ₀ 0, twoDimState t tPerp θ φ⟫_ℂ =
      (Real.sin (θ₀ / 2) : ℂ) * (Complex.exp (Complex.I * φ) * Real.sin (θ / 2)) +
        (Real.cos (θ₀ / 2) : ℂ) * Real.cos (θ / 2) := by
  have hs₀ : twoDimState t tPerp θ₀ 0 =
      (Real.sin (θ₀ / 2) : ℂ) • t + (Real.cos (θ₀ / 2) : ℂ) • tPerp := by
    simp [twoDimState]
  rw [hs₀, inner_add_left, inner_smul_left, inner_smul_left,
    inner_target_twoDimState ht hperp, inner_orth_twoDimState htp hperp]
  simp only [Complex.conj_ofReal]

/-- A unit vector `ψ` has `targetProb t ψ = 1` iff `ψ` equals `|t⟩` up to a global phase
`exp(i α)`. -/
theorem targetProb_eq_one_iff_exists_phase {t ψ : E} (ht : ‖t‖ = 1) (hψ : ‖ψ‖ = 1) :
    targetProb t ψ = 1 ↔ ∃ α : ℝ, ψ = Complex.exp (Complex.I * α) • t := by
  constructor
  · intro hprob
    set z : ℂ := ⟪t, ψ⟫_ℂ
    have hnorm_ip : ‖z‖ = 1 := by
      have hsq : ‖z‖ ^ 2 = 1 := hprob
      nlinarith [norm_nonneg z]
    have hdiff : ‖ψ - z • t‖ ^ 2 = 0 := by
      rw [← Complex.ofReal_inj]
      have hnorm : ((‖ψ - z • t‖ ^ 2 : ℝ) : ℂ) = ⟪ψ - z • t, ψ - z • t⟫_ℂ := by simp
      rw [hnorm, Complex.ofReal_zero]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right]
      have hψψ : ⟪ψ, ψ⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hψ]; simp
      have htt : ⟪t, t⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, ht]; simp
      have hsymm : ⟪ψ, t⟫_ℂ = (starRingEnd ℂ) z := (inner_conj_symm ψ t).symm
      have hmul : (starRingEnd ℂ) z * z = 1 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_ip]
        simp
      rw [hψψ, htt, hsymm]
      change 1 - (starRingEnd ℂ) z * z - z * ((starRingEnd ℂ) z - (starRingEnd ℂ) z * 1) = 0
      linear_combination -hmul
    have hsub : ψ - z • t = 0 := by
      rw [← norm_eq_zero]
      nlinarith [norm_nonneg (ψ - z • t)]
    have hψeq : ψ = z • t := sub_eq_zero.mp hsub
    refine ⟨Complex.arg z, ?_⟩
    rw [hψeq]
    congr 1
    have hpol := Complex.norm_mul_exp_arg_mul_I z
    rw [hnorm_ip, Complex.ofReal_one, one_mul, mul_comm] at hpol
    exact hpol.symm
  · rintro ⟨α, rfl⟩
    rw [targetProb, inner_smul_right, inner_self_eq_norm_sq_to_K, ht]
    simp [Complex.norm_exp_I_mul_ofReal]

/-! ### Closed form and unitarity of rank-one phase shifts -/

section CompleteHilbert

variable [CompleteSpace E]

/-- For a unit vector `u`, the rank-one projection `P = |u⟩⟨u|` satisfies `P ^ (n + 1) = P`. -/
private theorem rankOne_pow_succ {u : E} (hu : ‖u‖ = 1) (n : ℕ) :
    (InnerProductSpace.rankOne ℂ u u) ^ (n + 1) = InnerProductSpace.rankOne ℂ u u := by
  have hproj : IsIdempotentElem (InnerProductSpace.rankOne ℂ u u) :=
    (InnerProductSpace.isStarProjection_rankOne_self hu).isIdempotentElem
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, hproj.eq]

/-- Closed-form exponential of a rank-one projection:
`exp(-i α |u⟩⟨u|) = 1 + (exp(-i α) - 1) |u⟩⟨u|` for every unit vector `u` (Eq. (`eq:io`)). -/
theorem phaseShiftOp_eq_one_add {u : E} (hu : ‖u‖ = 1) (α : ℝ) :
    phaseShiftOp u α =
      1 + (Complex.exp (-Complex.I * α) - 1) • InnerProductSpace.rankOne ℂ u u := by
  let P : E →L[ℂ] E := InnerProductSpace.rankOne ℂ u u
  let c : ℂ := -Complex.I * α
  have hsum_exp :
      HasSum (fun n : ℕ ↦ (n.factorial : ℂ)⁻¹ • (c • P) ^ n) (NormedSpace.exp (c • P)) :=
    NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • P)
  have hsum_c : HasSum (fun n : ℕ ↦ c ^ n / (n.factorial : ℂ)) (Complex.exp c) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp c
  have hsum_tail : HasSum (fun n : ℕ ↦ c ^ (n + 1) / ((n + 1).factorial : ℂ))
      (Complex.exp c - 1) := by
    have h := (hasSum_nat_add_iff' 1).mpr hsum_c
    simpa using h
  have hsum_tail_op : HasSum
      (fun n : ℕ ↦ (c ^ (n + 1) / ((n + 1).factorial : ℂ)) • P)
      ((Complex.exp c - 1) • P) :=
    hsum_tail.smul_const P
  have hterm : ∀ n : ℕ, (c ^ (n + 1) / ((n + 1).factorial : ℂ)) • P =
      ((n + 1).factorial : ℂ)⁻¹ • (c • P) ^ (n + 1) := fun n ↦ by
    rw [smul_pow, rankOne_pow_succ hu n, smul_smul, div_eq_inv_mul]
  have hsum_exp_tail : HasSum
      (fun n : ℕ ↦ ((n + 1).factorial : ℂ)⁻¹ • (c • P) ^ (n + 1))
      (NormedSpace.exp (c • P) - 1) := by
    have h := (hasSum_nat_add_iff' 1).mpr hsum_exp
    simpa using h
  have huniq := (hsum_exp_tail.congr_fun hterm).unique hsum_tail_op
  exact eq_add_of_sub_eq' huniq

/-- Explicit action `exp(-i α |u⟩⟨u|) ψ = ψ + (exp(-i α) - 1) ⟨u | ψ⟩ u`. -/
theorem phaseShiftOp_apply {u : E} (hu : ‖u‖ = 1) (α : ℝ) (ψ : E) :
    phaseShiftOp u α ψ = ψ + (Complex.exp (-Complex.I * α) - 1) • (⟪u, ψ⟫_ℂ • u) := by
  rw [phaseShiftOp_eq_one_add hu]
  simp [InnerProductSpace.rankOne_apply]

/-- `phaseShiftOp u α` acts as scalar multiplication by `exp(-i α)` on `u`. -/
theorem phaseShiftOp_self {u : E} (hu : ‖u‖ = 1) (α : ℝ) :
    phaseShiftOp u α u = Complex.exp (-Complex.I * α) • u := by
  rw [phaseShiftOp_apply hu]
  have huu : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; simp
  rw [huu, one_smul]
  module

/-- `phaseShiftOp u α` fixes every vector orthogonal to `u`. -/
theorem phaseShiftOp_of_inner_zero {u ψ : E} (hu : ‖u‖ = 1) (h : ⟪u, ψ⟫_ℂ = 0) (α : ℝ) :
    phaseShiftOp u α ψ = ψ := by
  rw [phaseShiftOp_apply hu, h, zero_smul, smul_zero, add_zero]

omit [CompleteSpace E] in
/-- `phaseShiftOp u 0` is the identity operator. -/
theorem phaseShiftOp_zero (u : E) : phaseShiftOp u 0 = 1 := by
  simp [phaseShiftOp]

/-- `phaseShiftOp u α` is `2π`-periodic in `α`. -/
theorem phaseShiftOp_add_two_pi {u : E} (hu : ‖u‖ = 1) (α : ℝ) :
    phaseShiftOp u (α + 2 * Real.pi) = phaseShiftOp u α := by
  rw [phaseShiftOp_eq_one_add hu, phaseShiftOp_eq_one_add hu]
  congr 2
  have h : -Complex.I * ↑(α + 2 * Real.pi) = -Complex.I * ↑α + -(2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one, mul_one]

/-- `phaseShiftOp u α` is an isometry (`‖exp(-i α |u⟩⟨u|) ψ‖ = ‖ψ‖`). -/
theorem norm_phaseShiftOp {u : E} (hu : ‖u‖ = 1) (α : ℝ) (ψ : E) :
    ‖phaseShiftOp u α ψ‖ = ‖ψ‖ := by
  have hsq : ‖phaseShiftOp u α ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [← Complex.ofReal_inj]
    have h1 : ((‖phaseShiftOp u α ψ‖ ^ 2 : ℝ) : ℂ) =
        ⟪phaseShiftOp u α ψ, phaseShiftOp u α ψ⟫_ℂ := by simp
    have h2 : ((‖ψ‖ ^ 2 : ℝ) : ℂ) = ⟪ψ, ψ⟫_ℂ := by simp
    rw [h1, h2, phaseShiftOp_apply hu]
    set z : ℂ := Complex.exp (-Complex.I * α) - 1
    have huu : ⟪u, u⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hu]; simp
    have hsymm : ⟪ψ, u⟫_ℂ = (starRingEnd ℂ) ⟪u, ψ⟫_ℂ := (inner_conj_symm ψ u).symm
    have hz : (starRingEnd ℂ) z + z + (starRingEnd ℂ) z * z = 0 := by
      have hexp : (starRingEnd ℂ) (Complex.exp (-Complex.I * α)) *
          Complex.exp (-Complex.I * α) = 1 := by
        rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
          ← Complex.exp_add]
        simp
      have hzc : (starRingEnd ℂ) z = (starRingEnd ℂ) (Complex.exp (-Complex.I * α)) - 1 := by
        simp [z]
      rw [hzc]
      linear_combination hexp
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      huu, mul_one, hsymm]
    linear_combination (starRingEnd ℂ) ⟪u, ψ⟫_ℂ * ⟪u, ψ⟫_ℂ * hz
  nlinarith [norm_nonneg (phaseShiftOp u α ψ), norm_nonneg ψ]

/-- `phaseShiftOp u α` is Lipschitz in `α` with constant `‖ψ‖`. -/
theorem norm_phaseShiftOp_sub_le {u : E} (hu : ‖u‖ = 1) (α α' : ℝ) (ψ : E) :
    ‖phaseShiftOp u α ψ - phaseShiftOp u α' ψ‖ ≤ |α - α'| * ‖ψ‖ := by
  rw [phaseShiftOp_apply hu, phaseShiftOp_apply hu]
  have hsub : (ψ + (Complex.exp (-Complex.I * α) - 1) • (⟪u, ψ⟫_ℂ • u)) -
      (ψ + (Complex.exp (-Complex.I * α') - 1) • (⟪u, ψ⟫_ℂ • u)) =
      ((Complex.exp (-Complex.I * α) - Complex.exp (-Complex.I * α')) * ⟪u, ψ⟫_ℂ) • u := by
    rw [smul_smul, smul_smul]
    module
  rw [hsub, norm_smul, hu, mul_one, norm_mul]
  have hexp : ‖Complex.exp (-Complex.I * α) - Complex.exp (-Complex.I * α')‖ ≤ |α - α'| := by
    have hsq : ‖Complex.exp (-Complex.I * α) - Complex.exp (-Complex.I * α')‖ ^ 2 ≤
        |α - α'| ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, sq_abs]
      have he : ∀ x : ℝ, Complex.exp (-Complex.I * x) =
          ↑(Real.cos x) + ↑(-Real.sin x) * Complex.I := fun x ↦ by
        have h1 : -Complex.I * ↑x = ↑(-x) * Complex.I := by push_cast; ring
        rw [h1, Complex.exp_mul_I]
        simp [Complex.ofReal_cos, Complex.ofReal_sin]
      rw [he α, he α']
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
        Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, zero_add, add_zero]
      have hdiff : (Real.cos α - Real.cos α') * (Real.cos α - Real.cos α') +
          (-Real.sin α - -Real.sin α') * (-Real.sin α - -Real.sin α') =
          4 * Real.sin ((α - α') / 2) ^ 2 := by
        have h1 : Real.cos (α - α') = Real.cos α * Real.cos α' + Real.sin α * Real.sin α' :=
          Real.cos_sub α α'
        have h2 : Real.cos (α - α') = 1 - 2 * Real.sin ((α - α') / 2) ^ 2 := by
          have h := Real.cos_two_mul ((α - α') / 2)
          rw [show 2 * ((α - α') / 2) = α - α' by ring] at h
          have hsc := Real.sin_sq_add_cos_sq ((α - α') / 2)
          nlinarith
        have hsc1 := Real.sin_sq_add_cos_sq α
        have hsc2 := Real.sin_sq_add_cos_sq α'
        nlinarith
      rw [hdiff]
      have hsin : |Real.sin ((α - α') / 2)| ≤ |(α - α') / 2| := Real.abs_sin_le_abs
      have hsq_sin : Real.sin ((α - α') / 2) ^ 2 ≤ ((α - α') / 2) ^ 2 := by
        rw [← sq_abs (Real.sin _), ← sq_abs ((α - α') / 2)]
        exact sq_le_sq.mpr (by rwa [abs_abs, abs_abs])
      linarith
    nlinarith [norm_nonneg (Complex.exp (-Complex.I * α) - Complex.exp (-Complex.I * α')),
      abs_nonneg (α - α')]
  have hip : ‖⟪u, ψ⟫_ℂ‖ ≤ ‖ψ‖ := by
    calc ‖⟪u, ψ⟫_ℂ‖ ≤ ‖u‖ * ‖ψ‖ := norm_inner_le_norm u ψ
      _ = ‖ψ‖ := by rw [hu, one_mul]
  exact mul_le_mul hexp hip (norm_nonneg _) (abs_nonneg _)

/-- Every generalized iteration `G(β, γ)` preserves state norms. -/
theorem norm_qaaoOp {s₀ t : E} (hs₀ : ‖s₀‖ = 1) (ht : ‖t‖ = 1) (β γ : ℝ) (ψ : E) :
    ‖qaaoOp s₀ t β γ ψ‖ = ‖ψ‖ := by
  simp only [qaaoOp, ContinuousLinearMap.comp_apply, diffusionOp, oracleOp]
  rw [norm_phaseShiftOp hs₀, norm_phaseShiftOp ht]

/-- Every sequence `applyQAAOSeq s₀ t params` preserves state norms. -/
theorem norm_applyQAAOSeq {s₀ t : E} (hs₀ : ‖s₀‖ = 1) (ht : ‖t‖ = 1)
    (params : List (ℝ × ℝ)) (ψ : E) :
    ‖applyQAAOSeq s₀ t params ψ‖ = ‖ψ‖ := by
  induction params generalizing ψ with
  | nil => rfl
  | cons p ps ih =>
    simp only [applyQAAOSeq, List.foldl_cons] at ih ⊢
    rw [ih, norm_qaaoOp hs₀ ht]

/-- `qaaoOp s₀ t β γ` is `2π`-periodic in both `β` and `γ`. -/
theorem qaaoOp_add_two_pi_left {s₀ t : E} (hs₀ : ‖s₀‖ = 1) (β γ : ℝ) :
    qaaoOp s₀ t (β + 2 * Real.pi) γ = qaaoOp s₀ t β γ := by
  simp only [qaaoOp, diffusionOp, phaseShiftOp_add_two_pi hs₀]

/-- `qaaoOp s₀ t β γ` is `2π`-periodic in `γ`. -/
theorem qaaoOp_add_two_pi_right {s₀ t : E} (ht : ‖t‖ = 1) (β γ : ℝ) :
    qaaoOp s₀ t β (γ + 2 * Real.pi) = qaaoOp s₀ t β γ := by
  simp only [qaaoOp, oracleOp, phaseShiftOp_add_two_pi ht]

/-- `qaaoOp` is Lipschitz in `(β, γ)` with respect to the `ℓ¹` parameter perturbation:
`‖G(β, γ) ψ - G(β', γ') ψ‖ ≤ (|β - β'| + |γ - γ'|) ‖ψ‖`. -/
theorem norm_qaaoOp_sub_le {s₀ t : E} (hs₀ : ‖s₀‖ = 1) (ht : ‖t‖ = 1)
    (β β' γ γ' : ℝ) (ψ : E) :
    ‖qaaoOp s₀ t β γ ψ - qaaoOp s₀ t β' γ' ψ‖ ≤ (|β - β'| + |γ - γ'|) * ‖ψ‖ := by
  have htri : qaaoOp s₀ t β γ ψ - qaaoOp s₀ t β' γ' ψ =
      (diffusionOp s₀ β (oracleOp t γ ψ) - diffusionOp s₀ β' (oracleOp t γ ψ)) +
        diffusionOp s₀ β' (oracleOp t γ ψ - oracleOp t γ' ψ) := by
    simp [qaaoOp, map_sub]
  rw [htri]
  calc ‖(diffusionOp s₀ β (oracleOp t γ ψ) - diffusionOp s₀ β' (oracleOp t γ ψ)) +
          diffusionOp s₀ β' (oracleOp t γ ψ - oracleOp t γ' ψ)‖
      ≤ ‖diffusionOp s₀ β (oracleOp t γ ψ) - diffusionOp s₀ β' (oracleOp t γ ψ)‖ +
          ‖diffusionOp s₀ β' (oracleOp t γ ψ - oracleOp t γ' ψ)‖ := norm_add_le _ _
    _ ≤ |β - β'| * ‖oracleOp t γ ψ‖ + ‖oracleOp t γ ψ - oracleOp t γ' ψ‖ := by
        gcongr
        · exact norm_phaseShiftOp_sub_le hs₀ β β' _
        · rw [diffusionOp, norm_phaseShiftOp hs₀]
    _ ≤ |β - β'| * ‖ψ‖ + |γ - γ'| * ‖ψ‖ := by
        rw [oracleOp, norm_phaseShiftOp ht]
        gcongr
        exact norm_phaseShiftOp_sub_le ht γ γ' ψ
    _ = (|β - β'| + |γ - γ'|) * ‖ψ‖ := by ring

/-- Action of `oracleOp t γ` on `|s(θ, φ)⟩`: shifts the target phase by `-γ`. -/
theorem oracleOp_twoDimState {t tPerp : E} (ht : ‖t‖ = 1) (hperp : ⟪t, tPerp⟫_ℂ = 0)
    (θ φ γ : ℝ) :
    oracleOp t γ (twoDimState t tPerp θ φ) = twoDimState t tPerp θ (φ - γ) := by
  simp only [oracleOp, twoDimState, map_add, map_smul, phaseShiftOp_self ht,
    phaseShiftOp_of_inner_zero ht hperp]
  congr 1
  rw [smul_smul]
  congr 1
  rw [mul_right_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Action of the Grover iteration `G(π, π)` on `|s(θ, 0)⟩`: rotates `θ ↦ θ + 2 θ₀` up to global
sign `-1`. -/
theorem qaaoOp_grover_apply {t tPerp : E} (ht : ‖t‖ = 1) (htp : ‖tPerp‖ = 1)
    (hperp : ⟪t, tPerp⟫_ℂ = 0) (θ₀ θ : ℝ) :
    qaaoOp (twoDimState t tPerp θ₀ 0) t Real.pi Real.pi (twoDimState t tPerp θ 0) =
      -twoDimState t tPerp (θ + 2 * θ₀) 0 := by
  set s₀ := twoDimState t tPerp θ₀ 0
  have hs₀ : ‖s₀‖ = 1 := norm_twoDimState ht htp hperp θ₀ 0
  simp only [qaaoOp, ContinuousLinearMap.comp_apply, diffusionOp, oracleOp_twoDimState ht hperp,
    zero_sub, phaseShiftOp_apply hs₀]
  have hexp_neg_pi : Complex.exp (-Complex.I * ↑Real.pi) - 1 = -2 := by
    have h : -Complex.I * ↑Real.pi = -(↑Real.pi * Complex.I) := by ring
    rw [h, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  have hip : ⟪s₀, twoDimState t tPerp θ (-Real.pi)⟫_ℂ = (Real.cos ((θ + θ₀) / 2) : ℂ) := by
    rw [inner_twoDimState_zero ht htp hperp]
    have hexp_m : Complex.exp (Complex.I * ↑(-Real.pi)) = -1 := by
      have h : Complex.I * ↑(-Real.pi) = -(↑Real.pi * Complex.I) := by push_cast; ring
      rw [h, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    rw [hexp_m]
    have hcos : Real.cos ((θ + θ₀) / 2) =
        Real.cos (θ / 2) * Real.cos (θ₀ / 2) - Real.sin (θ / 2) * Real.sin (θ₀ / 2) := by
      rw [add_div, Real.cos_add]
    rw [hcos]
    push_cast
    ring
  rw [hexp_neg_pi, hip]
  simp only [twoDimState, s₀, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  have hexp_m : Complex.exp (Complex.I * ↑(-Real.pi)) = -1 := by
    have h : Complex.I * ↑(-Real.pi) = -(↑Real.pi * Complex.I) := by push_cast; ring
    rw [h, Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [hexp_m]
  have hsin : Real.sin ((θ + 2 * θ₀) / 2) =
      Real.sin (θ / 2) + 2 * Real.cos ((θ + θ₀) / 2) * Real.sin (θ₀ / 2) := by
    have h1 : (θ + 2 * θ₀) / 2 = (θ + θ₀) / 2 + θ₀ / 2 := by ring
    have h2 : θ / 2 = (θ + θ₀) / 2 - θ₀ / 2 := by ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]
    ring
  have hcos : Real.cos ((θ + 2 * θ₀) / 2) =
      -Real.cos (θ / 2) + 2 * Real.cos ((θ + θ₀) / 2) * Real.cos (θ₀ / 2) := by
    have h1 : (θ + 2 * θ₀) / 2 = (θ + θ₀) / 2 + θ₀ / 2 := by ring
    have h2 : θ / 2 = (θ + θ₀) / 2 - θ₀ / 2 := by ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]
    ring
  rw [hsin, hcos]
  push_cast
  module

/-- Repeated application of `G(π, π)` to `|s(θ₀, 0)⟩`:
`G(π, π)^k |s₀⟩ = (-1)^k |s((2k + 1) θ₀, 0)⟩`. -/
theorem qaaoOp_grover_pow_apply {t tPerp : E} (ht : ‖t‖ = 1) (htp : ‖tPerp‖ = 1)
    (hperp : ⟪t, tPerp⟫_ℂ = 0) (θ₀ : ℝ) (k : ℕ) :
    ((qaaoOp (twoDimState t tPerp θ₀ 0) t Real.pi Real.pi) ^ k) (twoDimState t tPerp θ₀ 0) =
      ((-1 : ℂ) ^ k) • twoDimState t tPerp ((2 * k + 1) * θ₀) 0 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    change qaaoOp (twoDimState t tPerp θ₀ 0) t Real.pi Real.pi
        (((qaaoOp (twoDimState t tPerp θ₀ 0) t Real.pi Real.pi) ^ m)
          (twoDimState t tPerp θ₀ 0)) = _
    rw [ih, map_smul, qaaoOp_grover_apply ht htp hperp]
    rw [show (2 * (m : ℝ) + 1) * θ₀ + 2 * θ₀ = (2 * ((m + 1 : ℕ) : ℝ) + 1) * θ₀ by
      push_cast; ring]
    rw [pow_succ, mul_smul, neg_one_smul, smul_neg]

omit [CompleteSpace E] in
/-- `applyQAAOSeq` with `k` copies of `(π, π)` agrees with `G(π, π)^k`. -/
theorem applyQAAOSeq_replicate_grover (s₀ t : E) (k : ℕ) (ψ : E) :
    applyQAAOSeq s₀ t (List.replicate k (Real.pi, Real.pi)) ψ =
      ((qaaoOp s₀ t Real.pi Real.pi) ^ k) ψ := by
  induction k generalizing ψ with
  | zero => simp [applyQAAOSeq]
  | succ m ih =>
    rw [List.replicate_succ, applyQAAOSeq, List.foldl_cons]
    change applyQAAOSeq s₀ t (List.replicate m (Real.pi, Real.pi))
        (qaaoOp s₀ t Real.pi Real.pi ψ) = _
    rw [ih, pow_succ]
    rfl

/-- Target probability after `k` Grover iterations `G(π, π)^k |s₀⟩` is
`sin²((2k + 1) θ₀ / 2)`, matching `Cslib.Quantum.regProb_run_grover`. -/
theorem targetProb_grover_pow {t tPerp : E} (ht : ‖t‖ = 1) (htp : ‖tPerp‖ = 1)
    (hperp : ⟪t, tPerp⟫_ℂ = 0) (θ₀ : ℝ) (k : ℕ) :
    targetProb t (((qaaoOp (twoDimState t tPerp θ₀ 0) t Real.pi Real.pi) ^ k)
        (twoDimState t tPerp θ₀ 0)) =
      Real.sin ((2 * k + 1) * θ₀ / 2) ^ 2 := by
  rw [qaaoOp_grover_pow_apply ht htp hperp, targetProb, inner_smul_right, norm_mul,
    norm_pow, norm_neg, norm_one, one_pow, one_mul, ← targetProb,
    targetProb_twoDimState ht hperp, mul_div_assoc]

/-! ### Exact trigonometric decomposition of `Δ(β, γ)` (Eq. (`eq:sim`)) -/

/-- Exact target amplitude `⟨t | G(β, γ) | s(θ, φ)⟩`. -/
theorem inner_target_qaaoOp_twoDimState {t tPerp : E} (ht : ‖t‖ = 1) (htp : ‖tPerp‖ = 1)
    (hperp : ⟪t, tPerp⟫_ℂ = 0) (θ₀ θ φ β γ : ℝ) :
    ⟪t, qaaoOp (twoDimState t tPerp θ₀ 0) t β γ (twoDimState t tPerp θ φ)⟫_ℂ =
      Complex.exp (Complex.I * (φ - γ : ℝ)) * Real.sin (θ / 2) +
        (Complex.exp (-Complex.I * β) - 1) * Real.sin (θ₀ / 2) *
          (Real.sin (θ₀ / 2) * (Complex.exp (Complex.I * (φ - γ : ℝ)) * Real.sin (θ / 2)) +
            Real.cos (θ₀ / 2) * Real.cos (θ / 2)) := by
  set s₀ := twoDimState t tPerp θ₀ 0
  have hs₀ : ‖s₀‖ = 1 := norm_twoDimState ht htp hperp θ₀ 0
  simp only [qaaoOp, ContinuousLinearMap.comp_apply, diffusionOp, oracleOp_twoDimState ht hperp,
    phaseShiftOp_apply hs₀, inner_add_right, inner_smul_right]
  rw [inner_target_twoDimState ht hperp, inner_target_twoDimState ht hperp,
    inner_twoDimState_zero ht htp hperp]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  ring

/-- **Exact trigonometric decomposition (Eq. (`eq:sim`), `main.tex:244`)**:
`Δ(β, γ) = A(β) cos θ + B(β, γ) sin θ` for all angles `θ₀, θ, φ, β, γ ∈ ℝ`. -/
theorem increment_eq_sim {t tPerp : E} (ht : ‖t‖ = 1) (htp : ‖tPerp‖ = 1)
    (hperp : ⟪t, tPerp⟫_ℂ = 0) (θ₀ θ φ β γ : ℝ) :
    increment t tPerp θ₀ θ φ β γ =
      coeffA θ₀ β * Real.cos θ + coeffB θ₀ φ β γ * Real.sin θ := by
  rw [increment, targetProb, inner_target_qaaoOp_twoDimState ht htp hperp,
    targetProb_twoDimState ht hperp]
  set ψ : ℝ := φ - γ
  set s₀ := Real.sin (θ₀ / 2)
  set c₀ := Real.cos (θ₀ / 2)
  set s := Real.sin (θ / 2)
  set c := Real.cos (θ / 2)
  set sb := Real.sin (β / 2)
  set cb := Real.cos (β / 2)
  have hnormSq : ‖Complex.exp (Complex.I * ↑ψ) * ↑s +
      (Complex.exp (-Complex.I * ↑β) - 1) * ↑s₀ *
        (↑s₀ * (Complex.exp (Complex.I * ↑ψ) * ↑s) + ↑c₀ * ↑c)‖ ^ 2 =
      Complex.normSq (Complex.exp (Complex.I * ↑ψ) * ↑s +
        (Complex.exp (-Complex.I * ↑β) - 1) * ↑s₀ *
          (↑s₀ * (Complex.exp (Complex.I * ↑ψ) * ↑s) + ↑c₀ * ↑c)) :=
    (Complex.normSq_eq_norm_sq _).symm
  rw [hnormSq]
  -- Expand complex exponentials into real and imaginary parts
  have heψ : Complex.exp (Complex.I * ψ) = ↑(Real.cos ψ) + ↑(Real.sin ψ) * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
  have heb : Complex.exp (-Complex.I * β) - 1 =
      ↑(Real.cos β - 1) + ↑(-Real.sin β) * Complex.I := by
    have h1 : -Complex.I * ↑β = ↑(-β) * Complex.I := by push_cast; ring
    rw [h1, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  rw [heψ, heb]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, add_zero, zero_add, sub_zero, mul_one]
  -- Double-angle identities
  have hcosβ : Real.cos β - 1 = -2 * sb ^ 2 := by
    have h := Real.cos_two_mul (β / 2)
    rw [show 2 * (β / 2) = β by ring] at h
    have hsc := Real.sin_sq_add_cos_sq (β / 2)
    nlinarith
  have hsinβ : Real.sin β = 2 * sb * cb := by
    have h := Real.sin_two_mul (β / 2)
    rw [show 2 * (β / 2) = β by ring] at h
    exact h
  have hsinθ₀ : Real.sin θ₀ = 2 * s₀ * c₀ := by
    have h := Real.sin_two_mul (θ₀ / 2)
    rw [show 2 * (θ₀ / 2) = θ₀ by ring] at h
    exact h
  have hcosθ₀ : Real.cos θ₀ = c₀ ^ 2 - s₀ ^ 2 := by
    have h := Real.cos_two_mul (θ₀ / 2)
    rw [show 2 * (θ₀ / 2) = θ₀ by ring] at h
    have hsc := Real.sin_sq_add_cos_sq (θ₀ / 2)
    nlinarith
  have hsinθ : Real.sin θ = 2 * s * c := by
    have h := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    exact h
  have hcosθ : Real.cos θ = c ^ 2 - s ^ 2 := by
    have h := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at h
    have hsc := Real.sin_sq_add_cos_sq (θ / 2)
    nlinarith
  have hsc₀ : s₀ ^ 2 + c₀ ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ₀ / 2)
  have hscb : sb ^ 2 + cb ^ 2 = 1 := Real.sin_sq_add_cos_sq (β / 2)
  have hscψ : Real.sin ψ ^ 2 + Real.cos ψ ^ 2 = 1 := Real.sin_sq_add_cos_sq ψ
  simp only [coeffA, coeffB, coeffC]
  rw [hcosβ, hsinβ, hsinθ₀, hcosθ₀, hsinθ, hcosθ]
  linear_combination
    (s ^ 2 + 4 * sb ^ 2 * s₀ ^ 4 * s ^ 2 - 4 * sb ^ 2 * s₀ ^ 2 * s ^ 2) * hscψ +
    (4 * sb ^ 2 * s₀ ^ 4 * s ^ 2 * (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) +
      4 * sb ^ 2 * s₀ ^ 2 * c₀ ^ 2 * c ^ 2 +
      8 * sb ^ 2 * s₀ ^ 3 * c₀ * s * c * Real.cos ψ) * hscb +
    (4 * sb ^ 2 * s₀ ^ 2 * s ^ 2 + 4 * sb ^ 2 * s₀ * c₀ * s * c * Real.cos ψ) * hsc₀

/-- Exact Grover increment at `β = π, γ = π, φ = 0`:
`Δ(π, π) = sin(θ₀) sin(θ + θ₀)`. -/
theorem increment_grover_eq {t tPerp : E} (ht : ‖t‖ = 1) (htp : ‖tPerp‖ = 1)
    (hperp : ⟪t, tPerp⟫_ℂ = 0) (θ₀ θ : ℝ) :
    increment t tPerp θ₀ θ 0 Real.pi Real.pi = Real.sin θ₀ * Real.sin (θ + θ₀) := by
  rw [increment_eq_sim ht htp hperp]
  simp only [coeffA, coeffB, coeffC, zero_sub, Real.sin_pi_div_two, Real.cos_pi_div_two,
    Real.sin_neg, Real.sin_pi, Real.cos_neg, Real.cos_pi, Real.sin_add]
  ring

end CompleteHilbert

/-! ### Algebraic bounds on `coeffA`, `coeffB`, `coeffC`, and `uniformInitAngle` -/

/-- `0 ≤ A(β)`. -/
theorem coeffA_nonneg (θ₀ β : ℝ) : 0 ≤ coeffA θ₀ β := by
  unfold coeffA
  positivity

/-- `A(β) ≤ sin²(θ₀)`. -/
theorem coeffA_le_sin_sq (θ₀ β : ℝ) : coeffA θ₀ β ≤ Real.sin θ₀ ^ 2 := by
  unfold coeffA
  nlinarith [Real.sin_sq_le_one (β / 2), sq_nonneg (Real.sin θ₀)]

/-- `A(β) ≤ 1`. -/
theorem coeffA_le_one (θ₀ β : ℝ) : coeffA θ₀ β ≤ 1 :=
  (coeffA_le_sin_sq θ₀ β).trans (Real.sin_sq_le_one θ₀)

/-- Exact Cauchy–Schwarz upper bound `C(β, γ)² ≤ 1 - A(β)`. -/
theorem coeffC_sq_le (θ₀ φ β γ : ℝ) : coeffC θ₀ φ β γ ^ 2 ≤ 1 - coeffA θ₀ β := by
  unfold coeffC coeffA
  have hcs : (Real.cos (β / 2) * Real.sin (φ - γ) +
        Real.sin (β / 2) * Real.cos (φ - γ) * Real.cos θ₀) ^ 2 +
      (Real.cos (β / 2) * Real.cos (φ - γ) -
        Real.sin (β / 2) * Real.sin (φ - γ) * Real.cos θ₀) ^ 2 =
      (Real.cos (β / 2) ^ 2 + Real.sin (β / 2) ^ 2 * Real.cos θ₀ ^ 2) *
        (Real.sin (φ - γ) ^ 2 + Real.cos (φ - γ) ^ 2) := by ring
  have h1 : Real.sin (φ - γ) ^ 2 + Real.cos (φ - γ) ^ 2 = 1 := Real.sin_sq_add_cos_sq _
  have h2 : Real.cos (β / 2) ^ 2 + Real.sin (β / 2) ^ 2 * Real.cos θ₀ ^ 2 =
      1 - Real.sin (β / 2) ^ 2 * Real.sin θ₀ ^ 2 := by
    have hb := Real.sin_sq_add_cos_sq (β / 2)
    have h0 := Real.sin_sq_add_cos_sq θ₀
    nlinarith
  nlinarith [sq_nonneg (Real.cos (β / 2) * Real.cos (φ - γ) -
    Real.sin (β / 2) * Real.sin (φ - γ) * Real.cos θ₀)]

/-- `|C(β, γ)| ≤ 1`. -/
theorem abs_coeffC_le_one (θ₀ φ β γ : ℝ) : |coeffC θ₀ φ β γ| ≤ 1 := by
  have h := coeffC_sq_le θ₀ φ β γ
  have hA := coeffA_nonneg θ₀ β
  rw [← sq_abs] at h
  nlinarith [abs_nonneg (coeffC θ₀ φ β γ)]

/-- Exact coupling bound `B(β, γ)² ≤ A(β) (1 - A(β))`. -/
theorem coeffB_sq_le (θ₀ φ β γ : ℝ) :
    coeffB θ₀ φ β γ ^ 2 ≤ coeffA θ₀ β * (1 - coeffA θ₀ β) := by
  unfold coeffB
  have hC := coeffC_sq_le θ₀ φ β γ
  have hA := coeffA_nonneg θ₀ β
  have hEq : (-coeffC θ₀ φ β γ * Real.sin (β / 2) * Real.sin θ₀) ^ 2 =
      coeffA θ₀ β * coeffC θ₀ φ β γ ^ 2 := by
    unfold coeffA; ring
  rw [hEq]
  exact mul_le_mul_of_nonneg_left hC hA

/-- `|B(β, γ)| ≤ |sin(β / 2) sin θ₀|`. -/
theorem abs_coeffB_le_abs_sin_mul_sin (θ₀ φ β γ : ℝ) :
    |coeffB θ₀ φ β γ| ≤ |Real.sin (β / 2)| * |Real.sin θ₀| := by
  unfold coeffB
  rw [abs_mul, abs_mul, abs_neg]
  have hC := abs_coeffC_le_one θ₀ φ β γ
  calc |coeffC θ₀ φ β γ| * |Real.sin (β / 2)| * |Real.sin θ₀|
      ≤ 1 * |Real.sin (β / 2)| * |Real.sin θ₀| := by gcongr
    _ = |Real.sin (β / 2)| * |Real.sin θ₀| := by rw [one_mul]

/-- `|B(β, γ)| ≤ |sin θ₀|`. -/
theorem abs_coeffB_le_abs_sin (θ₀ φ β γ : ℝ) : |coeffB θ₀ φ β γ| ≤ |Real.sin θ₀| := by
  calc |coeffB θ₀ φ β γ| ≤ |Real.sin (β / 2)| * |Real.sin θ₀| :=
        abs_coeffB_le_abs_sin_mul_sin θ₀ φ β γ
    _ ≤ 1 * |Real.sin θ₀| :=
        mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
    _ = |Real.sin θ₀| := one_mul _

/-- Shifting `γ ↦ γ + π` negates `C(β, γ)`. -/
theorem coeffC_add_pi (θ₀ φ β γ : ℝ) : coeffC θ₀ φ β (γ + Real.pi) = -coeffC θ₀ φ β γ := by
  simp only [coeffC, show φ - (γ + Real.pi) = (φ - γ) - Real.pi by ring,
    Real.sin_sub_pi, Real.cos_sub_pi]
  ring

/-- Shifting `γ ↦ γ + π` negates `B(β, γ)`. -/
theorem coeffB_add_pi (θ₀ φ β γ : ℝ) : coeffB θ₀ φ β (γ + Real.pi) = -coeffB θ₀ φ β γ := by
  simp only [coeffB, coeffC_add_pi]
  ring

/-- `C(β, γ)` is `2π`-periodic in `γ`. -/
theorem coeffC_add_two_pi (θ₀ φ β γ : ℝ) :
    coeffC θ₀ φ β (γ + 2 * Real.pi) = coeffC θ₀ φ β γ := by
  simp only [coeffC, show φ - (γ + 2 * Real.pi) = (φ - γ) - 2 * Real.pi by ring,
    Real.sin_sub_two_pi, Real.cos_sub_two_pi]

/-- `B(β, γ)` is `2π`-periodic in `γ`. -/
theorem coeffB_add_two_pi (θ₀ φ β γ : ℝ) :
    coeffB θ₀ φ β (γ + 2 * Real.pi) = coeffB θ₀ φ β γ := by
  simp only [coeffB, coeffC_add_two_pi]

/-- `sin(θ₀ / 2) = 1 / √N` for `θ₀ = uniformInitAngle N` and `N ≥ 1`. -/
theorem sin_half_uniformInitAngle {N : ℕ} (hN : 1 ≤ N) :
    Real.sin (uniformInitAngle N / 2) = (Real.sqrt N)⁻¹ := by
  rw [uniformInitAngle, mul_div_cancel_left₀ _ two_ne_zero, Cslib.Quantum.groverAngle]
  exact Real.sin_arcsin (by linarith [inv_nonneg.mpr (Real.sqrt_nonneg N)])
    ((inv_le_one₀ (Real.sqrt_pos.mpr (by positivity))).mpr
      (Real.one_le_sqrt.mpr (by exact_mod_cast hN)))

/-- `cos(θ₀ / 2) = √(1 - 1 / N)` for `θ₀ = uniformInitAngle N`. -/
theorem cos_half_uniformInitAngle (N : ℕ) :
    Real.cos (uniformInitAngle N / 2) = Real.sqrt (1 - (N : ℝ)⁻¹) := by
  rw [uniformInitAngle, mul_div_cancel_left₀ _ two_ne_zero, Cslib.Quantum.groverAngle,
    Real.cos_arcsin, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N)]

/-- `sin(θ₀) = 2 √(N - 1) / N` for `θ₀ = uniformInitAngle N` and `N ≥ 1`. -/
theorem sin_uniformInitAngle {N : ℕ} (hN : 1 ≤ N) :
    Real.sin (uniformInitAngle N) = 2 * Real.sqrt ((N : ℝ) - 1) / N := by
  have h1 : Real.sin (uniformInitAngle N) =
      2 * Real.sin (uniformInitAngle N / 2) * Real.cos (uniformInitAngle N / 2) := by
    have h := Real.sin_two_mul (uniformInitAngle N / 2)
    rwa [show 2 * (uniformInitAngle N / 2) = uniformInitAngle N by ring] at h
  rw [h1, sin_half_uniformInitAngle hN, cos_half_uniformInitAngle N]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsub : 1 - (N : ℝ)⁻¹ = ((N : ℝ) - 1) / N := by field_simp
  rw [hsub, Real.sqrt_div (by linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN])]
  field_simp
  rw [Real.sq_sqrt (Nat.cast_nonneg N)]

/-- `cos(θ₀) = 1 - 2 / N` for `θ₀ = uniformInitAngle N` and `N ≥ 1`. -/
theorem cos_uniformInitAngle {N : ℕ} (hN : 1 ≤ N) :
    Real.cos (uniformInitAngle N) = 1 - 2 / (N : ℝ) := by
  have h1 : Real.cos (uniformInitAngle N) = 1 - 2 * Real.sin (uniformInitAngle N / 2) ^ 2 := by
    have h := Real.cos_two_mul (uniformInitAngle N / 2)
    rw [show 2 * (uniformInitAngle N / 2) = uniformInitAngle N by ring] at h
    have hsc := Real.sin_sq_add_cos_sq (uniformInitAngle N / 2)
    nlinarith
  rw [h1, sin_half_uniformInitAngle hN, inv_pow, Real.sq_sqrt (Nat.cast_nonneg N), div_eq_mul_inv]

/-- Range `0 < uniformInitAngle N ≤ π / 2` for `N ≥ 2`. -/
theorem uniformInitAngle_mem_Ioc {N : ℕ} (hN : 2 ≤ N) :
    0 < uniformInitAngle N ∧ uniformInitAngle N ≤ Real.pi / 2 := by
  rw [uniformInitAngle, Cslib.Quantum.groverAngle]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hinv_pos : 0 < (Real.sqrt N)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hNpos)
  have hinv_le : (Real.sqrt N)⁻¹ ≤ (Real.sqrt 2)⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (by exact_mod_cast hN))
  have harcsin_le : Real.arcsin (Real.sqrt N)⁻¹ ≤ Real.pi / 4 := by
    have h2 : Real.arcsin (Real.sqrt 2)⁻¹ = Real.pi / 4 := by
      have heq : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
        field_simp
        linarith
      rw [heq, ← Real.sin_pi_div_four]
      exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    calc Real.arcsin (Real.sqrt N)⁻¹ ≤ Real.arcsin (Real.sqrt 2)⁻¹ :=
          Real.arcsin_le_arcsin hinv_le
      _ = Real.pi / 4 := h2
  exact ⟨by linarith [Real.arcsin_pos.mpr hinv_pos], by linarith⟩

/-- Strict range `0 < uniformInitAngle N < π / 2` for `N ≥ 3`. -/
theorem uniformInitAngle_lt_pi_div_two {N : ℕ} (hN : 3 ≤ N) :
    uniformInitAngle N < Real.pi / 2 := by
  rw [uniformInitAngle, Cslib.Quantum.groverAngle]
  have hinv_lt : (Real.sqrt N)⁻¹ < (Real.sqrt 2)⁻¹ :=
    inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast (by omega : 2 < N)))
  have h2 : Real.arcsin (Real.sqrt 2)⁻¹ = Real.pi / 4 := by
    have heq : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by positivity)
      field_simp
      linarith
    rw [heq, ← Real.sin_pi_div_four]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hlt : Real.arcsin (Real.sqrt N)⁻¹ < Real.arcsin (Real.sqrt 2)⁻¹ :=
    Real.arcsin_lt_arcsin (by linarith [inv_nonneg.mpr (Real.sqrt_nonneg N)]) hinv_lt
      (by
        have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.mpr (by norm_num)
        exact (inv_le_one₀ (by positivity)).mpr hsq2)
  linarith

/-- Positivity `0 < sin(uniformInitAngle N)` for `N ≥ 2`. -/
theorem sin_uniformInitAngle_pos {N : ℕ} (hN : 2 ≤ N) : 0 < Real.sin (uniformInitAngle N) := by
  rw [sin_uniformInitAngle (by omega)]
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  positivity

/-- Positivity `0 < cos(uniformInitAngle N)` for `N ≥ 3`. -/
theorem cos_uniformInitAngle_pos {N : ℕ} (hN : 3 ≤ N) : 0 < Real.cos (uniformInitAngle N) := by
  rw [cos_uniformInitAngle (by omega)]
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hdiv : 2 / (N : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  linarith

/-- Exact `O(N⁻¹)` bound `A(β) ≤ 4 / N` for `θ₀ = uniformInitAngle N` (`N ≥ 1`). -/
theorem coeffA_le_four_div {N : ℕ} (hN : 1 ≤ N) (β : ℝ) :
    coeffA (uniformInitAngle N) β ≤ 4 / (N : ℝ) := by
  calc coeffA (uniformInitAngle N) β ≤ Real.sin (uniformInitAngle N) ^ 2 := coeffA_le_sin_sq _ _
    _ = (2 * Real.sqrt ((N : ℝ) - 1) / N) ^ 2 := by rw [sin_uniformInitAngle hN]
    _ = 4 * ((N : ℝ) - 1) / (N : ℝ) ^ 2 := by
        rw [div_pow, mul_pow, Real.sq_sqrt (by linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN])]
        norm_num
    _ ≤ 4 / (N : ℝ) := by
        have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
        rw [div_le_div_iff₀ (sq_pos_of_pos hNpos) hNpos]
        nlinarith

/-- Strict upper bound `sin(uniformInitAngle N) < 2 / √N` for `N ≥ 1`. -/
theorem sin_uniformInitAngle_lt_two_div_sqrt {N : ℕ} (hN : 1 ≤ N) :
    Real.sin (uniformInitAngle N) < 2 / Real.sqrt N := by
  rw [sin_uniformInitAngle hN]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsq : Real.sqrt ((N : ℝ) - 1) < Real.sqrt N :=
    Real.sqrt_lt_sqrt (by linarith [show (1 : ℝ) ≤ N by exact_mod_cast hN]) (by linarith)
  have hNsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg N)
  rw [div_lt_div_iff₀ hNpos (Real.sqrt_pos.mpr hNpos)]
  nlinarith [Real.sqrt_pos.mpr hNpos]

/-- Strict `O(N⁻¹/²)` bound `|B(β, γ)| < 2 / √N` for `θ₀ = uniformInitAngle N` (`N ≥ 1`). -/
theorem abs_coeffB_lt_two_div_sqrt {N : ℕ} (hN : 1 ≤ N) (φ β γ : ℝ) :
    |coeffB (uniformInitAngle N) φ β γ| < 2 / Real.sqrt N := by
  have hsin_nn : 0 ≤ Real.sin (uniformInitAngle N) := by
    rw [sin_uniformInitAngle hN]
    positivity
  calc |coeffB (uniformInitAngle N) φ β γ| ≤ |Real.sin (uniformInitAngle N)| :=
        abs_coeffB_le_abs_sin _ _ _ _
    _ = Real.sin (uniformInitAngle N) := abs_of_nonneg hsin_nn
    _ < 2 / Real.sqrt N := sin_uniformInitAngle_lt_two_div_sqrt hN

end HilbertSpace

/-! ### Concrete `n`-qubit instantiation on `Cslib.Quantum.Qubits n` -/

section QubitsInstantiation

/-- The `n`-qubit uniform superposition state `|s₀⟩ = 2^{-n/2} ∑_x |x⟩` on
`Cslib.Quantum.Qubits n`. -/
noncomputable def uniformQubitState (n : ℕ) : Cslib.Quantum.Qubits n :=
  WithLp.toLp 2 fun _ : Fin n → Bool ↦ ((Real.sqrt (2 ^ n : ℕ))⁻¹ : ℝ)

/-- Single-qubit Hadamard gate placed on wire `i` of an `n`-qubit register. -/
noncomputable def placedHadamard {n : ℕ} (i : Fin n) : Cslib.Quantum.PlacedGate n :=
  ⟨1, Cslib.Quantum.Gate.hadamard, ⟨fun _ ↦ i, Function.injective_of_subsingleton _⟩⟩

/-- The `n`-qubit Hadamard layer circuit `H^{⊗ n}` constructed from
`Cslib.Quantum.Gate.hadamard`. -/
noncomputable def hadamardLayerCircuit (n : ℕ) : Cslib.Quantum.Circuit n :=
  (List.finRange n).map placedHadamard

/-- The orthogonal complement `|t^⊥⟩ = (2^n - 1)^{-1/2} ∑_{x ≠ t} |x⟩` to a target basis state
`|t⟩` in `Cslib.Quantum.Qubits n`. -/
noncomputable def targetOrthCompl (n : ℕ) (t : Fin n → Bool) : Cslib.Quantum.Qubits n :=
  WithLp.toLp 2 fun x : Fin n → Bool ↦
    if x = t then 0 else ((Real.sqrt ((2 ^ n : ℕ) - 1 : ℝ))⁻¹ : ℝ)

/-- Applying a single-qubit Hadamard gate on wire `i` to a state. -/
private theorem eval_placedHadamard_apply {n : ℕ} (i : Fin n) (ψ : Cslib.Quantum.Qubits n)
    (y : Fin n → Bool) :
    ((placedHadamard i).eval ψ).ofLp y =
      ((Real.sqrt 2)⁻¹ : ℝ) *
        (ψ.ofLp (Function.update y i false) +
          (if y i then (-1 : ℂ) else 1) * ψ.ofLp (Function.update y i true)) := by
  unfold placedHadamard
  simp only [Cslib.Quantum.PlacedGate.eval, Cslib.Quantum.unitaryEquiv_apply, Matrix.mulVec,
    dotProduct, Cslib.Quantum.PlacedGate.matrix_apply]
  have hfilter : ∀ x : Fin n → Bool,
      (∀ j : Fin n, (¬∃ _ : Fin 1, i = j) → y j = x j) ↔
        x = Function.update y i false ∨ x = Function.update y i true := by
    intro x
    constructor
    · intro h
      cases hx : x i
      · left
        ext j
        by_cases hj : j = i
        · subst hj; simp [hx]
        · rw [Function.update_of_ne hj]
          exact (h j (by rintro ⟨_, rfl⟩; exact hj rfl)).symm
      · right
        ext j
        by_cases hj : j = i
        · subst hj; simp [hx]
        · rw [Function.update_of_ne hj]
          exact (h j (by rintro ⟨_, rfl⟩; exact hj rfl)).symm
    · rintro (rfl | rfl) j hj
      · have hne : j ≠ i := fun h ↦ hj ⟨0, h.symm⟩
        rw [Function.update_of_ne hne]
      · have hne : j ≠ i := fun h ↦ hj ⟨0, h.symm⟩
        rw [Function.update_of_ne hne]
  have hne_upd : Function.update y i false ≠ Function.update y i true := by
    intro h
    have := congr_fun h i
    simp at this
  rw [Finset.sum_eq_add (Function.update y i false) (Function.update y i true) hne_upd]
  · have htrue1 :
        ∀ j : Fin n, (¬∃ _ : Fin 1, i = j) → y j = Function.update y i false j :=
      (hfilter _).mpr (Or.inl rfl)
    have htrue2 :
        ∀ j : Fin n, (¬∃ _ : Fin 1, i = j) → y j = Function.update y i true j :=
      (hfilter _).mpr (Or.inr rfl)
    simp only [Function.Embedding.coeFn_mk, eq_true htrue1, eq_true htrue2, ite_true]
    rw [Cslib.Quantum.Gate.hadamard_apply, Cslib.Quantum.Gate.hadamard_apply]
    simp only [Function.comp_apply, Function.update_self, Bool.and_false, Bool.and_true,
      Bool.false_eq_true, ite_false]
    ring
  · intro x _ hx
    have hnot : ¬(∀ j : Fin n, (¬∃ _ : Fin 1, i = j) → y j = x j) := by
      rw [hfilter]; tauto
    simp only [Function.Embedding.coeFn_mk, eq_false hnot, ite_false, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Running `H^{⊗ n}` (`hadamardLayerCircuit n`) on `|0⟩^{⊗ n}` prepares the uniform superposition
`uniformQubitState n` (`main.tex:193`). -/
theorem hadamardLayerCircuit_run_zero (n : ℕ) :
    (hadamardLayerCircuit n).run (fun _ ↦ false) = uniformQubitState n := by
  have hpref : ∀ (l : List (Fin n)), l.Nodup →
      ∀ y : Fin n → Bool,
        (Cslib.Quantum.Circuit.eval (l.map placedHadamard)
            (Cslib.Quantum.ket (fun _ : Fin n ↦ false))).ofLp y =
          if ∀ j : Fin n, j ∉ l → y j = false
          then ((Real.sqrt (2 ^ l.length : ℕ))⁻¹ : ℝ)
          else 0 := by
    intro l
    induction l with
    | nil =>
      intro _ y
      simp only [List.map_nil, Cslib.Quantum.Circuit.eval_nil, Cslib.Quantum.ket_apply,
        List.not_mem_nil, not_false_eq_true, forall_true_left, List.length_nil, pow_zero,
        Nat.cast_one, Real.sqrt_one, inv_one]
      have hiff : (y = fun _ ↦ false) ↔ ∀ j : Fin n, y j = false :=
        ⟨fun h j ↦ congr_fun h j, fun h ↦ funext h⟩
      by_cases hy : ∀ j : Fin n, y j = false
      · simp [hiff.mpr hy]
      · simp [mt hiff.mp hy, hy]
    | cons i rest ih =>
      intro hnd y
      rw [List.nodup_cons] at hnd
      have hstep : ∀ (r : List (Fin n)), i ∉ r →
          ∀ ψ : Cslib.Quantum.Qubits n,
            Cslib.Quantum.Circuit.eval (r.map placedHadamard) ((placedHadamard i).eval ψ) =
              (placedHadamard i).eval (Cslib.Quantum.Circuit.eval (r.map placedHadamard) ψ) := by
        intro r
        induction r with
        | nil => intro _ ψ; simp
        | cons j r' ihr =>
          intro hj ψ
          rw [List.mem_cons, not_or] at hj
          simp only [List.map_cons, Cslib.Quantum.Circuit.eval_cons]
          rw [← ihr hj.2]
          congr 1
          ext z
          rw [eval_placedHadamard_apply j, eval_placedHadamard_apply i,
            eval_placedHadamard_apply i, eval_placedHadamard_apply i,
            eval_placedHadamard_apply j, eval_placedHadamard_apply j]
          have hij : i ≠ j := hj.1
          have hji : j ≠ i := hij.symm
          simp only [Function.update_of_ne hji, Function.update_of_ne hij,
            Function.update_comm hji]
          ring
      have hcomm :
          Cslib.Quantum.Circuit.eval ((i :: rest).map placedHadamard)
              (Cslib.Quantum.ket (fun _ : Fin n ↦ false)) =
            (placedHadamard i).eval
              (Cslib.Quantum.Circuit.eval (rest.map placedHadamard)
                (Cslib.Quantum.ket (fun _ : Fin n ↦ false))) := by
        simp only [List.map_cons, Cslib.Quantum.Circuit.eval_cons]
        exact hstep rest hnd.1 _
      rw [hcomm, eval_placedHadamard_apply i, ih hnd.2, ih hnd.2]
      have htrue_zero : ¬(∀ j : Fin n, j ∉ rest → Function.update y i true j = false) := by
        intro h
        have := h i hnd.1
        simp at this
      have hfalse_iff :
          (∀ j : Fin n, j ∉ rest → Function.update y i false j = false) ↔
            ∀ j : Fin n, j ∉ i :: rest → y j = false := by
        constructor
        · intro h j hj
          rw [List.mem_cons, not_or] at hj
          have := h j hj.2
          rwa [Function.update_of_ne hj.1] at this
        · intro h j hj
          by_cases hji : j = i
          · subst hji; simp
          · rw [Function.update_of_ne hji]
            exact h j (by simp [hji, hj])
      simp only [htrue_zero, ite_false, Complex.ofReal_zero, mul_zero, add_zero]
      rw [← Complex.ofReal_mul]
      congr 1
      by_cases h1 : ∀ j : Fin n, j ∉ rest → Function.update y i false j = false
      · have h2 : ∀ j : Fin n, j ∉ i :: rest → y j = false := hfalse_iff.mp h1
        simp only [eq_true h1, eq_true h2, ite_true, List.length_cons, pow_succ', Nat.cast_mul,
          Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv]
      · have h2 : ¬∀ j : Fin n, j ∉ i :: rest → y j = false := mt hfalse_iff.mpr h1
        simp only [eq_false h1, eq_false h2, ite_false, mul_zero]
  ext y
  rw [Cslib.Quantum.Circuit.run, hadamardLayerCircuit,
    hpref (List.finRange n) (List.nodup_finRange n)]
  simp [uniformQubitState]

/-- The orthogonal complement `|t^⊥⟩` has unit norm for `n ≥ 1`. -/
theorem norm_targetOrthCompl {n : ℕ} (hn : 1 ≤ n) (t : Fin n → Bool) :
    ‖targetOrthCompl n t‖ = 1 := by
  have h2n : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hsq : ‖targetOrthCompl n t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ x : Fin n → Bool,
        ‖(targetOrthCompl n t).ofLp x‖ ^ 2 =
          if x = t then 0 else ((Real.sqrt ((2 ^ n : ℕ) - 1 : ℝ))⁻¹) ^ 2 := fun x ↦ by
      simp only [targetOrthCompl, PiLp.toLp_apply]
      split_ifs
      · simp
      · simp [Complex.norm_real]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun x : Fin n → Bool ↦ ¬x = t)).card = 2 ^ n - 1 := by
      rw [Finset.filter_not, Finset.card_sdiff]
      have hcard_univ : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
        simp [Fintype.card_pi]
      have hcard_eq : (Finset.univ.filter (fun x : Fin n → Bool ↦ x = t)).card = 1 := by
        simp [Finset.filter_eq']
      have hsub : Finset.univ.filter (fun x : Fin n → Bool ↦ x = t) ⊆ Finset.univ :=
        Finset.filter_subset _ _
      rw [Finset.inter_eq_left.mpr hsub, hcard_univ, hcard_eq]
    rw [hcard, inv_pow, Real.sq_sqrt (by
      have : (2 : ℝ) ≤ (2 ^ n : ℕ) := by exact_mod_cast h2n
      linarith)]
    have hcast : ((2 ^ n - 1 : ℕ) : ℝ) = ((2 ^ n : ℕ) : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    rw [hcast]
    have hne : ((2 ^ n : ℕ) : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (2 ^ n : ℕ) := by exact_mod_cast h2n
      linarith
    exact mul_inv_cancel₀ hne
  nlinarith [norm_nonneg (targetOrthCompl n t)]

/-- `|t⟩` and `|t^⊥⟩` are orthogonal in `Cslib.Quantum.Qubits n`. -/
theorem inner_ket_targetOrthCompl (n : ℕ) (t : Fin n → Bool) :
    ⟪Cslib.Quantum.ket t, targetOrthCompl n t⟫_ℂ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, targetOrthCompl]

/-- On `Cslib.Quantum.Qubits n` (`n ≥ 1`), the uniform superposition equals
`|s(uniformInitAngle (2^n), 0)⟩`. -/
theorem uniformQubitState_eq_twoDimState {n : ℕ} (hn : 1 ≤ n) (t : Fin n → Bool) :
    uniformQubitState n =
      twoDimState (Cslib.Quantum.ket t) (targetOrthCompl n t) (uniformInitAngle (2 ^ n)) 0 := by
  have h2n : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  ext x
  simp only [twoDimState, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Cslib.Quantum.ket_apply, uniformQubitState,
    targetOrthCompl, PiLp.toLp_apply]
  rw [sin_half_uniformInitAngle (by omega), cos_half_uniformInitAngle (2 ^ n)]
  by_cases hx : x = t
  · subst hx
    simp
  · simp only [hx, ite_false, mul_zero, zero_add]
    have hNpos : (0 : ℝ) < (2 ^ n : ℕ) := by positivity
    have hN1 : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (2 ^ n : ℕ) := by exact_mod_cast h2n
      linarith
    have hsub : 1 - ((2 ^ n : ℕ) : ℝ)⁻¹ = (((2 ^ n : ℕ) : ℝ) - 1) / (2 ^ n : ℕ) := by
      field_simp
    rw [hsub, Real.sqrt_div (le_of_lt hN1), ← Complex.ofReal_mul]
    congr 1
    have hne : Real.sqrt (((2 ^ n : ℕ) : ℝ) - 1) ≠ 0 := (Real.sqrt_pos.mpr hN1).ne'
    field_simp

/-- Target probability `targetProb (ket t) ψ` equals `Cslib.Quantum.measureProb ψ {t}`. -/
theorem targetProb_ket_eq_measureProb {n : ℕ} (t : Fin n → Bool) (ψ : Cslib.Quantum.Qubits n) :
    targetProb (Cslib.Quantum.ket t) ψ = Cslib.Quantum.measureProb ψ {t} := by
  rw [targetProb, Cslib.Quantum.measureProb, Finset.sum_singleton]
  have hip : ⟪Cslib.Quantum.ket t, ψ⟫_ℂ = ψ.ofLp t := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct]
  rw [hip]

/-- Action of the phase oracle `oracleOp (ket t) γ` on computational basis states `|x⟩`
(`main.tex:213`, Fig. 2): `|x⟩ ↦ exp(-i γ δ_{t, x}) |x⟩`. -/
theorem oracleOp_ket_apply {n : ℕ} (t x : Fin n → Bool) (γ : ℝ) :
    oracleOp (Cslib.Quantum.ket t) γ (Cslib.Quantum.ket x) =
      (if x = t then Complex.exp (-Complex.I * γ) else 1) • Cslib.Quantum.ket x := by
  by_cases hx : x = t
  · subst hx
    simp [oracleOp, phaseShiftOp_self (Cslib.Quantum.norm_ket x)]
  · have hperp : ⟪Cslib.Quantum.ket t, Cslib.Quantum.ket x⟫_ℂ = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [dotProduct, Ne.symm hx]
    simp [oracleOp, phaseShiftOp_of_inner_zero (Cslib.Quantum.norm_ket t) hperp, hx]

end QubitsInstantiation

end Papers.arxiv_2105_09559

end
