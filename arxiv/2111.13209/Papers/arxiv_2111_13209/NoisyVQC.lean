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

public import Papers.arxiv_2111_13209.Pauli
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Noisy Variational Quantum Circuits and Gradient Vanishing Bounds

This module formalizes Section 2.2 (`main.tex`, lines 223–279) and
Lemma A.1 (`main.tex:650-660`) of *Mitigating Noise-Induced Gradient Vanishing in Variational
Quantum Algorithm Training* (`arXiv:2111.13209`):

* `VQCLayer`, `VQCLayer.unitary`, and `NoisyVQC`: the `L`-layer local-Pauli noisy VQC model
  with `U_l(θ_l) = exp(-i ∑_j (θ_{lj} H_{lj} + R_{lj}))` (`equ:uni_def`, `main.tex:231-233`)
  and `ρ_l = (𝒫^{⊗ n} ∘ 𝒰_l(θ_l))(ρ_{l-1})` (`main.tex:243-246`).
* `stateDeriv`: partial derivative `∂_{θ_{lm}} ρ_L`, proved via Duhamel's integral formula
  (`TauCeti.expFDeriv_apply_eq_integral`), together with **Lemma A.1** (`trace_stateDeriv`,
  `main.tex:650-660`).
* **Definition 2.4** (`cost0`, `cost0_eq_sum_eigenvalues`, `main.tex:255-258`) and
  **Proposition 2.1** (`deriv_cost0_eq_dot`, `main.tex:259-262`).
* **Lemma 2.2** (`exp_decay`, `main.tex:277-278`): exponential decay of state Pauli coefficients
  `‖a^l‖_∞ ≤ ‖a^l‖_2 ≤ q^l √(2^n - 1)` under physical noise, plus a counterexample when `q < 0`
  (`exp_decay_counterexample_negative_q`).
* **Lemma 2.1** (`grad_van_pauli_sharp`, `main.tex:266-272`): sharp gradient vanishing bound
  `‖g_{lm}^L‖_∞ ≤ ‖g_{lm}^L‖_2 ≤ 2 √(2^n - 1) N_{lm} ‖η_{lm}‖_∞ q^L`, together with a concrete
  1-qubit counterexample (`grad_van_pauli_literal_counterexample`) showing the literal
  `√(2^{n+1} - 2) q^{L+1}` bound fails for `equ:uni_def` with `L` noise layers, and the exact
  Wang-et-al. half-angle + pre-circuit-noise version (`grad_van_pauli_wang_convention`) where the
  literal `√(2^{n+1} - 2) q^{L+1}` bound holds verbatim.
-/

public section

namespace Papers.arxiv_2111_13209

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped ComplexOrder

/-- Update a single scalar parameter `(l, j)` of the `L × m` parameter array `θ` to `t`. -/
def updateParam {L m : ℕ} (θ : Fin L → Fin m → ℝ) (l : Fin L) (j : Fin m) (t : ℝ) :
    Fin L → Fin m → ℝ :=
  Function.update θ l (Function.update (θ l) j t)

/-- Updating parameter `(l, j)` to its current value leaves `θ` unchanged. -/
@[simp]
theorem updateParam_self {L m : ℕ} (θ : Fin L → Fin m → ℝ) (l : Fin L) (j : Fin m) :
    updateParam θ l j (θ l j) = θ := by
  simp [updateParam]

/-- Evaluating `updateParam θ l j t` at a different layer `k ≠ l` yields `θ k`. -/
theorem updateParam_apply_ne {L m : ℕ} (θ : Fin L → Fin m → ℝ) {l k : Fin L} (j : Fin m) (t : ℝ)
    (hkl : k ≠ l) : updateParam θ l j t k = θ k := by
  simp [updateParam, hkl]

/-- Evaluating `updateParam θ l j t` at layer `l` updates entry `j` to `t`. -/
@[simp]
theorem updateParam_apply_same {L m : ℕ} (θ : Fin L → Fin m → ℝ) (l : Fin L) (j : Fin m) (t : ℝ) :
    updateParam θ l j t l = Function.update (θ l) j t := by
  simp [updateParam]

/-- A single parameterized layer of an `n`-qubit VQC with `m` real parameters (`equ:uni_def`,
`main.tex:231-234`): `U_l(θ_l) = exp(-i ∑_j (θ_{lj} H_{lj} + R_{lj}))`. -/
@[ext]
structure VQCLayer (n m : ℕ) where
  /-- Parameterized Hermitian generators `H_{lj}`. -/
  H : Fin m → Matrix (QubitBasis n) (QubitBasis n) ℂ
  /-- Fixed Hermitian offset generators `R_{lj}`. -/
  R : Fin m → Matrix (QubitBasis n) (QubitBasis n) ℂ
  /-- Hermiticity of each `H_{lj}`. -/
  isHermitian_H : ∀ j, (H j).IsHermitian
  /-- Hermiticity of each `R_{lj}`. -/
  isHermitian_R : ∀ j, (R j).IsHermitian

/-- Total Hermitian generator `∑_j (θ_{lj} H_{lj} + R_{lj})` of a VQC layer (`equ:uni_def`). -/
noncomputable def VQCLayer.generator {n m : ℕ} (layer : VQCLayer n m) (θ : Fin m → ℝ) :
    Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  ∑ j : Fin m, ((θ j : ℂ) • layer.H j + layer.R j)

/-- Sum formula for `VQCLayer.generator`. -/
theorem VQCLayer.generator_eq_sum {n m : ℕ} (layer : VQCLayer n m) (θ : Fin m → ℝ) :
    layer.generator θ = ∑ j : Fin m, ((θ j : ℂ) • layer.H j + layer.R j) := by
  unfold VQCLayer.generator; rfl

/-- The layer generator is Hermitian for every real parameter vector `θ`. -/
theorem VQCLayer.generator_isHermitian {n m : ℕ} (layer : VQCLayer n m) (θ : Fin m → ℝ) :
    (layer.generator θ).IsHermitian := by
  unfold VQCLayer.generator
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (layer.isHermitian_H j).eq, (layer.isHermitian_R j).eq]

/-- Layer unitary `U_l(θ_l) = exp(-i ∑_j (θ_{lj} H_{lj} + R_{lj}))` (`equ:uni_def`,
`main.tex:231-233`). -/
noncomputable def VQCLayer.unitary {n m : ℕ} (layer : VQCLayer n m) (θ : Fin m → ℝ) :
    Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  NormedSpace.exp ((-Complex.I) • layer.generator θ)

/-- Matrix-exponential formula for `VQCLayer.unitary`. -/
theorem VQCLayer.unitary_eq_exp {n m : ℕ} (layer : VQCLayer n m) (θ : Fin m → ℝ) :
    layer.unitary θ = NormedSpace.exp ((-Complex.I) • layer.generator θ) := by
  unfold VQCLayer.unitary; rfl

/-- Exponential of `-i • G` for any Hermitian `G` is unitary. -/
theorem exp_neg_I_smul_mem_unitaryGroup {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : Matrix ι ι ℂ} (hG : G.IsHermitian) :
    NormedSpace.exp ((-Complex.I) • G) ∈ unitaryGroup ι ℂ := by
  open scoped Matrix.Norms.Operator in
  let _ : CompleteSpace (Matrix ι ι ℂ) := Matrix.linftyOpCompleteSpace
  let _ : ContinuousStar (Matrix ι ι ℂ) := Matrix.linftyOpContinuousStar ι ℂ
  have hskew : ((-Complex.I) • G)ᴴ = -((-Complex.I) • G) := by
    rw [Matrix.conjTranspose_smul, hG.eq, Complex.star_def, map_neg, Complex.conj_I, neg_neg,
      neg_smul, neg_neg]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, ← Matrix.exp_conjTranspose, hskew]
  exact Matrix.exp_mul_exp_neg ((-Complex.I) • G)

/-- Every VQC layer unitary belongs to `unitaryGroup (QubitBasis n) ℂ`. -/
theorem VQCLayer.unitary_mem_unitaryGroup {n m : ℕ} (layer : VQCLayer n m) (θ : Fin m → ℝ) :
    layer.unitary θ ∈ unitaryGroup (QubitBasis n) ℂ :=
  exp_neg_I_smul_mem_unitaryGroup (layer.generator_isHermitian θ)

/-- Unitary superoperator `𝒰_l(θ_l)(ρ) = U_l(θ_l) ρ U_l(θ_l)†` (`main.tex:229`). -/
noncomputable def VQCLayer.apply {n m : ℕ} (layer : VQCLayer n m) (θ : Fin m → ℝ)
    (ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  layer.unitary θ * ρ * (layer.unitary θ)ᴴ

/-- Conjugation formula for `VQCLayer.apply`. -/
theorem VQCLayer.apply_eq_conj {n m : ℕ} (layer : VQCLayer n m) (θ : Fin m → ℝ)
    (ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    layer.apply θ ρ = layer.unitary θ * ρ * (layer.unitary θ)ᴴ := by
  unfold VQCLayer.apply; rfl

/-- An `n`-qubit, `L`-layer noisy VQC with local Pauli channel noise (`main.tex:242-246`). -/
@[ext]
structure NoisyVQC (n L m : ℕ) where
  /-- Sequence of `L` parameterized unitary layers. -/
  layers : Fin L → VQCLayer n m
  /-- Local Pauli noise channel parameters applied after each layer. -/
  noise : LocalPauliParams
  /-- Initial `n`-qubit density matrix `ρ_0`. -/
  initState : Matrix (QubitBasis n) (QubitBasis n) ℂ
  /-- Proof that `initState` is a valid density matrix. -/
  isDensityMatrix_initState : IsDensityMatrix initState

/-- Single noisy layer `Ũ_l(θ_l)(ρ) = 𝒫^{⊗ n}(U_l(θ_l) ρ U_l(θ_l)†)` (`main.tex:244`). -/
noncomputable def NoisyVQC.noisyLayer {n L m : ℕ} (c : NoisyVQC n L m) (l : Fin L)
    (θl : Fin m → ℝ) (ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  localPauliChannel n c.noise ((c.layers l).apply θl ρ)

/-- Channel formula for `NoisyVQC.noisyLayer`. -/
theorem NoisyVQC.noisyLayer_eq_channel {n L m : ℕ} (c : NoisyVQC n L m) (l : Fin L)
    (θl : Fin m → ℝ) (ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ) :
    c.noisyLayer l θl ρ = localPauliChannel n c.noise ((c.layers l).apply θl ρ) := by
  unfold NoisyVQC.noisyLayer; rfl

/-- Intermediate state `ρ_k` after the first `k ≤ L` noisy layers (`main.tex:245`). -/
noncomputable def NoisyVQC.stateAt {n L m : ℕ} (c : NoisyVQC n L m) (θ : Fin L → Fin m → ℝ) :
    (k : ℕ) → k ≤ L → Matrix (QubitBasis n) (QubitBasis n) ℂ
  | 0, _ => c.initState
  | k + 1, hk => c.noisyLayer ⟨k, hk⟩ (θ ⟨k, hk⟩) (c.stateAt θ k (Nat.le_of_lt hk))

/-- Base step `ρ_0 = initState` of `NoisyVQC.stateAt`. -/
theorem NoisyVQC.stateAt_zero {n L m : ℕ} (c : NoisyVQC n L m) (θ : Fin L → Fin m → ℝ)
    (h0 : 0 ≤ L) : c.stateAt θ 0 h0 = c.initState := by
  unfold NoisyVQC.stateAt; rfl

/-- Inductive step `ρ_{k+1} = Ũ_k(θ_k)(ρ_k)` of `NoisyVQC.stateAt`. -/
theorem NoisyVQC.stateAt_succ {n L m : ℕ} (c : NoisyVQC n L m) (θ : Fin L → Fin m → ℝ)
    (k : ℕ) (hk : k + 1 ≤ L) :
    c.stateAt θ (k + 1) hk =
      c.noisyLayer ⟨k, hk⟩ (θ ⟨k, hk⟩) (c.stateAt θ k (Nat.le_of_lt hk)) := by
  conv_lhs => unfold NoisyVQC.stateAt

/-- Final output state `ρ_L` of the noisy VQC (`main.tex:246`). -/
noncomputable def NoisyVQC.outputState {n L m : ℕ} (c : NoisyVQC n L m)
    (θ : Fin L → Fin m → ℝ) : Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  c.stateAt θ L le_rfl

/-- `outputState` equals `stateAt` at depth `L`. -/
theorem NoisyVQC.outputState_eq_stateAt {n L m : ℕ} (c : NoisyVQC n L m)
    (θ : Fin L → Fin m → ℝ) : c.outputState θ = c.stateAt θ L le_rfl := by
  unfold NoisyVQC.outputState; rfl

/-- Every intermediate state `ρ_k` of a noisy VQC is a valid density matrix. -/
theorem NoisyVQC.isDensityMatrix_stateAt {n L m : ℕ} (c : NoisyVQC n L m)
    (θ : Fin L → Fin m → ℝ) : ∀ (k : ℕ) (hk : k ≤ L), IsDensityMatrix (c.stateAt θ k hk)
  | 0, _ => c.isDensityMatrix_initState
  | k + 1, hk => by
    have ih := c.isDensityMatrix_stateAt θ k (Nat.le_of_lt hk)
    exact localPauliChannel_isDensityMatrix n c.noise
      (ih.conj_unitary ((c.layers ⟨k, hk⟩).unitary_mem_unitaryGroup (θ ⟨k, hk⟩)))

/-- The final output state `ρ_L` of a noisy VQC is a valid density matrix. -/
theorem NoisyVQC.isDensityMatrix_outputState {n L m : ℕ} (c : NoisyVQC n L m)
    (θ : Fin L → Fin m → ℝ) : IsDensityMatrix (c.outputState θ) :=
  c.isDensityMatrix_stateAt θ L le_rfl

/-- Layerwise Pauli-norm propagation from an arbitrary initial bound `M₀`. -/
theorem NoisyVQC.norm_pauliCoeffVec_stateAt_le_of_init {n L m : ℕ} (c : NoisyVQC n L m)
    (θ : Fin L → Fin m → ℝ) {M₀ : ℝ} (hM₀ : ‖pauliCoeffVec c.initState‖ ≤ M₀) :
    ∀ (k : ℕ) (hk : k ≤ L),
      ‖pauliCoeffVec (c.stateAt θ k hk)‖ ≤ c.noise.contractionParam ^ k * M₀
  | 0, _ => by simpa [NoisyVQC.stateAt] using hM₀
  | k + 1, hk => by
    have ih := c.norm_pauliCoeffVec_stateAt_le_of_init θ hM₀ k (Nat.le_of_lt hk)
    have hρk := c.isDensityMatrix_stateAt θ k (Nat.le_of_lt hk)
    have hU := (c.layers ⟨k, hk⟩).unitary_mem_unitaryGroup (θ ⟨k, hk⟩)
    have hconj :
        ((c.layers ⟨k, hk⟩).apply (θ ⟨k, hk⟩) (c.stateAt θ k (Nat.le_of_lt hk))).IsHermitian :=
      (hρk.conj_unitary hU).posSemidef.isHermitian
    calc
      ‖pauliCoeffVec (c.stateAt θ (k + 1) hk)‖
        ≤ c.noise.contractionParam *
            ‖pauliCoeffVec ((c.layers ⟨k, hk⟩).apply (θ ⟨k, hk⟩)
              (c.stateAt θ k (Nat.le_of_lt hk)))‖ :=
          norm_pauliCoeffVec_localPauliChannel_le n c.noise hconj
      _ = c.noise.contractionParam * ‖pauliCoeffVec (c.stateAt θ k (Nat.le_of_lt hk))‖ := by
          rw [VQCLayer.apply, norm_pauliCoeffVec_conj_unitary hρk.posSemidef.isHermitian hU]
      _ ≤ c.noise.contractionParam * (c.noise.contractionParam ^ k * M₀) :=
          mul_le_mul_of_nonneg_left ih c.noise.contractionParam_nonneg
      _ = c.noise.contractionParam ^ (k + 1) * M₀ := by ring

/-! ### Lemma 2.2: Noise-Induced Exponential Decay of Pauli Coefficients (`main.tex:277-278`) -/

/-- **Lemma 2.2 (`exp-decay`, `main.tex:277-278`)** in absolute-value contraction form:
for every layer `k ≤ L`, `‖a^k‖_∞ ≤ ‖a^k‖_2 ≤ q_abs^k √(2^n - 1)`. -/
theorem NoisyVQC.exp_decay_abs {n L m : ℕ} (c : NoisyVQC n L m) (θ : Fin L → Fin m → ℝ)
    (k : ℕ) (hk : k ≤ L) :
    ‖pauliCoeff (c.stateAt θ k hk)‖ ≤ ‖pauliCoeffVec (c.stateAt θ k hk)‖ ∧
    ‖pauliCoeffVec (c.stateAt θ k hk)‖ ≤
      c.noise.contractionParam ^ k * Real.sqrt ((2 ^ n : ℝ) - 1) :=
  ⟨norm_pauliCoeff_le_norm_pauliCoeffVec _,
    c.norm_pauliCoeffVec_stateAt_le_of_init θ
      (norm_pauliCoeffVec_le_of_isDensityMatrix c.isDensityMatrix_initState) k hk⟩

/-- **Lemma 2.2 (`exp-decay`, `main.tex:277-278`)** under physical local Pauli noise (`IsPhysical`,
where `q = max {1 - 2q_Y - 2q_Z, 1 - 2q_X - 2q_Z, 1 - 2q_X - 2q_Y} ≥ 0`):
`‖a^k‖_∞ ≤ ‖a^k‖_2 ≤ q^k √(2^n - 1)`. -/
theorem NoisyVQC.exp_decay {n L m : ℕ} (c : NoisyVQC n L m) (hphys : c.noise.IsPhysical)
    (θ : Fin L → Fin m → ℝ) (k : ℕ) (hk : k ≤ L) :
    ‖pauliCoeff (c.stateAt θ k hk)‖ ≤ ‖pauliCoeffVec (c.stateAt θ k hk)‖ ∧
    ‖pauliCoeffVec (c.stateAt θ k hk)‖ ≤
      c.noise.noiseParam ^ k * Real.sqrt ((2 ^ n : ℝ) - 1) := by
  rw [← c.noise.contractionParam_eq_noiseParam hphys]
  exact c.exp_decay_abs θ k hk

/-- Counterexample showing that the literal `q = max {1 - 2q_Y - 2q_Z, ...}` in `main.tex:264`
without the physical nonnegativity condition violates Lemma 2.2 (`exp-decay`) at
`q_X = q_Y = q_Z = 1/3` (`q = -1/3 < 0`, `n = 1`, `L = 1`). -/
theorem exp_decay_counterexample_negative_q :
    ∃ (c : NoisyVQC 1 1 1) (θ : Fin 1 → Fin 1 → ℝ),
      c.noise.noiseParam = -(1 / 3 : ℝ) ∧
      ¬(‖pauliCoeffVec (c.outputState θ)‖ ≤
        c.noise.noiseParam ^ 1 * Real.sqrt ((2 ^ 1 : ℝ) - 1)) := by
  let p : LocalPauliParams :=
    { qX := 1 / 3, qY := 1 / 3, qZ := 1 / 3
      qX_nonneg := by norm_num, qY_nonneg := by norm_num, qZ_nonneg := by norm_num
      sum_le_one := by norm_num }
  let layer : VQCLayer 1 1 :=
    { H := fun _ ↦ 0, R := fun _ ↦ 0
      isHermitian_H := fun _ ↦ Matrix.isHermitian_zero
      isHermitian_R := fun _ ↦ Matrix.isHermitian_zero }
  let ρ₀ : Matrix (QubitBasis 1) (QubitBasis 1) ℂ :=
    pureState (WithLp.toLp 2 fun x : QubitBasis 1 ↦ if x 0 then 0 else 1)
  have hnorm : ‖(WithLp.toLp 2 fun x : QubitBasis 1 ↦ if x 0 then (0 : ℂ) else 1)‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ x : QubitBasis 1, ‖if x 0 then (0 : ℂ) else 1‖ ^ 2 = 1 := by
      have heq : (Finset.univ : Finset (QubitBasis 1)) =
          {fun _ ↦ false, fun _ ↦ true} := by
        ext f
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        cases hf : f 0
        · left; ext i; fin_cases i; exact hf
        · right; ext i; fin_cases i; exact hf
      rw [heq, Finset.sum_pair (by intro h; exact Bool.false_ne_true (congrFun h 0))]
      simp
    simp [hsum]
  let c : NoisyVQC 1 1 1 :=
    { layers := fun _ ↦ layer, noise := p, initState := ρ₀
      isDensityMatrix_initState := isDensityMatrix_pureState hnorm }
  have hq : c.noise.noiseParam = -(1 / 3 : ℝ) := by
    change p.noiseParam = -(1 / 3 : ℝ)
    rw [LocalPauliParams.noiseParam_eq]
    dsimp [p]
    norm_num
  refine ⟨c, fun _ _ ↦ 0, hq, ?_⟩
  rw [hq, pow_one]
  have hsqrt : Real.sqrt ((2 ^ 1 : ℝ) - 1) = 1 := by norm_num
  rw [hsqrt, mul_one]
  linarith [norm_nonneg (pauliCoeffVec (c.outputState (fun _ _ ↦ 0)))]

/-! ### Duhamel Derivative, Lemma A.1, Proposition 2.1, and Lemma 2.1 -/

/-- Partial derivative `∂_{θ_{lj}} ρ_L` of the noisy VQC output state, defined entrywise via
standard scalar differentiation `deriv` so that no matrix norm appears in its type signature. -/
noncomputable def NoisyVQC.stateDeriv {n L m : ℕ} (c : NoisyVQC n L m)
    (θ : Fin L → Fin m → ℝ) (l : Fin L) (j : Fin m) :
    Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  Matrix.of fun y z ↦ deriv (fun t ↦ c.outputState (updateParam θ l j t) y z) (θ l j)

section MatrixCalculus

open scoped Matrix.Norms.Operator

private theorem isHermitian_real_smul {ι : Type*}
    {G : Matrix ι ι ℂ} (hG : G.IsHermitian) (r : ℝ) : (r • G).IsHermitian := by
  have heq : r • G = (r : ℂ) • G := (Complex.coe_smul r G).symm
  rw [heq, Matrix.IsHermitian, Matrix.conjTranspose_smul, hG.eq, Complex.star_def,
    Complex.conj_ofReal]

/-- Helper: entrywise Duhamel derivative of unitary conjugation
`t ↦ exp(-i(A + t B)) ρ exp(-i(A + t B))†`, together with Hermiticity, tracelessness, and the
Pauli-norm bound. -/
private theorem hasDerivAt_unitaryConj_and_bound {n : ℕ}
    (A B ρ : Matrix (QubitBasis n) (QubitBasis n) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hρ : ρ.IsHermitian) (t₀ : ℝ) :
    let U : ℝ → Matrix (QubitBasis n) (QubitBasis n) ℂ :=
      fun t ↦ NormedSpace.exp ((-Complex.I) • (A + (t : ℂ) • B))
    ∃ D : Matrix (QubitBasis n) (QubitBasis n) ℂ,
      (∀ y z, HasDerivAt (fun t ↦ (U t * ρ * (U t)ᴴ) y z) (D y z) t₀) ∧
      D.IsHermitian ∧
      D.trace = 0 ∧
      ‖pauliCoeffVec D‖ ≤ 2 * (observableRank B : ℝ) * ‖pauliWeight B‖ * ‖pauliCoeffVec ρ‖ := by
  let _ : NormedAddCommGroup (Matrix (QubitBasis n) (QubitBasis n) ℂ) :=
    Matrix.linftyOpNormedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (QubitBasis n) (QubitBasis n) ℂ) := Matrix.linftyOpNormedSpace
  let _ : NormedRing (Matrix (QubitBasis n) (QubitBasis n) ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℝ (Matrix (QubitBasis n) (QubitBasis n) ℂ) := Matrix.linftyOpNormedAlgebra
  let _ : CompleteSpace (Matrix (QubitBasis n) (QubitBasis n) ℂ) := Matrix.linftyOpCompleteSpace
  let _ : ContinuousStar (Matrix (QubitBasis n) (QubitBasis n) ℂ) :=
    Matrix.linftyOpContinuousStar (QubitBasis n) ℂ
  intro U
  let G₀ : Matrix (QubitBasis n) (QubitBasis n) ℂ := A + (t₀ : ℂ) • B
  let X₀ : Matrix (QubitBasis n) (QubitBasis n) ℂ := (-Complex.I) • G₀
  let Y : Matrix (QubitBasis n) (QubitBasis n) ℂ := (-Complex.I) • B
  have hG₀ : G₀.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA.eq, hB.eq,
      Complex.star_def, Complex.conj_ofReal]
  have hlin1 := ((hasDerivAt_id t₀).smul_const B).const_add A
  have hlin2 := hlin1.const_smul (-Complex.I)
  have hlin_fn : ((-Complex.I) • fun x : ℝ ↦ A + id x • B) =
      fun t : ℝ ↦ (-Complex.I) • (A + (t : ℂ) • B) := by
    ext t y z
    change ((-Complex.I) • (A + t • B)) y z = ((-Complex.I) • (A + (t : ℂ) • B)) y z
    rw [← Complex.coe_smul t B]
  have hlin_val : (-Complex.I) • (1 : ℝ) • B = Y := by
    dsimp only [Y]; rw [one_smul]
  have hlin3 := hlin_val ▸ hlin_fn ▸ hlin2
  have hU_deriv := (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) X₀).comp_hasDerivAt t₀ hlin3
  let conjLM : Matrix (QubitBasis n) (QubitBasis n) ℂ →ₗ[ℝ]
      Matrix (QubitBasis n) (QubitBasis n) ℂ :=
    { toFun := Matrix.conjTranspose
      map_add' := Matrix.conjTranspose_add
      map_smul' := fun r M ↦ by
        change (r • M)ᴴ = r • Mᴴ
        rw [← Complex.coe_smul r M, Matrix.conjTranspose_smul, Complex.star_def,
          Complex.conj_ofReal, Complex.coe_smul] }
  let conjCLM := conjLM.toContinuousLinearMap
  have hUconj_deriv := conjCLM.hasFDerivAt.comp_hasDerivAt t₀ hU_deriv
  let D : Matrix (QubitBasis n) (QubitBasis n) ℂ :=
    TauCeti.expFDeriv ℝ X₀ Y * ρ * (U t₀)ᴴ + U t₀ * ρ * (TauCeti.expFDeriv ℝ X₀ Y)ᴴ
  have hprod_deriv := (hU_deriv.mul_const ρ).mul hUconj_deriv
  let V : ℝ → Matrix (QubitBasis n) (QubitBasis n) ℂ := fun s ↦ NormedSpace.exp ((1 - s) • X₀)
  let W : ℝ → Matrix (QubitBasis n) (QubitBasis n) ℂ := fun s ↦ NormedSpace.exp (s • X₀)
  have hV_unit : ∀ s : ℝ, V s ∈ unitaryGroup (QubitBasis n) ℂ := fun s ↦ by
    have heq : (1 - s) • X₀ = (-Complex.I) • ((1 - s) • G₀) := by
      dsimp only [X₀]
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_comm]
    have hVeq : V s = NormedSpace.exp ((-Complex.I) • ((1 - s) • G₀)) := by
      dsimp only [V]; rw [heq]
    rw [hVeq]
    exact exp_neg_I_smul_mem_unitaryGroup (isHermitian_real_smul hG₀ (1 - s))
  have hW_unit : ∀ s : ℝ, W s ∈ unitaryGroup (QubitBasis n) ℂ := fun s ↦ by
    have heq : s • X₀ = (-Complex.I) • (s • G₀) := by
      dsimp only [X₀]
      rw [← Complex.coe_smul, ← Complex.coe_smul, smul_comm]
    have hWeq : W s = NormedSpace.exp ((-Complex.I) • (s • G₀)) := by
      dsimp only [W]; rw [heq]
    rw [hWeq]
    exact exp_neg_I_smul_mem_unitaryGroup (isHermitian_real_smul hG₀ s)
  have hU₀_fac : ∀ s : ℝ, U t₀ = V s * W s := fun s ↦ by
    have hcomm : Commute ((1 - s) • X₀) (s • X₀) :=
      ((Commute.refl X₀).smul_left (1 - s)).smul_right s
    have hadd : (1 - s) • X₀ + s • X₀ = X₀ := by
      rw [← add_smul, sub_add_cancel, one_smul]
    calc
      U t₀ = NormedSpace.exp X₀ := rfl
      _ = NormedSpace.exp ((1 - s) • X₀ + s • X₀) := by rw [hadd]
      _ = V s * W s := NormedSpace.exp_add_of_commute hcomm
  have hV_cont : Continuous V :=
    NormedSpace.exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const)
  have hW_cont : Continuous W :=
    NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)
  have hInt := TauCeti.intervalIntegrable_exp_smul_mul_mul_exp_smul X₀ Y X₀
  have hFDeriv : TauCeti.expFDeriv ℝ X₀ Y = ∫ s in (0 : ℝ)..1, V s * Y * W s :=
    TauCeti.expFDeriv_apply_eq_integral X₀ Y
  let rightMulLM : Matrix (QubitBasis n) (QubitBasis n) ℂ →ₗ[ℝ]
      Matrix (QubitBasis n) (QubitBasis n) ℂ :=
    { toFun := fun M ↦ M * (ρ * (U t₀)ᴴ)
      map_add' := fun M₁ M₂ ↦ Matrix.add_mul M₁ M₂ _
      map_smul' := fun r M ↦ by simp }
  let rightMulCLM := rightMulLM.toContinuousLinearMap
  have hterm1 :
      TauCeti.expFDeriv ℝ X₀ Y * ρ * (U t₀)ᴴ =
        ∫ s in (0 : ℝ)..1, V s * Y * (W s * ρ * (W s)ᴴ) * (V s)ᴴ := by
    have h1 := (rightMulCLM.intervalIntegral_comp_comm hInt).symm
    have h1' : TauCeti.expFDeriv ℝ X₀ Y * ρ * (U t₀)ᴴ =
        ∫ s in (0 : ℝ)..1, (V s * Y * W s) * (ρ * (U t₀)ᴴ) := by
      rw [Matrix.mul_assoc, hFDeriv]
      exact h1
    rw [h1']
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [hU₀_fac s, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have hterm2 :
      U t₀ * ρ * (TauCeti.expFDeriv ℝ X₀ Y)ᴴ =
        (TauCeti.expFDeriv ℝ X₀ Y * ρ * (U t₀)ᴴ)ᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hρ.eq, Matrix.mul_assoc]
  let I : ℝ → Matrix (QubitBasis n) (QubitBasis n) ℂ := fun s ↦
    V s * (-Complex.I • (B * (W s * ρ * (W s)ᴴ) - (W s * ρ * (W s)ᴴ) * B)) * (V s)ᴴ
  have h1_cont : Continuous (fun s ↦ V s * Y * (W s * ρ * (W s)ᴴ) * (V s)ᴴ) :=
    ((hV_cont.mul (continuous_const (y := Y))).mul
      ((hW_cont.mul (continuous_const (y := ρ))).mul (conjCLM.continuous.comp hW_cont))).mul
      (conjCLM.continuous.comp hV_cont)
  have hInt1 := h1_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 1
  have hInt2 :=
    (conjCLM.continuous.comp h1_cont).intervalIntegrable (μ := MeasureTheory.volume) 0 1
  have hpt : ∀ s : ℝ,
      V s * Y * (W s * ρ * (W s)ᴴ) * (V s)ᴴ + (V s * Y * (W s * ρ * (W s)ᴴ) * (V s)ᴴ)ᴴ =
        I s := by
    intro s
    have hWρ : (W s * ρ * (W s)ᴴ).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, hρ.eq, Matrix.mul_assoc]
    have hYconj : Yᴴ = Complex.I • B := by
      simp only [Y, Matrix.conjTranspose_smul, hB.eq, Complex.star_def, map_neg,
        Complex.conj_I, neg_neg]
    have h2 :
        (V s * Y * (W s * ρ * (W s)ᴴ) * (V s)ᴴ)ᴴ =
          V s * ((W s * ρ * (W s)ᴴ) * (Complex.I • B)) * (V s)ᴴ := by
      have hsub1 : (V s * Y * (W s * ρ * (W s)ᴴ) * (V s)ᴴ)ᴴ =
          (V s)ᴴᴴ * (V s * Y * (W s * ρ * (W s)ᴴ))ᴴ := Matrix.conjTranspose_mul _ _
      have hsub2 : (V s * Y * (W s * ρ * (W s)ᴴ))ᴴ =
          (W s * ρ * (W s)ᴴ)ᴴ * (V s * Y)ᴴ := Matrix.conjTranspose_mul _ _
      have hsub3 : (V s * Y)ᴴ = Yᴴ * (V s)ᴴ := Matrix.conjTranspose_mul _ _
      rw [hsub1, hsub2, hsub3, Matrix.conjTranspose_conjTranspose, hWρ.eq, hYconj]
      simp only [Matrix.mul_assoc]
    rw [h2]
    let M := W s * ρ * (W s)ᴴ
    change V s * ((-Complex.I) • B) * M * (V s)ᴴ + V s * (M * (Complex.I • B)) * (V s)ᴴ =
      V s * ((-Complex.I) • (B * M - M * B)) * (V s)ᴴ
    calc
      V s * ((-Complex.I) • B) * M * (V s)ᴴ + V s * (M * (Complex.I • B)) * (V s)ᴴ
        = V s * ((-Complex.I) • (B * M)) * (V s)ᴴ + V s * (Complex.I • (M * B)) * (V s)ᴴ := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = V s * ((-Complex.I) • (B * M) + Complex.I • (M * B)) * (V s)ᴴ := by
          rw [Matrix.mul_add, Matrix.add_mul]
      _ = V s * ((-Complex.I) • (B * M - M * B)) * (V s)ᴴ := by
          congr 2
          rw [smul_sub, neg_smul, neg_smul, sub_neg_eq_add]
  have hD_int : D = ∫ s in (0 : ℝ)..1, I s := by
    have hconj_int :
        (∫ s in (0 : ℝ)..1, V s * Y * (W s * ρ * (W s)ᴴ) * (V s)ᴴ)ᴴ =
          ∫ s in (0 : ℝ)..1, (V s * Y * (W s * ρ * (W s)ᴴ) * (V s)ᴴ)ᴴ :=
      (conjCLM.intervalIntegral_comp_comm hInt1).symm
    calc
      D = (TauCeti.expFDeriv ℝ X₀ Y * ρ * (U t₀)ᴴ) +
            (TauCeti.expFDeriv ℝ X₀ Y * ρ * (U t₀)ᴴ)ᴴ := by rw [← hterm2]
      _ = (∫ s in (0 : ℝ)..1, V s * Y * (W s * ρ * (W s)ᴴ) * (V s)ᴴ) +
            ∫ s in (0 : ℝ)..1, (V s * Y * (W s * ρ * (W s)ᴴ) * (V s)ᴴ)ᴴ := by
          rw [hterm1, hconj_int]
      _ = ∫ s in (0 : ℝ)..1, (V s * Y * (W s * ρ * (W s)ᴴ) * (V s)ᴴ +
            (V s * Y * (W s * ρ * (W s)ᴴ) * (V s)ᴴ)ᴴ) :=
          (intervalIntegral.integral_add hInt1 hInt2).symm
      _ = ∫ s in (0 : ℝ)..1, I s :=
          intervalIntegral.integral_congr fun s _ ↦ hpt s
  have hI_cont : Continuous I := by
    have hEq : (fun s ↦ V s * Y * (W s * ρ * (W s)ᴴ) * (V s)ᴴ +
        conjCLM (V s * Y * (W s * ρ * (W s)ᴴ) * (V s)ᴴ)) = I := funext fun s ↦ hpt s
    exact hEq ▸ h1_cont.add (conjCLM.continuous.comp h1_cont)
  have hIntI := hI_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 1
  refine ⟨D, ?_, ?_, ?_, ?_⟩
  · intro y z
    let entryLM : Matrix (QubitBasis n) (QubitBasis n) ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun M ↦ M y z, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    exact entryLM.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t₀ hprod_deriv
  · rw [Matrix.IsHermitian, show D = (TauCeti.expFDeriv ℝ X₀ Y * ρ * (U t₀)ᴴ) +
      (TauCeti.expFDeriv ℝ X₀ Y * ρ * (U t₀)ᴴ)ᴴ by rw [← hterm2]]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_conjTranspose, add_comm]
  · have htr_const : HasDerivAt (fun t : ℝ ↦ (U t * ρ * (U t)ᴴ).trace) 0 t₀ := by
      have hconst : (fun t : ℝ ↦ (U t * ρ * (U t)ᴴ).trace) = fun _ ↦ ρ.trace := by
        ext t
        have hGt : (A + (t : ℂ) • B).IsHermitian := by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA.eq,
            hB.eq, Complex.star_def, Complex.conj_ofReal]
        have hUt := exp_neg_I_smul_mem_unitaryGroup hGt
        have hUU : (U t)ᴴ * U t = 1 := (Matrix.mem_unitaryGroup_iff').mp hUt
        rw [Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
      rw [hconst]
      exact hasDerivAt_const t₀ ρ.trace
    let trLM : Matrix (QubitBasis n) (QubitBasis n) ℂ →ₗ[ℝ] ℂ :=
      { toFun := Matrix.trace
        map_add' := Matrix.trace_add
        map_smul' := fun r M ↦ by simp [Matrix.trace_smul] }
    exact (trLM.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t₀ hprod_deriv).unique htr_const
  · let pLM : Matrix (QubitBasis n) (QubitBasis n) ℂ →ₗ[ℝ] EuclideanSpace ℝ (NonIdPauli n) :=
      { toFun := pauliCoeffVec
        map_add' := pauliCoeffVec_add
        map_smul' := fun r M ↦ by
          change pauliCoeffVec (r • M) = r • pauliCoeffVec M
          rw [← Complex.coe_smul r M]
          exact pauliCoeffVec_real_smul r M }
    let pCLM := pLM.toContinuousLinearMap
    have hp_int : pauliCoeffVec D = ∫ s in (0 : ℝ)..1, pauliCoeffVec (I s) := by
      rw [hD_int]
      exact (pCLM.intervalIntegral_comp_comm hIntI).symm
    rw [hp_int]
    have hbound : ∀ s ∈ Set.uIoc (0 : ℝ) 1,
        ‖pauliCoeffVec (I s)‖ ≤
          2 * (observableRank B : ℝ) * ‖pauliWeight B‖ * ‖pauliCoeffVec ρ‖ := by
      intro s _
      have hWρ : (W s * ρ * (W s)ᴴ).IsHermitian := by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hρ.eq, Matrix.mul_assoc]
      have hcommH : ∀ {M : Matrix (QubitBasis n) (QubitBasis n) ℂ}, M.IsHermitian →
          (-Complex.I • (B * M - M * B)).IsHermitian := by
        intro M hM
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hB.eq, hM.eq]
        simp only [Complex.star_def, map_neg, Complex.conj_I, neg_neg, smul_sub, neg_smul]
        abel
      calc
        ‖pauliCoeffVec (I s)‖
          = ‖pauliCoeffVec (-Complex.I • (B * (W s * ρ * (W s)ᴴ) - (W s * ρ * (W s)ᴴ) * B))‖ :=
            norm_pauliCoeffVec_conj_unitary (hcommH hWρ) (hV_unit s)
        _ ≤ 2 * (observableRank B : ℝ) * ‖pauliWeight B‖ * ‖pauliCoeffVec (W s * ρ * (W s)ᴴ)‖ :=
            norm_pauliCoeffVec_commutator_le hB hWρ
        _ = 2 * (observableRank B : ℝ) * ‖pauliWeight B‖ * ‖pauliCoeffVec ρ‖ := by
            rw [norm_pauliCoeffVec_conj_unitary hρ (hW_unit s)]
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const hbound

/-- Helper: entrywise differentiability propagates through `M ↦ A * M * B`. -/
private theorem hasDerivAt_mul_mul_apply {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) (f : ℝ → Matrix ι ι ℂ) (D : Matrix ι ι ℂ) (t₀ : ℝ)
    (hf : ∀ u v, HasDerivAt (fun t ↦ f t u v) (D u v) t₀) (y z : ι) :
    HasDerivAt (fun t ↦ (A * f t * B) y z) ((A * D * B) y z) t₀ := by
  simp only [Matrix.mul_apply]
  refine HasDerivAt.fun_sum fun v _ ↦ ?_
  refine (HasDerivAt.fun_sum fun u _ ↦ ?_).mul_const (B v z)
  exact (hf u v).const_mul (A y u)

/-- Helper: entrywise differentiability propagates through `localPauliChannel`. -/
private theorem hasDerivAt_localPauliChannel_apply {n : ℕ} (p : LocalPauliParams)
    (f : ℝ → Matrix (QubitBasis n) (QubitBasis n) ℂ)
    (D : Matrix (QubitBasis n) (QubitBasis n) ℂ) (t₀ : ℝ)
    (hf : ∀ u v, HasDerivAt (fun t ↦ f t u v) (D u v) t₀) (y z : QubitBasis n) :
    HasDerivAt (fun t ↦ localPauliChannel n p (f t) y z)
      (localPauliChannel n p D y z) t₀ := by
  let L : Matrix (QubitBasis n) (QubitBasis n) ℂ →ₗ[ℂ]
      Matrix (QubitBasis n) (QubitBasis n) ℂ :=
    { toFun := localPauliChannel n p
      map_add' := localPauliChannel_add n p
      map_smul' := localPauliChannel_smul n p }
  have hlin : ∀ M : Matrix (QubitBasis n) (QubitBasis n) ℂ,
      localPauliChannel n p M y z =
        ∑ u : QubitBasis n, ∑ v : QubitBasis n,
          M u v * localPauliChannel n p (Matrix.single u v (1 : ℂ)) y z := by
    intro M
    have hM : M = ∑ u : QubitBasis n, ∑ v : QubitBasis n,
        M u v • Matrix.single u v (1 : ℂ) := by
      ext a b
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single b]
        · simp
        · intro v _ hv; simp [hv]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · intro u _ hu
        exact Finset.sum_eq_zero fun v _ ↦ by simp [hu]
      · intro ha; exact absurd (Finset.mem_univ a) ha
    have hLM : L M = ∑ u : QubitBasis n, ∑ v : QubitBasis n,
        M u v • L (Matrix.single u v (1 : ℂ)) := by
      conv_lhs => rw [hM]
      rw [map_sum]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun v _ ↦ map_smul L _ _
    have hLyz := congrFun (congrFun hLM y) z
    simpa only [L, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul] using hLyz
  have hfn : (fun t ↦ localPauliChannel n p (f t) y z) =
      fun t ↦ ∑ u : QubitBasis n, ∑ v : QubitBasis n,
        f t u v * localPauliChannel n p (Matrix.single u v (1 : ℂ)) y z :=
    funext fun t ↦ hlin (f t)
  rw [hfn, hlin D]
  refine HasDerivAt.fun_sum fun u _ ↦ HasDerivAt.fun_sum fun v _ ↦ ?_
  exact (hf u v).mul_const _

/-- Helper: `c.stateAt (updateParam θ l j t) k hk` is independent of `t` whenever `k ≤ l`. -/
private theorem stateAt_updateParam_of_le {n L m : ℕ} (c : NoisyVQC n L m)
    (θ : Fin L → Fin m → ℝ) (l : Fin L) (j : Fin m) (t : ℝ) :
    ∀ (k : ℕ) (hk : k ≤ L), k ≤ l.1 →
      c.stateAt (updateParam θ l j t) k hk = c.stateAt θ k hk
  | 0, _, _ => rfl
  | k + 1, hk, hle => by
    have hlt : k < l.1 := Nat.lt_of_succ_le hle
    have hne : (⟨k, hk⟩ : Fin L) ≠ l := fun h ↦ Nat.ne_of_lt hlt (congrArg Fin.val h)
    simp only [NoisyVQC.stateAt, updateParam_apply_ne θ j t hne]
    rw [stateAt_updateParam_of_le c θ l j t k (Nat.le_of_lt hk) (Nat.le_of_lt hlt)]

/-- General entrywise derivative and Pauli-norm bound for intermediate states `c.stateAt`
given an initial bound `‖pauliCoeffVec c.initState‖ ≤ M₀`. -/
private theorem hasDerivAt_stateAt_and_bound_of_init {n L m : ℕ} (c : NoisyVQC n L m)
    (θ : Fin L → Fin m → ℝ) (l : Fin L) (j : Fin m)
    {M₀ : ℝ} (hM₀ : ‖pauliCoeffVec c.initState‖ ≤ M₀) :
    ∀ (k : ℕ) (hk : k ≤ L),
      ∃ D : Matrix (QubitBasis n) (QubitBasis n) ℂ,
        (∀ y z, HasDerivAt (fun t ↦ c.stateAt (updateParam θ l j t) k hk y z) (D y z) (θ l j)) ∧
        D.IsHermitian ∧
        D.trace = 0 ∧
        (l.1 < k →
          ‖pauliCoeffVec D‖ ≤
            2 * M₀ * (observableRank ((c.layers l).H j) : ℝ) *
              ‖pauliWeight ((c.layers l).H j)‖ * c.noise.contractionParam ^ k)
  | 0, hk => by
    refine ⟨0, ?_, Matrix.isHermitian_zero, Matrix.trace_zero _ _, fun h ↦ by omega⟩
    intro y z
    simpa [NoisyVQC.stateAt] using hasDerivAt_const (θ l j) (c.initState y z)
  | k + 1, hk => by
    have hk' : k ≤ L := Nat.le_of_lt hk
    rcases hasDerivAt_stateAt_and_bound_of_init c θ l j hM₀ k hk' with
      ⟨Dk, hDk_deriv, hDk_herm, hDk_tr, hDk_bound⟩
    by_cases hlt : k < l.1
    · refine ⟨0, ?_, Matrix.isHermitian_zero, Matrix.trace_zero _ _, fun h ↦ by omega⟩
      intro y z
      have hconst : (fun t ↦ c.stateAt (updateParam θ l j t) (k + 1) hk y z) =
          fun _ ↦ c.stateAt θ (k + 1) hk y z :=
        funext fun t ↦ congrFun (congrFun
          (stateAt_updateParam_of_le c θ l j t (k + 1) hk (Nat.succ_le_of_lt hlt)) y) z
      rw [hconst]
      exact hasDerivAt_const (θ l j) _
    · by_cases heq : k = l.1
      · have hfin : (⟨k, hk⟩ : Fin L) = l := Fin.ext heq
        let ρk := c.stateAt θ k hk'
        have hρk := c.isDensityMatrix_stateAt θ k hk'
        let A : Matrix (QubitBasis n) (QubitBasis n) ℂ :=
          (∑ i ∈ Finset.univ.erase j, ((θ l i : ℂ) • (c.layers l).H i + (c.layers l).R i)) +
            (c.layers l).R j
        have hA : A.IsHermitian := by
          refine Matrix.IsHermitian.add ?_ ((c.layers l).isHermitian_R j)
          rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
            Complex.conj_ofReal, ((c.layers l).isHermitian_H i).eq,
            ((c.layers l).isHermitian_R i).eq]
        have hgen : ∀ t : ℝ, (c.layers l).generator (Function.update (θ l) j t) =
            A + (t : ℂ) • (c.layers l).H j := by
          intro t
          unfold VQCLayer.generator
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
          have herase :
              ∑ i ∈ Finset.univ.erase j,
                (((Function.update (θ l) j t i : ℝ) : ℂ) • (c.layers l).H i + (c.layers l).R i) =
              ∑ i ∈ Finset.univ.erase j,
                ((θ l i : ℂ) • (c.layers l).H i + (c.layers l).R i) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          rw [herase, Function.update_self]
          dsimp only [A]
          abel
        rcases hasDerivAt_unitaryConj_and_bound A ((c.layers l).H j) ρk hA
            ((c.layers l).isHermitian_H j) hρk.posSemidef.isHermitian (θ l j) with
          ⟨D₀, hD₀_deriv, hD₀_herm, hD₀_tr, hD₀_bound⟩
        let D₁ := localPauliChannel n c.noise D₀
        refine ⟨D₁, ?_, localPauliChannel_isHermitian n c.noise hD₀_herm,
          by rw [trace_localPauliChannel, hD₀_tr], fun _ ↦ ?_⟩
        · intro y z
          have hfunc : (fun t : ℝ ↦ c.stateAt (updateParam θ l j t) (k + 1) hk y z) =
              fun t : ℝ ↦ localPauliChannel n c.noise
                (NormedSpace.exp ((-Complex.I) • (A + (t : ℂ) • (c.layers l).H j)) * ρk *
                  (NormedSpace.exp ((-Complex.I) • (A + (t : ℂ) • (c.layers l).H j)))ᴴ) y z := by
            ext t
            have hprev := stateAt_updateParam_of_le c θ l j t k hk' (le_of_eq heq)
            simp only [NoisyVQC.stateAt, hfin, updateParam_apply_same, hprev, NoisyVQC.noisyLayer,
              VQCLayer.apply, VQCLayer.unitary, hgen t]
            rfl
          rw [hfunc]
          exact hasDerivAt_localPauliChannel_apply c.noise _ D₀ (θ l j) hD₀_deriv y z
        · have hρk_bound := c.norm_pauliCoeffVec_stateAt_le_of_init θ hM₀ k hk'
          calc
            ‖pauliCoeffVec D₁‖
              ≤ c.noise.contractionParam * ‖pauliCoeffVec D₀‖ :=
                norm_pauliCoeffVec_localPauliChannel_le n c.noise hD₀_herm
            _ ≤ c.noise.contractionParam *
                  (2 * (observableRank ((c.layers l).H j) : ℝ) *
                    ‖pauliWeight ((c.layers l).H j)‖ * ‖pauliCoeffVec ρk‖) :=
                mul_le_mul_of_nonneg_left hD₀_bound c.noise.contractionParam_nonneg
            _ ≤ c.noise.contractionParam *
                  (2 * (observableRank ((c.layers l).H j) : ℝ) *
                    ‖pauliWeight ((c.layers l).H j)‖ *
                    (c.noise.contractionParam ^ k * M₀)) := by
                refine mul_le_mul_of_nonneg_left ?_ c.noise.contractionParam_nonneg
                exact mul_le_mul_of_nonneg_left hρk_bound (by positivity)
            _ = 2 * M₀ * (observableRank ((c.layers l).H j) : ℝ) *
                  ‖pauliWeight ((c.layers l).H j)‖ * c.noise.contractionParam ^ (k + 1) := by ring
      · have hgt : l.1 < k := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm heq)
        have hne : (⟨k, hk⟩ : Fin L) ≠ l := fun h ↦ Nat.ne_of_gt hgt (congrArg Fin.val h)
        have hUk := (c.layers ⟨k, hk⟩).unitary_mem_unitaryGroup (θ ⟨k, hk⟩)
        let D₁ := c.noisyLayer ⟨k, hk⟩ (θ ⟨k, hk⟩) Dk
        have hconjH : ((c.layers ⟨k, hk⟩).apply (θ ⟨k, hk⟩) Dk).IsHermitian := by
          rw [VQCLayer.apply, Matrix.IsHermitian, Matrix.conjTranspose_mul,
            Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hDk_herm.eq,
            Matrix.mul_assoc]
        have hconjTr : ((c.layers ⟨k, hk⟩).apply (θ ⟨k, hk⟩) Dk).trace = 0 := by
          have hUU : ((c.layers ⟨k, hk⟩).unitary (θ ⟨k, hk⟩))ᴴ *
              (c.layers ⟨k, hk⟩).unitary (θ ⟨k, hk⟩) = 1 := by
            simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff').mp hUk
          rw [VQCLayer.apply, Matrix.trace_mul_cycle, hUU, Matrix.one_mul, hDk_tr]
        have htrD₁ : D₁.trace = 0 := by
          change (localPauliChannel n c.noise _).trace = 0
          rw [trace_localPauliChannel, hconjTr]
        refine ⟨D₁, ?_, localPauliChannel_isHermitian n c.noise hconjH, htrD₁, fun _ ↦ ?_⟩
        · intro y z
          have hfunc : (fun t : ℝ ↦ c.stateAt (updateParam θ l j t) (k + 1) hk y z) =
              fun t : ℝ ↦ localPauliChannel n c.noise
                ((c.layers ⟨k, hk⟩).unitary (θ ⟨k, hk⟩) *
                  c.stateAt (updateParam θ l j t) k hk' *
                  ((c.layers ⟨k, hk⟩).unitary (θ ⟨k, hk⟩))ᴴ) y z := by
            ext t
            simp only [NoisyVQC.stateAt, updateParam_apply_ne θ j t hne, NoisyVQC.noisyLayer,
              VQCLayer.apply]
          rw [hfunc]
          have hconj_deriv : ∀ u v, HasDerivAt
              (fun t : ℝ ↦ ((c.layers ⟨k, hk⟩).unitary (θ ⟨k, hk⟩) *
                c.stateAt (updateParam θ l j t) k hk' *
                ((c.layers ⟨k, hk⟩).unitary (θ ⟨k, hk⟩))ᴴ) u v)
              (((c.layers ⟨k, hk⟩).apply (θ ⟨k, hk⟩) Dk) u v) (θ l j) := fun u v ↦
            hasDerivAt_mul_mul_apply _ _ _ Dk (θ l j) hDk_deriv u v
          exact hasDerivAt_localPauliChannel_apply c.noise _ _ (θ l j) hconj_deriv y z
        · have ih := hDk_bound hgt
          calc
            ‖pauliCoeffVec D₁‖
              ≤ c.noise.contractionParam *
                  ‖pauliCoeffVec ((c.layers ⟨k, hk⟩).apply (θ ⟨k, hk⟩) Dk)‖ :=
                norm_pauliCoeffVec_localPauliChannel_le n c.noise hconjH
            _ = c.noise.contractionParam * ‖pauliCoeffVec Dk‖ := by
                rw [VQCLayer.apply, norm_pauliCoeffVec_conj_unitary hDk_herm hUk]
            _ ≤ c.noise.contractionParam *
                  (2 * M₀ * (observableRank ((c.layers l).H j) : ℝ) *
                    ‖pauliWeight ((c.layers l).H j)‖ * c.noise.contractionParam ^ k) :=
                mul_le_mul_of_nonneg_left ih c.noise.contractionParam_nonneg
            _ = 2 * M₀ * (observableRank ((c.layers l).H j) : ℝ) *
                  ‖pauliWeight ((c.layers l).H j)‖ * c.noise.contractionParam ^ (k + 1) := by ring

/-- Entrywise differentiability of the noisy VQC output state `ρ_L` with derivative `stateDeriv`. -/
theorem NoisyVQC.hasDerivAt_outputState_apply {n L m : ℕ} (c : NoisyVQC n L m)
    (θ : Fin L → Fin m → ℝ) (l : Fin L) (j : Fin m) (y z : QubitBasis n) :
    HasDerivAt (fun t ↦ c.outputState (updateParam θ l j t) y z)
      (c.stateDeriv θ l j y z) (θ l j) := by
  rcases hasDerivAt_stateAt_and_bound_of_init c θ l j
      (norm_pauliCoeffVec_le_of_isDensityMatrix c.isDensityMatrix_initState) L le_rfl with
    ⟨D, hD, _, _, _⟩
  have hEq : c.stateDeriv θ l j = D := by
    ext u v
    exact (hD u v).deriv
  rw [hEq]
  exact hD y z

/-- The partial derivative `∂_{θ_{lj}} ρ_L` is Hermitian. -/
theorem NoisyVQC.isHermitian_stateDeriv {n L m : ℕ} (c : NoisyVQC n L m)
    (θ : Fin L → Fin m → ℝ) (l : Fin L) (j : Fin m) :
    (c.stateDeriv θ l j).IsHermitian := by
  rcases hasDerivAt_stateAt_and_bound_of_init c θ l j
      (norm_pauliCoeffVec_le_of_isDensityMatrix c.isDensityMatrix_initState) L le_rfl with
    ⟨D, hD, hH, _, _⟩
  have hEq : c.stateDeriv θ l j = D := by
    ext u v
    exact (hD u v).deriv
  rwa [hEq]

/-- **Lemma A.1 (`lemma:tl_dr`, `main.tex:650-660`, Traceless derivative of the quantum state)**:
For a variational circuit with local Pauli channel noise, `Tr(∂_{θ_{lj}} ρ_L) = 0`. -/
theorem NoisyVQC.trace_stateDeriv {n L m : ℕ} (c : NoisyVQC n L m)
    (θ : Fin L → Fin m → ℝ) (l : Fin L) (j : Fin m) :
    (c.stateDeriv θ l j).trace = 0 := by
  rcases hasDerivAt_stateAt_and_bound_of_init c θ l j
      (norm_pauliCoeffVec_le_of_isDensityMatrix c.isDensityMatrix_initState) L le_rfl with
    ⟨D, hD, _, htr, _⟩
  have hEq : c.stateDeriv θ l j = D := by
    ext u v
    exact (hD u v).deriv
  rwa [hEq]

/-- **Lemma 2.1 (`lemma:grad_van_pauli`)** generalized to any initial Pauli-norm bound `M₀`. -/
theorem NoisyVQC.grad_van_pauli_of_init {n L m : ℕ} (c : NoisyVQC n L m)
    (θ : Fin L → Fin m → ℝ) (l : Fin L) (j : Fin m)
    {M₀ : ℝ} (hM₀ : ‖pauliCoeffVec c.initState‖ ≤ M₀) :
    ‖pauliCoeffVec (c.stateDeriv θ l j)‖ ≤
      2 * M₀ * (observableRank ((c.layers l).H j) : ℝ) *
        ‖pauliWeight ((c.layers l).H j)‖ * c.noise.contractionParam ^ L := by
  rcases hasDerivAt_stateAt_and_bound_of_init c θ l j hM₀ L le_rfl with
    ⟨D, hD, _, _, hbound⟩
  have hEq : c.stateDeriv θ l j = D := by
    ext u v
    exact (hD u v).deriv
  rw [hEq]
  exact hbound l.2

/-- Explicit exponential formula for a single-qubit `X`-rotation on `QubitBasis 1`:
`exp(-i θ σ_X) = cos(θ) • 1 - i sin(θ) • σ_X`. -/
theorem exp_neg_I_smul_pauliX_one (t : ℝ) :
    NormedSpace.exp ((-Complex.I) • ((t : ℂ) • hermPauliString 1 (fun _ ↦ true, fun _ ↦ false))) =
      (Real.cos t : ℂ) • (1 : Matrix (QubitBasis 1) (QubitBasis 1) ℂ) -
        (Complex.I * Real.sin t) • hermPauliString 1 (fun _ ↦ true, fun _ ↦ false) := by
  let _ : CompleteSpace (Matrix (QubitBasis 1) (QubitBasis 1) ℂ) := Matrix.linftyOpCompleteSpace
  let X₁ : Matrix (QubitBasis 1) (QubitBasis 1) ℂ :=
    hermPauliString 1 (fun _ ↦ true, fun _ ↦ false)
  have hX2 : X₁ * X₁ = 1 := hermPauliString_mul_self 1 _
  let F : ℝ → Matrix (QubitBasis 1) (QubitBasis 1) ℂ := fun u ↦
    (Real.cos u : ℂ) • 1 - (Complex.I * Real.sin u) • X₁
  let H : ℝ → Matrix (QubitBasis 1) (QubitBasis 1) ℂ := fun u ↦
    NormedSpace.exp (u • (Complex.I • X₁)) * F u
  have hH0 : H 0 = 1 := by simp [H, F]
  have hderiv : ∀ u : ℝ, HasDerivAt H 0 u := by
    intro u
    have hE : HasDerivAt (fun v : ℝ ↦ NormedSpace.exp (v • (Complex.I • X₁)))
        (NormedSpace.exp (u • (Complex.I • X₁)) * (Complex.I • X₁)) u :=
      hasDerivAt_exp_smul_const (Complex.I • X₁) u
    have hF : HasDerivAt F
        ((-Real.sin u : ℂ) • 1 - (Complex.I * Real.cos u) • X₁) u := by
      have hc : HasDerivAt (fun v : ℝ ↦ (Real.cos v : ℂ)) (-(Real.sin u : ℂ)) u := by
        simpa using (Real.hasDerivAt_cos u).ofReal_comp
      have hs : HasDerivAt (fun v : ℝ ↦ Complex.I * (Real.sin v : ℂ))
          (Complex.I * (Real.cos u : ℂ)) u := by
        simpa using ((Real.hasDerivAt_sin u).ofReal_comp).const_mul Complex.I
      exact (hc.smul_const (1 : Matrix (QubitBasis 1) (QubitBasis 1) ℂ)).sub (hs.smul_const X₁)
    have hmul : HasDerivAt H
        (NormedSpace.exp (u • (Complex.I • X₁)) * (Complex.I • X₁) * F u +
          NormedSpace.exp (u • (Complex.I • X₁)) *
            ((-Real.sin u : ℂ) • 1 - (Complex.I * Real.cos u) • X₁)) u :=
      hE.mul hF
    have hzero :
        NormedSpace.exp (u • (Complex.I • X₁)) * (Complex.I • X₁) * F u +
          NormedSpace.exp (u • (Complex.I • X₁)) *
            ((-Real.sin u : ℂ) • 1 - (Complex.I * Real.cos u) • X₁) = 0 := by
      have hcalc :
          (Complex.I • X₁) * F u +
            ((-Real.sin u : ℂ) • 1 - (Complex.I * Real.cos u) • X₁) = 0 := by
        simp only [F, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, hX2,
          smul_smul]
        ext y z
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.zero_apply]
        have hi : Complex.I * Complex.I = -1 := Complex.I_mul_I
        linear_combination -(Real.sin u : ℂ) * (1 : Matrix (QubitBasis 1) (QubitBasis 1) ℂ) y z * hi
      rw [Matrix.mul_assoc, ← Matrix.mul_add, hcalc, Matrix.mul_zero]
    rwa [hzero] at hmul
  have hHt : H t = 1 := by
    have hconst := is_const_of_deriv_eq_zero (fun u ↦ (hderiv u).differentiableAt)
      (fun u ↦ (hderiv u).deriv) t 0
    rw [hconst, hH0]
  have hneg : (-Complex.I) • ((t : ℂ) • X₁) = -(t • (Complex.I • X₁)) := by
    rw [← Complex.coe_smul, neg_smul, smul_comm]
  have hinv : NormedSpace.exp ((-Complex.I) • ((t : ℂ) • X₁)) *
      NormedSpace.exp (t • (Complex.I • X₁)) = 1 := by
    rw [hneg]
    exact Matrix.exp_neg_mul_exp _
  calc
    NormedSpace.exp ((-Complex.I) • ((t : ℂ) • X₁))
      = NormedSpace.exp ((-Complex.I) • ((t : ℂ) • X₁)) * 1 := (Matrix.mul_one _).symm
    _ = NormedSpace.exp ((-Complex.I) • ((t : ℂ) • X₁)) * H t := by rw [hHt]
    _ = (NormedSpace.exp ((-Complex.I) • ((t : ℂ) • X₁)) *
          NormedSpace.exp (t • (Complex.I • X₁))) * F t := by
        simp only [H, Matrix.mul_assoc]
    _ = 1 * F t := by rw [hinv]
    _ = F t := Matrix.one_mul _

end MatrixCalculus

/-- Differentiability of `t ↦ Tr(ρ_L(t) O).re` with derivative `Tr((∂_{θ_{lj}} ρ_L) O).re`. -/
theorem NoisyVQC.hasDerivAt_trace_mul_re {n L m : ℕ} (c : NoisyVQC n L m)
    (O : Matrix (QubitBasis n) (QubitBasis n) ℂ)
    (θ : Fin L → Fin m → ℝ) (l : Fin L) (j : Fin m) :
    HasDerivAt (fun t ↦ (c.outputState (updateParam θ l j t) * O).trace.re)
      ((c.stateDeriv θ l j * O).trace.re) (θ l j) := by
  have hC : HasDerivAt (fun t ↦ (c.outputState (updateParam θ l j t) * O).trace)
      (c.stateDeriv θ l j * O).trace (θ l j) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine HasDerivAt.fun_sum fun y _ ↦ HasDerivAt.fun_sum fun z _ ↦ ?_
    exact (c.hasDerivAt_outputState_apply θ l j y z).mul_const (O z y)
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt (θ l j) hC

/-- Differentiability of each Pauli coefficient `a^L_p(t)` with derivative
`g^L_p = pauliCoeff (∂ ρ_L) p`. -/
theorem NoisyVQC.hasDerivAt_pauliCoeff {n L m : ℕ} (c : NoisyVQC n L m)
    (θ : Fin L → Fin m → ℝ) (l : Fin L) (j : Fin m) (p : NonIdPauli n) :
    HasDerivAt (fun t ↦ pauliCoeff (c.outputState (updateParam θ l j t)) p)
      (pauliCoeff (c.stateDeriv θ l j) p) (θ l j) := by
  have h := c.hasDerivAt_trace_mul_re (hermPauliString n p.1) θ l j
  have hfn : (fun t ↦ (c.outputState (updateParam θ l j t) * hermPauliString n p.1).trace.re) =
      fun t ↦ pauliCoeff (c.outputState (updateParam θ l j t)) p :=
    funext fun t ↦ (pauliCoeff_apply _ p).symm
  rw [hfn, ← pauliCoeff_apply] at h
  exact h

/-- **Definition 2.4 (`main.tex:255-258`, Cost function of the local noisy circuit)**:
`C_0(θ) = Tr(ρ_L(θ) O)`. -/
noncomputable def NoisyVQC.cost0 {n L m : ℕ} (c : NoisyVQC n L m)
    (O : Matrix (QubitBasis n) (QubitBasis n) ℂ) (θ : Fin L → Fin m → ℝ) : ℝ :=
  (c.outputState θ * O).trace.re

/-- **Definition 2.4 eigendecomposition identity (`main.tex:256`)**:
For any Hermitian observable `O` with eigenbasis `|i⟩` and eigenvalues `λ_i`,
`Tr(ρ O).re = ∑_i λ_i p_i`, where `p_i = Tr(ρ |i⟩⟨i|).re` is the measurement probability. -/
theorem trace_mul_re_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ O : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) (hO : O.IsHermitian) :
    (ρ * O).trace.re =
      ∑ i : ι, hO.eigenvalues i * (ρ * pureState (hO.eigenvectorBasis i)).trace.re := by
  have hspec := hO.spectral_theorem
  let U : Matrix ι ι ℂ := (hO.eigenvectorUnitary : Matrix ι ι ℂ)
  let D : Matrix ι ι ℂ := Matrix.diagonal (RCLike.ofReal ∘ hO.eigenvalues)
  have hOeq : O = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hspec
  have hOsum : O = ∑ i : ι, (hO.eigenvalues i : ℂ) • pureState (hO.eigenvectorBasis i) := by
    ext y z
    have h1 : O y z = (U * D * Uᴴ) y z := congrFun (congrFun hOeq y) z
    rw [h1, Matrix.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hUD : (U * D) y i = U y i * (hO.eigenvalues i : ℂ) := by
      dsimp only [D]
      rw [Matrix.mul_diagonal]
      rfl
    have hbasis : (hO.eigenvectorBasis i).ofLp y = U y i := rfl
    have hbasis' : (hO.eigenvectorBasis i).ofLp z = U z i := rfl
    rw [hUD, Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, pureState_apply,
      hbasis, hbasis']
    ring
  have hmul : ρ * O =
      ∑ i : ι, (hO.eigenvalues i : ℂ) • (ρ * pureState (hO.eigenvectorBasis i)) := by
    conv_lhs => rw [hOsum]
    rw [Matrix.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Matrix.mul_smul _ _ _
  rw [hmul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.trace_smul, smul_eq_mul,
    ← ofReal_trace_mul_re hρ (posSemidef_pureState _).isHermitian,
    ← Complex.ofReal_mul, Complex.ofReal_re, Complex.ofReal_re]

/-- **Definition 2.4 (`main.tex:256`)** specialized to `NoisyVQC.cost0`. -/
theorem NoisyVQC.cost0_eq_sum_eigenvalues {n L m : ℕ} (c : NoisyVQC n L m)
    {O : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hO : O.IsHermitian)
    (θ : Fin L → Fin m → ℝ) :
    c.cost0 O θ =
      ∑ i : QubitBasis n,
        hO.eigenvalues i * (c.outputState θ * pureState (hO.eigenvectorBasis i)).trace.re :=
  trace_mul_re_eq_sum_eigenvalues (c.isDensityMatrix_outputState θ).posSemidef.isHermitian hO

/-- **Proposition 2.1 (`main.tex:259-262`, Gradient of cost function `C_0`)**:
For any parameter `θ_{lj}` in the noisy VQC, `∂_{θ_{lj}} C_0 = g^L · w`, where `g^L` is the
Pauli coefficient of `∂_{θ_{lj}} ρ_L` and `2^n w` is the Pauli coefficient of `O`. -/
theorem NoisyVQC.hasDerivAt_cost0 {n L m : ℕ} (c : NoisyVQC n L m)
    {O : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hO : O.IsHermitian)
    (θ : Fin L → Fin m → ℝ) (l : Fin L) (j : Fin m) :
    HasDerivAt (fun t ↦ c.cost0 O (updateParam θ l j t))
      (∑ p : NonIdPauli n, pauliCoeff (c.stateDeriv θ l j) p * pauliWeight O p) (θ l j) := by
  have h := c.hasDerivAt_trace_mul_re O θ l j
  have hdot := trace_traceless_mul_re_eq (c.isHermitian_stateDeriv θ l j)
    (c.trace_stateDeriv θ l j) hO
  rwa [hdot] at h

/-- **Proposition 2.1 (`main.tex:259-262`)** in `deriv` form:
`∂_{θ_{lj}} C_0 = ∑_{p ≠ 0} g^L_p w_p`. -/
theorem NoisyVQC.deriv_cost0_eq_dot {n L m : ℕ} (c : NoisyVQC n L m)
    {O : Matrix (QubitBasis n) (QubitBasis n) ℂ} (hO : O.IsHermitian)
    (θ : Fin L → Fin m → ℝ) (l : Fin L) (j : Fin m) :
    deriv (fun t ↦ c.cost0 O (updateParam θ l j t)) (θ l j) =
      ∑ p : NonIdPauli n, pauliCoeff (c.stateDeriv θ l j) p * pauliWeight O p :=
  (c.hasDerivAt_cost0 hO θ l j).deriv

/-- **Lemma 2.1 (`lemma:grad_van_pauli`, `main.tex:266-272`, sharp repaired bound)** for the
paper's exact circuit `equ:uni_def` with `L` local Pauli noise layers:
`‖g_{lm}^L‖_∞ ≤ ‖g_{lm}^L‖_2 ≤ 2 √(2^n - 1) N_{lm} ‖η_{lm}‖_∞ q_abs^L`. -/
theorem NoisyVQC.grad_van_pauli_sharp_abs {n L m : ℕ} (c : NoisyVQC n L m)
    (θ : Fin L → Fin m → ℝ) (l : Fin L) (j : Fin m) :
    ‖pauliCoeff (c.stateDeriv θ l j)‖ ≤ ‖pauliCoeffVec (c.stateDeriv θ l j)‖ ∧
    ‖pauliCoeffVec (c.stateDeriv θ l j)‖ ≤
      2 * Real.sqrt ((2 ^ n : ℝ) - 1) * (observableRank ((c.layers l).H j) : ℝ) *
        ‖pauliWeight ((c.layers l).H j)‖ * c.noise.contractionParam ^ L :=
  ⟨norm_pauliCoeff_le_norm_pauliCoeffVec _,
    c.grad_van_pauli_of_init θ l j
      (norm_pauliCoeffVec_le_of_isDensityMatrix c.isDensityMatrix_initState)⟩

/-- **Lemma 2.1 (`lemma:grad_van_pauli`, `main.tex:266-272`, sharp repaired bound)** under
physical local Pauli noise (`IsPhysical`, using `q = noiseParam`):
`‖g_{lm}^L‖_∞ ≤ ‖g_{lm}^L‖_2 ≤ 2 √(2^n - 1) N_{lm} ‖η_{lm}‖_∞ q^L`. -/
theorem NoisyVQC.grad_van_pauli_sharp {n L m : ℕ} (c : NoisyVQC n L m)
    (hphys : c.noise.IsPhysical) (θ : Fin L → Fin m → ℝ) (l : Fin L) (j : Fin m) :
    ‖pauliCoeff (c.stateDeriv θ l j)‖ ≤ ‖pauliCoeffVec (c.stateDeriv θ l j)‖ ∧
    ‖pauliCoeffVec (c.stateDeriv θ l j)‖ ≤
      2 * Real.sqrt ((2 ^ n : ℝ) - 1) * (observableRank ((c.layers l).H j) : ℝ) *
        ‖pauliWeight ((c.layers l).H j)‖ * c.noise.noiseParam ^ L := by
  rw [← c.noise.contractionParam_eq_noiseParam hphys]
  exact c.grad_van_pauli_sharp_abs θ l j

/-- **Counterexample to the literal constant in Lemma 2.1 (`lemma:grad_van_pauli`,
`main.tex:266-272`)**: for `n = 1`, `L = 1`, physical depolarizing noise `q_X = q_Y = q_Z = 1/8`
(`q = 1/2 ∈ (0, 1)`), `ρ_0 = |0⟩⟨0|`, and `H_{11} = σ_X` (`N_{11} = 1`, `‖η_{11}‖_∞ = 1`),
we have `‖g_{11}^1‖_2 = 1`, whereas the literal RHS is
`√(2^{1+1} - 2) * N_{11} * ‖η_{11}‖_∞ * q^{1+1} = √2 / 4 < 1`. -/
theorem grad_van_pauli_literal_counterexample :
    ∃ (c : NoisyVQC 1 1 1) (θ : Fin 1 → Fin 1 → ℝ),
      c.noise.IsPhysical ∧
      0 < c.noise.noiseParam ∧ c.noise.noiseParam < 1 ∧
      ‖pauliCoeffVec (c.stateDeriv θ 0 0)‖ = 1 ∧
      ¬(‖pauliCoeffVec (c.stateDeriv θ 0 0)‖ ≤
        Real.sqrt ((2 ^ (1 + 1) : ℝ) - 2) * (observableRank ((c.layers 0).H 0) : ℝ) *
          ‖pauliWeight ((c.layers 0).H 0)‖ * c.noise.noiseParam ^ (1 + 1)) := by
  let pX : PauliIndex 1 := (fun _ ↦ true, fun _ ↦ false)
  let pY : PauliIndex 1 := (fun _ ↦ true, fun _ ↦ true)
  let pZ : PauliIndex 1 := (fun _ ↦ false, fun _ ↦ true)
  let X₁ : Matrix (QubitBasis 1) (QubitBasis 1) ℂ := hermPauliString 1 pX
  let Y₁ : Matrix (QubitBasis 1) (QubitBasis 1) ℂ := hermPauliString 1 pY
  let Z₁ : Matrix (QubitBasis 1) (QubitBasis 1) ℂ := hermPauliString 1 pZ
  let p : LocalPauliParams :=
    { qX := 1 / 8, qY := 1 / 8, qZ := 1 / 8
      qX_nonneg := by norm_num, qY_nonneg := by norm_num, qZ_nonneg := by norm_num
      sum_le_one := by norm_num }
  let layer : VQCLayer 1 1 :=
    { H := fun _ ↦ X₁, R := fun _ ↦ 0
      isHermitian_H := fun _ ↦ hermPauliString_isHermitian 1 pX
      isHermitian_R := fun _ ↦ Matrix.isHermitian_zero }
  let ket0 : EuclideanSpace ℂ (QubitBasis 1) :=
    WithLp.toLp 2 fun x : QubitBasis 1 ↦ if x 0 then 0 else 1
  have huniv1 : (Finset.univ : Finset (QubitBasis 1)) = {fun _ ↦ false, fun _ ↦ true} := by
    ext f
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    cases hf : f 0
    · left; ext i; fin_cases i; exact hf
    · right; ext i; fin_cases i; exact hf
  have hket0 : ‖ket0‖ = 1 := by
    rw [EuclideanSpace.norm_eq, huniv1,
      Finset.sum_pair (by intro h; exact Bool.false_ne_true (congrFun h 0))]
    simp [ket0]
  let ρ₀ := pureState ket0
  let c : NoisyVQC 1 1 1 :=
    { layers := fun _ ↦ layer, noise := p, initState := ρ₀
      isDensityMatrix_initState := isDensityMatrix_pureState hket0 }
  have hρ₀_eq : ρ₀ = ((2 : ℂ)⁻¹) • ((1 : Matrix (QubitBasis 1) (QubitBasis 1) ℂ) + Z₁) := by
    ext y z
    simp only [ρ₀, pureState_apply, ket0, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Z₁,
      hermPauliString_apply, Fin.prod_univ_one]
    cases hy : y 0 <;> cases hz : z 0
    · have hyz : y = z := by ext i; fin_cases i; change y 0 = z 0; rw [hy, hz]
      subst hyz; simp [pZ, pauliZ_apply]; norm_num
    · have hyz : y ≠ z := fun h ↦ Bool.false_ne_true (hy.symm.trans ((congrFun h 0).trans hz))
      simp [pZ, Matrix.one_apply_ne hyz, pauliZ_apply]
    · have hyz : y ≠ z := fun h ↦ Bool.false_ne_true (hz.symm.trans ((congrFun h 0).symm.trans hy))
      simp [pZ, Matrix.one_apply_ne hyz, pauliZ_apply]
    · have hyz : y = z := by ext i; fin_cases i; change y 0 = z 0; rw [hy, hz]
      subst hyz; simp [pZ, pauliZ_apply]
  have hXZ : X₁ * Z₁ * X₁ = -Z₁ := by
    have h := hermPauliString_conj_hermPauliString 1 pX pZ
    simpa [X₁, Z₁, pX, pZ, Fin.prod_univ_one, signVal_true] using h
  have hXZY : X₁ * Z₁ = -Complex.I • Y₁ := by
    ext y z
    rw [Matrix.mul_apply, huniv1,
      Finset.sum_pair (by intro h; exact Bool.false_ne_true (congrFun h 0))]
    simp only [X₁, Z₁, Y₁, Matrix.smul_apply, smul_eq_mul, hermPauliString_apply,
      Fin.prod_univ_one, pX, pZ, pY, singlePauli_tf, singlePauli_ft, singlePauli_tt]
    cases y 0 <;> cases z 0 <;> simp [pauliX_apply, pauliZ_apply, pauliY_apply]
  have hZX : Z₁ * X₁ = Complex.I • Y₁ := by
    have h := congrArg Matrix.conjTranspose hXZY
    rw [Matrix.conjTranspose_mul, (hermPauliString_isHermitian 1 pX).eq,
      (hermPauliString_isHermitian 1 pZ).eq, Matrix.conjTranspose_smul,
      (hermPauliString_isHermitian 1 pY).eq] at h
    simpa [Complex.star_def] using h
  have hout : ∀ t : ℝ, c.outputState (updateParam (fun _ _ ↦ 0) 0 0 t) =
      ((2 : ℂ)⁻¹) • ((1 : Matrix (QubitBasis 1) (QubitBasis 1) ℂ) +
        (((1 / 2 : ℝ) * Real.cos (2 * t) : ℝ) : ℂ) • Z₁ -
        (((1 / 2 : ℝ) * Real.sin (2 * t) : ℝ) : ℂ) • Y₁) := by
    intro t
    have hgen : layer.generator (Function.update (fun _ : Fin 1 ↦ (0 : ℝ)) 0 t) = (t : ℂ) • X₁ := by
      simp [VQCLayer.generator, layer]
    have hU : layer.unitary (Function.update (fun _ : Fin 1 ↦ (0 : ℝ)) 0 t) =
        (Real.cos t : ℂ) • 1 - (Complex.I * Real.sin t) • X₁ := by
      rw [VQCLayer.unitary, hgen]
      exact exp_neg_I_smul_pauliX_one t
    have hUconj : (layer.unitary (Function.update (fun _ : Fin 1 ↦ (0 : ℝ)) 0 t))ᴴ =
        (Real.cos t : ℂ) • 1 + (Complex.I * Real.sin t) • X₁ := by
      rw [hU, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one, (hermPauliString_isHermitian 1 pX).eq]
      simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul,
        neg_smul, sub_neg_eq_add]
      rfl
    have hconjZ :
        layer.apply (Function.update (fun _ : Fin 1 ↦ (0 : ℝ)) 0 t) Z₁ =
          (Real.cos (2 * t) : ℂ) • Z₁ - (Real.sin (2 * t) : ℂ) • Y₁ := by
      rw [VQCLayer.apply, hUconj, hU]
      have hexp :
          ((Real.cos t : ℂ) • 1 - (Complex.I * Real.sin t) • X₁) * Z₁ *
            ((Real.cos t : ℂ) • 1 + (Complex.I * Real.sin t) • X₁) =
            ((Real.cos t : ℂ) ^ 2) • Z₁ +
              ((Real.cos t : ℂ) * (Complex.I * Real.sin t)) • (Z₁ * X₁ - X₁ * Z₁) +
              (-((Complex.I * Real.sin t) ^ 2)) • (X₁ * Z₁ * X₁) := by
        simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.mul_one, smul_smul, smul_sub]
        ext y z
        simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      rw [hexp, hXZ, hZX, hXZY]
      have hcos2 : (Real.cos (2 * t) : ℂ) = (Real.cos t : ℂ) ^ 2 - (Real.sin t : ℂ) ^ 2 := by
        exact_mod_cast Real.cos_two_mul' t
      have hsin2 : (Real.sin (2 * t) : ℂ) = 2 * (Real.sin t : ℂ) * (Real.cos t : ℂ) := by
        exact_mod_cast Real.sin_two_mul t
      rw [hcos2, hsin2]
      ext y z
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
        smul_eq_mul]
      have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (Real.sin t : ℂ) ^ 2 * Z₁ y z * hi2 +
        2 * (Real.cos t : ℂ) * (Real.sin t : ℂ) * Y₁ y z * hi2
    have hconj1 : layer.apply (Function.update (fun _ : Fin 1 ↦ (0 : ℝ)) 0 t) 1 = 1 := by
      rw [VQCLayer.apply, Matrix.mul_one]
      simpa [Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff.mp (layer.unitary_mem_unitaryGroup _))
    have hUρ :
        layer.apply (Function.update (fun _ : Fin 1 ↦ (0 : ℝ)) 0 t) ρ₀ =
          ((2 : ℂ)⁻¹) • (1 + (Real.cos (2 * t) : ℂ) • Z₁ - (Real.sin (2 * t) : ℂ) • Y₁) := by
      rw [hρ₀_eq, VQCLayer.apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul]
      change ((2 : ℂ)⁻¹) • (layer.apply _ 1 + layer.apply _ Z₁) = _
      rw [hconj1, hconjZ, add_sub_assoc]
    have hchan1 : localPauliChannel 1 p (1 : Matrix (QubitBasis 1) (QubitBasis 1) ℂ) = 1 := by
      have h := localPauliChannel_hermPauliString 1 p (0, 0)
      rw [hermPauliString_zero, Fin.prod_univ_one] at h
      have hev : p.eigenval (0 : Bool) (0 : Bool) = 1 := p.eigenval_ff
      simpa [hev] using h
    have hchanZ : localPauliChannel 1 p Z₁ = ((1 / 2 : ℝ) : ℂ) • Z₁ := by
      have h := localPauliChannel_hermPauliString 1 p pZ
      rw [Fin.prod_univ_one] at h
      have hev : p.eigenval (pZ.1 0) (pZ.2 0) = 1 / 2 := by
        change p.eigenval false true = 1 / 2
        rw [p.eigenval_ft]; dsimp [p]; norm_num
      simpa [Z₁, hev] using h
    have hchanY : localPauliChannel 1 p Y₁ = ((1 / 2 : ℝ) : ℂ) • Y₁ := by
      have h := localPauliChannel_hermPauliString 1 p pY
      rw [Fin.prod_univ_one] at h
      have hev : p.eigenval (pY.1 0) (pY.2 0) = 1 / 2 := by
        change p.eigenval true true = 1 / 2
        rw [p.eigenval_tt]; dsimp [p]; norm_num
      simpa [Y₁, hev] using h
    change localPauliChannel 1 p
      (layer.apply (Function.update (fun _ : Fin 1 ↦ (0 : ℝ)) 0 t) ρ₀) = _
    rw [hUρ, localPauliChannel_smul, sub_eq_add_neg, localPauliChannel_add, localPauliChannel_add,
      ← neg_one_smul ℂ, localPauliChannel_smul, localPauliChannel_smul, localPauliChannel_smul,
      hchan1, hchanZ, hchanY]
    congr 1
    ext y z
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_mul]
    ring
  have hderiv0 : c.stateDeriv (fun _ _ ↦ 0) 0 0 = (-(1 / 2 : ℝ) : ℂ) • Y₁ := by
    ext y z
    rw [NoisyVQC.stateDeriv, Matrix.of_apply]
    have hfun : (fun t ↦ c.outputState (updateParam (fun _ _ ↦ 0) 0 0 t) y z) =
        fun t ↦ (2 : ℂ)⁻¹ * ((1 : Matrix (QubitBasis 1) (QubitBasis 1) ℂ) y z +
          ((1 / 2 : ℝ) * Real.cos (2 * t) : ℂ) * Z₁ y z -
          ((1 / 2 : ℝ) * Real.sin (2 * t) : ℂ) * Y₁ y z) := by
      ext t
      rw [hout t]
      simp [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply]
    rw [hfun]
    have hcos : HasDerivAt (fun t : ℝ ↦ ((1 / 2 : ℝ) * Real.cos (2 * t) : ℂ)) 0 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.cos (2 * t))
          ((1 / 2 : ℝ) * (-Real.sin (2 * 0) * (2 * 1))) 0 :=
        ((Real.hasDerivAt_cos (2 * 0)).comp 0 ((hasDerivAt_id 0).const_mul 2)).const_mul (1 / 2)
      simpa using h1.ofReal_comp
    have hsin : HasDerivAt (fun t : ℝ ↦ ((1 / 2 : ℝ) * Real.sin (2 * t) : ℂ)) 1 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.sin (2 * t))
          ((1 / 2 : ℝ) * (Real.cos (2 * 0) * (2 * 1))) 0 :=
        ((Real.hasDerivAt_sin (2 * 0)).comp 0 ((hasDerivAt_id 0).const_mul 2)).const_mul (1 / 2)
      simpa using h1.ofReal_comp
    have htot :
        HasDerivAt (fun t : ℝ ↦ (2 : ℂ)⁻¹ *
          ((1 : Matrix (QubitBasis 1) (QubitBasis 1) ℂ) y z +
            ((1 / 2 : ℝ) * Real.cos (2 * t) : ℂ) * Z₁ y z -
            ((1 / 2 : ℝ) * Real.sin (2 * t) : ℂ) * Y₁ y z))
          ((2 : ℂ)⁻¹ * (0 + 0 * Z₁ y z - 1 * Y₁ y z)) 0 :=
      (((hasDerivAt_const (0 : ℝ) _).add (hcos.mul_const (Z₁ y z))).sub
        (hsin.mul_const (Y₁ y z))).const_mul (2 : ℂ)⁻¹
    rw [htot.deriv]
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    ring
  have hnorm_g : ‖pauliCoeffVec (c.stateDeriv (fun _ _ ↦ 0) 0 0)‖ = 1 := by
    rw [hderiv0]
    have hYH : ((-(1 / 2 : ℝ) : ℂ) • Y₁).IsHermitian := by
      have heq : (-(1 / 2 : ℝ) : ℂ) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [heq, Matrix.IsHermitian, Matrix.conjTranspose_smul, (hermPauliString_isHermitian 1 pY).eq,
        Complex.star_def, Complex.conj_ofReal]
    have hparse := trace_sq_re_eq_pauliCoeff hYH
    have htr0 : ((-(1 / 2 : ℝ) : ℂ) • Y₁).trace = 0 := by
      rw [Matrix.trace_smul, trace_hermPauliString 1 pY]
      have hne : pY ≠ (0, 0) :=
        fun h ↦ Bool.false_ne_true (congrFun (congrArg Prod.fst h) 0).symm
      simp [hne]
    have hsq : (((-(1 / 2 : ℝ) : ℂ) • Y₁) * ((-(1 / 2 : ℝ) : ℂ) • Y₁)).trace.re = 1 / 2 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hermPauliString_mul_self 1 pY,
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      norm_num
    rw [hsq, htr0, Complex.zero_re, zero_pow two_ne_zero, zero_add] at hparse
    have hsq1 : ‖pauliCoeffVec ((-(1 / 2 : ℝ) : ℂ) • Y₁)‖ ^ 2 = 1 := by linarith
    nlinarith [norm_nonneg (pauliCoeffVec ((-(1 / 2 : ℝ) : ℂ) • Y₁))]
  have hpX_ne : pX ≠ (0, 0) :=
    fun h ↦ Bool.false_ne_true (congrFun (congrArg Prod.fst h) 0).symm
  have hrank : observableRank X₁ = 1 := observableRank_hermPauliString hpX_ne
  have hinf : ‖pauliWeight X₁‖ = 1 := norm_pauliWeight_hermPauliString hpX_ne
  have hq : p.noiseParam = 1 / 2 := by
    rw [LocalPauliParams.noiseParam_eq]; dsimp [p]; norm_num
  have hphys : p.IsPhysical := by
    rw [LocalPauliParams.isPhysical_iff]; dsimp [p]; norm_num
  refine ⟨c, fun _ _ ↦ 0, hphys, by rw [show c.noise = p from rfl, hq]; norm_num,
    by rw [show c.noise = p from rfl, hq]; norm_num, hnorm_g, ?_⟩
  change ¬(‖pauliCoeffVec (c.stateDeriv (fun _ _ ↦ 0) 0 0)‖ ≤
    Real.sqrt ((2 ^ (1 + 1) : ℝ) - 2) * (observableRank X₁ : ℝ) *
      ‖pauliWeight X₁‖ * p.noiseParam ^ (1 + 1))
  rw [hnorm_g, hrank, hinf, hq]
  have hsqrt2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  intro hle
  norm_num at hle
  linarith

/-- **Lemma 2.1 (`lemma:grad_van_pauli`, Wang et al. 2020 convention)**:
When an initial noise channel `𝒫^{⊗ n}` is applied before layer 1 and each parameterized unitary
uses the half-angle generator `exp(-(i/2) ∑_j (θ_{lj} H_{lj} + R_{lj}))`, the literal bound
`‖g_{lm}^L‖_∞ ≤ ‖g_{lm}^L‖_2 ≤ √(2^{n+1} - 2) N_{lm} ‖η_{lm}‖_∞ q^{L+1}` holds verbatim. -/
theorem grad_van_pauli_wang_convention {n L m : ℕ} (c : NoisyVQC n L m)
    (hphys : c.noise.IsPhysical) (θ : Fin L → Fin m → ℝ) (l : Fin L) (j : Fin m) :
    let cWang : NoisyVQC n L m :=
      { layers := fun k ↦
          { H := fun i ↦ ((1 / 2 : ℝ) : ℂ) • (c.layers k).H i
            R := fun i ↦ ((1 / 2 : ℝ) : ℂ) • (c.layers k).R i
            isHermitian_H := fun i ↦ by
              rw [Matrix.IsHermitian, Matrix.conjTranspose_smul,
                ((c.layers k).isHermitian_H i).eq, Complex.star_def, Complex.conj_ofReal]
            isHermitian_R := fun i ↦ by
              rw [Matrix.IsHermitian, Matrix.conjTranspose_smul,
                ((c.layers k).isHermitian_R i).eq, Complex.star_def, Complex.conj_ofReal] }
        noise := c.noise
        initState := localPauliChannel n c.noise c.initState
        isDensityMatrix_initState :=
          localPauliChannel_isDensityMatrix n c.noise c.isDensityMatrix_initState }
    ‖pauliCoeff (cWang.stateDeriv θ l j)‖ ≤ ‖pauliCoeffVec (cWang.stateDeriv θ l j)‖ ∧
    ‖pauliCoeffVec (cWang.stateDeriv θ l j)‖ ≤
      Real.sqrt ((2 ^ (n + 1) : ℝ) - 2) * (observableRank ((c.layers l).H j) : ℝ) *
        ‖pauliWeight ((c.layers l).H j)‖ * c.noise.noiseParam ^ (L + 1) := by
  intro cWang
  refine ⟨norm_pauliCoeff_le_norm_pauliCoeffVec _, ?_⟩
  have hqeq : c.noise.contractionParam = c.noise.noiseParam :=
    c.noise.contractionParam_eq_noiseParam hphys
  have hq0 : 0 ≤ c.noise.noiseParam := by rw [← hqeq]; exact c.noise.contractionParam_nonneg
  have hinit_pauli :
      ‖pauliCoeffVec cWang.initState‖ ≤
        c.noise.noiseParam * Real.sqrt ((2 ^ n : ℝ) - 1) := by
    calc
      ‖pauliCoeffVec (localPauliChannel n c.noise c.initState)‖
        ≤ c.noise.contractionParam * ‖pauliCoeffVec c.initState‖ :=
          norm_pauliCoeffVec_localPauliChannel_le n c.noise
            c.isDensityMatrix_initState.posSemidef.isHermitian
      _ ≤ c.noise.noiseParam * Real.sqrt ((2 ^ n : ℝ) - 1) := by
          rw [hqeq]
          exact mul_le_mul_of_nonneg_left
            (norm_pauliCoeffVec_le_of_isDensityMatrix c.isDensityMatrix_initState) hq0
  have hbound := cWang.grad_van_pauli_of_init θ l j hinit_pauli
  have hH_eq : (cWang.layers l).H j = ((1 / 2 : ℝ) : ℂ) • (c.layers l).H j := rfl
  have hhalf_rank : observableRank ((cWang.layers l).H j) = observableRank ((c.layers l).H j) := by
    rw [hH_eq]
    exact observableRank_real_smul (by norm_num) _
  have hhalf_norm : ‖pauliWeight ((cWang.layers l).H j)‖ =
      (1 / 2 : ℝ) * ‖pauliWeight ((c.layers l).H j)‖ := by
    rw [hH_eq]
    have heq : pauliWeight (((1 / 2 : ℝ) : ℂ) • (c.layers l).H j) =
        (1 / 2 : ℝ) • pauliWeight ((c.layers l).H j) :=
      funext fun p ↦ pauliWeight_real_smul (1 / 2) _ p
    rw [heq, norm_smul, Real.norm_of_nonneg (by norm_num)]
  rw [hhalf_rank, hhalf_norm, show cWang.noise = c.noise from rfl, hqeq] at hbound
  have hsqrt_le : Real.sqrt ((2 ^ n : ℝ) - 1) ≤ Real.sqrt ((2 ^ (n + 1) : ℝ) - 2) := by
    refine Real.sqrt_le_sqrt ?_
    have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    rw [pow_succ]
    linarith
  calc
    ‖pauliCoeffVec (cWang.stateDeriv θ l j)‖
      ≤ 2 * (c.noise.noiseParam * Real.sqrt ((2 ^ n : ℝ) - 1)) *
          (observableRank ((c.layers l).H j) : ℝ) *
          ((1 / 2 : ℝ) * ‖pauliWeight ((c.layers l).H j)‖) *
          c.noise.noiseParam ^ L := hbound
    _ = Real.sqrt ((2 ^ n : ℝ) - 1) * (observableRank ((c.layers l).H j) : ℝ) *
          ‖pauliWeight ((c.layers l).H j)‖ * c.noise.noiseParam ^ (L + 1) := by ring
    _ ≤ Real.sqrt ((2 ^ (n + 1) : ℝ) - 2) * (observableRank ((c.layers l).H j) : ℝ) *
          ‖pauliWeight ((c.layers l).H j)‖ * c.noise.noiseParam ^ (L + 1) := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 _)
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        refine mul_le_mul_of_nonneg_right hsqrt_le (Nat.cast_nonneg _)

end Papers.arxiv_2111_13209
