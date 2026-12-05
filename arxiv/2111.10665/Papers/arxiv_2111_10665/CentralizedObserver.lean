module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Mohammadi, Mehdi Rahmati, Hafiz
   Malik, "Location-aware Beamforming for MIMO-enabled UAV Communications: An Unknown Input
   Observer Approach", arXiv:2111.10665 (v1), https://arxiv.org/abs/2111.10665. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Nonautonomous.DiscreteObserver.Basic
public import PaperLib.Dynamics.Nonautonomous.DiscreteObserver.Stability
public import Papers.arxiv_2111_10665.CommunicationModel
public import Papers.arxiv_2111_10665.KinematicModel

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Centralized Unknown Input Observer for UAV Networks

This module formalizes Section III ("The Centralized UIO for UAV Networks") of Mohammadi,
Rahmati, and Malik (`arXiv:2111.10665v1`), connecting the discrete-time UAV kinematic model,
general $\ell_\infty$-gain unknown input observer (UIO) synthesis and stability theory, and
zero-forcing mmWave transmit beamforming.

## Main declarations

* **Observer architecture and synthesis LMIs**: `uioPredictStep`, `perfOutput`,
  `uavObserverLmiMatrix`, `uavPerfLmiMatrix`, `IsUavObserverLmiSolution`, `uavObserverGain`,
  `uavObserverState`, `inputEstMatrix`, `inputEstMatrix_injective`,
  `l2_opNorm_inputEstMatrix_leftMoorePenrose`, `uioInputEstimate`, and
  `uioInputEstimate_eq_observerInputEstimate`.
* **State tracking and $\ell_\infty$-gain performance (Proposition 1)**:
  `proposition_state_existence` (LMI feasibility with $\sqrt{\mu}$ proportional to `‖H‖`),
  `proposition_state_gues` (global uniform exponential stability for zero input),
  `proposition_state_linf_zero_init` (zero-initial-error $\ell_\infty$ bound), and
  `proposition_state_linf_asymptotic` (asymptotic $\ell_\infty$ bound for arbitrary initial error).
* **Unknown input reconstruction (Repaired Proposition 2)**:
  `proposition_input_repaired` (asymptotic reconstruction error bound
  `3 * ‖(inputEstMatrix ΔT).leftMoorePenrose‖ * √μ * ‖W‖_∞` restoring the omitted pseudoinverse
  operator norm factor) and `proposition_input_sharp` (tight factor `2` exploiting the zero lower
  block of `inputEstMatrix ΔT`).
* **Angular position extraction and beamforming link**:
  `estimatedAngle`, `estimatedAngle_mem_Icc`, `cos_estimatedAngle`,
  `abs_cos_estimatedAngle_sub_le`, `estimatedAngle_lipschitz_cos_on_ball`,
  `estimatedAngle_mem_Ioo_of_lt`, and `beamformer_zero_forcing_of_estimatedAngles`.

## Formalization Notes

* **Proposition 2 (`arXiv:2111.10665v1`, Section III)**: the stated asymptotic unknown input
  reconstruction bound `limsup_{k → ∞} ‖W_hat_k - W_k‖ ≤ 3 γ γ_W` omits the factor
  `‖G†‖ = ‖(inputEstMatrix ΔT).leftMoorePenrose‖` (which scales inversely with the sampling
  intervals `ΔT_i`). Both the repaired bound with factor `3` (`proposition_input_repaired`) and
  the tight bound with factor `2` (`proposition_input_sharp`) are proved here.
-/

public section

namespace Papers.arxiv_2111_10665

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator
open PaperLib

/-! ### 1. Observer Architecture and LMI Definitions -/

section ObserverArchitecture

/-- One prediction step `Q Xhat + L Y` of the centralized discrete-time UIO. -/
@[expose] noncomputable def uioPredictStep {N : ℕ} (Q L : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)
    (Xhat Y : EuclideanSpace ℝ (Fin (2 * N))) : EuclideanSpace ℝ (Fin (2 * N)) :=
  Q.toEuclideanLin Xhat + L.toEuclideanLin Y

/-- Definitional unfolding of `uioPredictStep`. -/
theorem uioPredictStep_def {N : ℕ} (Q L : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)
    (Xhat Y : EuclideanSpace ℝ (Fin (2 * N))) :
    uioPredictStep Q L Xhat Y = Q.toEuclideanLin Xhat + L.toEuclideanLin Y :=
  rfl

/-- Coordinatewise evaluation of `uioPredictStep`. -/
@[simp]
theorem uioPredictStep_apply {N : ℕ} (Q L : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)
    (Xhat Y : EuclideanSpace ℝ (Fin (2 * N))) (i : Fin (2 * N)) :
    uioPredictStep Q L Xhat Y i = (Q *ᵥ Xhat.ofLp) i + (L *ᵥ Y.ofLp) i := by
  simp [uioPredictStep, Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Performance output vector `H (Xhat - X)` weighting the state tracking error. -/
@[expose] noncomputable def perfOutput {N q : ℕ} (H : Matrix (Fin q) (Fin (2 * N)) ℝ)
    (X Xhat : EuclideanSpace ℝ (Fin (2 * N))) : EuclideanSpace ℝ (Fin q) :=
  H.toEuclideanLin (Xhat - X)

/-- Definitional unfolding of `perfOutput`. -/
theorem perfOutput_def {N q : ℕ} (H : Matrix (Fin q) (Fin (2 * N)) ℝ)
    (X Xhat : EuclideanSpace ℝ (Fin (2 * N))) :
    perfOutput H X Xhat = H.toEuclideanLin (Xhat - X) :=
  rfl

/-- Coordinatewise evaluation of `perfOutput`. -/
@[simp]
theorem perfOutput_apply {N q : ℕ} (H : Matrix (Fin q) (Fin (2 * N)) ℝ)
    (X Xhat : EuclideanSpace ℝ (Fin (2 * N))) (i : Fin q) :
    perfOutput H X Xhat i = (H *ᵥ (Xhat.ofLp - X.ofLp)) i := by
  simp [perfOutput, Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- Lyapunov dissipation LMI block matrix for the multi-UAV network with state matrix `1`,
input matrix `samplingMatrix ΔT`, output matrix `1`, and feedthrough matrix `D`. -/
@[expose] def uavObserverLmiMatrix {N : ℕ} (α : ℝ) (ΔT : Fin N → ℝ)
    (D P Z : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) :
    Matrix ((Fin (2 * N) ⊕ Fin (2 * N)) ⊕ Fin (2 * N))
      ((Fin (2 * N) ⊕ Fin (2 * N)) ⊕ Fin (2 * N)) ℝ :=
  Dynamics.observerLmiMatrix α 1 (samplingMatrix ΔT) 1 D P Z

/-- Definitional unfolding of `uavObserverLmiMatrix`. -/
theorem uavObserverLmiMatrix_def {N : ℕ} (α : ℝ) (ΔT : Fin N → ℝ)
    (D P Z : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) :
    uavObserverLmiMatrix α ΔT D P Z =
      Dynamics.observerLmiMatrix α 1 (samplingMatrix ΔT) 1 D P Z :=
  rfl

/-- Performance LMI block matrix `[[P, Hᵀ], [H, μ I_q]]` for the UAV observer. -/
@[expose] def uavPerfLmiMatrix {N q : ℕ} (P : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)
    (H : Matrix (Fin q) (Fin (2 * N)) ℝ) (μ : ℝ) :
    Matrix (Fin (2 * N) ⊕ Fin q) (Fin (2 * N) ⊕ Fin q) ℝ :=
  Dynamics.perfLmiMatrix P H μ

/-- Definitional unfolding of `uavPerfLmiMatrix`. -/
theorem uavPerfLmiMatrix_def {N q : ℕ} (P : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)
    (H : Matrix (Fin q) (Fin (2 * N)) ℝ) (μ : ℝ) :
    uavPerfLmiMatrix P H μ = Dynamics.perfLmiMatrix P H μ :=
  rfl

/-- Predicate that `(P, Z, μ)` solves the UAV observer synthesis LMIs at decay rate `α` and
$\ell_\infty$ performance level `√μ`. -/
@[expose] def IsUavObserverLmiSolution {N q : ℕ} (α : ℝ) (ΔT : Fin N → ℝ)
    (D : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) (H : Matrix (Fin q) (Fin (2 * N)) ℝ)
    (P Z : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) (μ : ℝ) : Prop :=
  Dynamics.IsObserverLmiSolution α 1 (samplingMatrix ΔT) 1 D H P Z μ

/-- Definitional equality for `IsUavObserverLmiSolution`. -/
theorem isUavObserverLmiSolution_def {N q : ℕ} (α : ℝ) (ΔT : Fin N → ℝ)
    (D : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) (H : Matrix (Fin q) (Fin (2 * N)) ℝ)
    (P Z : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) (μ : ℝ) :
    IsUavObserverLmiSolution α ΔT D H P Z μ =
      Dynamics.IsObserverLmiSolution α 1 (samplingMatrix ΔT) 1 D H P Z μ :=
  rfl

/-- Characterization of `IsUavObserverLmiSolution`. -/
@[simp, grind =]
theorem isUavObserverLmiSolution_iff {N q : ℕ} {α : ℝ} {ΔT : Fin N → ℝ}
    {D : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ} {H : Matrix (Fin q) (Fin (2 * N)) ℝ}
    {P Z : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ} {μ : ℝ} :
    IsUavObserverLmiSolution α ΔT D H P Z μ ↔
      P.PosDef ∧ 0 < μ ∧ (-uavObserverLmiMatrix α ΔT D P Z).PosSemidef ∧
        (uavPerfLmiMatrix P H μ).PosSemidef :=
  Iff.rfl

/-- Observer gain matrix `L = P⁻¹ Z`. -/
@[expose] noncomputable def uavObserverGain {N : ℕ}
    (P Z : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  P⁻¹ * Z

/-- Definitional unfolding of `uavObserverGain`. -/
theorem uavObserverGain_def {N : ℕ} (P Z : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) :
    uavObserverGain P Z = P⁻¹ * Z :=
  rfl

/-- Observer state transition matrix `Q = I - L = I - P⁻¹ Z`. -/
@[expose] noncomputable def uavObserverState {N : ℕ}
    (P Z : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
  1 - uavObserverGain P Z

/-- Definitional unfolding of `uavObserverState`. -/
theorem uavObserverState_def {N : ℕ} (P Z : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) :
    uavObserverState P Z = 1 - uavObserverGain P Z :=
  rfl

/-- Stacked input estimation matrix `G = [B_Tᵀ, 0]ᵀ` reindexed onto `Fin (2 * N + 2 * N)`. -/
@[expose] def inputEstMatrix {N : ℕ} (ΔT : Fin N → ℝ) :
    Matrix (Fin (2 * N + 2 * N)) (Fin (2 * N)) ℝ :=
  (Matrix.fromRows (samplingMatrix ΔT)
    (0 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)).reindex finSumFinEquiv (Equiv.refl _)

/-- Definitional unfolding of `inputEstMatrix`. -/
theorem inputEstMatrix_def {N : ℕ} (ΔT : Fin N → ℝ) :
    inputEstMatrix ΔT =
      (Matrix.fromRows (samplingMatrix ΔT)
        (0 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)).reindex finSumFinEquiv (Equiv.refl _) :=
  rfl

/-- When all sampling intervals `ΔT i` are nonzero, `inputEstMatrix ΔT` acts injectively on
`EuclideanSpace ℝ (Fin (2 * N))`. -/
theorem inputEstMatrix_injective {N : ℕ} (ΔT : Fin N → ℝ) (hΔT : ∀ i, ΔT i ≠ 0) :
    Function.Injective (inputEstMatrix ΔT).toEuclideanLin := by
  have hBT : Function.Injective (samplingMatrix ΔT).toEuclideanLin := by
    intro u v huv
    have hmul : (samplingMatrix ΔT)⁻¹.toEuclideanLin ((samplingMatrix ΔT).toEuclideanLin u) =
        (samplingMatrix ΔT)⁻¹.toEuclideanLin ((samplingMatrix ΔT).toEuclideanLin v) :=
      congrArg (samplingMatrix ΔT)⁻¹.toEuclideanLin huv
    have hinv : ∀ x : EuclideanSpace ℝ (Fin (2 * N)),
        (samplingMatrix ΔT)⁻¹.toEuclideanLin ((samplingMatrix ΔT).toEuclideanLin x) = x := by
      intro x
      calc (samplingMatrix ΔT)⁻¹.toEuclideanLin ((samplingMatrix ΔT).toEuclideanLin x)
          = ((samplingMatrix ΔT)⁻¹ * samplingMatrix ΔT).toEuclideanLin x := by
              simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
        _ = (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ).toEuclideanLin x := by
              rw [inv_mul_samplingMatrix ΔT hΔT]
        _ = x := by simp [Matrix.toEuclideanLin]
    rwa [hinv u, hinv v] at hmul
  let G₀ : Matrix (Fin (2 * N) ⊕ Fin (2 * N)) (Fin (2 * N)) ℝ :=
    Matrix.fromRows (samplingMatrix ΔT) 0
  have hG₀ : Function.Injective G₀.toEuclideanLin :=
    (Matrix.injective_toEuclideanLin_fromRows_zero_iff (samplingMatrix ΔT)).mpr hBT
  rw [injective_iff_map_eq_zero]
  intro v hv
  apply (injective_iff_map_eq_zero G₀.toEuclideanLin).mp hG₀ v
  ext s
  have hs := congrArg (fun u : EuclideanSpace ℝ (Fin (2 * N + 2 * N)) ↦ u (finSumFinEquiv s)) hv
  simp only [inputEstMatrix_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec,
    dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
    Equiv.symm_apply_apply, Equiv.refl_apply, PiLp.toLp_apply, PiLp.zero_apply] at hs
  simpa only [G₀, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    PiLp.toLp_apply, PiLp.zero_apply] using hs

/-- The `L²` operator norm of `(inputEstMatrix ΔT).leftMoorePenrose` equals that of the
sum-indexed block matrix `(Matrix.fromRows (samplingMatrix ΔT) 0).leftMoorePenrose`. -/
theorem l2_opNorm_inputEstMatrix_leftMoorePenrose {N : ℕ} (ΔT : Fin N → ℝ) :
    ‖(inputEstMatrix ΔT).leftMoorePenrose‖ =
      ‖(Matrix.fromRows (samplingMatrix ΔT)
        (0 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)).leftMoorePenrose‖ := by
  rw [inputEstMatrix_def, Matrix.leftMoorePenrose_reindex, Matrix.l2_opNorm_reindex']

/-- Unknown input reconstruction estimate `G† [(Xhat (k + 1) - Xhat k)ᵀ, (Y k - Xhat k)ᵀ]ᵀ`. -/
@[expose] noncomputable def uioInputEstimate {N : ℕ} (ΔT : Fin N → ℝ)
    (Xhat Y : ℕ → EuclideanSpace ℝ (Fin (2 * N))) (k : ℕ) :
    EuclideanSpace ℝ (Fin (2 * N)) :=
  (inputEstMatrix ΔT).leftMoorePenrose.toEuclideanLin
    (WithLp.toLp 2
      (Sum.elim (Xhat (k + 1) - Xhat k).ofLp (Y k - Xhat k).ofLp ∘ finSumFinEquiv.symm))

/-- Definitional unfolding of `uioInputEstimate`. -/
theorem uioInputEstimate_def {N : ℕ} (ΔT : Fin N → ℝ)
    (Xhat Y : ℕ → EuclideanSpace ℝ (Fin (2 * N))) (k : ℕ) :
    uioInputEstimate ΔT Xhat Y k =
      (inputEstMatrix ΔT).leftMoorePenrose.toEuclideanLin
        (WithLp.toLp 2
          (Sum.elim (Xhat (k + 1) - Xhat k).ofLp (Y k - Xhat k).ofLp ∘
            finSumFinEquiv.symm)) :=
  rfl

/-- Agreement between `uioInputEstimate` and `Dynamics.observerInputEstimate` on the
sum-indexed block pseudoinverse. -/
theorem uioInputEstimate_eq_observerInputEstimate {N : ℕ} (ΔT : Fin N → ℝ)
    (Xhat Y : ℕ → EuclideanSpace ℝ (Fin (2 * N))) (k : ℕ) :
    uioInputEstimate ΔT Xhat Y k =
      Dynamics.observerInputEstimate
        (Matrix.fromRows (samplingMatrix ΔT)
          (0 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)).leftMoorePenrose
        1 1 Xhat Y k := by
  let G₀ : Matrix (Fin (2 * N) ⊕ Fin (2 * N)) (Fin (2 * N)) ℝ :=
    Matrix.fromRows (samplingMatrix ΔT) 0
  have hpinv : (inputEstMatrix ΔT).leftMoorePenrose =
      G₀.leftMoorePenrose.reindex (Equiv.refl _) finSumFinEquiv := by
    rw [inputEstMatrix_def, Matrix.leftMoorePenrose_reindex]
  ext i
  rw [uioInputEstimate_def, hpinv, Dynamics.observerInputEstimate_def]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm, Equiv.refl_apply,
    PiLp.toLp_apply, Function.comp_apply, Matrix.toLpLin_one, LinearMap.id_apply]
  refine Fintype.sum_equiv finSumFinEquiv.symm _ _ fun idx ↦ ?_
  dsimp only [G₀]

end ObserverArchitecture

/-! ### 2. State Tracking and $\ell_\infty$-Gain Performance (Proposition 1) -/

section PropositionState

private lemma uav_error_dynamics {N : ℕ} {ΔT : Fin N → ℝ}
    {D P Z : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ}
    {X Y W Xhat : ℕ → EuclideanSpace ℝ (Fin (2 * N))}
    (hX : ∀ j, X (j + 1) = aggregateStateStep ΔT (X j) (W j))
    (hY : ∀ j, Y j = aggregateOutput D (X j) (W j))
    (hXhat : ∀ j, Xhat (j + 1) =
      uioPredictStep (uavObserverState P Z) (uavObserverGain P Z) (Xhat j) (Y j)) :
    ∀ j, (Xhat (j + 1) - X (j + 1)) =
      (1 - P⁻¹ * Z * 1).toEuclideanLin (Xhat j - X j) +
        (P⁻¹ * Z * D - samplingMatrix ΔT).toEuclideanLin (W j) := by
  intro j
  rw [hXhat j, uioPredictStep_def, uavObserverState_def, uavObserverGain_def,
    hY j, aggregateOutput_def, hX j, aggregateStateStep_def]
  ext i
  simp only [PiLp.add_apply, PiLp.sub_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mul_one, Matrix.mul_assoc,
    WithLp.ofLp_add, WithLp.ofLp_sub, Matrix.mulVec_add, Matrix.mulVec_sub,
    ← Matrix.mulVec_mulVec, Pi.add_apply, Pi.sub_apply]
  ring

/-- **Proposition 1 (LMI feasibility and gain scaling)**: for any `α ∈ (0, 1)`, sampling
intervals `ΔT`, and feedthrough matrix `D`, there exists a constant `c > 0` (independent of
`q` and `H`) such that for every `q : ℕ` and `H : Matrix (Fin q) (Fin (2 * N)) ℝ`, the UAV
observer synthesis LMIs admit a solution `(P, Z, μ)` with `√μ = c * ‖H‖` whenever `H ≠ 0`
and `√μ ≤ c * (‖H‖ + 1)` in general. -/
theorem proposition_state_existence {N : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ΔT : Fin N → ℝ) (D : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) :
    ∃ c > 0, ∀ (q : ℕ) (H : Matrix (Fin q) (Fin (2 * N)) ℝ),
      ∃ P Z : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ, ∃ μ : ℝ,
        IsUavObserverLmiSolution α ΔT D H P Z μ ∧
          (H ≠ 0 → Real.sqrt μ = c * ‖H‖) ∧
          Real.sqrt μ ≤ c * (‖H‖ + 1) := by
  let K : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ := 1
  have hKC : K * 1 = 1 := Matrix.one_mul 1
  let H₀ : Matrix (Fin 0) (Fin (2 * N)) ℝ := 0
  let invP₀ : ℝ := Dynamics.observerFeasibleMu α 1 (samplingMatrix ΔT) D H₀ K
  have hinvP₀_pos : 0 < invP₀ :=
    (Dynamics.isObserverLmiSolution_feasible hα₀ hα₁ 1 (samplingMatrix ΔT) 1 D H₀ hKC).2.1
  let c : ℝ := Real.sqrt invP₀
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hinvP₀_pos
  refine ⟨c, hc_pos, fun q H ↦ ?_⟩
  let P : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
    Dynamics.observerFeasibleP α 1 (samplingMatrix ΔT) D K
  let Z : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ :=
    Dynamics.observerFeasibleZ α 1 (samplingMatrix ΔT) D K
  let μ : ℝ := Dynamics.observerFeasibleMu α 1 (samplingMatrix ΔT) D H K
  have hsol' : Dynamics.IsObserverLmiSolution α 1 (samplingMatrix ΔT) 1 D H P Z μ :=
    Dynamics.isObserverLmiSolution_feasible hα₀ hα₁ 1 (samplingMatrix ΔT) 1 D H hKC
  have hsol : IsUavObserverLmiSolution α ΔT D H P Z μ := hsol'
  have hne : H ≠ 0 → Real.sqrt μ = c * ‖H‖ := fun hH ↦ by
    have hmu_eq : μ = ‖H‖ ^ 2 * invP₀ := by
      dsimp only [μ, invP₀]
      rw [Dynamics.observerFeasibleMu_def, Dynamics.observerFeasibleMu_def,
        ite_eq_right hH, ite_eq_left (rfl : H₀ = 0), div_eq_mul_one_div]
    rw [hmu_eq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    ring
  refine ⟨P, Z, μ, hsol, hne, ?_⟩
  by_cases hH : H = 0
  · have hmu0 : μ = invP₀ := by
      dsimp only [μ, invP₀]
      rw [Dynamics.observerFeasibleMu_def, Dynamics.observerFeasibleMu_def,
        ite_eq_left hH, ite_eq_left (rfl : H₀ = 0)]
    have hnorm0 : ‖H‖ = 0 := by simp [hH]
    rw [hmu0, hnorm0, zero_add, mul_one]
  · rw [hne hH]
    exact mul_le_mul_of_nonneg_left (by linarith) hc_pos.le

/-- **Proposition 1(i) (Global uniform exponential stability for zero input)**: when `N ≥ 1`,
`α ∈ (0, 1)`, and `W j = 0` for all `j`, the state estimation error `Xhat k - X k` decays
exponentially with rate `(1 - α) ^ ((k - k₀) / 2)` for all `k₀ ≤ k`. -/
theorem proposition_state_gues {N : ℕ} [NeZero N] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {ΔT : Fin N → ℝ} {D : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ}
    {q : ℕ} {H : Matrix (Fin q) (Fin (2 * N)) ℝ}
    {P Z : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ} {μ : ℝ}
    (hsol : IsUavObserverLmiSolution α ΔT D H P Z μ)
    {X Y W Xhat : ℕ → EuclideanSpace ℝ (Fin (2 * N))}
    (hX : ∀ j, X (j + 1) = aggregateStateStep ΔT (X j) (W j))
    (hY : ∀ j, Y j = aggregateOutput D (X j) (W j))
    (hXhat : ∀ j, Xhat (j + 1) =
      uioPredictStep (uavObserverState P Z) (uavObserverGain P Z) (Xhat j) (Y j))
    (hW : ∀ j, W j = 0) {k₀ k : ℕ} (hk : k₀ ≤ k) :
    ‖Xhat k - X k‖ ≤
      Real.sqrt (hsol.1.isHermitian.eigenvalues₀ ⟨0, Fintype.card_pos⟩ /
        hsol.1.isHermitian.eigenvalues₀
          ⟨Fintype.card (Fin (2 * N)) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩) *
        (1 - α) ^ (((k : ℝ) - k₀) / 2) * ‖Xhat k₀ - X k₀‖ := by
  have hsol' : Dynamics.IsObserverLmiSolution α 1 (samplingMatrix ΔT) 1 D H P Z μ := hsol
  convert Dynamics.observer_gues hα₀ hα₁ hsol' (e := fun j ↦ Xhat j - X j)
    (uav_error_dynamics hX hY hXhat) hW hk

/-- **Proposition 1(ii) (Zero-initial-error $\ell_\infty$ gain)**: when `Xhat 0 - X 0 = 0` and
`W` is $\ell_\infty$-bounded, `‖perfOutput H (X k) (Xhat k)‖ ≤ √μ * ‖W‖_∞` for all `k`. -/
theorem proposition_state_linf_zero_init {N : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {ΔT : Fin N → ℝ} {D : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ}
    {q : ℕ} {H : Matrix (Fin q) (Fin (2 * N)) ℝ}
    {P Z : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ} {μ : ℝ}
    (hsol : IsUavObserverLmiSolution α ΔT D H P Z μ)
    {X Y W Xhat : ℕ → EuclideanSpace ℝ (Fin (2 * N))}
    (hX : ∀ j, X (j + 1) = aggregateStateStep ΔT (X j) (W j))
    (hY : ∀ j, Y j = aggregateOutput D (X j) (W j))
    (hXhat : ∀ j, Xhat (j + 1) =
      uioPredictStep (uavObserverState P Z) (uavObserverGain P Z) (Xhat j) (Y j))
    (hW : Dynamics.SeqLinfBounded W) (hE₀ : Xhat 0 - X 0 = 0) :
    ∀ k, ‖perfOutput H (X k) (Xhat k)‖ ≤ Real.sqrt μ * Dynamics.seqLinfNorm W := by
  have hsol' : Dynamics.IsObserverLmiSolution α 1 (samplingMatrix ΔT) 1 D H P Z μ := hsol
  exact Dynamics.observer_linf_gain_zero_init hα₀ hα₁ hsol' (uav_error_dynamics hX hY hXhat) hW hE₀

/-- **Proposition 1(iii) (Asymptotic $\ell_\infty$ gain for arbitrary initial error)**: for any
initial states `X 0, Xhat 0` and $\ell_\infty$-bounded unknown input `W`,
`limsup_{k → ∞} ‖perfOutput H (X k) (Xhat k)‖ ≤ √μ * ‖W‖_∞`. -/
theorem proposition_state_linf_asymptotic {N : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {ΔT : Fin N → ℝ} {D : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ}
    {q : ℕ} {H : Matrix (Fin q) (Fin (2 * N)) ℝ}
    {P Z : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ} {μ : ℝ}
    (hsol : IsUavObserverLmiSolution α ΔT D H P Z μ)
    {X Y W Xhat : ℕ → EuclideanSpace ℝ (Fin (2 * N))}
    (hX : ∀ j, X (j + 1) = aggregateStateStep ΔT (X j) (W j))
    (hY : ∀ j, Y j = aggregateOutput D (X j) (W j))
    (hXhat : ∀ j, Xhat (j + 1) =
      uioPredictStep (uavObserverState P Z) (uavObserverGain P Z) (Xhat j) (Y j))
    (hW : Dynamics.SeqLinfBounded W) :
    Filter.limsup (fun k ↦ ‖perfOutput H (X k) (Xhat k)‖) Filter.atTop ≤
      Real.sqrt μ * Dynamics.seqLinfNorm W := by
  have hsol' : Dynamics.IsObserverLmiSolution α 1 (samplingMatrix ΔT) 1 D H P Z μ := hsol
  exact Dynamics.observer_limsup_perf_le hα₀ hα₁ hsol' (uav_error_dynamics hX hY hXhat) hW

end PropositionState

/-! ### 3. Unknown Input Reconstruction (Repaired Proposition 2) -/

section PropositionInput

/-- **Repaired Proposition 2 (Sharp asymptotic unknown input reconstruction bound)**: under
`α ∈ (0, 1)`, `∀ i, ΔT i ≠ 0`, an LMI solution `(P, Z, μ)` for `H = I_{2N}`, and
$\ell_\infty$-bounded `W`, the asymptotic unknown input estimation error satisfies
`limsup_{k → ∞} ‖uioInputEstimate ΔT Xhat Y k - W k‖ ≤ 2 * ‖G†‖ * √μ * ‖W‖_∞`. -/
theorem proposition_input_sharp {N : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {ΔT : Fin N → ℝ} (hΔT : ∀ i, ΔT i ≠ 0)
    {D P Z : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ} {μ : ℝ}
    (hsol : IsUavObserverLmiSolution α ΔT D
      (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) P Z μ)
    {X Y W Xhat : ℕ → EuclideanSpace ℝ (Fin (2 * N))}
    (hX : ∀ j, X (j + 1) = aggregateStateStep ΔT (X j) (W j))
    (hY : ∀ j, Y j = aggregateOutput D (X j) (W j))
    (hXhat : ∀ j, Xhat (j + 1) =
      uioPredictStep (uavObserverState P Z) (uavObserverGain P Z) (Xhat j) (Y j))
    (hW : Dynamics.SeqLinfBounded W) :
    Filter.limsup (fun k ↦ ‖uioInputEstimate ΔT Xhat Y k - W k‖) Filter.atTop ≤
      2 * ‖(inputEstMatrix ΔT).leftMoorePenrose‖ * Real.sqrt μ * Dynamics.seqLinfNorm W := by
  let G₀ : Matrix (Fin (2 * N) ⊕ Fin (2 * N)) (Fin (2 * N)) ℝ :=
    Matrix.fromRows (samplingMatrix ΔT) 0
  have hB : Function.Injective (samplingMatrix ΔT).toEuclideanLin := by
    intro u v huv
    have hmul : (samplingMatrix ΔT)⁻¹.toEuclideanLin ((samplingMatrix ΔT).toEuclideanLin u) =
        (samplingMatrix ΔT)⁻¹.toEuclideanLin ((samplingMatrix ΔT).toEuclideanLin v) :=
      congrArg (samplingMatrix ΔT)⁻¹.toEuclideanLin huv
    have hinv : ∀ x : EuclideanSpace ℝ (Fin (2 * N)),
        (samplingMatrix ΔT)⁻¹.toEuclideanLin ((samplingMatrix ΔT).toEuclideanLin x) = x := by
      intro x
      calc (samplingMatrix ΔT)⁻¹.toEuclideanLin ((samplingMatrix ΔT).toEuclideanLin x)
          = ((samplingMatrix ΔT)⁻¹ * samplingMatrix ΔT).toEuclideanLin x := by
              simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
        _ = (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ).toEuclideanLin x := by
              rw [inv_mul_samplingMatrix ΔT hΔT]
        _ = x := by simp [Matrix.toEuclideanLin]
    rwa [hinv u, hinv v] at hmul
  have hx : ∀ j, X (j + 1) =
      (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ).toEuclideanLin (X j) +
        (samplingMatrix ΔT).toEuclideanLin (W j) := fun j ↦ by
    rw [hX j, aggregateStateStep_def]
  have hy : ∀ j, Y j =
      (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ).toEuclideanLin (X j) +
        D.toEuclideanLin (W j) := fun j ↦ by
    rw [hY j, aggregateOutput_def]
  have hxhat : ∀ j, Xhat (j + 1) =
      (1 - P⁻¹ * Z * (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)).toEuclideanLin (Xhat j) +
        (P⁻¹ * Z).toEuclideanLin (Y j) := fun j ↦ by
    rw [hXhat j, uioPredictStep_def, uavObserverState_def, uavObserverGain_def, Matrix.mul_one]
  have hsol' : Dynamics.IsObserverLmiSolution α 1 (samplingMatrix ΔT) 1 D
      (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) P Z μ := hsol
  have hraw := Dynamics.observer_limsup_input_error_zero_row_le
    hα₀ hα₁ hsol' hx hy hxhat hW hB
  dsimp only at hraw
  simp_rw [← uioInputEstimate_eq_observerInputEstimate ΔT Xhat Y] at hraw
  have hone_norm : ‖(1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    simp [Matrix.toEuclideanLin]
  have hnonneg : 0 ≤ ‖G₀.leftMoorePenrose‖ * Real.sqrt μ * Dynamics.seqLinfNorm W :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (Dynamics.seqLinfNorm_nonneg W)
  have hmul_le : ‖G₀.leftMoorePenrose‖ * (1 + ‖(1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)‖) *
      Real.sqrt μ * Dynamics.seqLinfNorm W ≤
      2 * ‖G₀.leftMoorePenrose‖ * Real.sqrt μ * Dynamics.seqLinfNorm W := by
    have hcoeff : 1 + ‖(1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)‖ ≤ 2 := by linarith
    calc ‖G₀.leftMoorePenrose‖ * (1 + ‖(1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)‖) *
          Real.sqrt μ * Dynamics.seqLinfNorm W
        = (1 + ‖(1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)‖) *
            (‖G₀.leftMoorePenrose‖ * Real.sqrt μ * Dynamics.seqLinfNorm W) := by ring
      _ ≤ 2 * (‖G₀.leftMoorePenrose‖ * Real.sqrt μ * Dynamics.seqLinfNorm W) :=
          mul_le_mul_of_nonneg_right hcoeff hnonneg
      _ = 2 * ‖G₀.leftMoorePenrose‖ * Real.sqrt μ * Dynamics.seqLinfNorm W := by ring
  have hnorm_eq : ‖(inputEstMatrix ΔT).leftMoorePenrose‖ = ‖G₀.leftMoorePenrose‖ :=
    l2_opNorm_inputEstMatrix_leftMoorePenrose ΔT
  rw [hnorm_eq]
  exact hraw.trans hmul_le

/-- **Repaired Proposition 2 (Asymptotic unknown input reconstruction bound)**: under
`α ∈ (0, 1)`, `∀ i, ΔT i ≠ 0`, an LMI solution `(P, Z, μ)` for `H = I_{2N}`, and
$\ell_\infty$-bounded `W`, the asymptotic unknown input estimation error satisfies
`limsup_{k → ∞} ‖uioInputEstimate ΔT Xhat Y k - W k‖ ≤ 3 * ‖G†‖ * √μ * ‖W‖_∞`. -/
theorem proposition_input_repaired {N : ℕ} {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    {ΔT : Fin N → ℝ} (hΔT : ∀ i, ΔT i ≠ 0)
    {D P Z : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ} {μ : ℝ}
    (hsol : IsUavObserverLmiSolution α ΔT D
      (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) P Z μ)
    {X Y W Xhat : ℕ → EuclideanSpace ℝ (Fin (2 * N))}
    (hX : ∀ j, X (j + 1) = aggregateStateStep ΔT (X j) (W j))
    (hY : ∀ j, Y j = aggregateOutput D (X j) (W j))
    (hXhat : ∀ j, Xhat (j + 1) =
      uioPredictStep (uavObserverState P Z) (uavObserverGain P Z) (Xhat j) (Y j))
    (hW : Dynamics.SeqLinfBounded W) :
    Filter.limsup (fun k ↦ ‖uioInputEstimate ΔT Xhat Y k - W k‖) Filter.atTop ≤
      3 * ‖(inputEstMatrix ΔT).leftMoorePenrose‖ * Real.sqrt μ * Dynamics.seqLinfNorm W := by
  have hsharp := proposition_input_sharp hα₀ hα₁ hΔT hsol hX hY hXhat hW
  have hnonneg :
      0 ≤ ‖(inputEstMatrix ΔT).leftMoorePenrose‖ * Real.sqrt μ * Dynamics.seqLinfNorm W :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _)) (Dynamics.seqLinfNorm_nonneg W)
  calc Filter.limsup (fun k ↦ ‖uioInputEstimate ΔT Xhat Y k - W k‖) Filter.atTop
      ≤ 2 * ‖(inputEstMatrix ΔT).leftMoorePenrose‖ * Real.sqrt μ * Dynamics.seqLinfNorm W := hsharp
    _ = 2 * (‖(inputEstMatrix ΔT).leftMoorePenrose‖ * Real.sqrt μ * Dynamics.seqLinfNorm W) := by
        ring
    _ ≤ 3 * (‖(inputEstMatrix ΔT).leftMoorePenrose‖ * Real.sqrt μ * Dynamics.seqLinfNorm W) :=
        mul_le_mul_of_nonneg_right (by norm_num) hnonneg
    _ = 3 * ‖(inputEstMatrix ΔT).leftMoorePenrose‖ * Real.sqrt μ * Dynamics.seqLinfNorm W := by
        ring

end PropositionInput

/-! ### 4. Angular Position Extraction and Beamformer Link -/

section AngularPositionAndBeamformer

/-- Estimated azimuth angle `arccos ((uhat 0 - u_p 0) / ‖uhat - u_p‖)` of a UAV at `uhat`
relative to the central UAV at `u_p`. -/
@[expose] noncomputable def estimatedAngle (u_p uhat : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.arccos ((uhat 0 - u_p 0) / ‖uhat - u_p‖)

/-- Definitional unfolding of `estimatedAngle`. -/
theorem estimatedAngle_def (u_p uhat : EuclideanSpace ℝ (Fin 2)) :
    estimatedAngle u_p uhat = Real.arccos ((uhat 0 - u_p 0) / ‖uhat - u_p‖) :=
  rfl

/-- Principal range `[0, π]` of `estimatedAngle`. -/
theorem estimatedAngle_mem_Icc (u_p uhat : EuclideanSpace ℝ (Fin 2)) :
    estimatedAngle u_p uhat ∈ Set.Icc 0 Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- Cosine identity `cos (estimatedAngle u_p uhat) = (uhat 0 - u_p 0) / ‖uhat - u_p‖` when
`uhat ≠ u_p`. -/
theorem cos_estimatedAngle {u_p uhat : EuclideanSpace ℝ (Fin 2)} (h : uhat ≠ u_p) :
    Real.cos (estimatedAngle u_p uhat) = (uhat 0 - u_p 0) / ‖uhat - u_p‖ := by
  have hnorm_pos : 0 < ‖uhat - u_p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
  have habs_coord : |uhat 0 - u_p 0| ≤ ‖uhat - u_p‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (uhat - u_p) 0
  have hbounds := abs_le.mp habs_coord
  rw [estimatedAngle_def]
  exact Real.cos_arccos ((le_div_iff₀ hnorm_pos).mpr (by linarith [hbounds.1]))
    ((div_le_one hnorm_pos).mpr hbounds.2)

/-- Direction-cosine perturbation bound: for `u ≠ u_p` and `uhat ≠ u_p`,
`|cos (estimatedAngle u_p uhat) - cos (estimatedAngle u_p u)| ≤ 2 * ‖uhat - u‖ / ‖u - u_p‖`. -/
theorem abs_cos_estimatedAngle_sub_le {u_p u uhat : EuclideanSpace ℝ (Fin 2)}
    (hu : u ≠ u_p) (huhat : uhat ≠ u_p) :
    |Real.cos (estimatedAngle u_p uhat) - Real.cos (estimatedAngle u_p u)| ≤
      2 * ‖uhat - u‖ / ‖u - u_p‖ := by
  rw [cos_estimatedAngle huhat, cos_estimatedAngle hu]
  set a : EuclideanSpace ℝ (Fin 2) := u - u_p
  set b : EuclideanSpace ℝ (Fin 2) := uhat - u_p
  have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu)
  have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr huhat)
  have hba : b - a = uhat - u := by
    dsimp only [a, b]
    abel
  have hid : b 0 / ‖b‖ - a 0 / ‖a‖ =
      (b 0 - a 0) / ‖a‖ + (b 0 / ‖b‖) * ((‖a‖ - ‖b‖) / ‖a‖) := by
    field_simp [ha_pos.ne', hb_pos.ne']
    ring
  have hterm1 : |(b 0 - a 0) / ‖a‖| ≤ ‖uhat - u‖ / ‖a‖ := by
    rw [abs_div, abs_of_pos ha_pos]
    have hcoord : |b 0 - a 0| ≤ ‖uhat - u‖ := by
      rw [← hba]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (b - a) 0
    exact div_le_div_of_nonneg_right hcoord ha_pos.le
  have hterm2 : |(b 0 / ‖b‖) * ((‖a‖ - ‖b‖) / ‖a‖)| ≤ ‖uhat - u‖ / ‖a‖ := by
    rw [abs_mul, abs_div, abs_of_pos hb_pos, abs_div, abs_of_pos ha_pos]
    have hb_ratio : |b 0| / ‖b‖ ≤ 1 := by
      have hcoord : |b 0| ≤ ‖b‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le b 0
      exact (div_le_one hb_pos).mpr hcoord
    have hnorm_diff : |‖a‖ - ‖b‖| / ‖a‖ ≤ ‖uhat - u‖ / ‖a‖ := by
      have hrev : |‖a‖ - ‖b‖| ≤ ‖uhat - u‖ := by
        calc |‖a‖ - ‖b‖| ≤ ‖a - b‖ := abs_norm_sub_norm_le a b
          _ = ‖b - a‖ := norm_sub_rev a b
          _ = ‖uhat - u‖ := by rw [hba]
      exact div_le_div_of_nonneg_right hrev ha_pos.le
    calc (|b 0| / ‖b‖) * (|‖a‖ - ‖b‖| / ‖a‖)
        ≤ 1 * (‖uhat - u‖ / ‖a‖) :=
          mul_le_mul hb_ratio hnorm_diff (by positivity) zero_le_one
      _ = ‖uhat - u‖ / ‖a‖ := one_mul _
  calc |b 0 / ‖b‖ - a 0 / ‖a‖|
      = |(b 0 - a 0) / ‖a‖ + (b 0 / ‖b‖) * ((‖a‖ - ‖b‖) / ‖a‖)| := by rw [hid]
    _ ≤ |(b 0 - a 0) / ‖a‖| + |(b 0 / ‖b‖) * ((‖a‖ - ‖b‖) / ‖a‖)| := abs_add_le _ _
    _ ≤ ‖uhat - u‖ / ‖a‖ + ‖uhat - u‖ / ‖a‖ := add_le_add hterm1 hterm2
    _ = 2 * ‖uhat - u‖ / ‖a‖ := by ring

/-- Local Lipschitz bound for `cos (estimatedAngle u_p ·)` on any ball of radius `r` strictly
bounded away from the central UAV position `u_p`. -/
theorem estimatedAngle_lipschitz_cos_on_ball {u_p u uhat : EuclideanSpace ℝ (Fin 2)} {r : ℝ}
    (hr : 0 < r) (hu_norm : r ≤ ‖u - u_p‖) (hball : ‖uhat - u‖ < r) :
    uhat ≠ u_p ∧
      |Real.cos (estimatedAngle u_p uhat) - Real.cos (estimatedAngle u_p u)| ≤
        2 * ‖uhat - u‖ / r := by
  have hu : u ≠ u_p := by
    rw [← sub_ne_zero, ← norm_pos_iff]
    linarith
  have huhat : uhat ≠ u_p := by
    have htri : ‖u - u_p‖ ≤ ‖uhat - u_p‖ + ‖uhat - u‖ := by
      have hid : u - u_p = (uhat - u_p) - (uhat - u) := by abel
      rw [hid]
      exact norm_sub_le (uhat - u_p) (uhat - u)
    have hpos : 0 < ‖uhat - u_p‖ := by linarith
    exact sub_ne_zero.mp (norm_pos_iff.mp hpos)
  have hsub := abs_cos_estimatedAngle_sub_le hu huhat
  have hdiv : 2 * ‖uhat - u‖ / ‖u - u_p‖ ≤ 2 * ‖uhat - u‖ / r :=
    div_le_div_of_nonneg_left (by positivity) hr hu_norm
  exact ⟨huhat, hsub.trans hdiv⟩

/-- If `estimatedAngle u_p uhat ∈ (-π / 2, π / 2)`, then `uhat ≠ u_p`. -/
theorem ne_of_estimatedAngle_mem_Ioo {u_p uhat : EuclideanSpace ℝ (Fin 2)}
    (hIoo : estimatedAngle u_p uhat ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    uhat ≠ u_p := by
  intro h
  have hpi : estimatedAngle u_p uhat = Real.pi / 2 := by
    simp [estimatedAngle_def, h]
  linarith [hIoo.2]

/-- Whenever `u_p 0 < uhat 0`, `uhat ≠ u_p` and `estimatedAngle u_p uhat ∈ (-π / 2, π / 2)`. -/
theorem estimatedAngle_mem_Ioo_of_lt {u_p uhat : EuclideanSpace ℝ (Fin 2)}
    (hx : u_p 0 < uhat 0) :
    uhat ≠ u_p ∧ estimatedAngle u_p uhat ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by
  have hu : uhat ≠ u_p := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    linarith
  have hnorm_pos : 0 < ‖uhat - u_p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu)
  have harg_pos : 0 < (uhat 0 - u_p 0) / ‖uhat - u_p‖ := div_pos (sub_pos.mpr hx) hnorm_pos
  have hlt : estimatedAngle u_p uhat < Real.pi / 2 := by
    rw [estimatedAngle_def]
    exact Real.arccos_lt_pi_div_two.mpr harg_pos
  have hgt : -Real.pi / 2 < estimatedAngle u_p uhat := by
    have hpi : -Real.pi / 2 < 0 := by linarith [Real.pi_pos]
    exact lt_of_lt_of_le hpi (Real.arccos_nonneg _)
  exact ⟨hu, ⟨hgt, hlt⟩⟩

/-- **Zero-forcing interference cancellation from UIO angular position estimates**: when
`N ≤ M_CE`, `0 < d`, `0 < lam`, `2 * d ≤ lam`, the estimated UAV positions `uhat` have
estimated angles in `(-π / 2, π / 2)` (which automatically implies `uhat i ≠ u_p`) and are
pairwise distinct, the zero-forcing transmit beamformer
`zfBeamformer M_CE N d lam (fun i ↦ estimatedAngle u_p (uhat i))` achieves exact inter-UAV
interference cancellation in `receivedSignal`. -/
theorem beamformer_zero_forcing_of_estimatedAngles {M_CE N : ℕ} (N_U : ℕ) {d lam : ℝ} (h : ℂ)
    {u_p : EuclideanSpace ℝ (Fin 2)} {uhat : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hN : N ≤ M_CE) (hd : 0 < d) (hlam : 0 < lam) (hdlam : 2 * d ≤ lam)
    (hIoo : ∀ i, estimatedAngle u_p (uhat i) ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2))
    (hpair : Pairwise (fun i j ↦ estimatedAngle u_p (uhat i) ≠ estimatedAngle u_p (uhat j)))
    (sHat : EuclideanSpace ℂ (Fin N)) (ν : EuclideanSpace ℂ (Fin N_U)) (i : Fin N) :
    let θhat : Fin N → ℝ := fun j ↦ estimatedAngle u_p (uhat j)
    let s : EuclideanSpace ℂ (Fin M_CE) :=
      WithLp.toLp 2 ((zfBeamformer M_CE N d lam θhat).map star *ᵥ sHat.ofLp)
    ⟪centralSteeringVec M_CE d lam (θhat i), s⟫_ℂ = sHat i ∧
      receivedSignal M_CE N_U d lam h (θhat i) s ν =
        (((1 / Real.sqrt ((M_CE : ℝ) * N_U) : ℝ) : ℂ) * h * sHat i) •
          uavSteeringVec N_U d lam (θhat i) + ν := by
  intro θhat
  have hphase : Pairwise (fun j k ↦
      steeringPhaseNode d lam (θhat j) ≠ steeringPhaseNode d lam (θhat k)) :=
    fun j k hjk ↦ (steeringPhaseNode_injOn_Ioo hd hlam hdlam).ne (hIoo j) (hIoo k) (hpair hjk)
  exact zfBeamformer_zero_forcing N_U h hN hphase sHat ν i

/-- **Zero-forcing interference cancellation from forward-half-plane UAV positions**: when
`N ≤ M_CE`, `0 < d`, `0 < lam`, `2 * d ≤ lam`, `∀ i, u_p 0 < uhat i 0`, and the estimated
angles are pairwise distinct, `zfBeamformer` achieves exact interference cancellation in
`receivedSignal`. -/
theorem beamformer_zero_forcing_of_positions {M_CE N : ℕ} (N_U : ℕ) {d lam : ℝ} (h : ℂ)
    {u_p : EuclideanSpace ℝ (Fin 2)} {uhat : Fin N → EuclideanSpace ℝ (Fin 2)}
    (hN : N ≤ M_CE) (hd : 0 < d) (hlam : 0 < lam) (hdlam : 2 * d ≤ lam)
    (hx : ∀ i, u_p 0 < uhat i 0)
    (hpair : Pairwise (fun i j ↦ estimatedAngle u_p (uhat i) ≠ estimatedAngle u_p (uhat j)))
    (sHat : EuclideanSpace ℂ (Fin N)) (ν : EuclideanSpace ℂ (Fin N_U)) (i : Fin N) :
    let θhat : Fin N → ℝ := fun j ↦ estimatedAngle u_p (uhat j)
    let s : EuclideanSpace ℂ (Fin M_CE) :=
      WithLp.toLp 2 ((zfBeamformer M_CE N d lam θhat).map star *ᵥ sHat.ofLp)
    ⟪centralSteeringVec M_CE d lam (θhat i), s⟫_ℂ = sHat i ∧
      receivedSignal M_CE N_U d lam h (θhat i) s ν =
        (((1 / Real.sqrt ((M_CE : ℝ) * N_U) : ℝ) : ℂ) * h * sHat i) •
          uavSteeringVec N_U d lam (θhat i) + ν :=
  beamformer_zero_forcing_of_estimatedAngles N_U h hN hd hlam hdlam
    (fun i ↦ (estimatedAngle_mem_Ioo_of_lt (hx i)).2) hpair sHat ν i

end AngularPositionAndBeamformer

end Papers.arxiv_2111_10665
