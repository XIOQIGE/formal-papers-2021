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

public import Papers.arxiv_2111_10665.CentralizedObserver

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Source Discrepancies and Simulation Witnesses for Multi-UAV UIO Beamforming

This module formalizes the source statement discrepancies in Mohammadi, Rahmati, and Malik
(`arXiv:2111.10665v1`) together with the Section IV circular-trajectory simulation scenarios,
large-delay LMI infeasibility cutoffs, and a joint four-UAV closed-loop witness.

## Main declarations

* **Source discrepancies and counterexamples**:
  - `literalPaperLmiMatrix`, `literalPaperLmiMatrix_def`, `literalPaperLmiMatrix_apply`, and
    `lmi_literal_posP_uninhabited`: formalizes the literal Eq. (10) (``) block
    matrix carrying `+P` in the `(3, 3)` diagonal block and proves that `-literalPaperLmiMatrix`
    is never positive semidefinite when `P` is positive definite.
  - `proposition_input_unscaled_counterexample`: explicit `N = 1` counterexample showing that the
    unscaled bound `3 * √μ * ‖W‖_∞` stated in Proposition 2 (``) is strictly
    violated (`25 / 9 > 3 * √(25 / 184)`), whereas `proposition_input_repaired` (restoring the
    pseudoinverse operator norm factor `‖G†‖`) holds.
  - `zfBeamformer_unconjugated_interference_counterexample`: explicit two-UAV counterexample at
    angles `0` and `π / 6` showing that transmitting the unconjugated Eq. (7)
    (``) matrix product produces nonzero inter-UAV interference `1 - I`,
    whereas conjugating the beamformer matrix cancels inter-UAV interference.
* **Section IV circular trajectories, LMI verification, and delay cutoffs**:
  - `circularNominalVelocity`, `circularPerturbationVelocity`, `circularLumpedInput`, their
    `*_def` and `*_apply` APIs, Euclidean norm formulas (`norm_circularNominalVelocity`,
    `norm_circularPerturbationVelocity`), and uniform $\ell_\infty$ bound
    `circularLumpedInput_bounded`.
  - `section4_lmi_scenarios`: verifies the three four-UAV LMI design triples at `α = 1 / 2`,
    `ΔT = 3 / 20`, and `D = (1 / 2) • 1` yielding `√μ₁ = 21 / 100`, `√μ₂ = 47 / 100`, and
    `√μ₃ = 24 / 25`.
  - `lmi_infeasible_of_large_dt` and `section4_dt_cutoffs_infeasible`: proves general LMI
    infeasibility whenever `(1 - α) + 4 * α * μ₀ < (1 - 2 * dt) ^ 2` and specializes to the
    Section IV cutoffs `ΔT = 89 / 100` (`μ ≤ 1 / 20`), `ΔT = 101 / 100` (`μ ≤ 1 / 4`), and
    `ΔT = 13 / 10` (`μ ≤ 1`).
* **Joint closed-loop intended-domain witness**:
  - `four_uav_closed_loop_witness`: simultaneously verifies LMI feasibility, $\ell_\infty$
    boundedness of the circular lumped unknown input, asymptotic state tracking and input
    reconstruction bounds, and zero-forcing beamforming cancellation on the four-UAV network.

## Formalization Notes

* **Eq. (10) (``, Section III)**: the `(3, 3)` diagonal block is printed as `+P`
  rather than `-P`, rendering the negated block matrix non-positive-semidefinite for every
  `P ≻ 0` (`lmi_literal_posP_uninhabited`).
* **Proposition 2 (``, Section III)**: the asymptotic input reconstruction error
  bound omits the pseudoinverse operator norm factor `‖G†‖`
  (`proposition_input_unscaled_counterexample`).
* **Eq. (7) (``, Section II)**: under the steering-vector convention in
  Eq. (1), baseband precoding requires conjugating `F` (`s = F^* s_hat`) to cancel
  inter-UAV interference (`zfBeamformer_unconjugated_interference_counterexample`).
-/

public section

namespace Papers.arxiv_2111_10665

open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator
open PaperLib

/-! ### 1. Source Discrepancies and Counterexamples -/

section SourceDiscrepancies

/-- Literal block matrix with `+P` in the `(3, 3)` diagonal block, used to exhibit the sign
discrepancy in the synthesis LMI block structure. -/
@[expose] def literalPaperLmiMatrix {N : ℕ} (α : ℝ) (ΔT : Fin N → ℝ)
    (D P Z : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) :
    Matrix ((Fin (2 * N) ⊕ Fin (2 * N)) ⊕ Fin (2 * N))
      ((Fin (2 * N) ⊕ Fin (2 * N)) ⊕ Fin (2 * N)) ℝ :=
  Matrix.fromBlocks
    (Matrix.fromBlocks ((α - 1) • P) 0 0 (-α • 1))
    (Matrix.fromRows (P * 1 - Z * 1)ᵀ (Z * D - P * samplingMatrix ΔT)ᵀ)
    (Matrix.fromCols (P * 1 - Z * 1) (Z * D - P * samplingMatrix ΔT))
    P

/-- Definitional unfolding of `literalPaperLmiMatrix`. -/
theorem literalPaperLmiMatrix_def {N : ℕ} (α : ℝ) (ΔT : Fin N → ℝ)
    (D P Z : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) :
    literalPaperLmiMatrix α ΔT D P Z =
      Matrix.fromBlocks
        (Matrix.fromBlocks ((α - 1) • P) 0 0 (-α • 1))
        (Matrix.fromRows (P * 1 - Z * 1)ᵀ (Z * D - P * samplingMatrix ΔT)ᵀ)
        (Matrix.fromCols (P * 1 - Z * 1) (Z * D - P * samplingMatrix ΔT))
        P :=
  rfl

/-- Entrywise evaluation of `literalPaperLmiMatrix`. -/
@[simp]
theorem literalPaperLmiMatrix_apply {N : ℕ} (α : ℝ) (ΔT : Fin N → ℝ)
    (D P Z : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)
    (r c : (Fin (2 * N) ⊕ Fin (2 * N)) ⊕ Fin (2 * N)) :
    literalPaperLmiMatrix α ΔT D P Z r c =
      Matrix.fromBlocks
        (Matrix.fromBlocks ((α - 1) • P) 0 0 (-α • 1))
        (Matrix.fromRows (P * 1 - Z * 1)ᵀ (Z * D - P * samplingMatrix ΔT)ᵀ)
        (Matrix.fromCols (P * 1 - Z * 1) (Z * D - P * samplingMatrix ΔT))
        P r c :=
  rfl

/-- For any `N ≥ 1` and any positive definite `P`, the negated block matrix
`-literalPaperLmiMatrix α ΔT D P Z` is never positive semidefinite because its `(3, 3)` block is
`P` rather than `-P`. -/
theorem lmi_literal_posP_uninhabited {N : ℕ} [NeZero N] (α : ℝ) (ΔT : Fin N → ℝ)
    (D P Z : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) (hP : P.PosDef) :
    ¬ (-literalPaperLmiMatrix α ΔT D P Z).PosSemidef := by
  intro hpsd
  have hN : 0 < N := NeZero.pos N
  let e₀ : Fin (2 * N) → ℝ := fun i ↦ if i.val = 0 then 1 else 0
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have hval := congrFun h0 ⟨0, by omega⟩
    simp [e₀] at hval
  have hpos : 0 < star e₀ ⬝ᵥ (P *ᵥ e₀) :=
    (Matrix.posDef_iff_dotProduct_mulVec.mp hP).2 he₀_ne
  let v : (Fin (2 * N) ⊕ Fin (2 * N)) ⊕ Fin (2 * N) → ℝ :=
    Sum.elim (Sum.elim 0 0) e₀
  have hnonneg : 0 ≤ star v ⬝ᵥ ((-literalPaperLmiMatrix α ΔT D P Z) *ᵥ v) :=
    hpsd.dotProduct_mulVec_nonneg v
  have hquad : star v ⬝ᵥ (literalPaperLmiMatrix α ΔT D P Z *ᵥ v) =
      star e₀ ⬝ᵥ (P *ᵥ e₀) := by
    have hzero : (Sum.elim (0 : Fin (2 * N) → ℝ) (0 : Fin (2 * N) → ℝ)) = 0 := by
      ext (a | b) <;> rfl
    rw [literalPaperLmiMatrix_def]
    simp only [v, Matrix.fromBlocks_mulVec, hzero, dotProduct]
    rw [Fintype.sum_sum_type]
    simp
  rw [Matrix.neg_mulVec, dotProduct_neg, hquad] at hnonneg
  linarith

/-- Explicit single-UAV (`N = 1`) counterexample demonstrating that omitting the pseudoinverse
operator norm factor `‖G†‖` from the asymptotic unknown input reconstruction bound yields a false
inequality (`25 / 9 > 3 * √(25 / 184)`), whereas `proposition_input_repaired` holds. -/
theorem proposition_input_unscaled_counterexample :
    let α : ℝ := 1 / 2
    let ΔT : Fin 1 → ℝ := fun _ ↦ 3 / 20
    let D : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ := (1 / 2 : ℝ) • 1
    let P : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ := (184 / 25 : ℝ) • 1
    let Z : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ := (4 / 5 : ℝ) • P
    let μ : ℝ := 25 / 184
    let W : ℕ → EuclideanSpace ℝ (Fin (2 * 1)) :=
      fun k ↦ ((-1 : ℝ) ^ k) • EuclideanSpace.single ⟨0, by omega⟩ 1
    let X : ℕ → EuclideanSpace ℝ (Fin (2 * 1)) :=
      Nat.rec 0 fun j xj ↦ aggregateStateStep ΔT xj (W j)
    let Y : ℕ → EuclideanSpace ℝ (Fin (2 * 1)) :=
      fun j ↦ aggregateOutput D (X j) (W j)
    let Xhat : ℕ → EuclideanSpace ℝ (Fin (2 * 1)) :=
      Nat.rec 0 fun j xhatj ↦
        uioPredictStep (uavObserverState P Z) (uavObserverGain P Z) xhatj (Y j)
    IsUavObserverLmiSolution α ΔT D (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ) P Z μ ∧
      Dynamics.SeqLinfBounded W ∧
      Dynamics.seqLinfNorm W = 1 ∧
      Filter.limsup (fun k ↦ ‖uioInputEstimate ΔT Xhat Y k - W k‖) Filter.atTop = 25 / 9 ∧
      3 * Real.sqrt μ * Dynamics.seqLinfNorm W <
        Filter.limsup (fun k ↦ ‖uioInputEstimate ΔT Xhat Y k - W k‖) Filter.atTop ∧
      Filter.limsup (fun k ↦ ‖uioInputEstimate ΔT Xhat Y k - W k‖) Filter.atTop ≤
        3 * ‖(inputEstMatrix ΔT).leftMoorePenrose‖ * Real.sqrt μ *
          Dynamics.seqLinfNorm W := by
  dsimp only
  set α : ℝ := 1 / 2
  set ΔT : Fin 1 → ℝ := fun _ ↦ 3 / 20
  set D : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ := (1 / 2 : ℝ) • 1
  set P : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ := (184 / 25 : ℝ) • 1
  set Z : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ := (4 / 5 : ℝ) • P
  set μ : ℝ := 25 / 184
  set W : ℕ → EuclideanSpace ℝ (Fin (2 * 1)) :=
    fun k ↦ ((-1 : ℝ) ^ k) • EuclideanSpace.single ⟨0, by omega⟩ 1
  set X : ℕ → EuclideanSpace ℝ (Fin (2 * 1)) :=
    Nat.rec 0 fun j xj ↦ aggregateStateStep ΔT xj (W j)
  set Y : ℕ → EuclideanSpace ℝ (Fin (2 * 1)) :=
    fun j ↦ aggregateOutput D (X j) (W j)
  set Xhat : ℕ → EuclideanSpace ℝ (Fin (2 * 1)) :=
    Nat.rec 0 fun j xhatj ↦
      uioPredictStep (uavObserverState P Z) (uavObserverGain P Z) xhatj (Y j)
  obtain ⟨hsol_sharp, hw_bdd, hw_norm, hlim_sharp, hlt_sharp⟩ :=
    Dynamics.planar_input_scaling_sharpness
  have hBT : samplingMatrix ΔT = (3 / 20 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    rw [samplingMatrix_def]
    by_cases hij : i = j
    · subst hij
      simp [ΔT]
    · simp [hij]
  have hsol : IsUavObserverLmiSolution α ΔT D
      (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℝ) P Z μ := by
    rw [isUavObserverLmiSolution_def, hBT]
    exact hsol_sharp
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := (3 / 20 : ℝ) • 1
  let C : Matrix (Fin 2) (Fin 2) ℝ := 1
  let L : Matrix (Fin 2) (Fin 2) ℝ := P⁻¹ * Z
  let Q : Matrix (Fin 2) (Fin 2) ℝ := A - L * C
  let G₀ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℝ := Matrix.fromRows B (0 : Matrix (Fin 2) (Fin 2) ℝ)
  let x : ℕ → EuclideanSpace ℝ (Fin 2) :=
    Nat.rec 0 fun j xj ↦ A.toEuclideanLin xj + B.toEuclideanLin (W j)
  let y : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun j ↦ C.toEuclideanLin (x j) + D.toEuclideanLin (W j)
  let xhat : ℕ → EuclideanSpace ℝ (Fin 2) :=
    Nat.rec 0 fun j xhatj ↦ Q.toEuclideanLin xhatj + L.toEuclideanLin (y j)
  have hX_eq : ∀ j, X j = x j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      change aggregateStateStep ΔT (X j) (W j) = A.toEuclideanLin (x j) + B.toEuclideanLin (W j)
      rw [aggregateStateStep_def, ih, hBT]
  have hY_eq : ∀ j, Y j = y j := by
    intro j
    change aggregateOutput D (X j) (W j) = C.toEuclideanLin (x j) + D.toEuclideanLin (W j)
    rw [aggregateOutput_def, hX_eq j]
  have hXhat_eq : ∀ j, Xhat j = xhat j := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      change uioPredictStep (uavObserverState P Z) (uavObserverGain P Z) (Xhat j) (Y j) =
        Q.toEuclideanLin (xhat j) + L.toEuclideanLin (y j)
      rw [uioPredictStep_def, uavObserverState_def, uavObserverGain_def, ih, hY_eq j]
      simp only [Q, A, L, C, Matrix.mul_one]
  have hest_eq : (fun k ↦ ‖uioInputEstimate ΔT Xhat Y k - W k‖) =
      (fun k ↦ ‖Dynamics.observerInputEstimate G₀.leftMoorePenrose A C xhat y k - W k‖) := by
    ext k
    rw [uioInputEstimate_eq_observerInputEstimate ΔT Xhat Y k]
    have hXhat_fun : Xhat = xhat := funext hXhat_eq
    have hY_fun : Y = y := funext hY_eq
    rw [hBT, hXhat_fun, hY_fun]
  have hlim : Filter.limsup (fun k ↦ ‖uioInputEstimate ΔT Xhat Y k - W k‖) Filter.atTop =
      25 / 9 := by
    rw [hest_eq]
    exact hlim_sharp
  have hlt : 3 * Real.sqrt μ * Dynamics.seqLinfNorm W <
      Filter.limsup (fun k ↦ ‖uioInputEstimate ΔT Xhat Y k - W k‖) Filter.atTop := by
    rw [hest_eq]
    exact hlt_sharp
  have hrep : Filter.limsup (fun k ↦ ‖uioInputEstimate ΔT Xhat Y k - W k‖) Filter.atTop ≤
      3 * ‖(inputEstMatrix ΔT).leftMoorePenrose‖ * Real.sqrt μ *
        Dynamics.seqLinfNorm W :=
    proposition_input_repaired (by norm_num) (by norm_num) (fun _ ↦ by norm_num [ΔT])
      hsol (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hw_bdd
  exact ⟨hsol, hw_bdd, hw_norm, hlim, hlt, hrep⟩

/-- Explicit two-UAV counterexample at azimuth angles `0` and `π / 6` showing that transmitting
the unconjugated zero-forcing beamformer matrix product `F s_hat` leaves nonzero inter-UAV
interference `1 - I` at the second UAV, whereas conjugating `F` cancels interference. -/
theorem zfBeamformer_unconjugated_interference_counterexample :
    let θhat : Fin 2 → ℝ := ![0, Real.pi / 6]
    let sHat : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let sLit : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 (zfBeamformer 2 2 (1 / 2) 1 θhat *ᵥ sHat.ofLp)
    let sConj : EuclideanSpace ℂ (Fin 2) :=
      WithLp.toLp 2 ((zfBeamformer 2 2 (1 / 2) 1 θhat).map star *ᵥ sHat.ofLp)
    (∀ i, θhat i ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) ∧
      Pairwise (fun i j ↦ θhat i ≠ θhat j) ∧
      ⟪centralSteeringVec 2 (1 / 2) 1 (θhat 1), sLit⟫_ℂ = 1 - Complex.I ∧
      ⟪centralSteeringVec 2 (1 / 2) 1 (θhat 1), sLit⟫_ℂ ≠ 0 ∧
      ⟪centralSteeringVec 2 (1 / 2) 1 (θhat 1), sConj⟫_ℂ = 0 := by
  dsimp only
  set θhat : Fin 2 → ℝ := ![0, Real.pi / 6]
  set sHat : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
  set sLit : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 (zfBeamformer 2 2 (1 / 2) 1 θhat *ᵥ sHat.ofLp)
  set sConj : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 ((zfBeamformer 2 2 (1 / 2) 1 θhat).map star *ᵥ sHat.ofLp)
  have hIoo : ∀ i, θhat i ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by
    intro i
    fin_cases i <;> simp [θhat] <;> constructor <;> linarith [Real.pi_pos]
  have hpair : Pairwise (fun i j ↦ θhat i ≠ θhat j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [θhat] at hij ⊢; linarith [Real.pi_pos]
  have hnode0 : steeringPhaseNode (1 / 2) 1 (θhat 0) = 1 := by
    rw [steeringPhaseNode_def]
    simp [θhat]
  have hnode1 : steeringPhaseNode (1 / 2) 1 (θhat 1) = Complex.I := by
    rw [steeringPhaseNode_def]
    have hθ1 : θhat 1 = Real.pi / 6 := rfl
    have harg : (2 * Real.pi / 1 * (1 / 2) * Real.sin (θhat 1) : ℝ) = Real.pi / 2 := by
      rw [hθ1, Real.sin_pi_div_six]
      ring
    rw [harg]
    push_cast
    rw [mul_comm]
    exact Complex.exp_pi_div_two_mul_I
  let A : Matrix (Fin 2) (Fin 2) ℂ := steeringMatrix 2 2 (1 / 2) 1 θhat
  have hA : A = !![1, 1; 1, Complex.I] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
    · dsimp only [A]
      simp only [Fin.zero_eta, Fin.mk_one]
      rw [steeringMatrix_apply, centralSteeringVec_eq_pow]
      first | (rw [hnode0]; norm_num) | (rw [hnode1]; norm_num)
  let G : Matrix (Fin 2) (Fin 2) ℂ := Aᵀ * A.map star
  let H : Matrix (Fin 2) (Fin 2) ℂ :=
    !![1, (-1 + Complex.I) / 2; (-1 - Complex.I) / 2, 1]
  have hGH : G * H = 1 := by
    rw [show G = Aᵀ * A.map star from rfl, hA]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [H, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, Matrix.map_apply,
        Fin.zero_eta, Fin.mk_one, Matrix.one_apply_eq, Matrix.one_apply_ne, ne_eq, zero_ne_one,
        one_ne_zero, not_false_eq_true] <;>
      norm_num [Complex.ext_iff]
  have hGinv : G⁻¹ = H := Matrix.inv_eq_right_inv hGH
  have hlit : ⟪centralSteeringVec 2 (1 / 2) 1 (θhat 1), sLit⟫_ℂ = 1 - Complex.I := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    have hvec : centralSteeringVec 2 (1 / 2) 1 (θhat 1) =
        WithLp.toLp 2 ![1, Complex.I] := by
      ext m
      fin_cases m <;>
      · simp only [Fin.zero_eta, Fin.mk_one]
        rw [centralSteeringVec_eq_pow, hnode1]
        norm_num
    have hslit_eq : sLit.ofLp = (A.map star * G⁻¹) *ᵥ sHat.ofLp := by
      simp [sLit, zfBeamformer_eq, G, A]
    rw [hslit_eq, hGinv, hvec, hA]
    simp [H, sHat, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two,
      Complex.ext_iff]
  have hlit_ne : ⟪centralSteeringVec 2 (1 / 2) 1 (θhat 1), sLit⟫_ℂ ≠ 0 := by
    rw [hlit]
    intro h0
    have him := congrArg Complex.im h0
    simp at him
  have hphase : Pairwise (fun i j ↦
      steeringPhaseNode (1 / 2) 1 (θhat i) ≠ steeringPhaseNode (1 / 2) 1 (θhat j)) :=
    fun i j hij ↦
      (steeringPhaseNode_injOn_Ioo (by norm_num) (by norm_num) (by norm_num)).ne
        (hIoo i) (hIoo j) (hpair hij)
  have hconj : ⟪centralSteeringVec 2 (1 / 2) 1 (θhat 1), sConj⟫_ℂ = 0 := by
    simpa [sConj, sHat] using
      (zfBeamformer_zero_forcing 2 (1 : ℂ) (by norm_num) hphase sHat 0 1).1
  exact ⟨hIoo, hpair, hlit, hlit_ne, hconj⟩

end SourceDiscrepancies

/-! ### 2. Section IV Sinusoidal UAV Trajectories -/

section CircularTrajectories

/-- Nominal circular-orbit planar velocity vector
`[R * ω * cos (ω * ΔT * k + φ), -(R * ω * sin (ω * ΔT * k + φ))]` at time step `k`. -/
@[expose] noncomputable def circularNominalVelocity (R φ ω ΔT : ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![R * ω * Real.cos (ω * ΔT * k + φ), -(R * ω * Real.sin (ω * ΔT * k + φ))]

/-- Definitional unfolding of `circularNominalVelocity`. -/
theorem circularNominalVelocity_def (R φ ω ΔT : ℝ) (k : ℕ) :
    circularNominalVelocity R φ ω ΔT k =
      WithLp.toLp 2
        ![R * ω * Real.cos (ω * ΔT * k + φ), -(R * ω * Real.sin (ω * ΔT * k + φ))] :=
  rfl

/-- Coordinatewise evaluation of `circularNominalVelocity`. -/
@[simp]
theorem circularNominalVelocity_apply (R φ ω ΔT : ℝ) (k : ℕ) (c : Fin 2) :
    circularNominalVelocity R φ ω ΔT k c =
      ![R * ω * Real.cos (ω * ΔT * k + φ), -(R * ω * Real.sin (ω * ΔT * k + φ))] c :=
  rfl

/-- Euclidean norm of `circularNominalVelocity R φ ω ΔT k` equals `|R * ω|`. -/
theorem norm_circularNominalVelocity (R φ ω ΔT : ℝ) (k : ℕ) :
    ‖circularNominalVelocity R φ ω ΔT k‖ = |R * ω| := by
  have hsq : ‖circularNominalVelocity R φ ω ΔT k‖ ^ 2 = |R * ω| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [circularNominalVelocity_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, neg_sq]
    calc (R * ω * Real.cos (ω * ΔT * k + φ)) ^ 2 + (R * ω * Real.sin (ω * ΔT * k + φ)) ^ 2
        = (R * ω) ^ 2 *
            (Real.cos (ω * ΔT * k + φ) ^ 2 + Real.sin (ω * ΔT * k + φ) ^ 2) := by ring
      _ = (R * ω) ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = (R * ω) ^ 2 := mul_one _
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

/-- Sinusoidal velocity perturbation vector
`[(R * ω / 5) * cos (10 * ω * ΔT * k + φ), -((R * ω / 5) * sin (10 * ω * ΔT * k + φ))]`
at time step `k`. -/
@[expose] noncomputable def circularPerturbationVelocity (R φ ω ΔT : ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![(R * ω / 5) * Real.cos (10 * ω * ΔT * k + φ),
      -((R * ω / 5) * Real.sin (10 * ω * ΔT * k + φ))]

/-- Definitional unfolding of `circularPerturbationVelocity`. -/
theorem circularPerturbationVelocity_def (R φ ω ΔT : ℝ) (k : ℕ) :
    circularPerturbationVelocity R φ ω ΔT k =
      WithLp.toLp 2
        ![(R * ω / 5) * Real.cos (10 * ω * ΔT * k + φ),
          -((R * ω / 5) * Real.sin (10 * ω * ΔT * k + φ))] :=
  rfl

/-- Coordinatewise evaluation of `circularPerturbationVelocity`. -/
@[simp]
theorem circularPerturbationVelocity_apply (R φ ω ΔT : ℝ) (k : ℕ) (c : Fin 2) :
    circularPerturbationVelocity R φ ω ΔT k c =
      ![(R * ω / 5) * Real.cos (10 * ω * ΔT * k + φ),
        -((R * ω / 5) * Real.sin (10 * ω * ΔT * k + φ))] c :=
  rfl

/-- Euclidean norm of `circularPerturbationVelocity R φ ω ΔT k` equals `|R * ω| / 5`. -/
theorem norm_circularPerturbationVelocity (R φ ω ΔT : ℝ) (k : ℕ) :
    ‖circularPerturbationVelocity R φ ω ΔT k‖ = |R * ω| / 5 := by
  have hsq : ‖circularPerturbationVelocity R φ ω ΔT k‖ ^ 2 = (|R * ω| / 5) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [circularPerturbationVelocity_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, neg_sq]
    calc ((R * ω / 5) * Real.cos (10 * ω * ΔT * k + φ)) ^ 2 +
          ((R * ω / 5) * Real.sin (10 * ω * ΔT * k + φ)) ^ 2
        = (R * ω / 5) ^ 2 *
            (Real.cos (10 * ω * ΔT * k + φ) ^ 2 + Real.sin (10 * ω * ΔT * k + φ) ^ 2) := by ring
      _ = (R * ω / 5) ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
      _ = (|R * ω| / 5) ^ 2 := by rw [mul_one, div_pow, div_pow, sq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (div_nonneg (abs_nonneg _) (by norm_num))).mp hsq

/-- Lumped unknown input sequence generated by circular nominal velocities and sinusoidal
velocity perturbations across `N` UAVs. -/
@[expose] noncomputable def circularLumpedInput {N : ℕ} (R φ : Fin N → ℝ) (ω : ℝ)
    (ΔT : Fin N → ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin (2 * N)) :=
  lumpedUnknownInput ΔT
    (uavStackLinearEquiv N (fun i ↦ circularNominalVelocity (R i) (φ i) ω (ΔT i) k))
    (uavStackLinearEquiv N (fun i ↦ circularPerturbationVelocity (R i) (φ i) ω (ΔT i) k))

/-- Definitional unfolding of `circularLumpedInput`. -/
theorem circularLumpedInput_def {N : ℕ} (R φ : Fin N → ℝ) (ω : ℝ)
    (ΔT : Fin N → ℝ) (k : ℕ) :
    circularLumpedInput R φ ω ΔT k =
      lumpedUnknownInput ΔT
        (uavStackLinearEquiv N (fun i ↦ circularNominalVelocity (R i) (φ i) ω (ΔT i) k))
        (uavStackLinearEquiv N
          (fun i ↦ circularPerturbationVelocity (R i) (φ i) ω (ΔT i) k)) :=
  rfl

/-- Coordinatewise evaluation of `circularLumpedInput`. -/
@[simp]
theorem circularLumpedInput_apply {N : ℕ} (R φ : Fin N → ℝ) (ω : ℝ)
    (ΔT : Fin N → ℝ) (k : ℕ) (idx : Fin (2 * N)) :
    circularLumpedInput R φ ω ΔT k idx =
      circularNominalVelocity (R ⟨idx.val / 2, by omega⟩)
        (φ ⟨idx.val / 2, by omega⟩) ω (ΔT ⟨idx.val / 2, by omega⟩) k
        ⟨idx.val % 2, by omega⟩ +
      ((samplingMatrix ΔT)⁻¹ *ᵥ
        (uavStackLinearEquiv N
          (fun i ↦ circularPerturbationVelocity (R i) (φ i) ω (ΔT i) k)).ofLp) idx := by
  simp [circularLumpedInput_def, lumpedUnknownInput_def, Matrix.toEuclideanLin,
    Matrix.toLpLin_apply]

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, f i ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have ih' := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma norm_uavStackLinearEquiv_le {N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    ‖uavStackLinearEquiv N u‖ ≤ ∑ i : Fin N, ‖u i‖ := by
  have hsq : ‖uavStackLinearEquiv N u‖ ^ 2 ≤ (∑ i : Fin N, ‖u i‖) ^ 2 := by
    rw [norm_sq_uavStackLinearEquiv]
    exact sum_sq_le_sq_sum Finset.univ (fun i ↦ ‖u i‖) fun i _ ↦ norm_nonneg (u i)
  exact le_of_pow_le_pow_left₀ two_ne_zero
    (Finset.sum_nonneg fun i _ ↦ norm_nonneg (u i)) hsq

/-- Uniform $\ell_\infty$ boundedness and norm upper bound for `circularLumpedInput` under
nonzero sampling intervals `ΔT`. -/
theorem circularLumpedInput_bounded {N : ℕ} (R φ : Fin N → ℝ) (ω : ℝ)
    (ΔT : Fin N → ℝ) (hΔT : ∀ i, ΔT i ≠ 0) :
    Dynamics.SeqLinfBounded (circularLumpedInput R φ ω ΔT) ∧
      Dynamics.seqLinfNorm (circularLumpedInput R φ ω ΔT) ≤
        ∑ i : Fin N, (|R i * ω| + |ΔT i|⁻¹ * (|R i * ω| / 5)) := by
  let C : ℝ := ∑ i : Fin N, (|R i * ω| + |ΔT i|⁻¹ * (|R i * ω| / 5))
  have hpt : ∀ k, ‖circularLumpedInput R φ ω ΔT k‖ ≤ C := by
    intro k
    let u : Fin N → EuclideanSpace ℝ (Fin 2) := fun i ↦
      circularNominalVelocity (R i) (φ i) ω (ΔT i) k +
        (ΔT i)⁻¹ • circularPerturbationVelocity (R i) (φ i) ω (ΔT i) k
    have hstack : circularLumpedInput R φ ω ΔT k = uavStackLinearEquiv N u := by
      ext idx
      rw [circularLumpedInput_apply, nonsing_inv_samplingMatrix ΔT hΔT]
      simp only [samplingMatrix_def, Matrix.mulVec_diagonal, uavStackLinearEquiv_apply,
        PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, u]
    rw [hstack]
    have hle := norm_uavStackLinearEquiv_le u
    refine hle.trans (Finset.sum_le_sum fun i _ ↦ ?_)
    calc ‖u i‖
        ≤ ‖circularNominalVelocity (R i) (φ i) ω (ΔT i) k‖ +
            ‖(ΔT i)⁻¹ • circularPerturbationVelocity (R i) (φ i) ω (ΔT i) k‖ :=
          norm_add_le _ _
      _ = |R i * ω| + |ΔT i|⁻¹ * (|R i * ω| / 5) := by
          rw [norm_circularNominalVelocity, norm_smul, Real.norm_eq_abs, abs_inv,
            norm_circularPerturbationVelocity]
  have hbdd : Dynamics.SeqLinfBounded (circularLumpedInput R φ ω ΔT) := by
    rw [Dynamics.seqLinfBounded_iff]
    refine ⟨C, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hpt k
  exact ⟨hbdd, Dynamics.seqLinfNorm_le hpt⟩

end CircularTrajectories

/-! ### 3. Section IV LMI Verification and Delay-Cutoff Infeasibility -/

section Section4LmiAndCutoffs

private lemma section4_lmi_scenario_aux {p z μ l q s : ℝ}
    (hp : 0 < p) (hμ : 0 < μ) (hperf : 1 / p ≤ μ)
    (hobs : (p * 1 - z * 1) ^ 2 / ((1 - (1 / 2 : ℝ)) * p) +
      (z * (1 / 2 : ℝ) - p * (3 / 20 : ℝ)) ^ 2 / (1 / 2 : ℝ) ≤ p)
    (hl : p⁻¹ * z = l) (hq : 1 - l = q) (hs : s ^ 2 = μ) (hs0 : 0 ≤ s) :
    let α : ℝ := 1 / 2
    let ΔT : Fin 4 → ℝ := fun _ ↦ 3 / 20
    let D : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ := (1 / 2 : ℝ) • 1
    let H : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ := 1
    let P : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ := p • 1
    let Z : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ := z • 1
    IsUavObserverLmiSolution α ΔT D H P Z μ ∧
      Real.sqrt μ = s ∧
      uavObserverGain P Z = l • 1 ∧
      uavObserverState P Z = q • 1 := by
  dsimp only
  have hBT : samplingMatrix (fun _ : Fin 4 ↦ (3 / 20 : ℝ)) =
      (3 / 20 : ℝ) • (1 : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ) := by
    ext i j
    rw [samplingMatrix_def]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  have hsol : IsUavObserverLmiSolution (1 / 2 : ℝ) (fun _ : Fin 4 ↦ 3 / 20)
      ((1 / 2 : ℝ) • (1 : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ))
      (1 : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ) (p • 1) (z • 1) μ := by
    rw [isUavObserverLmiSolution_def, hBT]
    have hraw := Dynamics.isObserverLmiSolution_smul_one (n := Fin (2 * 4))
      (α := 1 / 2) (a := 1) (b := 3 / 20) (c := 1) (d := 1 / 2) (p := p) (z := z) (μ := μ)
      (by norm_num) (by norm_num) hp hμ hperf hobs
    rwa [one_smul ℝ (1 : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ)] at hraw
  have hsqrt : Real.sqrt μ = s := by
    rw [← hs, Real.sqrt_sq hs0]
  have hL : uavObserverGain (p • (1 : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ)) (z • 1) = l • 1 := by
    rw [uavObserverGain_def, Dynamics.smul_one_inv hp.ne', Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul, hl]
  have hQ : uavObserverState (p • (1 : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ)) (z • 1) = q • 1 := by
    rw [uavObserverState_def, hL,
      show (1 : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ) - l • 1 = (1 - l) • 1 by
        rw [sub_smul, one_smul],
      hq]
  exact ⟨hsol, hsqrt, hL, hQ⟩

/-- Verification of the three four-UAV LMI design triples at `α = 1 / 2`, `ΔT = 3 / 20`, and
`D = (1 / 2) • 1`, yielding performance levels `21 / 100`, `47 / 100`, and `24 / 25`. -/
theorem section4_lmi_scenarios :
    let α : ℝ := 1 / 2
    let ΔT : Fin 4 → ℝ := fun _ ↦ 3 / 20
    let D : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ := (1 / 2 : ℝ) • 1
    let H : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ := 1
    let P₁ : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ := (25 : ℝ) • 1
    let Z₁ : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ := (39 / 4 : ℝ) • 1
    let μ₁ : ℝ := 441 / 10000
    let P₂ : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ := (5 : ℝ) • 1
    let Z₂ : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ := (3 : ℝ) • 1
    let μ₂ : ℝ := 2209 / 10000
    let P₃ : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ := (2 : ℝ) • 1
    let Z₃ : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ := (38 / 25 : ℝ) • 1
    let μ₃ : ℝ := 576 / 625
    (IsUavObserverLmiSolution α ΔT D H P₁ Z₁ μ₁ ∧
      Real.sqrt μ₁ = 21 / 100 ∧
      uavObserverGain P₁ Z₁ = (39 / 100 : ℝ) • 1 ∧
      uavObserverState P₁ Z₁ = (61 / 100 : ℝ) • 1) ∧
    (IsUavObserverLmiSolution α ΔT D H P₂ Z₂ μ₂ ∧
      Real.sqrt μ₂ = 47 / 100 ∧
      uavObserverGain P₂ Z₂ = (3 / 5 : ℝ) • 1 ∧
      uavObserverState P₂ Z₂ = (2 / 5 : ℝ) • 1) ∧
    (IsUavObserverLmiSolution α ΔT D H P₃ Z₃ μ₃ ∧
      Real.sqrt μ₃ = 24 / 25 ∧
      uavObserverGain P₃ Z₃ = (19 / 25 : ℝ) • 1 ∧
      uavObserverState P₃ Z₃ = (6 / 25 : ℝ) • 1) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · exact section4_lmi_scenario_aux (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact section4_lmi_scenario_aux (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact section4_lmi_scenario_aux (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- General LMI infeasibility criterion for large sampling intervals: when `0 < α < 1`, `0 < μ₀`,
some UAV `i₀` has sampling interval `ΔT i₀ = dt`, and `(1 - α) + 4 * α * μ₀ < (1 - 2 * dt) ^ 2`,
no triple `(P, Z, μ)` with `μ ≤ μ₀` solves the UAV observer synthesis LMIs for `D = (1 / 2) • 1`
and `H = 1`. -/
theorem lmi_infeasible_of_large_dt {N : ℕ} {α μ₀ dt : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) (hμ₀ : 0 < μ₀)
    {ΔT : Fin N → ℝ} (hi₀ : ∃ i₀ : Fin N, ΔT i₀ = dt)
    (hcut : (1 - α) + 4 * α * μ₀ < (1 - 2 * dt) ^ 2)
    {μ : ℝ} (hμ : μ ≤ μ₀)
    (P Z : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) :
    ¬ IsUavObserverLmiSolution α ΔT
        ((1 / 2 : ℝ) • (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ))
        (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) P Z μ := by
  intro hsol
  obtain ⟨i₀, hΔTi₀⟩ := hi₀
  let idx : Fin (2 * N) := ⟨2 * i₀.val, by omega⟩
  let v : EuclideanSpace ℝ (Fin (2 * N)) := EuclideanSpace.single idx 1
  have hv_norm : ‖v‖ = 1 := by simp [v]
  have hsol' : Dynamics.IsObserverLmiSolution α 1 (samplingMatrix ΔT) 1
      ((1 / 2 : ℝ) • (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ))
      (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) P Z μ := hsol
  have hperf := Dynamics.observer_perf_sq_le hsol' v
  have h1_v : (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ).toEuclideanLin v = v := by
    simp [Matrix.toEuclideanLin]
  rw [h1_v, hv_norm, one_pow] at hperf
  have hμ_pos : 0 < μ := hsol.2.1
  have hvPv_pos : 0 < ⟪v, P.toEuclideanLin v⟫_ℝ := by nlinarith
  have hvPv_ge : 1 ≤ μ₀ * ⟪v, P.toEuclideanLin v⟫_ℝ := by nlinarith
  have h1_div : 1 / μ₀ ≤ ⟪v, P.toEuclideanLin v⟫_ℝ := (div_le_iff₀' hμ₀).mpr hvPv_ge
  have hlyap := Dynamics.observer_lyapunov_step hsol' v ((2 : ℝ) • v)
  dsimp only at hlyap
  set L : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ := P⁻¹ * Z
  set Q : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ := 1 - L * 1
  set e₁ : EuclideanSpace ℝ (Fin (2 * N)) :=
    Q.toEuclideanLin v +
      (L * ((1 / 2 : ℝ) • (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)) -
        samplingMatrix ΔT).toEuclideanLin ((2 : ℝ) • v)
  have hBTv : (samplingMatrix ΔT).toEuclideanLin v = dt • v := by
    ext j
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, samplingMatrix_def,
      Matrix.mulVec_diagonal, PiLp.smul_apply, smul_eq_mul, v, PiLp.single_apply]
    by_cases hj : j = idx
    · rw [hj]
      have hdiv : (⟨idx.val / 2, by omega⟩ : Fin N) = i₀ := Fin.ext (by simp [idx])
      simp [hdiv, hΔTi₀]
    · simp [hj]
  have he₁_eq : e₁ = (1 - 2 * dt) • v := by
    ext j
    simp only [e₁, Q, Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.add_apply,
      PiLp.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.sub_mulVec,
      Matrix.one_mulVec, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mulVec,
      WithLp.ofLp_smul, Matrix.mulVec_smul]
    have hBTj := congrArg (fun u : EuclideanSpace ℝ (Fin (2 * N)) ↦ u j) hBTv
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, PiLp.smul_apply, smul_eq_mul] at hBTj
    rw [hBTj]
    ring
  have hlhs : ⟪e₁, P.toEuclideanLin e₁⟫_ℝ = (1 - 2 * dt) ^ 2 * ⟪v, P.toEuclideanLin v⟫_ℝ := by
    rw [he₁_eq, map_smul, real_inner_smul_left, real_inner_smul_right]
    ring
  have hw_norm : ‖(2 : ℝ) • v‖ ^ 2 = 4 := by
    rw [norm_smul, hv_norm, mul_one, Real.norm_eq_abs, sq_abs]
    norm_num
  rw [hlhs, hw_norm] at hlyap
  have h4α : 4 * α ≤ 4 * α * μ₀ * ⟪v, P.toEuclideanLin v⟫_ℝ := by
    calc 4 * α = (4 * α * μ₀) * (1 / μ₀) := by field_simp [hμ₀.ne']
      _ ≤ (4 * α * μ₀) * ⟪v, P.toEuclideanLin v⟫_ℝ :=
          mul_le_mul_of_nonneg_left h1_div (mul_nonneg (mul_nonneg (by norm_num) hα₀.le) hμ₀.le)
      _ = 4 * α * μ₀ * ⟪v, P.toEuclideanLin v⟫_ℝ := by ring
  have hle_mul : (1 - 2 * dt) ^ 2 * ⟪v, P.toEuclideanLin v⟫_ℝ ≤
      ((1 - α) + 4 * α * μ₀) * ⟪v, P.toEuclideanLin v⟫_ℝ := by
    linarith
  have hle_cut : (1 - 2 * dt) ^ 2 ≤ (1 - α) + 4 * α * μ₀ :=
    le_of_mul_le_mul_right hle_mul hvPv_pos
  linarith

/-- Specialization of `lmi_infeasible_of_large_dt` to `α = 1 / 2` for the three four-UAV
delay-cutoff pairs `(μ ≤ 1 / 20, ΔT = 89 / 100)`, `(μ ≤ 1 / 4, ΔT = 101 / 100)`, and
`(μ ≤ 1, ΔT = 13 / 10)`. -/
theorem section4_dt_cutoffs_infeasible :
    let α : ℝ := 1 / 2
    let D : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ := (1 / 2 : ℝ) • 1
    let H : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ := 1
    (∀ P Z : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ, ∀ μ ≤ (1 / 20 : ℝ),
      ¬ IsUavObserverLmiSolution α (fun _ : Fin 4 ↦ 89 / 100) D H P Z μ) ∧
    (∀ P Z : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ, ∀ μ ≤ (1 / 4 : ℝ),
      ¬ IsUavObserverLmiSolution α (fun _ : Fin 4 ↦ 101 / 100) D H P Z μ) ∧
    (∀ P Z : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ, ∀ μ ≤ (1 : ℝ),
      ¬ IsUavObserverLmiSolution α (fun _ : Fin 4 ↦ 13 / 10) D H P Z μ) := by
  dsimp only
  refine ⟨fun P Z μ hμ ↦ ?_, fun P Z μ hμ ↦ ?_, fun P Z μ hμ ↦ ?_⟩
  · exact lmi_infeasible_of_large_dt (by norm_num) (by norm_num) (by norm_num)
      ⟨0, rfl⟩ (by norm_num) hμ P Z
  · exact lmi_infeasible_of_large_dt (by norm_num) (by norm_num) (by norm_num)
      ⟨0, rfl⟩ (by norm_num) hμ P Z
  · exact lmi_infeasible_of_large_dt (by norm_num) (by norm_num) (by norm_num)
      ⟨0, rfl⟩ (by norm_num) hμ P Z

end Section4LmiAndCutoffs

/-! ### 4. Joint 4-UAV Closed-Loop Intended-Domain Witness -/

section ClosedLoopWitness

/-- Joint four-UAV closed-loop witness instantiating `N = 4`, `M_CE = 64`, `N_U = 4`, `d = 1 / 2`,
`lam = 1`, `α = 1 / 2`, `ΔT = 3 / 20`, `D = (1 / 2) • 1`, and `(P₁, Z₁, μ₁)` on circular orbits of
radii `R = ![100, 150, 200, 250]` with `ω = 1 / 2` and `u_p = 0`, simultaneously verifying LMI
feasibility, $\ell_\infty$ boundedness of `W`, asymptotic state tracking and input reconstruction
error bounds, and zero-forcing beamforming interference cancellation. -/
theorem four_uav_closed_loop_witness :
    let α : ℝ := 1 / 2
    let ΔT : Fin 4 → ℝ := fun _ ↦ 3 / 20
    let D : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ := (1 / 2 : ℝ) • 1
    let P₁ : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ := (25 : ℝ) • 1
    let Z₁ : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ := (39 / 4 : ℝ) • 1
    let μ₁ : ℝ := 441 / 10000
    let R : Fin 4 → ℝ := ![100, 150, 200, 250]
    let φ : Fin 4 → ℝ := fun i ↦ (i : ℝ) * (Real.pi / 12)
    let ω : ℝ := 1 / 2
    let u_p : EuclideanSpace ℝ (Fin 2) := 0
    let u₀ : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      fun i ↦ WithLp.toLp 2 ![R i * Real.cos (φ i), R i * Real.sin (φ i)]
    let W : ℕ → EuclideanSpace ℝ (Fin (2 * 4)) := circularLumpedInput R φ ω ΔT
    let X : ℕ → EuclideanSpace ℝ (Fin (2 * 4)) :=
      Nat.rec (uavStackLinearEquiv 4 u₀) fun j xj ↦ aggregateStateStep ΔT xj (W j)
    let Y : ℕ → EuclideanSpace ℝ (Fin (2 * 4)) :=
      fun j ↦ aggregateOutput D (X j) (W j)
    let Xhat : ℕ → EuclideanSpace ℝ (Fin (2 * 4)) :=
      Nat.rec (uavStackLinearEquiv 4 u₀) fun j xhatj ↦
        uioPredictStep (uavObserverState P₁ Z₁) (uavObserverGain P₁ Z₁) xhatj (Y j)
    let uhat₀ : Fin 4 → EuclideanSpace ℝ (Fin 2) := (uavStackLinearEquiv 4).symm (Xhat 0)
    IsUavObserverLmiSolution α ΔT D (1 : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ) P₁ Z₁ μ₁ ∧
      Dynamics.SeqLinfBounded W ∧
      Filter.limsup (fun k ↦ ‖perfOutput (1 : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ)
        (X k) (Xhat k)‖) Filter.atTop ≤ Real.sqrt μ₁ * Dynamics.seqLinfNorm W ∧
      Filter.limsup (fun k ↦ ‖uioInputEstimate ΔT Xhat Y k - W k‖) Filter.atTop ≤
        3 * ‖(inputEstMatrix ΔT).leftMoorePenrose‖ * Real.sqrt μ₁ *
          Dynamics.seqLinfNorm W ∧
      ((∀ i, u_p 0 < uhat₀ i 0) ∧
        Pairwise (fun i j ↦ estimatedAngle u_p (uhat₀ i) ≠ estimatedAngle u_p (uhat₀ j))) ∧
      (∀ (h : ℂ) (sHat : EuclideanSpace ℂ (Fin 4)) (ν : EuclideanSpace ℂ (Fin 4)) (i : Fin 4),
        let θhat : Fin 4 → ℝ := fun j ↦ estimatedAngle u_p (uhat₀ j)
        let s : EuclideanSpace ℂ (Fin 64) :=
          WithLp.toLp 2 ((zfBeamformer 64 4 (1 / 2) 1 θhat).map star *ᵥ sHat.ofLp)
        ⟪centralSteeringVec 64 (1 / 2) 1 (θhat i), s⟫_ℂ = sHat i ∧
          receivedSignal 64 4 (1 / 2) 1 h (θhat i) s ν =
            (((1 / Real.sqrt ((64 : ℝ) * 4) : ℝ) : ℂ) * h * sHat i) •
              uavSteeringVec 4 (1 / 2) 1 (θhat i) + ν) ∧
      (∀ (h : ℂ) {uhat : Fin 4 → EuclideanSpace ℝ (Fin 2)},
        (∀ i, u_p 0 < uhat i 0) →
        Pairwise (fun i j ↦ estimatedAngle u_p (uhat i) ≠ estimatedAngle u_p (uhat j)) →
        ∀ (sHat : EuclideanSpace ℂ (Fin 4)) (ν : EuclideanSpace ℂ (Fin 4)) (i : Fin 4),
          let θhat : Fin 4 → ℝ := fun j ↦ estimatedAngle u_p (uhat j)
          let s : EuclideanSpace ℂ (Fin 64) :=
            WithLp.toLp 2 ((zfBeamformer 64 4 (1 / 2) 1 θhat).map star *ᵥ sHat.ofLp)
          ⟪centralSteeringVec 64 (1 / 2) 1 (θhat i), s⟫_ℂ = sHat i ∧
            receivedSignal 64 4 (1 / 2) 1 h (θhat i) s ν =
              (((1 / Real.sqrt ((64 : ℝ) * 4) : ℝ) : ℂ) * h * sHat i) •
                uavSteeringVec 4 (1 / 2) 1 (θhat i) + ν) := by
  dsimp only
  set α : ℝ := 1 / 2
  set ΔT : Fin 4 → ℝ := fun _ ↦ 3 / 20
  set D : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ := (1 / 2 : ℝ) • 1
  set P₁ : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ := (25 : ℝ) • 1
  set Z₁ : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ := (39 / 4 : ℝ) • 1
  set μ₁ : ℝ := 441 / 10000
  set R : Fin 4 → ℝ := ![100, 150, 200, 250]
  set φ : Fin 4 → ℝ := fun i ↦ (i : ℝ) * (Real.pi / 12)
  set ω : ℝ := 1 / 2
  set u_p : EuclideanSpace ℝ (Fin 2) := 0
  set u₀ : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ WithLp.toLp 2 ![R i * Real.cos (φ i), R i * Real.sin (φ i)]
  set W : ℕ → EuclideanSpace ℝ (Fin (2 * 4)) := circularLumpedInput R φ ω ΔT
  set X : ℕ → EuclideanSpace ℝ (Fin (2 * 4)) :=
    Nat.rec (uavStackLinearEquiv 4 u₀) fun j xj ↦ aggregateStateStep ΔT xj (W j)
  set Y : ℕ → EuclideanSpace ℝ (Fin (2 * 4)) :=
    fun j ↦ aggregateOutput D (X j) (W j)
  set Xhat : ℕ → EuclideanSpace ℝ (Fin (2 * 4)) :=
    Nat.rec (uavStackLinearEquiv 4 u₀) fun j xhatj ↦
      uioPredictStep (uavObserverState P₁ Z₁) (uavObserverGain P₁ Z₁) xhatj (Y j)
  have hsol : IsUavObserverLmiSolution α ΔT D
      (1 : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ) P₁ Z₁ μ₁ :=
    section4_lmi_scenarios.1.1
  have hW : Dynamics.SeqLinfBounded W :=
    (circularLumpedInput_bounded R φ ω ΔT (fun _ ↦ by norm_num [ΔT])).1
  have hstate : Filter.limsup (fun k ↦ ‖perfOutput (1 : Matrix (Fin (2 * 4)) (Fin (2 * 4)) ℝ)
      (X k) (Xhat k)‖) Filter.atTop ≤ Real.sqrt μ₁ * Dynamics.seqLinfNorm W :=
    proposition_state_linf_asymptotic (by norm_num) (by norm_num) hsol
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hW
  have hinput : Filter.limsup (fun k ↦ ‖uioInputEstimate ΔT Xhat Y k - W k‖) Filter.atTop ≤
      3 * ‖(inputEstMatrix ΔT).leftMoorePenrose‖ * Real.sqrt μ₁ *
        Dynamics.seqLinfNorm W :=
    proposition_input_repaired (by norm_num) (by norm_num) (fun _ ↦ by norm_num [ΔT]) hsol
      (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl) hW
  have huhat₀_eq : (uavStackLinearEquiv 4).symm (Xhat 0) = u₀ :=
    (uavStackLinearEquiv 4).symm_apply_apply u₀
  have hR_pos : ∀ i : Fin 4, 0 < R i := by
    intro i
    fin_cases i <;> norm_num [R]
  have hφ_nonneg : ∀ i : Fin 4, 0 ≤ φ i := fun i ↦ by positivity
  have hφ_lt : ∀ i : Fin 4, φ i < Real.pi / 2 := by
    intro i
    fin_cases i <;> simp [φ] <;> linarith [Real.pi_pos]
  have hφ_le_pi : ∀ i : Fin 4, φ i ≤ Real.pi := fun i ↦ by
    linarith [hφ_lt i, Real.pi_pos]
  have hcos_pos : ∀ i : Fin 4, 0 < Real.cos (φ i) := fun i ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ_nonneg i, Real.pi_pos], hφ_lt i⟩
  have hfwd₀ : ∀ i : Fin 4, u_p 0 < ((uavStackLinearEquiv 4).symm (Xhat 0)) i 0 := by
    intro i
    rw [huhat₀_eq]
    simp only [u_p, u₀, PiLp.zero_apply, Matrix.cons_val_zero]
    exact mul_pos (hR_pos i) (hcos_pos i)
  have hnorm₀ : ∀ i : Fin 4, ‖u₀ i - u_p‖ = R i := by
    intro i
    have hsub : u₀ i - u_p = u₀ i := sub_zero _
    rw [hsub]
    have hsq : ‖u₀ i‖ ^ 2 = R i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [u₀, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      calc (R i * Real.cos (φ i)) ^ 2 + (R i * Real.sin (φ i)) ^ 2
          = R i ^ 2 * (Real.cos (φ i) ^ 2 + Real.sin (φ i) ^ 2) := by ring
        _ = R i ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
        _ = R i ^ 2 := mul_one _
    exact (sq_eq_sq₀ (norm_nonneg _) (hR_pos i).le).mp hsq
  have hang₀ : ∀ i : Fin 4, estimatedAngle u_p ((uavStackLinearEquiv 4).symm (Xhat 0) i) = φ i := by
    intro i
    rw [huhat₀_eq, estimatedAngle_def, hnorm₀ i]
    have hcoord : u₀ i 0 - u_p 0 = R i * Real.cos (φ i) := by
      simp [u₀, u_p]
    rw [hcoord, mul_div_cancel_left₀ _ (hR_pos i).ne']
    exact Real.arccos_cos (hφ_nonneg i) (hφ_le_pi i)
  have hpair₀ : Pairwise (fun i j ↦
      estimatedAngle u_p ((uavStackLinearEquiv 4).symm (Xhat 0) i) ≠
        estimatedAngle u_p ((uavStackLinearEquiv 4).symm (Xhat 0) j)) := by
    intro i j hij
    rw [hang₀ i, hang₀ j]
    intro heq
    have hpi12 : (Real.pi / 12 : ℝ) ≠ 0 := by positivity
    have hcast : (i : ℝ) = (j : ℝ) := mul_right_cancel₀ hpi12 heq
    exact hij (Fin.ext (Nat.cast_injective hcast))
  have hzf₀ : ∀ (h : ℂ) (sHat : EuclideanSpace ℂ (Fin 4))
      (ν : EuclideanSpace ℂ (Fin 4)) (i : Fin 4),
      let θhat : Fin 4 → ℝ := fun j ↦
        estimatedAngle u_p ((uavStackLinearEquiv 4).symm (Xhat 0) j)
      let s : EuclideanSpace ℂ (Fin 64) :=
        WithLp.toLp 2 ((zfBeamformer 64 4 (1 / 2) 1 θhat).map star *ᵥ sHat.ofLp)
      ⟪centralSteeringVec 64 (1 / 2) 1 (θhat i), s⟫_ℂ = sHat i ∧
        receivedSignal 64 4 (1 / 2) 1 h (θhat i) s ν =
          (((1 / Real.sqrt ((64 : ℝ) * 4) : ℝ) : ℂ) * h * sHat i) •
            uavSteeringVec 4 (1 / 2) 1 (θhat i) + ν :=
    fun h sHat ν i ↦ beamformer_zero_forcing_of_positions 4 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hfwd₀ hpair₀ sHat ν i
  have hzf_gen : ∀ (h : ℂ) {uhat : Fin 4 → EuclideanSpace ℝ (Fin 2)},
      (∀ i, u_p 0 < uhat i 0) →
      Pairwise (fun i j ↦ estimatedAngle u_p (uhat i) ≠ estimatedAngle u_p (uhat j)) →
      ∀ (sHat : EuclideanSpace ℂ (Fin 4)) (ν : EuclideanSpace ℂ (Fin 4)) (i : Fin 4),
        let θhat : Fin 4 → ℝ := fun j ↦ estimatedAngle u_p (uhat j)
        let s : EuclideanSpace ℂ (Fin 64) :=
          WithLp.toLp 2 ((zfBeamformer 64 4 (1 / 2) 1 θhat).map star *ᵥ sHat.ofLp)
        ⟪centralSteeringVec 64 (1 / 2) 1 (θhat i), s⟫_ℂ = sHat i ∧
          receivedSignal 64 4 (1 / 2) 1 h (θhat i) s ν =
            (((1 / Real.sqrt ((64 : ℝ) * 4) : ℝ) : ℂ) * h * sHat i) •
              uavSteeringVec 4 (1 / 2) 1 (θhat i) + ν :=
    fun h uhat hx hp sHat ν i ↦ beamformer_zero_forcing_of_positions 4 h (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hx hp sHat ν i
  exact ⟨hsol, hW, hstate, hinput, ⟨hfwd₀, hpair₀⟩, hzf₀, hzf_gen⟩

end ClosedLoopWitness

end Papers.arxiv_2111_10665
