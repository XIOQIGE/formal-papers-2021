module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan H. Vogt and Sarah Strikwerda, "Solving
   Bang-Bang Problems Using The Immersed Interface Method and Integer Programming",
   arXiv:2104.08649 (v1), https://arxiv.org/abs/2104.08649. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Optimization.TrustRegion.BinaryTrustRegion
public import Papers.arxiv_2104_08649.DiscreteObjectiveGradient

/-!
# Steepest-Descent Binary Trust-Region Method, Benchmarks, and General Formulation

Formalization of Sections 8–10 (`\label{s:tr}`, Algorithm 1 `\label{A:Steepest}`, and
`\label{eq:moregenproblem}`, lines 338–553) of Vogt and Strikwerda:

1. **Discrete bang-bang steepest-descent trust-region algorithm (Section 8, Algorithm 1)**:
   coupling `discreteTrackingObjVec` and `discreteGradVecSeq` (evaluated on `stateIIMRollout` and
   `adjointIIMAtNode`) into `Optimization.BinaryTrustRegion.BinaryTRState` and
   `Optimization.BinaryTrustRegion.binaryTRRun`, with binary feasibility preservation, monotone
   objective descent, unconditional finite termination, and $1$-opt stationarity at termination.
2. **Numerical experiment benchmarks & rounding heuristic (Section 9)**:
   the continuous-relaxation rounding map (`v_i < 1 ↦ 0`, `v_i ≥ 1 ↦ 1`), the alternating
   bang-bang control benchmark on `[0, 10]` (`N = 10, K = 1, C = 3, T_0 = 70, T_s = 50`), its exact
   continuous piecewise-exponential solution, and a counterexample witness showing that printed
   Eqs. (395)–(399) omit the decaying memory of prior switching intervals and jump at `t = 1`.
3. **General vector-valued binary bang-bang formulation (Section 10)**:
   the vector-constraint Lagrangian `J(T, v) + ∫_0^{tFinal} ∑ j, λ_j(t) C_j(t, T, v) dt`,
   vanishing multiplier residual on feasible trajectories, and scalar specialization to
   `controlLagrangian`.

## Main declarations

- **Discrete trust-region algorithm**: `bangBangDiscreteObj`,
  `bangBangDiscreteObj_def`, `bangBangDiscreteGrad`, `bangBangDiscreteGrad_def`,
  `bangBangTRInit`, `bangBangTRInit_def`, `bangBangTRStep`, `bangBangTRStep_def`,
  `bangBangTRRun`, `bangBangTRRun_def`, `isBinaryVec_bangBangTRRun`,
  `antitone_obj_bangBangTRRun`, `obj_bangBangTRRun_succ_lt_of_pos_ratio`,
  `exists_termination_bangBangTRRun`, `exists_termination_step_oneOpt_bangBangTRRun`.
- **Rounding heuristic & alternating benchmark**: `roundingHeuristic`,
  `roundingHeuristic_def`, `roundingHeuristic_apply`, `isBinaryVec_roundingHeuristic`,
  `roundingHeuristic_eq_self_of_isBinaryVec`, `roundingHeuristic_le_of_isUnitIntervalVec`,
  `altBangControl`, `altBangControl_def`, `isBinaryVec_altBangControl`,
  `altExactState_piece_recurrence`, `printedAltStateFormula`, `printedAltStateFormula_def`,
  `erratum3_printedAltStateFormula_jump_at_one`, `erratum3_printedAltStateFormula_ne_exactState`.
- **General vector-valued problem**: `generalVectorLagrangian`,
  `generalVectorLagrangian_def`, `generalVectorLagrangian_eq_of_constraint_zero`,
  `generalVectorLagrangian_one_eq_controlLagrangian`.
- **Concrete trust-region witness**: `witness_bangBangTR_two_piece`.

## Source correspondence

`paper.tex`, Sections 8–10 (lines 338–553):
- Section 8 (`\label{s:tr}`, Algorithm 1 `\label{A:Steepest}`): `bangBangDiscreteObj`,
  `bangBangDiscreteGrad`, `bangBangTRInit`, `bangBangTRStep`, `bangBangTRRun`,
  `isBinaryVec_bangBangTRRun`, `antitone_obj_bangBangTRRun`, `exists_termination_bangBangTRRun`,
  `exists_termination_step_oneOpt_bangBangTRRun`.
- Section 9 (`\label{numerics}`, Eqs. 386–415): `altBangControl`,
  `altExactState_piece_recurrence`, `printedAltStateFormula`,
  `erratum3_printedAltStateFormula_jump_at_one`, `erratum3_printedAltStateFormula_ne_exactState`,
  `roundingHeuristic`, `isBinaryVec_roundingHeuristic`.
- Section 10 (`\label{eq:moregenproblem}`, Eqs. 527–545): `generalVectorLagrangian`,
  `generalVectorLagrangian_eq_of_constraint_zero`,
  `generalVectorLagrangian_one_eq_controlLagrangian`.

## Formalization Notes

- **Erratum 3 (printed Eqs. 395–399)**: For the alternating bang-bang control (`v_1 = 1, v_2 = 0,
  ...`) on `[0, 10]` with `N = 10, K = 1, C = 3, T_0 = 70, T_s = 50`, Eqs. (395)–(399) print
  `T_0 e^{-Kt} + T_s(1 - e^{-Kt}) + (C/K)(1 - e^{-Kt})` on odd 1-indexed intervals and
  `T_0 e^{-Kt} + T_s(1 - e^{-Kt})` on even intervals, omitting the decaying memory of previous
  switches. That printed formula has a nonzero jump `-3 (1 - e^{-1}) ≠ 0` at `t = 1`
  (`erratum3_printedAltStateFormula_jump_at_one`) and disagrees with `exactState` on `(1, 2)`
  (`erratum3_printedAltStateFormula_ne_exactState`).
-/

@[expose] public section

open Filter MeasureTheory Set PaperLib
open scoped Topology

namespace Papers.arxiv_2104_08649

/-! ### 1. Steepest-Descent Binary Trust-Region Algorithm -/

section DiscreteTrustRegion

/-- Discrete reduced objective `\hat{J}^{\Delta t}(v)` evaluated via the forward IIM state
rollout `stateIIMRollout` (`\label{s:tr}`, Algorithm 1). -/
noncomputable def bangBangDiscreteObj (K C Ts T0 tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (f THat : ℝ → ℝ) (Nt : ℕ) (v : Fin N → ℝ) : ℝ :=
  discreteTrackingObjVec tFinal THat Nt (stateIIMRollout K C Ts T0 tFinal τ N f v Nt)

/-- Definitional unfolding of `bangBangDiscreteObj`. -/
theorem bangBangDiscreteObj_def (K C Ts T0 tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (f THat : ℝ → ℝ) (Nt : ℕ) (v : Fin N → ℝ) :
    bangBangDiscreteObj K C Ts T0 tFinal τ N f THat Nt v =
      discreteTrackingObjVec tFinal THat Nt (stateIIMRollout K C Ts T0 tFinal τ N f v Nt) := rfl

/-- Discrete reduced gradient `g_{\Delta t}(v) : Fin N → ℝ` evaluated via the forward IIM state
rollout and backward IIM adjoint rollout over subinterval step counts `NtSub` starting at global
mesh indices `startIdx` (`\label{s:tr}`, Algorithm 1). -/
noncomputable def bangBangDiscreteGrad (K C Ts T0 tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (f THat : ℝ → ℝ) (Nt : ℕ) (NtSub startIdx : Fin N → ℕ) (v : Fin N → ℝ) : Fin N → ℝ :=
  discreteGradVecSeq C τ N NtSub fun i k ↦
    adjointIIMAtNode K tFinal τ N (stateIIMRollout K C Ts T0 tFinal τ N f v Nt) THat 0 Nt
      (startIdx i + k)

/-- Definitional unfolding of `bangBangDiscreteGrad`. -/
theorem bangBangDiscreteGrad_def (K C Ts T0 tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (f THat : ℝ → ℝ) (Nt : ℕ) (NtSub startIdx : Fin N → ℕ) (v : Fin N → ℝ) :
    bangBangDiscreteGrad K C Ts T0 tFinal τ N f THat Nt NtSub startIdx v =
      discreteGradVecSeq C τ N NtSub fun i k ↦
        adjointIIMAtNode K tFinal τ N (stateIIMRollout K C Ts T0 tFinal τ N f v Nt) THat 0 Nt
          (startIdx i + k) := rfl

/-- Initial state `(v^{(0)}, \Delta_0)` for Algorithm 1. -/
def bangBangTRInit {N : ℕ} (v₀ : Fin N → ℝ) (Δ₀ : ℝ) :
    Optimization.BinaryTrustRegion.BinaryTRState N :=
  ⟨v₀, Δ₀⟩

/-- Definitional unfolding of `bangBangTRInit`. -/
theorem bangBangTRInit_def {N : ℕ} (v₀ : Fin N → ℝ) (Δ₀ : ℝ) :
    bangBangTRInit v₀ Δ₀ = ⟨v₀, Δ₀⟩ := rfl

/-- One iteration of Algorithm 1 applied to `bangBangDiscreteObj` and
`bangBangDiscreteGrad`. -/
noncomputable def bangBangTRStep (K C Ts T0 tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (f THat : ℝ → ℝ) (Nt : ℕ) (NtSub startIdx : Fin N → ℕ) (ρBar : ℝ)
    (st : Optimization.BinaryTrustRegion.BinaryTRState N) :
    Optimization.BinaryTrustRegion.BinaryTRState N :=
  Optimization.BinaryTrustRegion.binaryTRStep
    (bangBangDiscreteObj K C Ts T0 tFinal τ N f THat Nt)
    (bangBangDiscreteGrad K C Ts T0 tFinal τ N f THat Nt NtSub startIdx) ρBar st

/-- Definitional unfolding of `bangBangTRStep`. -/
theorem bangBangTRStep_def (K C Ts T0 tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (f THat : ℝ → ℝ) (Nt : ℕ) (NtSub startIdx : Fin N → ℕ) (ρBar : ℝ)
    (st : Optimization.BinaryTrustRegion.BinaryTRState N) :
    bangBangTRStep K C Ts T0 tFinal τ N f THat Nt NtSub startIdx ρBar st =
      Optimization.BinaryTrustRegion.binaryTRStep
        (bangBangDiscreteObj K C Ts T0 tFinal τ N f THat Nt)
        (bangBangDiscreteGrad K C Ts T0 tFinal τ N f THat Nt NtSub startIdx) ρBar st := rfl

/-- `k`-step trajectory `(v^{(k)}, \Delta_k)` of Algorithm 1 initialized
at `(v₀, Δ₀)`. -/
noncomputable def bangBangTRRun (K C Ts T0 tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (f THat : ℝ → ℝ) (Nt : ℕ) (NtSub startIdx : Fin N → ℕ) (ρBar : ℝ)
    (v₀ : Fin N → ℝ) (Δ₀ : ℝ) (k : ℕ) : Optimization.BinaryTrustRegion.BinaryTRState N :=
  Optimization.BinaryTrustRegion.binaryTRRun
    (bangBangDiscreteObj K C Ts T0 tFinal τ N f THat Nt)
    (bangBangDiscreteGrad K C Ts T0 tFinal τ N f THat Nt NtSub startIdx)
    ρBar (bangBangTRInit v₀ Δ₀) k

/-- Definitional unfolding of `bangBangTRRun`. -/
theorem bangBangTRRun_def (K C Ts T0 tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (f THat : ℝ → ℝ) (Nt : ℕ) (NtSub startIdx : Fin N → ℕ) (ρBar : ℝ)
    (v₀ : Fin N → ℝ) (Δ₀ : ℝ) (k : ℕ) :
    bangBangTRRun K C Ts T0 tFinal τ N f THat Nt NtSub startIdx ρBar v₀ Δ₀ k =
      Optimization.BinaryTrustRegion.binaryTRRun
        (bangBangDiscreteObj K C Ts T0 tFinal τ N f THat Nt)
        (bangBangDiscreteGrad K C Ts T0 tFinal τ N f THat Nt NtSub startIdx)
        ρBar (bangBangTRInit v₀ Δ₀) k := rfl

/-- **Binary feasibility invariance of Algorithm 1**: starting from `v₀ ∈ {0, 1}^N`, every
iterate `v^{(k)}` remains binary (`v^{(k)} ∈ {0, 1}^N`). -/
theorem isBinaryVec_bangBangTRRun (K C Ts T0 tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (f THat : ℝ → ℝ) (Nt : ℕ) (NtSub startIdx : Fin N → ℕ) (ρBar : ℝ)
    {v₀ : Fin N → ℝ} (hv₀ : Optimization.IsBinaryVec v₀) (Δ₀ : ℝ) (k : ℕ) :
    Optimization.IsBinaryVec
      (bangBangTRRun K C Ts T0 tFinal τ N f THat Nt NtSub startIdx ρBar v₀ Δ₀ k).x := by
  rw [bangBangTRRun_def]
  exact Optimization.BinaryTrustRegion.isBinaryVec_binaryTRRun _ _ ρBar
    (by simpa [bangBangTRInit_def] using hv₀) k

/-- **Monotone objective descent of Algorithm 1**: for any `0 ≤ ρBar`, the discrete objective
`k ↦ bangBangDiscreteObj ... (bangBangTRRun ... k).x` is antitone. -/
theorem antitone_obj_bangBangTRRun (K C Ts T0 tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (f THat : ℝ → ℝ) (Nt : ℕ) (NtSub startIdx : Fin N → ℕ) {ρBar : ℝ} (hρBar : 0 ≤ ρBar)
    (v₀ : Fin N → ℝ) (Δ₀ : ℝ) :
    Antitone fun k ↦ bangBangDiscreteObj K C Ts T0 tFinal τ N f THat Nt
      (bangBangTRRun K C Ts T0 tFinal τ N f THat Nt NtSub startIdx ρBar v₀ Δ₀ k).x := by
  intro a b hab
  simpa only [bangBangTRRun_def] using
    Optimization.BinaryTrustRegion.antitone_obj_binaryTRRun
      (bangBangDiscreteObj K C Ts T0 tFinal τ N f THat Nt)
      (bangBangDiscreteGrad K C Ts T0 tFinal τ N f THat Nt NtSub startIdx)
      hρBar (bangBangTRInit v₀ Δ₀) hab

/-- **Strict objective decrease on active steps of Algorithm 1**: whenever `1 ≤ Δ_k` and
`0 < ρ_k`, `bangBangDiscreteObj` strictly decreases at step `k + 1`. -/
theorem obj_bangBangTRRun_succ_lt_of_pos_ratio (K C Ts T0 tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (f THat : ℝ → ℝ) (Nt : ℕ) (NtSub startIdx : Fin N → ℕ) (ρBar : ℝ)
    (v₀ : Fin N → ℝ) (Δ₀ : ℝ) {k : ℕ}
    (hRad : 1 ≤ (bangBangTRRun K C Ts T0 tFinal τ N f THat Nt NtSub startIdx ρBar v₀ Δ₀ k).radius)
    (hρ : 0 < Optimization.BinaryTrustRegion.binaryTRRatio
      (bangBangDiscreteObj K C Ts T0 tFinal τ N f THat Nt)
      (bangBangDiscreteGrad K C Ts T0 tFinal τ N f THat Nt NtSub startIdx)
      (bangBangTRRun K C Ts T0 tFinal τ N f THat Nt NtSub startIdx ρBar v₀ Δ₀ k)) :
    bangBangDiscreteObj K C Ts T0 tFinal τ N f THat Nt
      (bangBangTRRun K C Ts T0 tFinal τ N f THat Nt NtSub startIdx ρBar v₀ Δ₀ (k + 1)).x <
    bangBangDiscreteObj K C Ts T0 tFinal τ N f THat Nt
      (bangBangTRRun K C Ts T0 tFinal τ N f THat Nt NtSub startIdx ρBar v₀ Δ₀ k).x := by
  simpa only [bangBangTRRun_def] using
    Optimization.BinaryTrustRegion.obj_binaryTRRun_succ_lt_of_pos_ratio
      (bangBangDiscreteObj K C Ts T0 tFinal τ N f THat Nt)
      (bangBangDiscreteGrad K C Ts T0 tFinal τ N f THat Nt NtSub startIdx)
      ρBar (bangBangTRInit v₀ Δ₀) hRad hρ

/-- **Unconditional finite termination of Algorithm 1**: for every binary initialization
`v₀ ∈ {0, 1}^N`, initial radius `Δ₀ : ℝ`, and `0 ≤ ρBar`, the while-loop guard `Δ_k ≥ 1`
terminates (`Δ_k < 1`) in finitely many iterations. -/
theorem exists_termination_bangBangTRRun (K C Ts T0 tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (f THat : ℝ → ℝ) (Nt : ℕ) (NtSub startIdx : Fin N → ℕ) {ρBar : ℝ} (hρBar : 0 ≤ ρBar)
    {v₀ : Fin N → ℝ} (hv₀ : Optimization.IsBinaryVec v₀) (Δ₀ : ℝ) :
    ∃ k : ℕ,
      (bangBangTRRun K C Ts T0 tFinal τ N f THat Nt NtSub startIdx ρBar v₀ Δ₀ k).radius < 1 := by
  simpa only [bangBangTRRun_def] using
    Optimization.BinaryTrustRegion.exists_radius_lt_one_binaryTRRun
      (bangBangDiscreteObj K C Ts T0 tFinal τ N f THat Nt)
      (bangBangDiscreteGrad K C Ts T0 tFinal τ N f THat Nt NtSub startIdx)
      hρBar (by simpa [bangBangTRInit_def] using hv₀)

/-- **$1$-opt stationarity dichotomy at termination of Algorithm 1**: whenever `0 ≤ ρBar`,
`v₀ ∈ {0, 1}^N`, and `1 ≤ Δ₀`, there exists a halting transition step `k` with `1 ≤ Δ_k < 2`,
`Δ_{k+1} < 1`, `v^{(k+1)} = v^{(k)}`, `J(v^{(k)}) ≤ J(v^{(0)})`, and either every coordinate
flip gain `binaryFlipGain v^{(k)} (g_{\Delta t}(v^{(k)})) i ≥ 0` or the knapsack trial step
`binaryKnapsackMin v^{(k)} (g_{\Delta t}(v^{(k)})) Δ_k` fails to improve `J`. -/
theorem exists_termination_step_oneOpt_bangBangTRRun (K C Ts T0 tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (f THat : ℝ → ℝ) (Nt : ℕ) (NtSub startIdx : Fin N → ℕ) {ρBar : ℝ} (hρBar : 0 ≤ ρBar)
    {v₀ : Fin N → ℝ} (hv₀ : Optimization.IsBinaryVec v₀) {Δ₀ : ℝ} (hΔ₀ : 1 ≤ Δ₀) :
    ∃ k : ℕ,
      let J := bangBangDiscreteObj K C Ts T0 tFinal τ N f THat Nt
      let g := bangBangDiscreteGrad K C Ts T0 tFinal τ N f THat Nt NtSub startIdx
      let stk := bangBangTRRun K C Ts T0 tFinal τ N f THat Nt NtSub startIdx ρBar v₀ Δ₀ k
      let stk1 := bangBangTRRun K C Ts T0 tFinal τ N f THat Nt NtSub startIdx ρBar v₀ Δ₀ (k + 1)
      Optimization.IsBinaryVec stk.x ∧ 1 ≤ stk.radius ∧ stk.radius < 2 ∧ stk1.radius < 1 ∧
        stk1.x = stk.x ∧ J stk.x ≤ J v₀ ∧
        ((∀ i : Fin N, 0 ≤ Optimization.BinaryTrustRegion.binaryFlipGain stk.x (g stk.x) i) ∨
          (0 < Optimization.BinaryTrustRegion.binaryTRPredRed g stk ∧
            J stk.x ≤ J (Optimization.BinaryTrustRegion.binaryKnapsackMin
              stk.x (g stk.x) stk.radius))) := by
  simpa only [bangBangTRRun_def, bangBangTRInit_def] using
    Optimization.BinaryTrustRegion.exists_termination_step_oneOpt
      (bangBangDiscreteObj K C Ts T0 tFinal τ N f THat Nt)
      (bangBangDiscreteGrad K C Ts T0 tFinal τ N f THat Nt NtSub startIdx)
      hρBar (by simpa [bangBangTRInit_def] using hv₀)
      (by simpa [bangBangTRInit_def] using hΔ₀)

end DiscreteTrustRegion

/-! ### 2. Rounding Heuristic and Numerical Experiment Benchmarks -/

section RoundingAndBenchmarks

/-- Threshold rounding heuristic (`\label{numerics}`, Eqs. 412–415): maps `v_i < 1` to `0` and
`v_i ≥ 1` to `1`. -/
noncomputable def roundingHeuristic {N : ℕ} (v : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ if v i < 1 then 0 else 1

/-- Definitional unfolding of `roundingHeuristic`. -/
theorem roundingHeuristic_def {N : ℕ} (v : Fin N → ℝ) :
    roundingHeuristic v = fun i ↦ if v i < 1 then 0 else 1 := rfl

/-- Coordinate evaluation of `roundingHeuristic`. -/
@[simp, grind =]
theorem roundingHeuristic_apply {N : ℕ} (v : Fin N → ℝ) (i : Fin N) :
    roundingHeuristic v i = if v i < 1 then 0 else 1 := rfl

/-- `roundingHeuristic v` always belongs to `{0, 1}^N`. -/
theorem isBinaryVec_roundingHeuristic {N : ℕ} (v : Fin N → ℝ) :
    Optimization.IsBinaryVec (roundingHeuristic v) := by
  intro i
  rw [roundingHeuristic_apply]
  split_ifs <;> simp

/-- `roundingHeuristic` fixes every already-binary vector `v ∈ {0, 1}^N`. -/
theorem roundingHeuristic_eq_self_of_isBinaryVec {N : ℕ} {v : Fin N → ℝ}
    (hv : Optimization.IsBinaryVec v) : roundingHeuristic v = v := by
  ext i
  rcases hv i with h0 | h1
  · simp [roundingHeuristic_apply, h0]
  · simp [roundingHeuristic_apply, h1]

/-- For every relaxed control `v ∈ [0, 1]^N`, `roundingHeuristic v ≤ v` coordinatewise. -/
theorem roundingHeuristic_le_of_isUnitIntervalVec {N : ℕ} {v : Fin N → ℝ}
    (hv : Optimization.IsUnitIntervalVec v) (i : Fin N) : roundingHeuristic v i ≤ v i := by
  obtain ⟨h0, h1⟩ := Optimization.isUnitIntervalVec_iff.mp hv i
  rw [roundingHeuristic_apply]
  split_ifs with hlt
  · exact h0
  · linarith

/-- Alternating bang-bang control sequence (`\label{numerics}`, Eqs. 386–391): in 0-indexed Lean
coordinates `i : Fin N`, `altBangControl i = 1` when `Even i.1` (corresponding to 1-indexed odd
intervals `1, 3, ...`) and `0` when `¬ Even i.1` (1-indexed even intervals `2, 4, ...`). -/
def altBangControl {N : ℕ} : Fin N → ℝ :=
  fun i ↦ if Even i.1 then 1 else 0

/-- Definitional unfolding of `altBangControl`. -/
theorem altBangControl_def {N : ℕ} :
    (altBangControl : Fin N → ℝ) = fun i ↦ if Even i.1 then 1 else 0 := rfl

/-- `altBangControl` is binary (`∈ {0, 1}^N`). -/
theorem isBinaryVec_altBangControl (N : ℕ) :
    Optimization.IsBinaryVec (altBangControl : Fin N → ℝ) := by
  intro i
  rw [altBangControl_def]
  change Optimization.IsBinary (if Even i.1 then 1 else 0)
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

private lemma ae_ne_endpoints {a b : ℝ} : ∀ᵐ s ∂volume, s ≠ a ∧ s ≠ b := by
  have h1 : ∀ᵐ s ∂volume, s ∉ ({a, b} : Finset ℝ) :=
    ({a, b} : Finset ℝ).countable_toSet.ae_notMem volume
  filter_upwards [h1] with s hs
  exact ⟨fun h ↦ hs (h ▸ Finset.mem_insert_self a {b}),
    fun h ↦ hs (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))⟩

/-- Exact piece-by-piece recurrence satisfied by `exactState` when forcing `f = 0` and `K ≠ 0`:
on `[τ i.1, τ (i.1 + 1)]`, `T(t) = T(τ i.1) e^{-K(t - τ i.1)} + (Ts + (C / K) v_i) (1 - e^{-K(t -
τ i.1)})`. -/
theorem altExactState_piece_recurrence {K C Ts T0 : ℝ} (hK : K ≠ 0) {τ : ℕ → ℝ} {N : ℕ}
    (hτ_mono : MonotoneOn τ (Set.Iic N))
    (v : Fin N → ℝ) (i : Fin N) {t : ℝ} (ht : t ∈ Set.Icc (τ i.1) (τ (i.1 + 1))) :
    exactState K C Ts T0 τ N 0 v t =
      exactState K C Ts T0 τ N 0 v (τ i.1) * Real.exp (-K * (t - τ i.1)) +
        (Ts + (C / K) * v i) * (1 - Real.exp (-K * (t - τ i.1))) := by
  have hint_all : ∀ a b, IntervalIntegrable
      (fun s ↦ Real.exp (K * s) * (K * Ts + C * bangControl τ N v s + (0 : ℝ → ℝ) s))
      volume a b := fun a b ↦
    (((intervalIntegrable_const (c := K * Ts)).add
      ((intervalIntegrable_bangControl τ N v a b).const_mul C)).add
      (intervalIntegrable_const (c := 0))).continuousOn_mul
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn
  have hsplit : exactState K C Ts T0 τ N 0 v t =
      Real.exp (-K * (t - τ i.1)) * exactState K C Ts T0 τ N 0 v (τ i.1) +
        Real.exp (-K * t) * ∫ s in τ i.1..t,
          Real.exp (K * s) * (K * Ts + C * bangControl τ N v s + (0 : ℝ → ℝ) s) := by
    rw [exactState_def, exactState_def,
      ← intervalIntegral.integral_add_adjacent_intervals (hint_all 0 (τ i.1))
        (hint_all (τ i.1) t)]
    have hexp : Real.exp (-K * (t - τ i.1)) * Real.exp (-K * τ i.1) = Real.exp (-K * t) := by
      rw [← Real.exp_add]; congr 1; ring
    have hmul : Real.exp (-K * t) *
        (T0 + ((∫ s in (0 : ℝ)..τ i.1,
            Real.exp (K * s) * (K * Ts + C * bangControl τ N v s + (0 : ℝ → ℝ) s)) +
          ∫ s in τ i.1..t,
            Real.exp (K * s) * (K * Ts + C * bangControl τ N v s + (0 : ℝ → ℝ) s))) =
        (Real.exp (-K * (t - τ i.1)) * Real.exp (-K * τ i.1)) *
          (T0 + ∫ s in (0 : ℝ)..τ i.1,
            Real.exp (K * s) * (K * Ts + C * bangControl τ N v s + (0 : ℝ → ℝ) s)) +
        Real.exp (-K * t) * ∫ s in τ i.1..t,
          Real.exp (K * s) * (K * Ts + C * bangControl τ N v s + (0 : ℝ → ℝ) s) := by
      rw [hexp]; ring
    rw [hmul]; ring
  have hpiece : ∫ s in τ i.1..t,
      Real.exp (K * s) * (K * Ts + C * bangControl τ N v s + (0 : ℝ → ℝ) s) =
      (Ts + (C / K) * v i) * (Real.exp (K * t) - Real.exp (K * τ i.1)) := by
    have hcongr : ∫ s in τ i.1..t,
        Real.exp (K * s) * (K * Ts + C * bangControl τ N v s + (0 : ℝ → ℝ) s) =
        ∫ s in τ i.1..t, (K * Ts + C * v i) * Real.exp (K * s) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_ne_endpoints (a := τ i.1) (b := t)] with s hs hsu
      rw [Set.uIoc_of_le ht.1] at hsu
      have hsIoo : s ∈ Set.Ioo (τ i.1) (τ (i.1 + 1)) :=
        ⟨hsu.1, (hsu.2.lt_of_ne hs.2).trans_le ht.2⟩
      rw [bangControl_apply_of_mem_Ioo hτ_mono v hsIoo]
      simp only [Pi.zero_apply, add_zero]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := τ i.1) (b := t)
      (f := fun s : ℝ ↦ (Ts + (C / K) * v i) * Real.exp (K * s))
      (f' := fun s : ℝ ↦ (K * Ts + C * v i) * Real.exp (K * s))
      (fun s _ ↦ by
        have hd := (((hasDerivAt_id s).const_mul K).exp).const_mul (Ts + (C / K) * v i)
        refine hd.congr_deriv ?_
        simp only [id_eq]; field_simp [hK])
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable (τ i.1) t)
    rw [hcongr, hftc]; ring
  rw [hsplit, hpiece]
  have he1 : Real.exp (-K * t) * Real.exp (K * t) = 1 := by
    rw [← Real.exp_add, show -K * t + K * t = 0 by ring, Real.exp_zero]
  have he2 : Real.exp (-K * t) * Real.exp (K * τ i.1) = Real.exp (-K * (t - τ i.1)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    Real.exp (-K * (t - τ i.1)) * exactState K C Ts T0 τ N 0 v (τ i.1) +
        Real.exp (-K * t) * ((Ts + (C / K) * v i) * (Real.exp (K * t) - Real.exp (K * τ i.1)))
        = exactState K C Ts T0 τ N 0 v (τ i.1) * Real.exp (-K * (t - τ i.1)) +
            (Ts + (C / K) * v i) *
              (Real.exp (-K * t) * Real.exp (K * t) -
                Real.exp (-K * t) * Real.exp (K * τ i.1)) := by
          ring
    _ = exactState K C Ts T0 τ N 0 v (τ i.1) * Real.exp (-K * (t - τ i.1)) +
          (Ts + (C / K) * v i) * (1 - Real.exp (-K * (t - τ i.1))) := by rw [he1, he2]

/-- Printed piecewise formula `T_{\mathrm{true}}(t)` from Eqs. (395)–(399) for the alternating
benchmark (`K = 1, C = 3, T_0 = 70, T_s = 50, t_{\mathrm{final}} = 10, N = 10`), using
`70 e^{-t} + 50 (1 - e^{-t}) + 3 (1 - e^{-t})` on 1-indexed odd intervals `[2m, 2m + 1)` and
`70 e^{-t} + 50 (1 - e^{-t})` on 1-indexed even intervals `[2m + 1, 2m + 2)`. -/
noncomputable def printedAltStateFormula (t : ℝ) : ℝ :=
  if Even (Int.floor t) then
    70 * Real.exp (-t) + 50 - 50 * Real.exp (-t) + 3 - 3 * Real.exp (-t)
  else
    70 * Real.exp (-t) + 50 - 50 * Real.exp (-t)

/-- Definitional unfolding of `printedAltStateFormula`. -/
theorem printedAltStateFormula_def (t : ℝ) :
    printedAltStateFormula t = if Even (Int.floor t) then
      70 * Real.exp (-t) + 50 - 50 * Real.exp (-t) + 3 - 3 * Real.exp (-t)
    else
      70 * Real.exp (-t) + 50 - 50 * Real.exp (-t) := rfl

/-- **Erratum 3 witness (jump discontinuity at `t = 1` in printed Eqs. 395–399)**: at `t = 1`,
`printedAltStateFormula` jumps by `-3 (1 - e^{-1}) ≠ 0`, whereas `exactState` is continuous
(`jumpAt (exactState ...) 1 = 0`). -/
theorem erratum3_printedAltStateFormula_jump_at_one :
    NumericalAnalysis.jumpAt printedAltStateFormula 1 = -3 * (1 - Real.exp (-1)) ∧
    NumericalAnalysis.jumpAt printedAltStateFormula 1 ≠ 0 ∧
    NumericalAnalysis.jumpAt
      (exactState 1 3 50 70 (uniformNode 10 10) 10 0 (altBangControl (N := 10))) 1 = 0 := by
  let fOdd : ℝ → ℝ := fun t ↦ 70 * Real.exp (-t) + 50 - 50 * Real.exp (-t) + 3 - 3 * Real.exp (-t)
  let fEven : ℝ → ℝ := fun t ↦ 70 * Real.exp (-t) + 50 - 50 * Real.exp (-t)
  have hfOdd_cont : Continuous fOdd := by dsimp only [fOdd]; fun_prop
  have hfEven_cont : Continuous fEven := by dsimp only [fEven]; fun_prop
  have hleft_eq : printedAltStateFormula =ᶠ[𝓝[<] (1 : ℝ)] fOdd := by
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT zero_lt_one
    filter_upwards [hmem] with t ht
    have hfl : Int.floor t = 0 := Int.floor_eq_iff.mpr ⟨by norm_num; exact ht.1.le, by
      norm_num; exact ht.2⟩
    simp [printedAltStateFormula_def, fOdd, hfl]
  have hright_eq : printedAltStateFormula =ᶠ[𝓝[>] (1 : ℝ)] fEven := by
    have hmem : Set.Ioo (1 : ℝ) 2 ∈ 𝓝[>] (1 : ℝ) := Ioo_mem_nhdsGT one_lt_two
    filter_upwards [hmem] with t ht
    have hfl : Int.floor t = 1 := Int.floor_eq_iff.mpr ⟨by norm_num; exact ht.1.le, by
      norm_num; exact ht.2⟩
    simp [printedAltStateFormula_def, fEven, hfl, Int.not_even_one]
  have hlimL : Filter.Tendsto printedAltStateFormula (𝓝[<] (1 : ℝ)) (𝓝 (fOdd 1)) :=
    (hfOdd_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hleft_eq.symm
  have hlimR : Filter.Tendsto printedAltStateFormula (𝓝[>] (1 : ℝ)) (𝓝 (fEven 1)) :=
    (hfEven_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' hright_eq.symm
  have hjump : NumericalAnalysis.jumpAt printedAltStateFormula 1 = -3 * (1 - Real.exp (-1)) := by
    rw [NumericalAnalysis.jumpAt_def, NumericalAnalysis.rightLimitAt_eq_of_tendsto hlimR,
      NumericalAnalysis.leftLimitAt_eq_of_tendsto hlimL]
    dsimp only [fOdd, fEven]; ring
  have hne : NumericalAnalysis.jumpAt printedAltStateFormula 1 ≠ 0 := by
    rw [hjump]
    have hexp : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    linarith
  have hexact_jump : NumericalAnalysis.jumpAt
      (exactState 1 3 50 70 (uniformNode 10 10) 10 0 (altBangControl (N := 10))) 1 = 0 :=
    jumpAt_exactState_eq_zero (tFinal := 10) (altBangControl (N := 10))
      (intervalIntegrable_const (c := 0)) ⟨zero_lt_one, by norm_num⟩
  exact ⟨hjump, hne, hexact_jump⟩

/-- **Erratum 3 evaluation mismatch on `(1, 2)`**: at `t = 3 / 2`, `printedAltStateFormula (3 / 2)`
differs from `exactState 1 3 50 70 (uniformNode 10 10) 10 0 altBangControl (3 / 2)` by
`-3 * (Real.exp (-1 / 2) - Real.exp (-3 / 2)) ≠ 0`. -/
theorem erratum3_printedAltStateFormula_ne_exactState :
    printedAltStateFormula (3 / 2) ≠
      exactState 1 3 50 70 (uniformNode 10 10) 10 0 (altBangControl (N := 10)) (3 / 2) := by
  let τ := uniformNode 10 10
  let v : Fin 10 → ℝ := altBangControl
  have hτ_mono : MonotoneOn τ (Set.Iic 10) := (monotone_uniformNode (by norm_num) 10).monotoneOn _
  have hτ0 : τ 0 = 0 := uniformNode_zero 10 10
  have hτ1 : τ 1 = 1 := by
    simp [τ, uniformNode_def, Dynamics.timeGridNode_apply, Dynamics.timeGridStep_apply]
  have hτ2 : τ 2 = 2 := by
    simp [τ, uniformNode_def, Dynamics.timeGridNode_apply, Dynamics.timeGridStep_apply]
  have hT0 : exactState 1 3 50 70 τ 10 0 v (τ 0) = 70 := by
    rw [hτ0]; exact exactState_zero _ _ _ _ _ _ _ _
  have hv0 : v ⟨0, by norm_num⟩ = 1 := by simp [v, altBangControl_def]
  have hv1 : v ⟨1, by norm_num⟩ = 0 := by simp [v, altBangControl_def]
  have hT1 : exactState 1 3 50 70 τ 10 0 v (τ 1) =
      70 * Real.exp (-1) + 53 * (1 - Real.exp (-1)) := by
    have hrec := altExactState_piece_recurrence (K := 1) (C := 3) (Ts := 50) (T0 := 70)
      one_ne_zero hτ_mono v ⟨0, by norm_num⟩
      ⟨hτ_mono (Nat.zero_le 10) (by norm_num) (by norm_num), le_rfl⟩
    rw [hrec, hT0, hv0, hτ0, hτ1]; norm_num
  have hT32 : exactState 1 3 50 70 τ 10 0 v (3 / 2) =
      exactState 1 3 50 70 τ 10 0 v (τ 1) * Real.exp (-1 / 2) + 50 * (1 - Real.exp (-1 / 2)) := by
    have ht1 : τ 1 ≤ 3 / 2 := by rw [hτ1]; norm_num
    have ht2 : (3 / 2 : ℝ) ≤ τ 2 := by rw [hτ2]; norm_num
    have hrec := altExactState_piece_recurrence (K := 1) (C := 3) (Ts := 50) (T0 := 70)
      one_ne_zero hτ_mono v ⟨1, by norm_num⟩ ⟨ht1, ht2⟩
    rw [hrec, hv1, hτ1]; norm_num
  have hfl : Int.floor (3 / 2 : ℝ) = 1 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hprint : printedAltStateFormula (3 / 2) = 20 * Real.exp (-3 / 2) + 50 := by
    simp [printedAltStateFormula_def, hfl, Int.not_even_one, show -(3 / 2 : ℝ) = -3 / 2 by ring]
    ring
  have hexp_split : Real.exp (-1) * Real.exp (-1 / 2) = Real.exp (-3 / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexact_val : exactState 1 3 50 70 τ 10 0 v (3 / 2) =
      20 * Real.exp (-3 / 2) + 50 + 3 * (Real.exp (-1 / 2) - Real.exp (-3 / 2)) := by
    rw [hT32, hT1]
    calc
      (70 * Real.exp (-1) + 53 * (1 - Real.exp (-1))) * Real.exp (-1 / 2) +
          50 * (1 - Real.exp (-1 / 2))
          = 17 * (Real.exp (-1) * Real.exp (-1 / 2)) + 3 * Real.exp (-1 / 2) + 50 := by ring
      _ = 20 * Real.exp (-3 / 2) + 50 + 3 * (Real.exp (-1 / 2) - Real.exp (-3 / 2)) := by
          rw [hexp_split]; ring
  rw [hprint, hexact_val]
  have hexp_lt : Real.exp (-3 / 2) < Real.exp (-1 / 2) := Real.exp_lt_exp.mpr (by norm_num)
  linarith

end RoundingAndBenchmarks

/-! ### 3. General Vector-Valued Binary Bang-Bang Formulation -/

section GeneralVectorFormulation

/-- General formal Lagrangian `\mathcal{L}(T, \lambda, v) = \mathcal{J}(T, v) +
\int_0^{t_{\mathrm{final}}} \lambda(t)^T C(t, T, v)\,dt` for vector-valued constraints
`C(t, T, v) \in \mathbb{R}^k` (`\label{eq:moregenproblem}`, Eqs. 527–545). -/
noncomputable def generalVectorLagrangian {m k N : ℕ} (tFinal : ℝ)
    (J : (ℝ → Fin m → ℝ) → (Fin N → ℝ) → ℝ)
    (C : ℝ → (ℝ → Fin m → ℝ) → (Fin N → ℝ) → Fin k → ℝ)
    (T : ℝ → Fin m → ℝ) (lam : ℝ → Fin k → ℝ) (v : Fin N → ℝ) : ℝ :=
  J T v + ∫ t in (0 : ℝ)..tFinal, ∑ j : Fin k, lam t j * C t T v j

/-- Definitional unfolding of `generalVectorLagrangian`. -/
theorem generalVectorLagrangian_def {m k N : ℕ} (tFinal : ℝ)
    (J : (ℝ → Fin m → ℝ) → (Fin N → ℝ) → ℝ)
    (C : ℝ → (ℝ → Fin m → ℝ) → (Fin N → ℝ) → Fin k → ℝ)
    (T : ℝ → Fin m → ℝ) (lam : ℝ → Fin k → ℝ) (v : Fin N → ℝ) :
    generalVectorLagrangian tFinal J C T lam v =
      J T v + ∫ t in (0 : ℝ)..tFinal, ∑ j : Fin k, lam t j * C t T v j := rfl

/-- When `C(t, T, v) = 0` a.e. on `0..tFinal`, `generalVectorLagrangian` reduces to `J T v`. -/
theorem generalVectorLagrangian_eq_of_constraint_zero {m k N : ℕ} (tFinal : ℝ)
    (J : (ℝ → Fin m → ℝ) → (Fin N → ℝ) → ℝ)
    (C : ℝ → (ℝ → Fin m → ℝ) → (Fin N → ℝ) → Fin k → ℝ)
    (T : ℝ → Fin m → ℝ) (lam : ℝ → Fin k → ℝ) (v : Fin N → ℝ)
    (hC : ∀ᵐ t ∂volume, t ∈ Set.uIoc 0 tFinal → ∀ j : Fin k, C t T v j = 0) :
    generalVectorLagrangian tFinal J C T lam v = J T v := by
  rw [generalVectorLagrangian_def]
  have hzero : ∫ t in (0 : ℝ)..tFinal, ∑ j : Fin k, lam t j * C t T v j = 0 := by
    refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
    filter_upwards [hC] with t ht htu
    exact Finset.sum_eq_zero fun j _ ↦ by rw [ht htu j, mul_zero]
  rw [hzero, add_zero]

/-- Specialization of `generalVectorLagrangian` (`m = 1, k = 1`) recovering the scalar temperature
tracking Lagrangian `controlLagrangian`. -/
theorem generalVectorLagrangian_one_eq_controlLagrangian (K C Ts tFinal : ℝ) (τ : ℕ → ℝ) (N : ℕ)
    (f THat T lam : ℝ → ℝ) (v : Fin N → ℝ) :
    generalVectorLagrangian (m := 1) (k := 1) tFinal
      (fun T' _ ↦ trackingObj tFinal THat fun t ↦ T' t 0)
      (fun t T' v' _ ↦
        deriv (fun s ↦ T' s 0) t + K * (T' t 0 - Ts) - C * bangControl τ N v' t - f t)
      (fun t _ ↦ T t) (fun t _ ↦ lam t) v =
      controlLagrangian K C Ts tFinal τ N f THat T lam v := by
  rw [generalVectorLagrangian_def, controlLagrangian_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]

end GeneralVectorFormulation

/-! ### 4. Concrete Two-Piece Witness for Algorithm 1 -/

section TrustRegionWitness

/-- Concrete non-vacuity witness for Algorithm 1 on `N = 2, Nt = 2`
(`K = 0, C = 1, Ts = 0, T0 = 0, tFinal = 2, f = 0, THat = 1, ρBar = 1 / 4`, initial guess
`v₀ = ![0, 0]`, `Δ₀ = 1`): proves binary feasibility, monotone objective descent, and finite
termination with `1`-opt stationarity. -/
theorem witness_bangBangTR_two_piece :
    let τ := uniformNode 2 2
    let f : ℝ → ℝ := 0
    let THat : ℝ → ℝ := fun _ ↦ 1
    let NtSub : Fin 2 → ℕ := ![1, 1]
    let startIdx : Fin 2 → ℕ := ![0, 1]
    let v₀ : Fin 2 → ℝ := ![0, 0]
    (∀ k : ℕ, Optimization.IsBinaryVec
      (bangBangTRRun 0 1 0 0 2 τ 2 f THat 2 NtSub startIdx (1 / 4) v₀ 1 k).x) ∧
    (Antitone fun k ↦ bangBangDiscreteObj 0 1 0 0 2 τ 2 f THat 2
      (bangBangTRRun 0 1 0 0 2 τ 2 f THat 2 NtSub startIdx (1 / 4) v₀ 1 k).x) ∧
    (∃ k : ℕ,
      let J := bangBangDiscreteObj 0 1 0 0 2 τ 2 f THat 2
      let g := bangBangDiscreteGrad 0 1 0 0 2 τ 2 f THat 2 NtSub startIdx
      let stk := bangBangTRRun 0 1 0 0 2 τ 2 f THat 2 NtSub startIdx (1 / 4) v₀ 1 k
      let stk1 := bangBangTRRun 0 1 0 0 2 τ 2 f THat 2 NtSub startIdx (1 / 4) v₀ 1 (k + 1)
      Optimization.IsBinaryVec stk.x ∧ 1 ≤ stk.radius ∧ stk.radius < 2 ∧ stk1.radius < 1 ∧
        stk1.x = stk.x ∧ J stk.x ≤ J v₀ ∧
        ((∀ i : Fin 2, 0 ≤ Optimization.BinaryTrustRegion.binaryFlipGain stk.x (g stk.x) i) ∨
          (0 < Optimization.BinaryTrustRegion.binaryTRPredRed g stk ∧
            J stk.x ≤ J (Optimization.BinaryTrustRegion.binaryKnapsackMin
              stk.x (g stk.x) stk.radius)))) := by
  intro τ f THat NtSub startIdx v₀
  have hv₀ : Optimization.IsBinaryVec v₀ := by
    intro i; fin_cases i <;> simp [v₀]
  exact ⟨isBinaryVec_bangBangTRRun 0 1 0 0 2 τ 2 f THat 2 NtSub startIdx (1 / 4) hv₀ 1,
    antitone_obj_bangBangTRRun 0 1 0 0 2 τ 2 f THat 2 NtSub startIdx (by norm_num) v₀ 1,
    exists_termination_step_oneOpt_bangBangTRRun 0 1 0 0 2 τ 2 f THat 2 NtSub startIdx
      (by norm_num) hv₀ le_rfl⟩

end TrustRegionWitness

end Papers.arxiv_2104_08649
