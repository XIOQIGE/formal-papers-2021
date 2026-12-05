module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Diffenderfer, William W. Hager,
   "NPASA: An algorithm for nonlinear programming -- Motivation and Global Convergence",
   arXiv:2107.07479, https://arxiv.org/abs/2107.07479. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2107_07479.Defs
public import Papers.arxiv_2107_07479.PhaseOne
public import Papers.arxiv_2107_07479.GradientProjection
public import Papers.arxiv_2107_07479.ModifiedPASA
public import Papers.arxiv_2107_07479.PhaseTwoBase
public import Papers.arxiv_2107_07479.ConstraintStep
public import Papers.arxiv_2107_07479.MultiplierStep

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# NPASA Global Step, Local Step, Two-Phase Algorithm, and Global Convergence

Formalization of the Global Step (GS), Local Step (LS), two-phase Nonlinear Polyhedral Active Set
Algorithm (NPASA), and the NPASA Global Convergence Theorem of Diffenderfer and Hager
(`arXiv:2107.07479v1`), proved under standard Lean axioms:

1. **Global Step**: Safeguarded multiplier map `globalStepSafeguard`, exact primal-dual subproblem
   optimality `NLProblem.errorMult0_eq_zero_of_isLocalMinOn_augLagrangian` and compact attainment
   `NLProblem.exists_globalStep_minimizer_of_isCompact`, and Modified PASA branching-or-convergence
   dichotomy `ModifiedPASATrace.exists_branch_or_liminf_error1_eq_zero` under `(G1)` and `(G2)`.
2. **Local Step**: Concrete finite two-stage trajectory `LocalStepTrace` coupling `kC` perturbed
   Newton Constraint Step iterations (`wBarNext`, `yNext`, `ConstraintArmijo`) and `kM` Multiplier
   Step iterations (`step2aSet`, `step2bSet`, `step2cSet`) with polyhedral feasibility, `D_0`
   preservation, geometric multiplier-error contraction, and balanced error-estimator bounds.
3. **NPASA Two-Phase Algorithm & Global Convergence**: Execution trace `NPASATrace` with phase sets
   `phaseOneSet` (`S_1`) and `phaseTwoSet` (`S_2`), penalty growth
   `NPASATrace.tendsto_q_atTop_of_infinite_phaseOne`, finite-`S_1` linear convergence
   `NPASATrace.tendsto_error1_zero_of_finite_phaseOne`, finite-`S_2` KKT cluster-point convergence
   `NPASATrace.exists_kkt_subseq_of_finite_phaseTwo`, infinite-`S_1`/`S_2` subsequence contraction
   `NPASATrace.exists_contraction_subseq_of_infinite_phases`, full outer global convergence
   `NPASATrace.liminf_error1_eq_zero`, and coupled two-level Modified-PASA + NPASA global
   convergence `NPASACoupledRun.liminf_error1_eq_zero` under `(H1)` and `(H2)`.

## Main declarations

- **Global Step**: `globalStepSafeguard`, `NLProblem.globalStepLam`, `NLProblem.globalStepMu`,
  `NLProblem.errorMult0_eq_zero_of_isLocalMinOn_augLagrangian`,
  `NLProblem.exists_globalStep_minimizer_of_isCompact`, `ModifiedPASATrace.SubproblemG1G2`,
  `ModifiedPASATrace.frequently_error_lt_of_no_branch`,
  `ModifiedPASATrace.exists_branch_or_liminf_error1_eq_zero`.
- **Local Step**: `LocalStepTrace`, `LocalStepTrace.w_mem_omega`, `LocalStepTrace.z_mem_omega`,
  `LocalStepTrace.out_mem_domainD0`, `LocalStepTrace.norm_h_w_succ_le`,
  `LocalStepTrace.errorMult1_out_le_pow`, `LocalStepTrace.error1_sq_le_of_zero_mult_steps`.
- **NPASA & Global Convergence**: `NPASAPhase`, `NPASATrace`, `NPASATrace.phaseOneSet`,
  `NPASATrace.phaseTwoSet`, `NPASATrace.hlam_one`, `NPASATrace.hμ_one`, `NPASATrace.hem_one`,
  `NPASATrace.he1_two`, `NPASATrace.mem_omega`, `NPASATrace.mem_domainD0`,
  `NPASATrace.tendsto_q_atTop_of_infinite_phaseOne`,
  `NPASATrace.tendsto_error1_zero_of_finite_phaseOne`,
  `NPASATrace.exists_kkt_subseq_of_finite_phaseTwo`,
  `NPASATrace.exists_contraction_subseq_of_infinite_phases`, `NPASATrace.liminf_error1_eq_zero`,
  `NPASACoupledRun`, `NPASACoupledRun.ofInitial`, `NPASACoupledRun.ofInitial_spec`,
  `NPASACoupledRun.liminf_error1_eq_zero`.

## Source correspondence

- `\label{section:npasa}`, `\label{alg:gs}` (Section 3.1, Algorithm 1): `globalStepSafeguard`,
  `NLProblem.globalStepLam`, `NLProblem.globalStepMu`,
  `NLProblem.errorMult0_eq_zero_of_isLocalMinOn_augLagrangian`,
  `NLProblem.exists_globalStep_minimizer_of_isCompact`, `ModifiedPASATrace.SubproblemG1G2`,
  `ModifiedPASATrace.exists_branch_or_liminf_error1_eq_zero`.
- `\label{alg:cms}` (Section 3.1, Algorithm 2): `LocalStepTrace`, `LocalStepTrace.w_mem_omega`,
  `LocalStepTrace.z_mem_omega`, `LocalStepTrace.out_mem_domainD0`,
  `LocalStepTrace.norm_h_w_succ_le`, `LocalStepTrace.errorMult1_out_le_pow`,
  `LocalStepTrace.error1_sq_le_of_zero_mult_steps`.
- `\label{alg:npasa}` (Section 3.1, Algorithm 3): `NPASAPhase`, `NPASATrace`, `NPASACoupledRun`,
  `NPASACoupledRun.ofInitial`.
- `\label{section:npasa-global-convergence}`, `\label{thm:npasa-global-conv}` (Section 6,
  Theorem 6.1): `NPASATrace.tendsto_error1_zero_of_finite_phaseOne`,
  `NPASATrace.exists_kkt_subseq_of_finite_phaseTwo`,
  `NPASATrace.exists_contraction_subseq_of_infinite_phases`,
  `NPASATrace.liminf_error1_eq_zero`, `NPASACoupledRun.liminf_error1_eq_zero`.

## Mathematical clarifications

See `Papers/arxiv-2107.07479/NPASACounterexamples.lean` and `README.md#formalization-notes` for
the penalty-update (`q_{k+1} = max{φ, e_k⁻¹} q_k` inside Phase 1) and Phase 1→2 branching
(`E_{m,0}(x_{k+1}, ...) ≤ θ E_c(x_{k+1})`) clarifications to Algorithm 3 (`\label{alg:npasa}`).
-/

public section

open Filter Matrix Metric Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

noncomputable section

namespace Papers.arxiv_2107_07479

/-! ### 1. Global Step (GS): Exact Subproblem and Modified PASA Dichotomy -/

/-- Safeguarded equality-multiplier projection `Proj_{[-lamBar, lamBar]}(lam)` used at the start of
each Global Step. -/
def globalStepSafeguard {ℓ : ℕ} (lamBar : ℝ) (lam : EuclideanSpace ℝ (Fin ℓ)) :
    EuclideanSpace ℝ (Fin ℓ) :=
  projBox (-lamBar) lamBar lam

theorem globalStepSafeguard_def {ℓ : ℕ} (lamBar : ℝ) (lam : EuclideanSpace ℝ (Fin ℓ)) :
    globalStepSafeguard lamBar lam = projBox (-lamBar) lamBar lam := by rfl

@[simp, grind =] theorem globalStepSafeguard_apply {ℓ : ℕ} (lamBar : ℝ)
    (lam : EuclideanSpace ℝ (Fin ℓ)) (i : Fin ℓ) :
    globalStepSafeguard lamBar lam i = max (-lamBar) (min lamBar (lam i)) := by
  rw [globalStepSafeguard_def, projBox_apply]

theorem norm_globalStepSafeguard_le {ℓ : ℕ} {lamBar : ℝ} (hlamBar : 0 ≤ lamBar)
    (lam : EuclideanSpace ℝ (Fin ℓ)) :
    ‖globalStepSafeguard lamBar lam‖ ≤ Real.sqrt ℓ * lamBar := by
  rw [globalStepSafeguard_def]
  exact norm_projBox_le hlamBar lam

namespace NLProblem

variable {n ℓ m : ℕ}

/-- Safeguarded augmented-Lagrangian equality-multiplier update
`lam' = Proj_{[-lamBar, lamBar]}(lam) + 2 q h(x')` in the Global Step. -/
def globalStepLam (P : NLProblem n ℓ m) (lamBar q : ℝ) (lam : EuclideanSpace ℝ (Fin ℓ))
    (x' : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin ℓ) :=
  globalStepSafeguard lamBar lam + (2 * q) • P.h x'

theorem globalStepLam_def (P : NLProblem n ℓ m) (lamBar q : ℝ) (lam : EuclideanSpace ℝ (Fin ℓ))
    (x' : EuclideanSpace ℝ (Fin n)) :
    P.globalStepLam lamBar q lam x' = globalStepSafeguard lamBar lam + (2 * q) • P.h x' := by rfl

/-- Inequality multiplier `μ(x', 1)` constructed from the unit-step polyhedral gradient projection
of `L_q(·, Proj_{[-lamBar, lamBar]}(lam))` at `x'`. -/
def globalStepMu (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) (lamBar q : ℝ)
    (lam : EuclideanSpace ℝ (Fin ℓ)) (x' : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) :=
  P.pasaMultiplier hne q (globalStepSafeguard lamBar lam) x' 1

theorem globalStepMu_def (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) (lamBar q : ℝ)
    (lam : EuclideanSpace ℝ (Fin ℓ)) (x' : EuclideanSpace ℝ (Fin n)) :
    P.globalStepMu hne lamBar q lam x' =
      P.pasaMultiplier hne q (globalStepSafeguard lamBar lam) x' 1 := by rfl

theorem globalStep_mem_domainD0 (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) (lamBar q : ℝ)
    (lam : EuclideanSpace ℝ (Fin ℓ)) {x' : EuclideanSpace ℝ (Fin n)} (hx' : x' ∈ P.omega) :
    (x', P.globalStepLam lamBar q lam x', P.globalStepMu hne lamBar q lam x') ∈ P.domainD0 := by
  rw [globalStepMu_def]
  exact P.pasaMultiplier_one_mem_domainD0 hne q (globalStepSafeguard lamBar lam) _ hx'

/-- First-order variational inequality at any local minimizer of `L_q(·, ν)` on `P.omega`, yielding
`E_{m,0}(x', ν + 2 q h(x'), μ(x', 1)) = 0`. -/
theorem errorMult0_eq_zero_of_isLocalMinOn_augLagrangian (P : NLProblem n ℓ m)
    (hne : P.omega.Nonempty) (q : ℝ) (ν : EuclideanSpace ℝ (Fin ℓ))
    {x' : EuclideanSpace ℝ (Fin n)} (hx' : x' ∈ P.omega)
    (hmin : IsLocalMinOn (fun z ↦ P.augLagrangian q z ν) P.omega x')
    (hf : DifferentiableAt ℝ P.f x') (hh : DifferentiableAt ℝ P.h x') :
    P.errorMult0 x' (ν + (2 * q) • P.h x') (P.pasaMultiplier hne q ν x' 1) = 0 := by
  rw [P.errorMult0_pasaMultiplier_one_eq_zero_iff hne q ν hx' hf hh, P.pasaProj_def, eq_comm,
    GameTheory.eq_hilbertProjection_iff hne P.isClosed_omega.isComplete P.convex_omega]
  refine ⟨hx', fun w hw ↦ ?_⟩
  let F : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ P.augLagrangian q z ν
  let g : EuclideanSpace ℝ (Fin n) := ∇ F x'
  let d : EuclideanSpace ℝ (Fin n) := w - x'
  have hsub : x' - (1 : ℝ) • ∇ F x' - x' = -g := by dsimp [g]; rw [one_smul]; abel
  rw [hsub, inner_neg_left]
  suffices hnn : 0 ≤ ⟪g, d⟫_ℝ by linarith
  by_cases hd0 : d = 0
  · simp [hd0]
  · by_contra hlt
    push Not at hlt
    have hd_pos : 0 < ‖d‖ := norm_pos_iff.2 hd0
    let ε : ℝ := -⟪g, d⟫_ℝ / 2
    have hε_pos : 0 < ε := by dsimp [ε]; linarith
    have hg : HasFDerivAt F (InnerProductSpace.toDual ℝ _ g) x' := by
      have hgrad := P.hasGradientAt_augLagrangian q ν hf hh
      rw [← P.gradient_augLagrangian q ν hf hh] at hgrad
      exact hasGradientAt_iff_hasFDerivAt.1 hgrad
    have ho : ∀ᶠ u in 𝓝 (0 : EuclideanSpace ℝ (Fin n)),
        ‖F (x' + u) - F x' - ⟪g, u⟫_ℝ‖ ≤ (ε / ‖d‖) * ‖u‖ := by
      have hb := hg.isLittleO.bound (div_pos hε_pos hd_pos)
      have hshift : Tendsto (fun u : EuclideanSpace ℝ (Fin n) ↦ x' + u) (𝓝 0) (𝓝 x') := by
        have h : Tendsto (fun u : EuclideanSpace ℝ (Fin n) ↦ x' + u) (𝓝 0) (𝓝 (x' + 0)) :=
          tendsto_const_nhds.add tendsto_id
        rwa [add_zero] at h
      refine (hshift.eventually hb).mono fun u hu ↦ ?_
      simpa [InnerProductSpace.toDual_apply_apply] using hu
    have htd0 : Tendsto (fun t : ℝ ↦ t • d) (𝓝[>] 0) (𝓝 0) := by
      have ht : Tendsto (fun t : ℝ ↦ t • d) (𝓝 0) (𝓝 ((0 : ℝ) • d)) :=
        (continuousAt_id.smul continuousAt_const).tendsto
      rw [zero_smul] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    have hseg : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), x' + t • d ∈ P.omega := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      have heq : x' + t • d = (1 - t) • x' + t • w := by
        dsimp [d]; rw [smul_sub, sub_smul, one_smul]; abel
      rw [heq]
      exact P.convex_omega hx' hw (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    have hnhdsW : Tendsto (fun t : ℝ ↦ x' + t • d) (𝓝[>] 0) (𝓝[P.omega] x') :=
      tendsto_nhdsWithin_iff.2 ⟨by simpa using htd0.const_add x', hseg⟩
    have hevAll : ∀ᶠ t : ℝ in 𝓝[>] 0,
        0 < t ∧ F x' ≤ F (x' + t • d) ∧
          ‖F (x' + t • d) - F x' - ⟪g, t • d⟫_ℝ‖ ≤ (ε / ‖d‖) * ‖t • d‖ := by
      filter_upwards [self_mem_nhdsWithin, hnhdsW.eventually hmin, htd0.eventually ho] with
        t ht hFt hrem
      exact ⟨ht, hFt, hrem⟩
    obtain ⟨t, ht_pos', hFt, hrem⟩ := hevAll.exists
    have hnorm_td : ‖t • d‖ = t * ‖d‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos'.le]
    rw [real_inner_smul_right, hnorm_td] at hrem
    have hcanc : ε / ‖d‖ * (t * ‖d‖) = t * ε := by field_simp [hd_pos.ne']
    rw [hcanc, Real.norm_eq_abs] at hrem
    have hub : F (x' + t • d) - F x' - t * ⟪g, d⟫_ℝ ≤ t * ε := (abs_le.1 hrem).2
    have hneg : t * (⟪g, d⟫_ℝ + ε) < 0 :=
      mul_neg_of_pos_of_neg ht_pos' (by dsimp [ε]; linarith)
    linarith

/-- Exact Global Step attainment on compact `P.omega`: there exists a global minimizer
`x' ∈ P.omega` of `L_q(·, Proj_{[-lamBar, lamBar]}(lam))` whose updated primal-dual triple satisfies
`E_{m,0}(x', lam', μ') = 0` and hence `E_{m,0}(x', lam', μ') ≤ θ * E_c(x')` for every `θ ≥ 0`. -/
theorem exists_globalStep_minimizer_of_isCompact (P : NLProblem n ℓ m)
    (hne : P.omega.Nonempty) (hcomp : IsCompact P.omega)
    (hf : ∀ z ∈ P.omega, ContDiffAt ℝ 1 P.f z)
    (hh : ∀ z ∈ P.omega, ContDiffAt ℝ 1 P.h z)
    (lamBar q : ℝ) (lam : EuclideanSpace ℝ (Fin ℓ)) :
    ∃ x' ∈ P.omega,
      IsMinOn (fun z ↦ P.augLagrangian q z (globalStepSafeguard lamBar lam)) P.omega x' ∧
      P.errorMult0 x' (P.globalStepLam lamBar q lam x')
        (P.globalStepMu hne lamBar q lam x') = 0 ∧
      ∀ θ : ℝ, 0 ≤ θ →
        P.errorMult0 x' (P.globalStepLam lamBar q lam x')
          (P.globalStepMu hne lamBar q lam x') ≤ θ * P.errorCon x' := by
  let ν := globalStepSafeguard lamBar lam
  have hcont : ContinuousOn (fun z ↦ P.augLagrangian q z ν) P.omega := fun z hz ↦
    (P.augLagrangian_contDiffAt_of_contDiffAt (q := q) (ν := ν)
      (hf z hz) (hh z hz)).continuousAt.continuousWithinAt
  obtain ⟨x', hx', hmin⟩ := hcomp.exists_isMinOn hne hcont
  have hem0 : P.errorMult0 x' (P.globalStepLam lamBar q lam x')
      (P.globalStepMu hne lamBar q lam x') = 0 := by
    rw [globalStepLam_def, globalStepMu_def]
    exact P.errorMult0_eq_zero_of_isLocalMinOn_augLagrangian hne q ν hx' hmin.isLocalMinOn
      ((hf x' hx').differentiableAt one_ne_zero) ((hh x' hx').differentiableAt one_ne_zero)
  refine ⟨x', hx', hmin, hem0, fun θ hθ ↦ ?_⟩
  rw [hem0]
  exact mul_nonneg hθ (P.errorCon_nonneg x')

end NLProblem

namespace ModifiedPASATrace

variable {n ℓ m : ℕ} {P : NLProblem n ℓ m} {hne : P.omega.Nonempty}
  {ν : EuclideanSpace ℝ (Fin ℓ)} {q : ℝ}

/-- `(G1)` + `(G2)` Phase-1 regularity hypothesis `(H1)` at `(Tsub.u 1, ν, q)` on a
`ModifiedPASATrace`. -/
@[expose] def SubproblemG1G2 (Tsub : ModifiedPASATrace P hne ν q) : Prop :=
  ∃ Lmin dMax κ : ℝ,
    P.HasBoundG1 hne (Tsub.u 1) ν q Tsub.αMin Tsub.αMax Lmin dMax ∧
    P.HasLipschitzGradG2 (Tsub.u 1) ν q dMax κ

theorem subproblemG1G2_def (Tsub : ModifiedPASATrace P hne ν q) :
    Tsub.SubproblemG1G2 =
      (∃ Lmin dMax κ : ℝ,
        P.HasBoundG1 hne (Tsub.u 1) ν q Tsub.αMin Tsub.αMax Lmin dMax ∧
        P.HasLipschitzGradG2 (Tsub.u 1) ν q dMax κ) := by rfl

@[simp, grind =] theorem subproblemG1G2_iff (Tsub : ModifiedPASATrace P hne ν q) :
    Tsub.SubproblemG1G2 ↔
      ∃ Lmin dMax κ : ℝ,
        P.HasBoundG1 hne (Tsub.u 1) ν q Tsub.αMin Tsub.αMax Lmin dMax ∧
        P.HasLipschitzGradG2 (Tsub.u 1) ν q dMax κ := by rfl

/-- Convenience equivalence for `SubproblemG1G2` when `Tsub.u 0 ∈ P.omega` (since
`Tsub.u 1 = Tsub.u 0`). -/
theorem subproblemG1G2_of_u0_mem (Tsub : ModifiedPASATrace P hne ν q)
    (hu0 : Tsub.u 0 ∈ P.omega) :
    Tsub.SubproblemG1G2 ↔
      ∃ Lmin dMax κ : ℝ,
        P.HasBoundG1 hne (Tsub.u 0) ν q Tsub.αMin Tsub.αMax Lmin dMax ∧
        P.HasLipschitzGradG2 (Tsub.u 0) ν q dMax κ := by
  rw [subproblemG1G2_iff, Tsub.u_one_eq_u_zero hu0]

/-- When a `ModifiedPASATrace` fails to satisfy `E_{m,0}(u_i, ...) ≤ θ * E_c(u_i)` at every
`i ≥ 1` under `(G1)` and `(G2)` at `(T.u 1, ν, q)`, both `E_0` and `E_1` fall below every `τ > 0`
at shifted indices `u_{k + 1}` infinitely often. -/
theorem frequently_error_lt_of_no_branch (T : ModifiedPASATrace P hne ν q)
    {Lmin dMax κ : ℝ}
    (hG1 : P.HasBoundG1 hne (T.u 1) ν q T.αMin T.αMax Lmin dMax)
    (hG2 : P.HasLipschitzGradG2 (T.u 1) ν q dMax κ)
    {θ : ℝ} (hθ : 0 < θ)
    (hno : ∀ i : ℕ, 1 ≤ i → θ * P.errorCon (T.u i) <
      P.errorMult0 (T.u i) (ν + (2 * q) • P.h (T.u i))
        (P.pasaMultiplier hne q ν (T.u i) 1))
    {τ : ℝ} (hτ : 0 < τ) :
    (∃ᶠ i in atTop, 1 ≤ i ∧
      P.error0 (T.u i) (ν + (2 * q) • P.h (T.u i))
        (P.pasaMultiplier hne q ν (T.u i) 1) < τ) ∧
    (∃ᶠ k in atTop,
      P.error1 (T.u (k + 1)) (ν + (2 * q) • P.h (T.u (k + 1)))
        (P.pasaMultiplier hne q ν (T.u (k + 1)) 1) < τ) := by
  have hc_pos : 0 < 1 + θ⁻¹ := by positivity
  have hτ'_pos : 0 < τ ^ 2 / (1 + θ⁻¹) := div_pos (sq_pos_of_pos hτ) hc_pos
  have hfreq0 : ∃ᶠ i in atTop, 1 ≤ i ∧
      P.error0 (T.u i) (ν + (2 * q) • P.h (T.u i))
        (P.pasaMultiplier hne q ν (T.u i) 1) < τ := by
    refine ((T.frequently_errorMult0_lt hG1 hG2 hτ'_pos).and_eventually
      (eventually_ge_atTop 1)).mp (.of_forall fun i ⟨hi, hi1⟩ ↦ ?_)
    have hD0 : (T.u i, ν + (2 * q) • P.h (T.u i), P.pasaMultiplier hne q ν (T.u i) 1) ∈
        P.domainD0 :=
      P.pasaMultiplier_one_mem_domainD0 hne q ν _ (T.mem_omega hG1 hG2 hi1)
    have hec : P.errorCon (T.u i) < θ⁻¹ *
        P.errorMult0 (T.u i) (ν + (2 * q) • P.h (T.u i))
          (P.pasaMultiplier hne q ν (T.u i) 1) := by
      have hmul := mul_lt_mul_of_pos_left (hno i hi1) (inv_pos.2 hθ)
      rwa [inv_mul_cancel_left₀ hθ.ne'] at hmul
    have hsq : P.error0 (T.u i) (ν + (2 * q) • P.h (T.u i))
        (P.pasaMultiplier hne q ν (T.u i) 1) ^ 2 < τ ^ 2 := by
      rw [P.error0_sq_eq hD0]
      have h1 : P.errorMult0 (T.u i) (ν + (2 * q) • P.h (T.u i))
            (P.pasaMultiplier hne q ν (T.u i) 1) + P.errorCon (T.u i) <
          (1 + θ⁻¹) * P.errorMult0 (T.u i) (ν + (2 * q) • P.h (T.u i))
            (P.pasaMultiplier hne q ν (T.u i) 1) := by linarith
      have h2 : (1 + θ⁻¹) * P.errorMult0 (T.u i) (ν + (2 * q) • P.h (T.u i))
            (P.pasaMultiplier hne q ν (T.u i) 1) < τ ^ 2 := by
        have hm := mul_lt_mul_of_pos_left hi hc_pos
        rwa [mul_div_cancel₀ _ hc_pos.ne'] at hm
      exact h1.trans h2
    exact ⟨hi1, lt_of_pow_lt_pow_left₀ 2 hτ.le hsq⟩
  refine ⟨hfreq0, ?_⟩
  rw [Filter.frequently_atTop] at hfreq0 ⊢
  intro N
  obtain ⟨i, hiN, hi1, hi_lt⟩ := hfreq0 (N + 1)
  have hD0 : (T.u i, ν + (2 * q) • P.h (T.u i), P.pasaMultiplier hne q ν (T.u i) 1) ∈
      P.domainD0 :=
    P.pasaMultiplier_one_mem_domainD0 hne q ν _ (T.mem_omega hG1 hG2 hi1)
  refine ⟨i - 1, by omega, ?_⟩
  rw [show i - 1 + 1 = i by omega]
  exact (P.error1_le_error0 hD0).trans_lt hi_lt

/-- **Modified PASA Global-Step Dichotomy**: under `(G1)` and `(G2)` at `(T.u 1, ν, q)` and any
branching parameter `θ > 0`, a `ModifiedPASATrace` either reaches a finite inner index `i ≥ 1`
satisfying the Phase 1 → Phase 2 branching inequality
`E_{m,0}(u_i, ν + 2 q h(u_i), μ(u_i, 1)) ≤ θ * E_c(u_i)`, or remains strictly above `θ * E_c(u_i)`
for all `i ≥ 1`, in which case its inner primal-dual iterates directly satisfy
`liminf_{i → ∞} E_1(u_i, ν + 2 q h(u_i), μ(u_i, 1)) = 0` and
`liminf_{i → ∞} E_0(u_i, ν + 2 q h(u_i), μ(u_i, 1)) = 0`. -/
theorem exists_branch_or_liminf_error1_eq_zero (T : ModifiedPASATrace P hne ν q)
    {Lmin dMax κ : ℝ}
    (hG1 : P.HasBoundG1 hne (T.u 1) ν q T.αMin T.αMax Lmin dMax)
    (hG2 : P.HasLipschitzGradG2 (T.u 1) ν q dMax κ)
    {θ : ℝ} (hθ : 0 < θ) :
    (∃ i : ℕ, 1 ≤ i ∧ P.errorMult0 (T.u i) (ν + (2 * q) • P.h (T.u i))
        (P.pasaMultiplier hne q ν (T.u i) 1) ≤ θ * P.errorCon (T.u i)) ∨
      ((∀ i : ℕ, 1 ≤ i → θ * P.errorCon (T.u i) <
          P.errorMult0 (T.u i) (ν + (2 * q) • P.h (T.u i))
            (P.pasaMultiplier hne q ν (T.u i) 1)) ∧
        Filter.liminf (fun i ↦ P.error1 (T.u i) (ν + (2 * q) • P.h (T.u i))
          (P.pasaMultiplier hne q ν (T.u i) 1)) atTop = 0 ∧
        Filter.liminf (fun i ↦ P.error0 (T.u i) (ν + (2 * q) • P.h (T.u i))
          (P.pasaMultiplier hne q ν (T.u i) 1)) atTop = 0) := by
  by_cases hbr : ∃ i : ℕ, 1 ≤ i ∧ P.errorMult0 (T.u i) (ν + (2 * q) • P.h (T.u i))
      (P.pasaMultiplier hne q ν (T.u i) 1) ≤ θ * P.errorCon (T.u i)
  · exact Or.inl hbr
  · right
    push Not at hbr
    let e0 : ℕ → ℝ := fun i ↦
      P.error0 (T.u i) (ν + (2 * q) • P.h (T.u i)) (P.pasaMultiplier hne q ν (T.u i) 1)
    let e1 : ℕ → ℝ := fun i ↦
      P.error1 (T.u i) (ν + (2 * q) • P.h (T.u i)) (P.pasaMultiplier hne q ν (T.u i) 1)
    have hfreq0 : ∀ ⦃τ : ℝ⦄, 0 < τ → ∃ᶠ i in atTop, 1 ≤ i ∧ e0 i < τ :=
      fun τ hτ ↦ (T.frequently_error_lt_of_no_branch hG1 hG2 hθ hbr hτ).1
    have hfreq1 : ∀ ⦃τ : ℝ⦄, 0 < τ → ∃ᶠ i in atTop, 1 ≤ i ∧ e1 i < τ := by
      intro τ hτ
      refine (hfreq0 hτ).mp (.of_forall fun i ⟨hi1, hi_lt⟩ ↦ ⟨hi1, ?_⟩)
      have hD0 := P.pasaMultiplier_one_mem_domainD0 hne q ν (ν + (2 * q) • P.h (T.u i))
        (T.mem_omega hG1 hG2 hi1)
      exact (P.error1_le_error0 hD0).trans_lt hi_lt
    have hlim1 : Filter.liminf e1 atTop = 0 := by
      rw [Filter.liminf_eq]
      refine IsGreatest.csSup_eq
        ⟨Filter.eventually_atTop.2 ⟨1, fun i _ ↦ P.error1_nonneg _ _ _⟩, fun a ha ↦ ?_⟩
      by_contra hpos
      push Not at hpos
      obtain ⟨i, ⟨_, hlt⟩, hle⟩ := ((hfreq1 hpos).and_eventually ha).exists
      linarith
    have hlim0 : Filter.liminf e0 atTop = 0 := by
      rw [Filter.liminf_eq]
      refine IsGreatest.csSup_eq
        ⟨Filter.eventually_atTop.2 ⟨1, fun i _ ↦ P.error0_nonneg _ _ _⟩, fun a ha ↦ ?_⟩
      by_contra hpos
      push Not at hpos
      obtain ⟨i, ⟨_, hlt⟩, hle⟩ := ((hfreq0 hpos).and_eventually ha).exists
      linarith
    exact ⟨hbr, hlim1, hlim0⟩

end ModifiedPASATrace

/-! ### 2. Local Step (LS): Finite Constraint-Step and Multiplier-Step Trajectory -/

/-- Concrete finite two-stage trajectory of the NPASA Local Step (LS) algorithm starting from
`(x, lam, μ)` with `x ∈ P.omega`:
1. `kC` Constraint Step iterations (`w : Fin (kC + 1) → EuclideanSpace ℝ (Fin n)`) solving the
   perturbed Newton subproblem (`wBarNext`, `yNext`) with `pC i ≥ max (β ^ 2) ‖h(w_i)‖⁻²`,
   `1 - ‖yNext‖ ≥ α`, and backtracking step `sC i = σ ^ (armijoExp i)` satisfying
   `ConstraintArmijo`, terminating at `w (Fin.last kC)` with
   `E_c(w (Fin.last kC)) ≤ θ * E_{m,1}(x, lam, μ)`;
2. `kM` Multiplier Step iterations (`z, ν, η, η'`) starting at `z 0 = w (Fin.last kC)` executing
   Steps 2a–2c (`step2aSet`, `step2bSet`, `step2cSet`) with linear multiplier-error decrease
   `E_{m,1}(z_{i+1}, ν_{i+1}, η'_{i+1}) ≤ δ * E_{m,1}(z_i, ν_i, η'_i)`, terminating at
   `E_{m,1}(zOut, νOut, ηOut) ≤ θ * E_c(w (Fin.last kC))`. -/
structure LocalStepTrace {n ℓ m : ℕ} (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin ℓ))
    (μ : EuclideanSpace ℝ (Fin m)) (kC kM : ℕ) where
  /-- Phase-branching and balanced-reduction parameter `θ ∈ (0, 1)`. -/
  θ : ℝ
  /-- Minimum admissible constraint-step perturbation complement `α ∈ (0, 1]`. -/
  α : ℝ
  /-- Lower penalty floor `β ≥ 1` in the constraint step. -/
  β : ℝ
  /-- Armijo backtracking contraction factor `σ ∈ (0, 1)`. -/
  σ : ℝ
  /-- Armijo sufficient-decrease parameter `τ ∈ (0, 1)`. -/
  τ : ℝ
  /-- Multiplier-step linear decrease factor `δ ∈ (0, 1)`. -/
  δ : ℝ
  /-- Step 2a dual regularization parameter `γ > 0`. -/
  γ : ℝ
  hθ0 : 0 < θ
  hθ1 : θ < 1
  hα0 : 0 < α
  hα1 : α ≤ 1
  hβ : 1 ≤ β
  hσ0 : 0 < σ
  hσ1 : σ < 1
  hτ0 : 0 < τ
  hτ1 : τ < 1
  hδ0 : 0 < δ
  hδ1 : δ < 1
  hγ : 0 < γ
  hx : x ∈ P.omega
  /-- Constraint-step primal sequence `w_0, …, w_{kC}`. -/
  w : Fin (kC + 1) → EuclideanSpace ℝ (Fin n)
  /-- Constraint-step penalty sequence `p_i ≥ max (β^2) ‖h(w_i)‖⁻²`. -/
  pC : Fin kC → ℝ
  /-- Armijo backtracking exponent sequence `j_i` yielding step size `σ^{j_i}`. -/
  armijoExp : Fin kC → ℕ
  hw0 : w 0 = x
  hpC : ∀ i : Fin kC, max (β ^ 2) (‖P.h (w i.castSucc)‖ ^ 2)⁻¹ ≤ pC i
  hα_step : ∀ i : Fin kC, α ≤ 1 - ‖P.yNext hne (w i.castSucc) (pC i)‖
  harmijo : ∀ i : Fin kC,
    P.ConstraintArmijo (w i.castSucc) (P.wBarNext hne (w i.castSucc) (pC i))
      (1 - ‖P.yNext hne (w i.castSucc) (pC i)‖) τ (σ ^ armijoExp i)
  hw_succ : ∀ i : Fin kC,
    w i.succ = w i.castSucc + (σ ^ armijoExp i) •
      (P.wBarNext hne (w i.castSucc) (pC i) - w i.castSucc)
  hw_end : P.errorCon (w (Fin.last kC)) ≤ θ * P.errorMult1 x lam μ
  /-- Multiplier-step primal sequence `z_0, …, z_{kM}`. -/
  z : Fin (kM + 1) → EuclideanSpace ℝ (Fin n)
  /-- Multiplier-step equality multiplier sequence `ν_0, …, ν_{kM}`. -/
  ν : Fin (kM + 1) → EuclideanSpace ℝ (Fin ℓ)
  /-- Step 2a auxiliary inequality multiplier sequence `η_0, …, η_{kM}`. -/
  η : Fin (kM + 1) → EuclideanSpace ℝ (Fin m)
  /-- Step 2b inequality multiplier sequence `η'_0, …, η'_{kM}`. -/
  η' : Fin (kM + 1) → EuclideanSpace ℝ (Fin m)
  /-- Multiplier-step penalty sequence `p_0, …, p_{kM-1}`. -/
  pM : Fin kM → ℝ
  hz0 : z 0 = w (Fin.last kC)
  h2a : ∀ j : Fin (kM + 1), (ν j, η j) ∈ P.step2aSet (z j) γ
  h2b : ∀ j : Fin (kM + 1), η' j ∈ P.step2bSet (z j) (ν j)
  h2c : ∀ j : Fin kM, z j.succ ∈ P.step2cSet (z j.castSucc) (ν j.castSucc) (pM j)
  hmult_dec : ∀ j : Fin kM,
    P.errorMult1 (z j.succ) (ν j.succ) (η' j.succ) ≤
      δ * P.errorMult1 (z j.castSucc) (ν j.castSucc) (η' j.castSucc)
  hz_end :
    P.errorMult1 (z (Fin.last kM)) (ν (Fin.last kM)) (η' (Fin.last kM)) ≤
      θ * P.errorCon (w (Fin.last kC))

namespace LocalStepTrace

variable {n ℓ m kC kM : ℕ} {P : NLProblem n ℓ m} {hne : P.omega.Nonempty}
  {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin ℓ)}
  {μ : EuclideanSpace ℝ (Fin m)}

/-- Returned primal iterate `z_{kM}` of a `LocalStepTrace`. -/
def zOut (L : LocalStepTrace P hne x lam μ kC kM) : EuclideanSpace ℝ (Fin n) :=
  L.z (Fin.last kM)

/-- Returned equality multiplier `ν_{kM}` of a `LocalStepTrace`. -/
def νOut (L : LocalStepTrace P hne x lam μ kC kM) : EuclideanSpace ℝ (Fin ℓ) :=
  L.ν (Fin.last kM)

/-- Returned inequality multiplier `η'_{kM}` of a `LocalStepTrace`. -/
def ηOut (L : LocalStepTrace P hne x lam μ kC kM) : EuclideanSpace ℝ (Fin m) :=
  L.η' (Fin.last kM)

theorem zOut_def (L : LocalStepTrace P hne x lam μ kC kM) :
    L.zOut = L.z (Fin.last kM) := by rfl

theorem νOut_def (L : LocalStepTrace P hne x lam μ kC kM) :
    L.νOut = L.ν (Fin.last kM) := by rfl

theorem ηOut_def (L : LocalStepTrace P hne x lam μ kC kM) :
    L.ηOut = L.η' (Fin.last kM) := by rfl

/-- Every Constraint Step iterate `w_i` remains inside the convex polyhedron `P.omega`. -/
theorem w_mem_omega (L : LocalStepTrace P hne x lam μ kC kM) (i : Fin (kC + 1)) :
    L.w i ∈ P.omega := by
  refine Fin.induction ?_ (fun j ih ↦ ?_) i
  · rw [L.hw0]; exact L.hx
  · rw [L.hw_succ j]
    let s : ℝ := L.σ ^ L.armijoExp j
    have hs0 : 0 ≤ s := pow_nonneg L.hσ0.le _
    have hs1 : s ≤ 1 := pow_le_one₀ L.hσ0.le L.hσ1.le
    have heq : L.w j.castSucc + s • (P.wBarNext hne (L.w j.castSucc) (L.pC j) - L.w j.castSucc) =
        (1 - s) • L.w j.castSucc + s • P.wBarNext hne (L.w j.castSucc) (L.pC j) := by
      rw [smul_sub, sub_smul, one_smul]; abel
    rw [heq]
    exact P.convex_omega ih (P.wBarNext_mem_omega hne _ _) (sub_nonneg.2 hs1) hs0
      (sub_add_cancel 1 s)

/-- Every Multiplier Step iterate `z_j` remains inside `P.omega`. -/
theorem z_mem_omega (L : LocalStepTrace P hne x lam μ kC kM) (j : Fin (kM + 1)) :
    L.z j ∈ P.omega := by
  refine Fin.induction ?_ (fun i _ ↦ ?_) j
  · rw [L.hz0]; exact L.w_mem_omega (Fin.last kC)
  · exact ((P.mem_step2cConstraint_iff).1 ((P.mem_step2cSet_iff).1 (L.h2c i)).1).1

/-- The terminal triple `(zOut, νOut, ηOut)` of `LocalStepTrace` lies in `P.domainD0`. -/
theorem out_mem_domainD0 (L : LocalStepTrace P hne x lam μ kC kM) :
    (L.zOut, L.νOut, L.ηOut) ∈ P.domainD0 := by
  rw [zOut_def, νOut_def, ηOut_def, P.mem_domainD0_iff]
  refine ⟨L.z_mem_omega (Fin.last kM), ?_⟩
  have hmem := ((P.mem_step2bSet_iff).1 (L.h2b (Fin.last kM))).1
  exact mem_posOrthant_iff.1 hmem

/-- Per-iteration Armijo constraint residual contraction across the Constraint Step loop. -/
theorem norm_h_w_succ_le (L : LocalStepTrace P hne x lam μ kC kM) (i : Fin kC) :
    ‖P.h (L.w i.succ)‖ ≤ (1 - L.τ * L.α * (L.σ ^ L.armijoExp i)) * ‖P.h (L.w i.castSucc)‖ := by
  rw [L.hw_succ i]
  have harm := (P.constraintArmijo_iff).1 (L.harmijo i)
  refine harm.trans ?_
  have hs_nn : 0 ≤ L.σ ^ L.armijoExp i := pow_nonneg L.hσ0.le _
  have hmul : L.τ * L.α * (L.σ ^ L.armijoExp i) ≤
      L.τ * (1 - ‖P.yNext hne (L.w i.castSucc) (L.pC i)‖) * (L.σ ^ L.armijoExp i) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (L.hα_step i) L.hτ0.le) hs_nn
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- Geometric contraction `E_{m,1}(zOut, νOut, ηOut) ≤ δ ^ kM * E_{m,1}(z_0, ν_0, η'_0)` across the
Multiplier Step loop. -/
theorem errorMult1_out_le_pow (L : LocalStepTrace P hne x lam μ kC kM) :
    P.errorMult1 L.zOut L.νOut L.ηOut ≤
      L.δ ^ kM * P.errorMult1 (L.z 0) (L.ν 0) (L.η' 0) := by
  suffices hall : ∀ j : Fin (kM + 1),
      P.errorMult1 (L.z j) (L.ν j) (L.η' j) ≤
        L.δ ^ (j : ℕ) * P.errorMult1 (L.z 0) (L.ν 0) (L.η' 0) by
    rw [zOut_def, νOut_def, ηOut_def]
    simpa using hall (Fin.last kM)
  intro j
  refine Fin.induction (by simp) (fun i ih ↦ ?_) j
  calc P.errorMult1 (L.z i.succ) (L.ν i.succ) (L.η' i.succ)
      ≤ L.δ * P.errorMult1 (L.z i.castSucc) (L.ν i.castSucc) (L.η' i.castSucc) := L.hmult_dec i
    _ ≤ L.δ * (L.δ ^ (i : ℕ) * P.errorMult1 (L.z 0) (L.ν 0) (L.η' 0)) :=
          mul_le_mul_of_nonneg_left ih L.hδ0.le
    _ = L.δ ^ (i.succ : ℕ) * P.errorMult1 (L.z 0) (L.ν 0) (L.η' 0) := by
          rw [Fin.val_succ, pow_succ']; ring

/-- Balanced full-error bound `E_1(zOut, νOut, ηOut)² ≤ θ * (1 + θ) * E_{m,1}(x, lam, μ)` when the
Multiplier Step exits at `kM = 0` (`zOut = w (Fin.last kC)`). -/
theorem error1_sq_le_of_zero_mult_steps (L : LocalStepTrace P hne x lam μ kC 0) :
    P.error1 L.zOut L.νOut L.ηOut ^ 2 ≤ L.θ * (1 + L.θ) * P.errorMult1 x lam μ := by
  have hzw : L.zOut = L.w (Fin.last kC) := by
    rw [zOut_def]
    exact L.hz0
  rw [P.error1_sq_eq, hzw]
  have hEm1 : P.errorMult1 (L.w (Fin.last kC)) L.νOut L.ηOut ≤
      L.θ * P.errorCon (L.w (Fin.last kC)) := by
    rw [νOut_def, ηOut_def]
    have hzend := L.hz_end
    rwa [show L.z (Fin.last 0) = L.w (Fin.last kC) from L.hz0] at hzend
  calc P.errorMult1 (L.w (Fin.last kC)) L.νOut L.ηOut + P.errorCon (L.w (Fin.last kC))
      ≤ (1 + L.θ) * P.errorCon (L.w (Fin.last kC)) := by linarith
    _ ≤ (1 + L.θ) * (L.θ * P.errorMult1 x lam μ) :=
          mul_le_mul_of_nonneg_left L.hw_end (by linarith [L.hθ0])
    _ = L.θ * (1 + L.θ) * P.errorMult1 x lam μ := by ring

end LocalStepTrace

/-! ### 3. NPASA Two-Phase Algorithm and Global Convergence Analysis -/

/-- Phase tag indicating whether outer iterate `k` (`k ≥ 1`) of NPASA was generated in Phase 1
(Global Step) or Phase 2 (Local Step). -/
inductive NPASAPhase : Type
  | phaseOne
  | phaseTwo
  deriving DecidableEq, Repr

/-- Infinite (`ε = 0`) outer execution trace of the two-phase NPASA algorithm embedding actual
Phase 1 (`ModifiedPASATrace`) and Phase 2 (`LocalStepTrace`) subproblem trajectories rather than
raw postconditions. -/
structure NPASATrace {n ℓ m : ℕ} (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) where
  /-- Error-reduction and branching parameter `θ ∈ (0, 1)`. -/
  θ : ℝ
  /-- Penalty growth factor `φ > 1`. -/
  φ : ℝ
  /-- Equality-multiplier safeguarding bound `lamBar > 0`. -/
  lamBar : ℝ
  /-- Outer primal iterate sequence `x_k`. -/
  x : ℕ → EuclideanSpace ℝ (Fin n)
  /-- Outer equality multiplier sequence `λ_k`. -/
  lam : ℕ → EuclideanSpace ℝ (Fin ℓ)
  /-- Outer inequality multiplier sequence `μ_k`. -/
  μ : ℕ → EuclideanSpace ℝ (Fin m)
  /-- Augmented-Lagrangian penalty parameter sequence `q_k`. -/
  q : ℕ → ℝ
  /-- Running minimum error sequence `e_k = min_{0 ≤ i ≤ k} E_1(x_i, λ_i, μ_i)`. -/
  e : ℕ → ℝ
  /-- Phase label generating iterate `k` for `k ≥ 1`. -/
  phase : ℕ → NPASAPhase
  hθ0 : 0 < θ
  hθ1 : θ < 1
  hφ1 : 1 < φ
  hlamBar : 0 < lamBar
  hx0 : x 0 ∈ P.omega
  hq0 : 1 ≤ q 0
  he0 : e 0 = P.error1 (x 0) (lam 0) (μ 0)
  he_step : ∀ k, e (k + 1) = min (P.error1 (x (k + 1)) (lam (k + 1)) (μ (k + 1))) (e k)
  hq_one : ∀ k, phase (k + 1) = .phaseOne → q (k + 1) = max φ (e k)⁻¹ * q k
  /-- Phase 1 Modified PASA inner trajectory solving the Global Step subproblem at step `k`. -/
  subOne : ∀ k, phase (k + 1) = .phaseOne →
    ModifiedPASATrace P hne (globalStepSafeguard lamBar (lam k)) (q (k + 1))
  hsubOne_init : ∀ k (h : phase (k + 1) = .phaseOne), (subOne k h).u 0 = x k
  hsubOne_θ : ∀ k (h : phase (k + 1) = .phaseOne), (subOne k h).θ 1 = θ
  /-- Phase 1 Modified PASA exit iteration index `i ≥ 1` at outer step `k`. -/
  exitOne : ∀ k, phase (k + 1) = .phaseOne → ℕ
  hexitOne_ge : ∀ k (h : phase (k + 1) = .phaseOne), 1 ≤ exitOne k h
  hexitOne : ∀ k (h : phase (k + 1) = .phaseOne),
    let u := (subOne k h).u (exitOne k h)
    P.errorMult0 u (P.globalStepLam lamBar (q (k + 1)) (lam k) u)
      (P.globalStepMu hne lamBar (q (k + 1)) (lam k) u) ≤ θ * P.errorCon u
  hstep_one : ∀ k (h : phase (k + 1) = .phaseOne),
    let u := (subOne k h).u (exitOne k h)
    x (k + 1) = u ∧
    lam (k + 1) = P.globalStepLam lamBar (q (k + 1)) (lam k) u ∧
    μ (k + 1) = P.globalStepMu hne lamBar (q (k + 1)) (lam k) u
  hq_two : ∀ k, phase (k + 1) = .phaseTwo → q (k + 1) = q k
  /-- Number of Constraint Step inner iterations executed in Phase 2 at outer step `k`. -/
  kCTwo : ∀ k, phase (k + 1) = .phaseTwo → ℕ
  /-- Number of Multiplier Step inner iterations executed in Phase 2 at outer step `k`. -/
  kMTwo : ∀ k, phase (k + 1) = .phaseTwo → ℕ
  /-- Phase 2 Local Step trajectory from `(x k, lam k, μ k)` at outer step `k`. -/
  subTwo : ∀ k (h : phase (k + 1) = .phaseTwo),
    LocalStepTrace P hne (x k) (lam k) (μ k) (kCTwo k h) (kMTwo k h)
  hsubTwo_θ : ∀ k (h : phase (k + 1) = .phaseTwo), (subTwo k h).θ = θ
  hacceptTwo : ∀ k (h : phase (k + 1) = .phaseTwo),
    P.error1 (subTwo k h).zOut (subTwo k h).νOut (subTwo k h).ηOut ≤
      θ * P.error1 (x k) (lam k) (μ k)
  hstep_two : ∀ k (h : phase (k + 1) = .phaseTwo),
    x (k + 1) = (subTwo k h).zOut ∧
    lam (k + 1) = (subTwo k h).νOut ∧
    μ (k + 1) = (subTwo k h).ηOut

namespace NPASATrace

variable {n ℓ m : ℕ} {P : NLProblem n ℓ m} {hne : P.omega.Nonempty}

/-- Derived Phase 1 equality-multiplier update `λ_{k+1} = globalStepLam ... x_{k+1}`. -/
theorem hlam_one (T : NPASATrace P hne) (k : ℕ) (h : T.phase (k + 1) = .phaseOne) :
    T.lam (k + 1) = P.globalStepLam T.lamBar (T.q (k + 1)) (T.lam k) (T.x (k + 1)) := by
  obtain ⟨hx, hlam, _⟩ := T.hstep_one k h
  rw [hx, hlam]

/-- Derived Phase 1 inequality-multiplier update `μ_{k+1} = globalStepMu ... x_{k+1}`. -/
theorem hμ_one (T : NPASATrace P hne) (k : ℕ) (h : T.phase (k + 1) = .phaseOne) :
    T.μ (k + 1) = P.globalStepMu hne T.lamBar (T.q (k + 1)) (T.lam k) (T.x (k + 1)) := by
  obtain ⟨hx, _, hμ⟩ := T.hstep_one k h
  rw [hx, hμ]

/-- Derived Phase 1 branching bound `E_{m,0}(x_{k+1}, λ_{k+1}, μ_{k+1}) ≤ θ E_c(x_{k+1})`. -/
theorem hem_one (T : NPASATrace P hne) (k : ℕ) (h : T.phase (k + 1) = .phaseOne) :
    P.errorMult0 (T.x (k + 1)) (T.lam (k + 1)) (T.μ (k + 1)) ≤ T.θ * P.errorCon (T.x (k + 1)) := by
  obtain ⟨hx, hlam, hμ⟩ := T.hstep_one k h
  rw [hx, hlam, hμ]
  exact T.hexitOne k h

/-- Derived Phase 2 error reduction `E_1(x_{k+1}, λ_{k+1}, μ_{k+1}) ≤ θ E_1(x_k, λ_k, μ_k)`. -/
theorem he1_two (T : NPASATrace P hne) (k : ℕ) (h : T.phase (k + 1) = .phaseTwo) :
    P.error1 (T.x (k + 1)) (T.lam (k + 1)) (T.μ (k + 1)) ≤
      T.θ * P.error1 (T.x k) (T.lam k) (T.μ k) := by
  obtain ⟨hx, hlam, hμ⟩ := T.hstep_two k h
  rw [hx, hlam, hμ]
  exact T.hacceptTwo k h

/-- Derived polyhedral feasibility `x_k ∈ P.omega` for all `k` under `(H1)`. -/
theorem mem_omega (T : NPASATrace P hne)
    (hH1 : ∀ k (h : T.phase (k + 1) = .phaseOne), (T.subOne k h).SubproblemG1G2) (k : ℕ) :
    T.x k ∈ P.omega := by
  cases k with
  | zero => exact T.hx0
  | succ k =>
    cases hph : T.phase (k + 1)
    · obtain ⟨Lmin, dMax, κ, hG1, hG2⟩ := hH1 k hph
      rw [(T.hstep_one k hph).1]
      exact (T.subOne k hph).mem_omega hG1 hG2 (T.hexitOne_ge k hph)
    · rw [(T.hstep_two k hph).1]
      exact (T.subTwo k hph).out_mem_domainD0.1

/-- Derived `domainD0` membership `(x_k, λ_k, μ_k) ∈ D_0` for every `k ≥ 1` under `(H1)`. -/
theorem mem_domainD0 (T : NPASATrace P hne)
    (hH1 : ∀ k (h : T.phase (k + 1) = .phaseOne), (T.subOne k h).SubproblemG1G2)
    {k : ℕ} (hk : 1 ≤ k) : (T.x k, T.lam k, T.μ k) ∈ P.domainD0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk).symm⟩
  cases hph : T.phase (m + 1)
  · rw [T.hlam_one m hph, T.hμ_one m hph]
    exact P.globalStep_mem_domainD0 hne T.lamBar (T.q (m + 1)) (T.lam m) (T.mem_omega hH1 (m + 1))
  · obtain ⟨hx, hlam, hμ⟩ := T.hstep_two m hph
    rw [hx, hlam, hμ]
    exact (T.subTwo m hph).out_mem_domainD0

/-- Index set `S_1 := {k ≥ 1 | phase k = .phaseOne}` of iterates generated in Phase 1. -/
def phaseOneSet (T : NPASATrace P hne) : Set ℕ :=
  {k | 1 ≤ k ∧ T.phase k = .phaseOne}

/-- Index set `S_2 := {k ≥ 1 | phase k = .phaseTwo}` of iterates generated in Phase 2. -/
def phaseTwoSet (T : NPASATrace P hne) : Set ℕ :=
  {k | 1 ≤ k ∧ T.phase k = .phaseTwo}

@[simp, grind =] theorem mem_phaseOneSet_iff (T : NPASATrace P hne) {k : ℕ} :
    k ∈ T.phaseOneSet ↔ 1 ≤ k ∧ T.phase k = .phaseOne := Iff.rfl

@[simp, grind =] theorem mem_phaseTwoSet_iff (T : NPASATrace P hne) {k : ℕ} :
    k ∈ T.phaseTwoSet ↔ 1 ≤ k ∧ T.phase k = .phaseTwo := Iff.rfl

theorem disjoint_phaseOneSet_phaseTwoSet (T : NPASATrace P hne) :
    Disjoint T.phaseOneSet T.phaseTwoSet :=
  Set.disjoint_left.2 fun _ h1 h2 ↦ by simp [h1.2] at h2

theorem phaseOneSet_union_phaseTwoSet (T : NPASATrace P hne) :
    T.phaseOneSet ∪ T.phaseTwoSet = {k | 1 ≤ k} := by
  ext k
  simp only [Set.mem_union, mem_phaseOneSet_iff, mem_phaseTwoSet_iff, Set.mem_ofPred]
  cases T.phase k <;> simp

/-- `e_k` is antitonic (`e_{k+1} ≤ e_k`). -/
theorem antitone_e (T : NPASATrace P hne) : Antitone T.e :=
  antitone_nat_of_succ_le fun k ↦ by rw [T.he_step k]; exact min_le_right _ _

/-- Pointwise bound `e_k ≤ E_1(x_i, λ_i, μ_i)` for all `0 ≤ i ≤ k`. -/
theorem e_le_error1 (T : NPASATrace P hne) {i k : ℕ} (hik : i ≤ k) :
    T.e k ≤ P.error1 (T.x i) (T.lam i) (T.μ i) := by
  induction k with
  | zero =>
    obtain rfl : i = 0 := Nat.le_zero.1 hik
    rw [T.he0]
  | succ k ih =>
    rw [T.he_step k]
    rcases Nat.of_le_succ hik with hle | rfl
    · exact (min_le_right _ _).trans (ih hle)
    · exact min_le_left _ _

/-- Nonnegativity `0 ≤ e_k` for all `k`. -/
theorem e_nonneg (T : NPASATrace P hne) (k : ℕ) : 0 ≤ T.e k := by
  induction k with
  | zero => rw [T.he0]; exact P.error1_nonneg _ _ _
  | succ k ih => rw [T.he_step k]; exact le_min (P.error1_nonneg _ _ _) ih

/-- Strict positivity of `e_k` whenever `0 < E_1(x_i, λ_i, μ_i)` for all `i ≤ k`. -/
theorem e_pos_of_error1_pos (T : NPASATrace P hne) {k : ℕ}
    (hpos : ∀ i ≤ k, 0 < P.error1 (T.x i) (T.lam i) (T.μ i)) : 0 < T.e k := by
  induction k with
  | zero => rw [T.he0]; exact hpos 0 le_rfl
  | succ k ih =>
    rw [T.he_step k]
    exact lt_min (hpos (k + 1) le_rfl) (ih fun i hi ↦ hpos i (Nat.le_succ_of_le hi))

/-- Strict positivity `1 ≤ q_k` and monotonicity of the penalty sequence. -/
theorem one_le_q_and_step (T : NPASATrace P hne) :
    (∀ k, 1 ≤ T.q k) ∧ Monotone T.q := by
  have h1 : ∀ k, 1 ≤ T.q k ∧ T.q k ≤ T.q (k + 1) := by
    intro k
    induction k with
    | zero =>
      refine ⟨T.hq0, ?_⟩
      cases hph : T.phase 1
      · rw [T.hq_one 0 hph]
        have hmax : 1 ≤ max T.φ (T.e 0)⁻¹ := T.hφ1.le.trans (le_max_left _ _)
        nlinarith [T.hq0]
      · rw [T.hq_two 0 hph]
    | succ k ih =>
      have hk1 : 1 ≤ T.q (k + 1) := ih.1.trans ih.2
      refine ⟨hk1, ?_⟩
      cases hph : T.phase (k + 2)
      · rw [T.hq_one (k + 1) hph]
        have hmax : 1 ≤ max T.φ (T.e (k + 1))⁻¹ := T.hφ1.le.trans (le_max_left _ _)
        nlinarith
      · rw [T.hq_two (k + 1) hph]
  exact ⟨fun k ↦ (h1 k).1, monotone_nat_of_le_succ fun k ↦ (h1 k).2⟩

theorem one_le_q (T : NPASATrace P hne) (k : ℕ) : 1 ≤ T.q k :=
  T.one_le_q_and_step.1 k

theorem q_pos (T : NPASATrace P hne) (k : ℕ) : 0 < T.q k :=
  zero_lt_one.trans_le (T.one_le_q k)

theorem monotone_q (T : NPASATrace P hne) : Monotone T.q :=
  T.one_le_q_and_step.2

theorem mul_phi_le_q_of_phaseOne (T : NPASATrace P hne) {k : ℕ}
    (hph : T.phase (k + 1) = .phaseOne) : T.φ * T.q k ≤ T.q (k + 1) := by
  rw [T.hq_one k hph]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (T.q_pos k).le

/-- When `S_1` is infinite, `q_k → ∞` as `k → ∞`. -/
theorem tendsto_q_atTop_of_infinite_phaseOne (T : NPASATrace P hne)
    (hinf : T.phaseOneSet.Infinite) : Tendsto T.q atTop atTop := by
  have hpow : ∀ r : ℕ, ∃ K : ℕ, T.φ ^ r ≤ T.q K := by
    intro r
    induction r with
    | zero => exact ⟨0, by simpa using T.hq0⟩
    | succ r ih =>
      obtain ⟨K, hK⟩ := ih
      obtain ⟨m, hm_mem, hm_gt⟩ := hinf.exists_gt K
      obtain ⟨hm1, hmph⟩ := hm_mem
      obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, (Nat.sub_add_cancel hm1).symm⟩
      have hKk : K ≤ k := Nat.lt_succ_iff.1 hm_gt
      refine ⟨k + 1, ?_⟩
      calc T.φ ^ (r + 1) = T.φ * T.φ ^ r := by rw [pow_succ']
        _ ≤ T.φ * T.q K := mul_le_mul_of_nonneg_left hK (zero_lt_one.trans T.hφ1).le
        _ ≤ T.φ * T.q k := mul_le_mul_of_nonneg_left (T.monotone_q hKk)
              (zero_lt_one.trans T.hφ1).le
        _ ≤ T.q (k + 1) := T.mul_phi_le_q_of_phaseOne hmph
  rw [tendsto_atTop_atTop]
  intro B
  obtain ⟨r, hr⟩ := (tendsto_atTop.1 (tendsto_pow_atTop_atTop_of_one_lt T.hφ1) B).exists
  obtain ⟨K, hK⟩ := hpow r
  exact ⟨K, fun k hk ↦ hr.trans (hK.trans (T.monotone_q hk))⟩

/-- At every Phase 1 iterate `k ∈ S_1`, `(x_k, λ_k, μ_k) ∈ D_0` and
`E_{m,1}(x_k, λ_k, μ_k) ≤ θ * E_c(x_k)` under `(H1)`. -/
theorem errorMult1_le_of_mem_phaseOneSet (T : NPASATrace P hne)
    (hH1 : ∀ k (h : T.phase (k + 1) = .phaseOne), (T.subOne k h).SubproblemG1G2)
    {k : ℕ} (hk : k ∈ T.phaseOneSet) :
    (T.x k, T.lam k, T.μ k) ∈ P.domainD0 ∧
      P.errorMult1 (T.x k) (T.lam k) (T.μ k) ≤ T.θ * P.errorCon (T.x k) := by
  obtain ⟨hk1, hph⟩ := hk
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, (Nat.sub_add_cancel hk1).symm⟩
  have hD : (T.x (m + 1), T.lam (m + 1), T.μ (m + 1)) ∈ P.domainD0 :=
    T.mem_domainD0 hH1 (Nat.succ_pos m)
  exact ⟨hD, (P.errorMult1_le_errorMult0 hD).trans (T.hem_one m hph)⟩

private def phaseOneEnum (T : NPASATrace P hne) (hinf : T.phaseOneSet.Infinite) : ℕ → ℕ
  | 0 => (hinf.exists_gt 0).choose
  | r + 1 => (hinf.exists_gt (T.phaseOneEnum hinf r)).choose

private lemma phaseOneEnum_mem_and_strictMono (T : NPASATrace P hne)
    (hinf : T.phaseOneSet.Infinite) :
    (∀ r, T.phaseOneEnum hinf r ∈ T.phaseOneSet) ∧ StrictMono (T.phaseOneEnum hinf) := by
  refine ⟨fun r ↦ ?_, strictMono_nat_of_lt_succ fun r ↦ ?_⟩
  · cases r with
    | zero => exact (hinf.exists_gt 0).choose_spec.1
    | succ r => exact (hinf.exists_gt (T.phaseOneEnum hinf r)).choose_spec.1
  · exact (hinf.exists_gt (T.phaseOneEnum hinf r)).choose_spec.2

/-- **Case 1 of NPASA Global Convergence (`S_1` finite)**: when Phase 1 is entered only finitely
many times, there exists `N` such that `E_1(x_{N+j}, λ_{N+j}, μ_{N+j}) ≤ θ^j E_1(x_N, λ_N, μ_N)`
for all `j ≥ 0`, and consequently `E_1(x_k, λ_k, μ_k) → 0` as `k → ∞`. -/
theorem tendsto_error1_zero_of_finite_phaseOne (T : NPASATrace P hne)
    (hfin : T.phaseOneSet.Finite) :
    (∃ N : ℕ, ∀ j : ℕ,
      P.error1 (T.x (N + j)) (T.lam (N + j)) (T.μ (N + j)) ≤
        T.θ ^ j * P.error1 (T.x N) (T.lam N) (T.μ N)) ∧
      Tendsto (fun k ↦ P.error1 (T.x k) (T.lam k) (T.μ k)) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := hfin.bddAbove
  have htwo : ∀ k ≥ N, T.phase (k + 1) = .phaseTwo := by
    intro k hk
    cases hph : T.phase (k + 1)
    · exfalso
      have hmem : k + 1 ∈ T.phaseOneSet := ⟨Nat.succ_pos k, hph⟩
      exact Nat.not_succ_le_self k ((hN hmem).trans hk)
    · rfl
  have hgeom : ∀ j : ℕ,
      P.error1 (T.x (N + j)) (T.lam (N + j)) (T.μ (N + j)) ≤
        T.θ ^ j * P.error1 (T.x N) (T.lam N) (T.μ N) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hstep := T.he1_two (N + j) (htwo (N + j) (Nat.le_add_right N j))
      calc P.error1 (T.x (N + (j + 1))) (T.lam (N + (j + 1))) (T.μ (N + (j + 1)))
          = P.error1 (T.x (N + j + 1)) (T.lam (N + j + 1)) (T.μ (N + j + 1)) := by
              rw [Nat.add_assoc]
        _ ≤ T.θ * P.error1 (T.x (N + j)) (T.lam (N + j)) (T.μ (N + j)) := hstep
        _ ≤ T.θ * (T.θ ^ j * P.error1 (T.x N) (T.lam N) (T.μ N)) :=
              mul_le_mul_of_nonneg_left ih T.hθ0.le
        _ = T.θ ^ (j + 1) * P.error1 (T.x N) (T.lam N) (T.μ N) := by rw [pow_succ']; ring
  have hrhs : Tendsto (fun j : ℕ ↦ T.θ ^ j * P.error1 (T.x N) (T.lam N) (T.μ N))
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one T.hθ0.le T.hθ1).mul_const
      (P.error1 (T.x N) (T.lam N) (T.μ N))
  have hshift : Tendsto (fun j : ℕ ↦ P.error1 (T.x (j + N)) (T.lam (j + N)) (T.μ (j + N)))
      atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ P.error1_nonneg _ _ _)
      (fun j ↦ by simpa [Nat.add_comm] using hgeom j) hrhs
  exact ⟨⟨N, hgeom⟩, (tendsto_add_atTop_iff_nat N).1 hshift⟩

/-- Subsequential KKT convergence along any infinite `S_1` regime (covering both Case 2 and
Case 3): under compactness of `P.omega`, $C^1$ regularity, and `(H2)`, there exists a strictly
monotone subsequence `nSub : ℕ → ℕ` inside `S_1` converging to a KKT triple
`(xStar, lamStar, μ(xStar, 1))` along which `E_1` converges to `0`. -/
theorem exists_kkt_subseq_of_infinite_phaseOne (T : NPASATrace P hne)
    (hcomp : IsCompact P.omega)
    (hf : ∀ z ∈ P.omega, ContDiffAt ℝ 1 P.f z)
    (hh : ∀ z ∈ P.omega, ContDiffAt ℝ 1 P.h z)
    (hH1 : ∀ k (h : T.phase (k + 1) = .phaseOne), (T.subOne k h).SubproblemG1G2)
    (hlicq : ∀ xStar ∈ P.omega, MapClusterPt xStar atTop T.x → P.HasLICQ xStar)
    (hinf : T.phaseOneSet.Infinite) :
    ∃ (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : EuclideanSpace ℝ (Fin ℓ)) (nSub : ℕ → ℕ),
      xStar ∈ P.omega ∧ StrictMono nSub ∧ (∀ j, nSub j ∈ T.phaseOneSet) ∧
      Tendsto (T.x ∘ nSub) atTop (𝓝 xStar) ∧
      Tendsto (T.lam ∘ nSub) atTop (𝓝 lamStar) ∧
      P.IsKKT xStar lamStar (P.pasaMultiplier hne 0 lamStar xStar 1) ∧
      P.error1 xStar lamStar (P.pasaMultiplier hne 0 lamStar xStar 1) = 0 ∧
      Tendsto (fun j ↦ P.error1 (T.x (nSub j)) (T.lam (nSub j)) (T.μ (nSub j)))
        atTop (𝓝 0) := by
  let ψ := T.phaseOneEnum hinf
  obtain ⟨hψ_mem, hψ_mono⟩ := T.phaseOneEnum_mem_and_strictMono hinf
  let xSub : ℕ → EuclideanSpace ℝ (Fin n) := fun r ↦ T.x (ψ r)
  let lamPrev : ℕ → EuclideanSpace ℝ (Fin ℓ) := fun r ↦ T.lam (ψ r - 1)
  let lamSub : ℕ → EuclideanSpace ℝ (Fin ℓ) := fun r ↦ T.lam (ψ r)
  let qSub : ℕ → ℝ := fun r ↦ T.q (ψ r)
  have hstep_eq : ∀ r, ψ r = (ψ r - 1) + 1 := fun r ↦
    (Nat.sub_add_cancel (hψ_mem r).1).symm
  have hph_r : ∀ r, T.phase ((ψ r - 1) + 1) = .phaseOne := fun r ↦ by
    rw [← hstep_eq r]; exact (hψ_mem r).2
  have hlamSub : ∀ r,
      lamSub r = projBox (-T.lamBar) T.lamBar (lamPrev r) + (2 * qSub r) • P.h (xSub r) := by
    intro r
    dsimp [lamSub, lamPrev, qSub, xSub]
    conv_lhs => rw [hstep_eq r]
    rw [T.hlam_one (ψ r - 1) (hph_r r), NLProblem.globalStepLam_def,
      globalStepSafeguard_def, ← hstep_eq r]
  have hμSub : ∀ r,
      T.μ (ψ r) = P.pasaMultiplier hne (qSub r)
        (projBox (-T.lamBar) T.lamBar (lamPrev r)) (xSub r) 1 := by
    intro r
    dsimp [lamPrev, qSub, xSub]
    conv_lhs => rw [hstep_eq r]
    rw [T.hμ_one (ψ r - 1) (hph_r r), NLProblem.globalStepMu_def,
      globalStepSafeguard_def, ← hstep_eq r]
  have hemSub : ∀ r,
      P.errorMult0 (xSub r) (lamSub r)
        (P.pasaMultiplier hne (qSub r) (projBox (-T.lamBar) T.lamBar (lamPrev r)) (xSub r) 1) ≤
        T.θ * P.errorCon (xSub r) := by
    intro r
    rw [← hμSub r]
    dsimp [xSub, lamSub]
    have h := T.hem_one (ψ r - 1) (hph_r r)
    rwa [← hstep_eq r] at h
  have hqSub : Tendsto qSub atTop atTop :=
    (T.tendsto_q_atTop_of_infinite_phaseOne hinf).comp hψ_mono.tendsto_atTop
  have hlicqSub : ∀ xStar ∈ P.omega, MapClusterPt xStar atTop xSub → P.HasLICQ xStar :=
    fun xStar hxStar hcl ↦ hlicq xStar hxStar (hcl.of_comp hψ_mono.tendsto_atTop)
  obtain ⟨xStar, lamStar, χ, hxStar, hχ, hxLim, hlamLim, hkkt, herr1Star, _, herr1Lim⟩ :=
    P.exists_subseq_error0_error1_eq_zero_of_isCompact hne hcomp T.hlamBar.le hf hh
      (fun r ↦ T.mem_omega hH1 (ψ r)) hlamSub hqSub hemSub hlicqSub
  refine ⟨xStar, lamStar, ψ ∘ χ, hxStar, hψ_mono.comp hχ, fun j ↦ hψ_mem (χ j), hxLim, hlamLim,
    hkkt, herr1Star, herr1Lim.congr fun j ↦ ?_⟩
  dsimp [xSub, lamSub]
  rw [← hμSub (χ j)]

/-- **Case 2 of NPASA Global Convergence (`S_2` finite)**: when Phase 2 accepts only finitely many
steps, `S_1` is infinite and contains a KKT-convergent subsequence along which `E_1 → 0`. -/
theorem exists_kkt_subseq_of_finite_phaseTwo (T : NPASATrace P hne)
    (hcomp : IsCompact P.omega)
    (hf : ∀ z ∈ P.omega, ContDiffAt ℝ 1 P.f z)
    (hh : ∀ z ∈ P.omega, ContDiffAt ℝ 1 P.h z)
    (hH1 : ∀ k (h : T.phase (k + 1) = .phaseOne), (T.subOne k h).SubproblemG1G2)
    (hlicq : ∀ xStar ∈ P.omega, MapClusterPt xStar atTop T.x → P.HasLICQ xStar)
    (hfin2 : T.phaseTwoSet.Finite) :
    T.phaseOneSet.Infinite ∧
      ∃ (xStar : EuclideanSpace ℝ (Fin n)) (lamStar : EuclideanSpace ℝ (Fin ℓ)) (nSub : ℕ → ℕ),
        xStar ∈ P.omega ∧ StrictMono nSub ∧ (∀ j, nSub j ∈ T.phaseOneSet) ∧
        Tendsto (T.x ∘ nSub) atTop (𝓝 xStar) ∧
        Tendsto (T.lam ∘ nSub) atTop (𝓝 lamStar) ∧
        P.IsKKT xStar lamStar (P.pasaMultiplier hne 0 lamStar xStar 1) ∧
        Tendsto (fun j ↦ P.error1 (T.x (nSub j)) (T.lam (nSub j)) (T.μ (nSub j)))
          atTop (𝓝 0) := by
  have hinf1 : T.phaseOneSet.Infinite := by
    intro hfin1
    have hunion : (T.phaseOneSet ∪ T.phaseTwoSet).Finite := hfin1.union hfin2
    rw [T.phaseOneSet_union_phaseTwoSet] at hunion
    obtain ⟨M, hM⟩ := hunion.bddAbove
    exact Nat.not_succ_le_self M (hM (Nat.succ_pos M))
  obtain ⟨xStar, lamStar, nSub, hxStar, hn, hmem, hxL, hlamL, hkkt, _, herrL⟩ :=
    T.exists_kkt_subseq_of_infinite_phaseOne hcomp hf hh hH1 hlicq hinf1
  exact ⟨hinf1, xStar, lamStar, nSub, hxStar, hn, hmem, hxL, hlamL, hkkt, herrL⟩

/-- Contraction constant `(√(1 + θ)) / 2 ∈ (0, 1)` governing Case 3 of NPASA global convergence. -/
theorem sqrt_one_add_div_two_mem_Ioo {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    0 < Real.sqrt (1 + θ) / 2 ∧ Real.sqrt (1 + θ) / 2 < 1 := by
  refine ⟨by positivity, ?_⟩
  have hlt : Real.sqrt (1 + θ) < 2 :=
    (Real.sqrt_lt' two_pos).2 (by linarith)
  linarith

/-- **Case 3 Subsequence Contraction (`S_1` and `S_2` both infinite)**: along a convergent `S_1`
subsequence `nSub` and simultaneously along `S_2`, `E_1` contracts on `S_2` by `θ`, while on
`nSub` there exist `Λ > 0` and `J : ℕ` such that for all `j ≥ J + 1`,
`‖h(x_{nSub j})‖ ≤ Λ / (2 q_{nSub j})`, and whenever `0 < e_{nSub j - 1}`,
`E_1(x_{nSub j}, λ_{nSub j}, μ_{nSub j}) ≤ (√(1 + θ) / 2) * e_{nSub j - 1} ≤
  (√(1 + θ) / 2) * E_1(x_{nSub (j - 1)}, λ_{nSub (j - 1)}, μ_{nSub (j - 1)})`. -/
theorem exists_contraction_subseq_of_infinite_phases (T : NPASATrace P hne)
    (hcomp : IsCompact P.omega)
    (hf : ∀ z ∈ P.omega, ContDiffAt ℝ 1 P.f z)
    (hh : ∀ z ∈ P.omega, ContDiffAt ℝ 1 P.h z)
    (hH1 : ∀ k (h : T.phase (k + 1) = .phaseOne), (T.subOne k h).SubproblemG1G2)
    (hlicq : ∀ xStar ∈ P.omega, MapClusterPt xStar atTop T.x → P.HasLICQ xStar)
    (hinf1 : T.phaseOneSet.Infinite) (hinf2 : T.phaseTwoSet.Infinite) :
    (0 < Real.sqrt (1 + T.θ) / 2 ∧ Real.sqrt (1 + T.θ) / 2 < 1) ∧
      (∃ᶠ k in atTop, k ∈ T.phaseTwoSet ∧
        P.error1 (T.x k) (T.lam k) (T.μ k) ≤
          T.θ * P.error1 (T.x (k - 1)) (T.lam (k - 1)) (T.μ (k - 1))) ∧
      ∃ (xStar : EuclideanSpace ℝ (Fin n)) (nSub : ℕ → ℕ) (Λ : ℝ) (J : ℕ),
        xStar ∈ P.omega ∧ StrictMono nSub ∧ (∀ j, nSub j ∈ T.phaseOneSet) ∧
        0 < Λ ∧ Tendsto (T.x ∘ nSub) atTop (𝓝 xStar) ∧
        (∀ j ≥ J + 1,
          P.errorMult1 (T.x (nSub j)) (T.lam (nSub j)) (T.μ (nSub j)) ≤
            T.θ * P.errorCon (T.x (nSub j)) ∧
          ‖P.h (T.x (nSub j))‖ ≤ Λ / (2 * T.q (nSub j)) ∧
          (0 < T.e (nSub j - 1) →
            Λ / T.e (nSub j - 1) ≤ T.q (nSub j) ∧
            P.error1 (T.x (nSub j)) (T.lam (nSub j)) (T.μ (nSub j)) ≤
              (Real.sqrt (1 + T.θ) / 2) * T.e (nSub j - 1) ∧
            P.error1 (T.x (nSub j)) (T.lam (nSub j)) (T.μ (nSub j)) ≤
              (Real.sqrt (1 + T.θ) / 2) *
                P.error1 (T.x (nSub (j - 1))) (T.lam (nSub (j - 1))) (T.μ (nSub (j - 1))))) := by
  have hfreq2 : ∃ᶠ k in atTop, k ∈ T.phaseTwoSet ∧
      P.error1 (T.x k) (T.lam k) (T.μ k) ≤
        T.θ * P.error1 (T.x (k - 1)) (T.lam (k - 1)) (T.μ (k - 1)) := by
    rw [Filter.frequently_atTop]
    intro M
    obtain ⟨k, hk_mem, hk_gt⟩ := hinf2.exists_gt M
    have hk1 : 1 ≤ k := hk_mem.1
    have hkph : T.phase k = .phaseTwo := hk_mem.2
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
    refine ⟨k, hk_gt.le, hk_mem, ?_⟩
    conv_lhs => rw [hk_eq]
    exact T.he1_two (k - 1) (hk_eq ▸ hkph)
  refine ⟨sqrt_one_add_div_two_mem_Ioo T.hθ0 T.hθ1, hfreq2, ?_⟩
  obtain ⟨xStar, _, nSub, hxStar, hn, hmem, hxLim, _, _, _, _⟩ :=
    T.exists_kkt_subseq_of_infinite_phaseOne hcomp hf hh hH1 hlicq hinf1
  let barLam : ℕ → EuclideanSpace ℝ (Fin ℓ) :=
    fun j ↦ projBox (-T.lamBar) T.lamBar (T.lam (nSub j - 1))
  have hstep_eq : ∀ j, nSub j = (nSub j - 1) + 1 := fun j ↦
    (Nat.sub_add_cancel (hmem j).1).symm
  have hph_j : ∀ j, T.phase ((nSub j - 1) + 1) = .phaseOne := fun j ↦ by
    rw [← hstep_eq j]; exact (hmem j).2
  have hbar_bdd : ∃ Λ₀, ∀ j, ‖barLam j‖ ≤ Λ₀ :=
    ⟨Real.sqrt ℓ * T.lamBar, fun j ↦ norm_projBox_le T.hlamBar.le _⟩
  have hlam_j : ∀ j, T.lam (nSub j) = barLam j + (2 * T.q (nSub j)) • P.h (T.x (nSub j)) := by
    intro j
    dsimp [barLam]
    conv_lhs => rw [hstep_eq j]
    rw [T.hlam_one (nSub j - 1) (hph_j j), NLProblem.globalStepLam_def,
      globalStepSafeguard_def, ← hstep_eq j]
  have hμ_j : ∀ j, T.μ (nSub j) =
      P.pasaMultiplier hne (T.q (nSub j)) (barLam j) (T.x (nSub j)) 1 := by
    intro j
    dsimp [barLam]
    conv_lhs => rw [hstep_eq j]
    rw [T.hμ_one (nSub j - 1) (hph_j j), NLProblem.globalStepMu_def,
      globalStepSafeguard_def, ← hstep_eq j]
  have hem_j : ∀ j, P.errorMult0 (T.x (nSub j)) (T.lam (nSub j))
      (P.pasaMultiplier hne (T.q (nSub j)) (barLam j) (T.x (nSub j)) 1) ≤
        T.θ * P.errorCon (T.x (nSub j)) := by
    intro j
    rw [← hμ_j j]
    have h := T.hem_one (nSub j - 1) (hph_j j)
    rwa [← hstep_eq j] at h
  have hq_j : Tendsto (fun j ↦ T.q (nSub j)) atTop atTop :=
    (T.tendsto_q_atTop_of_infinite_phaseOne hinf1).comp hn.tendsto_atTop
  have hlicq_star : P.HasLICQ xStar :=
    hlicq xStar hxStar (hxLim.mapClusterPt.of_comp hn.tendsto_atTop)
  obtain ⟨_, Λ, hΛ_pos, hΛ_ev⟩ := P.exists_augLag_dual_bound_and_h_le hne hf hh
    (fun j ↦ T.mem_omega hH1 (nSub j)) hxLim hlicq_star hbar_bdd hlam_j hq_j hem_j
  have hq_ge : ∀ᶠ j in atTop, Λ ≤ T.q (nSub j) :=
    hq_j.eventually (tendsto_atTop.1 tendsto_id Λ)
  obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1 (hΛ_ev.and hq_ge)
  refine ⟨xStar, nSub, Λ, J, hxStar, hn, hmem, hΛ_pos, hxLim, fun j hj ↦ ?_⟩
  have hjJ : J ≤ j := by omega
  have hjprev : J ≤ j - 1 := by omega
  obtain ⟨⟨_, _, hh_le⟩, _⟩ := hJ j hjJ
  obtain ⟨_, hq_prev_Λ⟩ := hJ (j - 1) hjprev
  have hem1 : P.errorMult1 (T.x (nSub j)) (T.lam (nSub j)) (T.μ (nSub j)) ≤
      T.θ * P.errorCon (T.x (nSub j)) :=
    (T.errorMult1_le_of_mem_phaseOneSet hH1 (hmem j)).2
  refine ⟨hem1, hh_le, fun he_pos ↦ ?_⟩
  have hidx_lt : nSub (j - 1) < nSub j := hn (by omega)
  have hidx_le : nSub (j - 1) ≤ nSub j - 1 := Nat.le_sub_one_of_lt hidx_lt
  have hq_upd : T.q (nSub j) = max T.φ (T.e (nSub j - 1))⁻¹ * T.q (nSub j - 1) := by
    have h := T.hq_one (nSub j - 1) (hph_j j)
    rwa [← hstep_eq j] at h
  have hq_div : Λ / T.e (nSub j - 1) ≤ T.q (nSub j) := by
    rw [hq_upd, div_eq_inv_mul]
    exact mul_le_mul (le_max_right _ _) (hq_prev_Λ.trans (T.monotone_q hidx_le))
      hΛ_pos.le (le_trans (by positivity) (le_max_right T.φ (T.e (nSub j - 1))⁻¹))
  have he1_bound : P.error1 (T.x (nSub j)) (T.lam (nSub j)) (T.μ (nSub j)) ≤
      Real.sqrt (1 + T.θ) * ‖P.h (T.x (nSub j))‖ := by
    have hsq : P.error1 (T.x (nSub j)) (T.lam (nSub j)) (T.μ (nSub j)) ^ 2 ≤
        (Real.sqrt (1 + T.θ) * ‖P.h (T.x (nSub j))‖) ^ 2 := by
      rw [P.error1_sq_eq, mul_pow, Real.sq_sqrt (by linarith [T.hθ0]), ← P.errorCon_def]
      linarith
    exact (sq_le_sq₀ (P.error1_nonneg _ _ _) (by positivity)).1 hsq
  have hfrac_le : Λ / (2 * T.q (nSub j)) ≤ T.e (nSub j - 1) / 2 := by
    have hq_pos : 0 < T.q (nSub j) := T.q_pos _
    have hmul : Λ ≤ T.q (nSub j) * T.e (nSub j - 1) := (div_le_iff₀ he_pos).1 hq_div
    rw [div_le_div_iff₀ (by positivity) two_pos]
    linarith
  have he_mid : P.error1 (T.x (nSub j)) (T.lam (nSub j)) (T.μ (nSub j)) ≤
      (Real.sqrt (1 + T.θ) / 2) * T.e (nSub j - 1) := by
    calc P.error1 (T.x (nSub j)) (T.lam (nSub j)) (T.μ (nSub j))
        ≤ Real.sqrt (1 + T.θ) * ‖P.h (T.x (nSub j))‖ := he1_bound
      _ ≤ Real.sqrt (1 + T.θ) * (Λ / (2 * T.q (nSub j))) :=
            mul_le_mul_of_nonneg_left hh_le (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (1 + T.θ) * (T.e (nSub j - 1) / 2) :=
            mul_le_mul_of_nonneg_left hfrac_le (Real.sqrt_nonneg _)
      _ = (Real.sqrt (1 + T.θ) / 2) * T.e (nSub j - 1) := by ring
  have he_le_prev : T.e (nSub j - 1) ≤
      P.error1 (T.x (nSub (j - 1))) (T.lam (nSub (j - 1))) (T.μ (nSub (j - 1))) :=
    T.e_le_error1 hidx_le
  exact ⟨hq_div, he_mid,
    he_mid.trans (mul_le_mul_of_nonneg_left he_le_prev (by positivity))⟩

/-- **NPASA Global Convergence Theorem**: when `P.omega` is compact, `f, h` are $C^1$ on
`P.omega`, `(H1)` holds on every Phase 1 Modified-PASA subproblem trace, and `(H2)` holds
(`P.HasLICQ` at every subsequential limit point of `T.x`), the NPASA iterate sequence satisfies
coboundedness of `E_1`, visits `(−∞, τ)` frequently for every `τ > 0`, and satisfies
`liminf_{k → ∞} E_1(x_k, λ_k, μ_k) = 0`. -/
theorem liminf_error1_eq_zero (T : NPASATrace P hne)
    (hcomp : IsCompact P.omega)
    (hf : ∀ z ∈ P.omega, ContDiffAt ℝ 1 P.f z)
    (hh : ∀ z ∈ P.omega, ContDiffAt ℝ 1 P.h z)
    (hH1 : ∀ k (h : T.phase (k + 1) = .phaseOne), (T.subOne k h).SubproblemG1G2)
    (hlicq : ∀ xStar ∈ P.omega, MapClusterPt xStar atTop T.x → P.HasLICQ xStar) :
    IsCoboundedUnder (· ≥ ·) atTop (fun k ↦ P.error1 (T.x k) (T.lam k) (T.μ k)) ∧
      (∀ ⦃τ : ℝ⦄, 0 < τ → ∃ᶠ k in atTop, P.error1 (T.x k) (T.lam k) (T.μ k) < τ) ∧
      Filter.liminf (fun k ↦ P.error1 (T.x k) (T.lam k) (T.μ k)) atTop = 0 := by
  let E : ℕ → ℝ := fun k ↦ P.error1 (T.x k) (T.lam k) (T.μ k)
  have hfreq : ∀ ⦃τ : ℝ⦄, 0 < τ → ∃ᶠ k in atTop, E k < τ := by
    intro τ hτ
    by_cases hinf1 : T.phaseOneSet.Infinite
    · obtain ⟨_, _, nSub, _, hn, _, _, _, _, _, herrL⟩ :=
        T.exists_kkt_subseq_of_infinite_phaseOne hcomp hf hh hH1 hlicq hinf1
      have hev : ∀ᶠ j in atTop, E (nSub j) < τ := herrL.eventually (Iio_mem_nhds hτ)
      rw [Filter.frequently_atTop]
      intro M
      obtain ⟨J, hJ⟩ := Filter.eventually_atTop.1 hev
      exact ⟨nSub (max J M), (le_max_right J M).trans (hn.id_le _), hJ (max J M) (le_max_left J M)⟩
    · have hfin1 : T.phaseOneSet.Finite := Set.not_infinite.1 hinf1
      have hlim := (T.tendsto_error1_zero_of_finite_phaseOne hfin1).2
      exact (hlim.eventually (Iio_mem_nhds hτ)).frequently
  have hcob : IsCoboundedUnder (· ≥ ·) atTop E := by
    refine ⟨1, fun a ha ↦ ?_⟩
    obtain ⟨k, hlt, hle⟩ := ((hfreq zero_lt_one).and_eventually (eventually_map.1 ha)).exists
    linarith
  exact ⟨hcob, hfreq, liminf_eq_zero_of_nonneg_of_frequently_lt (fun _ ↦ P.error1_nonneg _ _ _)
    hfreq⟩

end NPASATrace

/-! ### 4. Coupled Two-Level Modified-PASA + NPASA Execution under `(H1)` and `(H2)` -/

/-- Coupled two-level run of NPASA (`ε = 0`) using Modified PASA (`ModifiedPASATrace`) inside Phase
1 and `LocalStepTrace` inside Phase 2: either every Phase 1 call finds a finite inner iterate
`i ≥ 1` satisfying `E_{m,0} ≤ θ * E_c` (yielding an infinite outer `NPASATrace`), or at some Phase
1 call `(ν, q)` the inner `ModifiedPASATrace` remains in Phase 1 with
`Tsub.θ 1 * E_c < E_{m,0}` for all inner iterations `i ≥ 1`. -/
inductive NPASACoupledRun {n ℓ m : ℕ} (P : NLProblem n ℓ m) (hne : P.omega.Nonempty) : Type
  | outer (T : NPASATrace P hne)
  | innerStall (ν : EuclideanSpace ℝ (Fin ℓ)) (q : ℝ) (Tsub : ModifiedPASATrace P hne ν q)
      (hno_branch : ∀ i : ℕ, 1 ≤ i → Tsub.θ 1 * P.errorCon (Tsub.u i) <
        P.errorMult0 (Tsub.u i) (ν + (2 * q) • P.h (Tsub.u i))
          (P.pasaMultiplier hne q ν (Tsub.u i) 1))

namespace NPASACoupledRun

variable {n ℓ m : ℕ} {P : NLProblem n ℓ m} {hne : P.omega.Nonempty}

/-- Generated primal-dual iterate stream `(x_k, λ_k, μ_k)` of a coupled NPASA + Modified-PASA
run (evaluating `.innerStall` along `Tsub.u (i + 1)` so all stream iterates lie in `P.omega`). -/
def stream : NPASACoupledRun P hne →
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m)
  | .outer T, k => (T.x k, T.lam k, T.μ k)
  | .innerStall ν q Tsub _, i =>
      (Tsub.u (i + 1), ν + (2 * q) • P.h (Tsub.u (i + 1)),
        P.pasaMultiplier hne q ν (Tsub.u (i + 1)) 1)

@[simp] theorem stream_outer (T : NPASATrace P hne) (k : ℕ) :
    (outer T).stream k = (T.x k, T.lam k, T.μ k) := by rfl

@[simp] theorem stream_innerStall (ν : EuclideanSpace ℝ (Fin ℓ)) (q : ℝ)
    (Tsub : ModifiedPASATrace P hne ν q)
    (hno : ∀ i : ℕ, 1 ≤ i → Tsub.θ 1 * P.errorCon (Tsub.u i) <
      P.errorMult0 (Tsub.u i) (ν + (2 * q) • P.h (Tsub.u i))
        (P.pasaMultiplier hne q ν (Tsub.u i) 1))
    (i : ℕ) :
    (innerStall ν q Tsub hno).stream i =
      (Tsub.u (i + 1), ν + (2 * q) • P.h (Tsub.u (i + 1)),
        P.pasaMultiplier hne q ν (Tsub.u (i + 1)) 1) := by rfl

/-- **Coupled NPASA + Modified-PASA Global Convergence Theorem**: when `P.omega` is compact, `f, h`
are $C^1$ on `P.omega`, `(H1)` (`ModifiedPASATrace.SubproblemG1G2`) holds on every Phase 1
Modified-PASA subproblem run, and `(H2)` (`P.HasLICQ`) holds at every subsequential limit point of
outer primal iterates, the generated primal-dual stream satisfies `liminf_{k → ∞} E_1 = 0`. -/
theorem liminf_error1_eq_zero (R : NPASACoupledRun P hne)
    (hcomp : IsCompact P.omega)
    (hf : ∀ z ∈ P.omega, ContDiffAt ℝ 1 P.f z)
    (hh : ∀ z ∈ P.omega, ContDiffAt ℝ 1 P.h z)
    (hH1 : match R with
      | .outer T => ∀ k (h : T.phase (k + 1) = .phaseOne), (T.subOne k h).SubproblemG1G2
      | .innerStall _ _ Tsub _ => Tsub.SubproblemG1G2)
    (hH2 : match R with
      | .outer T => ∀ xStar ∈ P.omega, MapClusterPt xStar atTop T.x → P.HasLICQ xStar
      | .innerStall _ _ _ _ => True) :
    Filter.liminf (fun k ↦ P.error1 (R.stream k).1 (R.stream k).2.1 (R.stream k).2.2)
      atTop = 0 := by
  cases R with
  | outer T =>
    simp only [stream_outer]
    exact (T.liminf_error1_eq_zero hcomp hf hh hH1 hH2).2.2
  | innerStall ν q Tsub hno =>
    simp only [stream_innerStall]
    obtain ⟨Lmin, dMax, κ, hG1, hG2⟩ := hH1
    exact liminf_eq_zero_of_nonneg_of_frequently_lt (fun _ ↦ P.error1_nonneg _ _ _)
      fun _ hτ ↦ (Tsub.frequently_error_lt_of_no_branch hG1 hG2 (Tsub.hθ_pos 1) hno hτ).2

private def coupledBranchPred (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (θ : ℝ) (M : ℕ) (hM : 1 ≤ M) (α : ℕ → ℝ) {αMin αMax η δ : ℝ}
    (hαMin : 0 < αMin) (hα_mem : ∀ i, α i ∈ Icc αMin αMax)
    (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hθ0 : 0 < θ)
    (u : EuclideanSpace ℝ (Fin n)) (ν : EuclideanSpace ℝ (Fin ℓ)) (q : ℝ) (i : ℕ) : Prop :=
  let T := ModifiedPASATrace.ofInitial P hne ν q u M hM α hαMin hα_mem hη0 hη1 hδ0 hδ1 hθ0
  P.errorMult0 (T.u i) (ν + (2 * q) • P.h (T.u i)) (P.pasaMultiplier hne q ν (T.u i) 1) ≤
    θ * P.errorCon (T.u i)

private abbrev CoupledState (n ℓ m : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin ℓ) × EuclideanSpace ℝ (Fin m) × ℝ × ℝ

private def coupledStep (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (θ φ lamBar : ℝ) (M : ℕ) (hM : 1 ≤ M) (α : ℕ → ℝ) {αMin αMax η δ : ℝ}
    (hαMin : 0 < αMin) (hα_mem : ∀ i, α i ∈ Icc αMin αMax)
    (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hθ0 : 0 < θ)
    (st : CoupledState n ℓ m) : CoupledState n ℓ m :=
  let qNext := max φ st.2.2.2.2⁻¹ * st.2.2.2.1
  let ν := globalStepSafeguard lamBar st.2.1
  @dite _ (∃ i : ℕ, 1 ≤ i ∧
      coupledBranchPred P hne θ M hM α hαMin hα_mem hη0 hη1 hδ0 hδ1 hθ0 st.1 ν qNext i)
    (Classical.propDecidable _)
    (fun hbr ↦
      let idx := @Nat.find _ (Classical.decPred _) hbr
      let u := (ModifiedPASATrace.ofInitial P hne ν qNext st.1 M hM α hαMin hα_mem
        hη0 hη1 hδ0 hδ1 hθ0).u idx
      let lamNext := P.globalStepLam lamBar qNext st.2.1 u
      let μNext := P.globalStepMu hne lamBar qNext st.2.1 u
      let eNext := min (P.error1 u lamNext μNext) st.2.2.2.2
      (u, lamNext, μNext, qNext, eNext))
    (fun _ ↦ st)

private def coupledSeq (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ : EuclideanSpace ℝ (Fin ℓ))
    (μ₀ : EuclideanSpace ℝ (Fin m)) (q₀ θ φ lamBar : ℝ)
    (M : ℕ) (hM : 1 ≤ M) (α : ℕ → ℝ) {αMin αMax η δ : ℝ}
    (hαMin : 0 < αMin) (hα_mem : ∀ i, α i ∈ Icc αMin αMax)
    (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hθ0 : 0 < θ)
    (k : ℕ) : CoupledState n ℓ m :=
  Nat.rec (x₀, lam₀, μ₀, q₀, P.error1 x₀ lam₀ μ₀)
    (fun _ st ↦ coupledStep P hne θ φ lamBar M hM α hαMin hα_mem hη0 hη1 hδ0 hδ1 hθ0 st) k

private lemma coupledSeq_mem_omega (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hx₀ : x₀ ∈ P.omega)
    (lam₀ : EuclideanSpace ℝ (Fin ℓ)) (μ₀ : EuclideanSpace ℝ (Fin m)) (q₀ θ φ lamBar : ℝ)
    (M : ℕ) (hM : 1 ≤ M) (α : ℕ → ℝ) {αMin αMax η δ : ℝ}
    (hαMin : 0 < αMin) (hα_mem : ∀ i, α i ∈ Icc αMin αMax)
    (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hθ0 : 0 < θ)
    (k : ℕ) :
    (coupledSeq P hne x₀ lam₀ μ₀ q₀ θ φ lamBar M hM α hαMin hα_mem hη0 hη1 hδ0 hδ1 hθ0 k).1 ∈
      P.omega := by
  induction k with
  | zero => exact hx₀
  | succ k ih =>
    change (coupledStep P hne θ φ lamBar M hM α hαMin hα_mem hη0 hη1 hδ0 hδ1 hθ0 _).1 ∈ P.omega
    dsimp only [coupledStep]
    split_ifs with hbr
    · exact ModifiedPASATrace.ofInitial_mem_omega P hne _ _ _ M hM α hαMin hα_mem
        hη0 hη1 hδ0 hδ1 hθ0 (@Nat.find_spec _ (Classical.decPred _) hbr).1
    · exact ih

private lemma coupledSeq_q_ge (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (x₀ : EuclideanSpace ℝ (Fin n)) (lam₀ : EuclideanSpace ℝ (Fin ℓ))
    (μ₀ : EuclideanSpace ℝ (Fin m)) {q₀ θ φ lamBar : ℝ} (hq₀ : 1 ≤ q₀) (hφ1 : 1 < φ)
    (M : ℕ) (hM : 1 ≤ M) (α : ℕ → ℝ) {αMin αMax η δ : ℝ}
    (hαMin : 0 < αMin) (hα_mem : ∀ i, α i ∈ Icc αMin αMax)
    (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) (hθ0 : 0 < θ)
    (k : ℕ) :
    q₀ ≤ (coupledSeq P hne x₀ lam₀ μ₀ q₀ θ φ lamBar M hM α hαMin hα_mem
      hη0 hη1 hδ0 hδ1 hθ0 k).2.2.2.1 := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    change q₀ ≤ (coupledStep P hne θ φ lamBar M hM α hαMin hα_mem
      hη0 hη1 hδ0 hδ1 hθ0 _).2.2.2.1
    dsimp only [coupledStep]
    split_ifs
    · have hq_nn : 0 ≤ (coupledSeq P hne x₀ lam₀ μ₀ q₀ θ φ lamBar M hM α hαMin hα_mem
          hη0 hη1 hδ0 hδ1 hθ0 k).2.2.2.1 := (by linarith : (0 : ℝ) ≤ q₀).trans ih
      exact ih.trans (le_mul_of_one_le_left hq_nn (hφ1.le.trans (le_max_left _ _)))
    · exact ih

/-- Deterministic coupled execution of Phase-1 NPASA using `ModifiedPASATrace.ofInitial` inside
every Global Step starting from `(x₀, lam₀, μ₀)` (`x₀ ∈ P.omega`). Either every Phase 1 call finds a
finite exit iterate `i ≥ 1` yielding an infinite outer `NPASATrace`, or at the first stalling step
it yields `.innerStall ν q Tsub hno_branch`. -/
def ofInitial (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hx₀ : x₀ ∈ P.omega)
    (lam₀ : EuclideanSpace ℝ (Fin ℓ)) (μ₀ : EuclideanSpace ℝ (Fin m))
    {θ φ lamBar q₀ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hφ1 : 1 < φ) (hlamBar : 0 < lamBar)
    (hq₀ : 1 ≤ q₀)
    (M : ℕ) (hM : 1 ≤ M) (α : ℕ → ℝ) {αMin αMax η δ : ℝ}
    (hαMin : 0 < αMin) (hα_mem : ∀ i, α i ∈ Icc αMin αMax)
    (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    NPASACoupledRun P hne :=
  let stSeq := coupledSeq P hne x₀ lam₀ μ₀ q₀ θ φ lamBar M hM α hαMin hα_mem
    hη0 hη1 hδ0 hδ1 hθ0
  let branchAt := coupledBranchPred P hne θ M hM α hαMin hα_mem hη0 hη1 hδ0 hδ1 hθ0
  @dite _ (∀ k : ℕ, ∃ i : ℕ, 1 ≤ i ∧
      branchAt (stSeq k).1 (globalStepSafeguard lamBar (stSeq k).2.1)
        (max φ (stSeq k).2.2.2.2⁻¹ * (stSeq k).2.2.2.1) i)
    (Classical.propDecidable _)
    (fun hall ↦
      let hstep_eq : ∀ k : ℕ,
          let qNext := max φ (stSeq k).2.2.2.2⁻¹ * (stSeq k).2.2.2.1
          let ν := globalStepSafeguard lamBar (stSeq k).2.1
          let idx := @Nat.find _ (Classical.decPred _) (hall k)
          let u := (ModifiedPASATrace.ofInitial P hne ν qNext (stSeq k).1 M hM α hαMin
            hα_mem hη0 hη1 hδ0 hδ1 hθ0).u idx
          let lamNext := P.globalStepLam lamBar qNext (stSeq k).2.1 u
          let μNext := P.globalStepMu hne lamBar qNext (stSeq k).2.1 u
          let eNext := min (P.error1 u lamNext μNext) (stSeq k).2.2.2.2
          stSeq (k + 1) = (u, lamNext, μNext, qNext, eNext) := fun k ↦ by
        change coupledStep P hne θ φ lamBar M hM α hαMin hα_mem hη0 hη1 hδ0 hδ1 hθ0
          (stSeq k) = _
        dsimp only [coupledStep]
        split_ifs with hbr
        · rfl
        · exact absurd (hall k) hbr
      let T : NPASATrace P hne :=
        { θ := θ, φ := φ, lamBar := lamBar
          x := fun k ↦ (stSeq k).1
          lam := fun k ↦ (stSeq k).2.1
          μ := fun k ↦ (stSeq k).2.2.1
          q := fun k ↦ (stSeq k).2.2.2.1
          e := fun k ↦ (stSeq k).2.2.2.2
          phase := fun _ ↦ .phaseOne
          hθ0 := hθ0, hθ1 := hθ1, hφ1 := hφ1, hlamBar := hlamBar
          hx0 := hx₀, hq0 := hq₀, he0 := rfl
          he_step := fun k ↦ by rw [hstep_eq k]
          hq_one := fun k _ ↦ by rw [hstep_eq k]
          subOne := fun k _ ↦
            ModifiedPASATrace.ofInitial P hne (globalStepSafeguard lamBar (stSeq k).2.1)
              (stSeq (k + 1)).2.2.2.1 (stSeq k).1 M hM α hαMin hα_mem hη0 hη1 hδ0 hδ1 hθ0
          hsubOne_init := fun k _ ↦ rfl
          hsubOne_θ := fun k _ ↦ rfl
          exitOne := fun k _ ↦ @Nat.find _ (Classical.decPred _) (hall k)
          hexitOne_ge := fun k _ ↦ (@Nat.find_spec _ (Classical.decPred _) (hall k)).1
          hexitOne := fun k _ ↦ by
            have hq : (stSeq (k + 1)).2.2.2.1 =
                max φ (stSeq k).2.2.2.2⁻¹ * (stSeq k).2.2.2.1 := by rw [hstep_eq k]
            have hspec := (@Nat.find_spec _ (Classical.decPred _) (hall k)).2
            dsimp only [branchAt, coupledBranchPred] at hspec
            dsimp only
            rw [hq, NLProblem.globalStepLam_def, NLProblem.globalStepMu_def]
            exact hspec
          hstep_one := fun k _ ↦ by
            have hq : (stSeq (k + 1)).2.2.2.1 =
                max φ (stSeq k).2.2.2.2⁻¹ * (stSeq k).2.2.2.1 := by rw [hstep_eq k]
            dsimp only
            rw [hq]
            refine ⟨?_, ?_, ?_⟩ <;> rw [hstep_eq k]
          hq_two := fun _ h ↦ by cases h
          kCTwo := fun _ h ↦ False.elim (NPASAPhase.noConfusion h)
          kMTwo := fun _ h ↦ False.elim (NPASAPhase.noConfusion h)
          subTwo := fun _ h ↦ False.elim (NPASAPhase.noConfusion h)
          hsubTwo_θ := fun _ h ↦ False.elim (NPASAPhase.noConfusion h)
          hacceptTwo := fun _ h ↦ False.elim (NPASAPhase.noConfusion h)
          hstep_two := fun _ h ↦ False.elim (NPASAPhase.noConfusion h) }
      .outer T)
    (fun hnot ↦
      have hex : ∃ k : ℕ, ¬ ∃ i : ℕ, 1 ≤ i ∧
          branchAt (stSeq k).1 (globalStepSafeguard lamBar (stSeq k).2.1)
            (max φ (stSeq k).2.2.2.2⁻¹ * (stSeq k).2.2.2.1) i := by
        by_contra h
        exact hnot fun k ↦ by
          by_contra hk
          exact h ⟨k, hk⟩
      let k₀ := @Nat.find _ (Classical.decPred _) hex
      have hk₀ := @Nat.find_spec _ (Classical.decPred _) hex
      let ν := globalStepSafeguard lamBar (stSeq k₀).2.1
      let q := max φ (stSeq k₀).2.2.2.2⁻¹ * (stSeq k₀).2.2.2.1
      let Tsub := ModifiedPASATrace.ofInitial P hne ν q (stSeq k₀).1 M hM α hαMin hα_mem
        hη0 hη1 hδ0 hδ1 hθ0
      .innerStall ν q Tsub fun i hi ↦ by
        have hnot_le : ¬ branchAt (stSeq k₀).1 ν q i := fun hle ↦ hk₀ ⟨i, hi, hle⟩
        dsimp only [branchAt, coupledBranchPred] at hnot_le
        have hlt := lt_of_not_ge hnot_le
        simpa [Tsub, ModifiedPASATrace.ofInitial_θ_one] using hlt)

/-- Specification of `NPASACoupledRun.ofInitial`, recording polyhedral feasibility of the
entire stream together with initial/parameter invariants on `.outer` and `.innerStall`. -/
theorem ofInitial_spec (P : NLProblem n ℓ m) (hne : P.omega.Nonempty)
    (x₀ : EuclideanSpace ℝ (Fin n)) (hx₀ : x₀ ∈ P.omega)
    (lam₀ : EuclideanSpace ℝ (Fin ℓ)) (μ₀ : EuclideanSpace ℝ (Fin m))
    {θ φ lamBar q₀ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hφ1 : 1 < φ) (hlamBar : 0 < lamBar)
    (hq₀ : 1 ≤ q₀)
    (M : ℕ) (hM : 1 ≤ M) (α : ℕ → ℝ) {αMin αMax η δ : ℝ}
    (hαMin : 0 < αMin) (hα_mem : ∀ i, α i ∈ Icc αMin αMax)
    (hη0 : 0 < η) (hη1 : η < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let R := ofInitial P hne x₀ hx₀ lam₀ μ₀ hθ0 hθ1 hφ1 hlamBar hq₀
      M hM α hαMin hα_mem hη0 hη1 hδ0 hδ1
    (∀ k, (R.stream k).1 ∈ P.omega) ∧
      match R with
      | .outer T =>
          T.x 0 = x₀ ∧ T.lam 0 = lam₀ ∧ T.μ 0 = μ₀ ∧ T.q 0 = q₀ ∧
          T.θ = θ ∧ T.φ = φ ∧ T.lamBar = lamBar ∧
          ∀ k, T.phase (k + 1) = .phaseOne
      | .innerStall ν q Tsub _ =>
          q₀ ≤ q ∧ 1 ≤ q ∧ (∃ lamPrev, ν = globalStepSafeguard lamBar lamPrev) ∧
          Tsub.u 0 ∈ P.omega ∧ Tsub.θ 1 = θ := by
  dsimp only [ofInitial]
  split_ifs with hall
  · refine ⟨fun k ↦ coupledSeq_mem_omega P hne x₀ hx₀ lam₀ μ₀ q₀ θ φ lamBar M hM α hαMin
        hα_mem hη0 hη1 hδ0 hδ1 hθ0 k, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ ↦ rfl⟩
  · have hq_all := coupledSeq_q_ge P hne x₀ lam₀ μ₀ (lamBar := lamBar) hq₀ hφ1 M hM α
      hαMin hα_mem hη0 hη1 hδ0 hδ1 hθ0
    have hq_step : ∀ k : ℕ,
        q₀ ≤ max φ (coupledSeq P hne x₀ lam₀ μ₀ q₀ θ φ lamBar M hM α hαMin hα_mem
          hη0 hη1 hδ0 hδ1 hθ0 k).2.2.2.2⁻¹ *
          (coupledSeq P hne x₀ lam₀ μ₀ q₀ θ φ lamBar M hM α hαMin hα_mem
            hη0 hη1 hδ0 hδ1 hθ0 k).2.2.2.1 := fun k ↦
      (hq_all k).trans (le_mul_of_one_le_left ((by linarith : (0 : ℝ) ≤ q₀).trans (hq_all k))
        (hφ1.le.trans (le_max_left _ _)))
    refine ⟨fun k ↦ ModifiedPASATrace.ofInitial_mem_omega P hne _ _ _ M hM α hαMin hα_mem
        hη0 hη1 hδ0 hδ1 hθ0 (Nat.succ_pos k),
      hq_step _, hq₀.trans (hq_step _), ⟨_, rfl⟩,
      coupledSeq_mem_omega P hne x₀ hx₀ lam₀ μ₀ q₀ θ φ lamBar M hM α hαMin
        hα_mem hη0 hη1 hδ0 hδ1 hθ0 _, rfl⟩

end NPASACoupledRun

end Papers.arxiv_2107_07479
