module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shourya Bose, Yu Zhang, "Load Restoration
   in Islanded Microgrids: Formulation and Solution Strategies", arXiv:2111.02054 (v4),
   https://arxiv.org/abs/2111.02054. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Papers.arxiv_2111_02054.ProblemFormulation
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Load Restoration in Islanded Microgrids: Convex Relaxations and Model Predictive Control

This module formalizes Section III (Convex Relaxation and Solution using Model Predictive Control)
and Appendices A–B of Shourya Bose and Yu Zhang, *Load Restoration in Islanded Microgrids:
Formulation and Solution Strategies* (`arXiv:2111.02054v4`), under standard Lean axioms.

## Main declarations

- `socpDistFlowVec`, `SOCPDistFlowCondition`, `socpDistFlowCondition_iff`,
  `convex_socpDistFlowSet`, `SOCPDistFlowWindowConstraints`,
  `socpDistFlowWindowConstraints_of_exact`: second-order cone relaxation of the nonconvex DistFlow
  apparent power equation $v_{i,t} l_{ij,t} = |S_{ij,t}|^2$, equivalence with
  $|S_{ij,t}|^2 \le v_{i,t} l_{ij,t}$, convexity, and relaxation soundness.
- `droopSOCVec`, `DroopSOCCondition`, `droopSOCCondition_iff`, `lemma1_droopSOC_of_eq`,
  `convex_droopSOCSet`, `DroopSOCWindowConstraints`,
  `droopSOCWindowConstraints_of_droopConstraints`: Lemma 1 second-order cone relaxation of the
  reactive voltage droop equation $\sqrt{v_{i,t}} = \sqrt{v_i^*} - k_Q (\Im(s_{i,t}) - Q_i^*)$,
  equivalence with $(\sqrt{v_i^*} - k_Q (\Im(s_{i,t}) - Q_i^*))^2 \le v_{i,t}$, convexity, and
  multi-period soundness.
- `essFeasibleRegion`, `essRelaxedRegion`, `convex_essRelaxedRegion`,
  `convexHull_essFeasibleRegion_eq`, `essRelaxedRegion_minimal_convex_superset`,
  `exists_cc_violating_in_essRelaxedRegion`, `ESSRelaxedWindowConstraints`,
  `essRelaxedWindowConstraints_of_complementarity`: Lemma 2 exact convex hull characterization
  $\mathrm{conv}(\mathcal{P}_i^t) = \mathcal{P}_i^{t,\mathrm{conv}}$ of the nonconvex ESS
  complementarity region and interior complementarity violation witness.
- `recoveredPCh`, `recoveredPDis`, `recoveredPDis_sub_recoveredPCh`,
  `recovered_mem_essFeasibleRegion`, `ess_posthoc_soc_underestimate`: post-hoc complementarity
  recovery $\hat{P}^{\mathrm{ch}}_{i,t} = [P^{\mathrm{ch}}_{i,t} - P^{\mathrm{dis}}_{i,t}]^+$,
  $\hat{P}^{\mathrm{dis}}_{i,t} = [P^{\mathrm{dis}}_{i,t} - P^{\mathrm{ch}}_{i,t}]^+$, net
  injection preservation, exact complementarity feasibility, and SoC underestimate induction
  $\mathcal{S}_{i,t} \le \hat{\mathcal{S}}_{i,t}$.
- `mpcHorizon`, `mpcObjective`, `mpcObjective_one_eq_objective`, `mpcObjective_combo_ge`,
  `MPCLinearDistFlowConstraints`, `MPCVoltageConstraints`, `MPCCurrentConstraints`,
  `MPCMTPowerBounds`, `MTRampHandoff`, `MPCMTRampConstraints`, `MTFuelHandoff`,
  `MPCMTFuelConstraints`, `MPCESSNetInjectionConstraint`, `ESSSoCHandoff`,
  `MPCESSSoCConstraints`, `MPCRESConstraints`, `MPCReactivePowerConstraints`, `LoadHandoff`,
  `MPCLoadConstraints`, `IsFeasibleMPCSubproblem`, `IsOptimalMPCSubproblem`,
  `isFeasibleMPCSubproblem_of_loadRestoration`, `isFeasibleMPCSubproblem_combo`: receding-horizon
  MPC subproblem over $\{t, \dots, t + H - 1\}$, inter-step handoff conditions, relaxation
  soundness, objective concavity, and convexity of the MPC feasible set.

## Source correspondence

- Section III, DistFlow SOCP relaxation -> `socpDistFlowVec`, `SOCPDistFlowCondition`,
  `socpDistFlowCondition_iff`, `convex_socpDistFlowSet`, `SOCPDistFlowWindowConstraints`,
  `socpDistFlowWindowConstraints_of_exact`
- Section III, Lemma 1 & Appendix A ->
  `droopSOCVec`, `DroopSOCCondition`, `droopSOCCondition_iff`, `lemma1_droopSOC_of_eq`,
  `convex_droopSOCSet`, `DroopSOCWindowConstraints`,
  `droopSOCWindowConstraints_of_droopConstraints`
- Section III, Lemma 2 & Appendix B ->
  `essFeasibleRegion`, `essRelaxedRegion`, `zero_mem_essFeasibleRegion`,
  `disMax_mem_essFeasibleRegion`, `chMax_mem_essFeasibleRegion`, `convex_essRelaxedRegion`,
  `essFeasibleRegion_subset_essRelaxedRegion`, `convexHull_essFeasibleRegion_subset`,
  `essRelaxedRegion_subset_convexHull`, `convexHull_essFeasibleRegion_eq`,
  `essRelaxedRegion_minimal_convex_superset`, `exists_cc_violating_in_essRelaxedRegion`,
  `ESSRelaxedWindowConstraints`, `essRelaxedWindowConstraints_of_complementarity`
- Section III, post-hoc ESS complementarity recovery -> `recoveredPCh`, `recoveredPDis`,
  `recoveredPDis_sub_recoveredPCh`, `recovered_mem_essFeasibleRegion`,
  `ess_posthoc_soc_underestimate`
- Section III, MPC Implementation -> `mpcHorizon`, `mpcObjective`,
  `mpcObjective_one_eq_objective`, `mpcObjective_combo_ge`, `MPCLinearDistFlowConstraints`,
  `MPCVoltageConstraints`, `MPCCurrentConstraints`, `MPCMTPowerBounds`, `MTRampHandoff`,
  `MPCMTRampConstraints`, `MTFuelHandoff`, `MPCMTFuelConstraints`, `MPCESSNetInjectionConstraint`,
  `ESSSoCHandoff`, `MPCESSSoCConstraints`, `MPCRESConstraints`, `MPCReactivePowerConstraints`,
  `LoadHandoff`, `MPCLoadConstraints`, `IsFeasibleMPCSubproblem`, `IsOptimalMPCSubproblem`,
  `isFeasibleMPCSubproblem_of_loadRestoration`, `isFeasibleMPCSubproblem_combo`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2111_02054

/-! ### Helper lemma for 3-component Euclidean norm -/

private theorem euclidean3_norm_sq (a b c : ℝ) :
    ‖(WithLp.toLp 2 ![a, b, c] : PiLp 2 (fun _ : Fin 3 => ℝ))‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  rfl

private theorem euclidean3_norm_le_iff {a b c r : ℝ} (hr : 0 ≤ r) :
    ‖(WithLp.toLp 2 ![a, b, c] : PiLp 2 (fun _ : Fin 3 => ℝ))‖ ≤ r ↔
      a ^ 2 + b ^ 2 + c ^ 2 ≤ r ^ 2 := by
  rw [← sq_le_sq₀ (norm_nonneg _) hr, euclidean3_norm_sq]

/-! ### Section III: SOCP relaxation of nonconvex DistFlow apparent power constraint -/

/-- Three-component Euclidean vector
$[2 \Re(S_{ij,t}),\; 2 \Im(S_{ij,t}),\; l_{ij,t} - v_{i,t}]^\top \in \mathbb{R}^3$
appearing on the left-hand side of the second-order cone relaxation of
$v_{i,t} l_{ij,t} = |S_{ij,t}|^2$. -/
@[expose] noncomputable def socpDistFlowVec (S : ℂ) (v l : ℝ) :
    PiLp 2 (fun _ : Fin 3 => ℝ) :=
  WithLp.toLp 2 ![2 * S.re, 2 * S.im, l - v]

/-- Second-order cone relaxation of the DistFlow branch apparent power relation:
$\|[2 \Re(S),\; 2 \Im(S),\; l - v]^\top\|_2 \le l + v$. -/
@[expose] def SOCPDistFlowCondition (S : ℂ) (v l : ℝ) : Prop :=
  ‖socpDistFlowVec S v l‖ ≤ l + v

/-- Unfolding lemma for `SOCPDistFlowCondition`. -/
theorem socpDistFlowCondition_def (S : ℂ) (v l : ℝ) :
    SOCPDistFlowCondition S v l ↔ ‖socpDistFlowVec S v l‖ ≤ l + v :=
  Iff.rfl

/-- For nonnegative squared voltage $v \ge 0$ and squared current $l \ge 0$, the second-order cone
condition `SOCPDistFlowCondition S v l` is equivalent to $|S|^2 \le v l$. -/
theorem socpDistFlowCondition_iff {S : ℂ} {v l : ℝ} (hv : 0 ≤ v) (hl : 0 ≤ l) :
    SOCPDistFlowCondition S v l ↔ Complex.normSq S ≤ v * l := by
  rw [socpDistFlowCondition_def, socpDistFlowVec, euclidean3_norm_le_iff (add_nonneg hl hv),
    Complex.normSq_apply]
  constructor <;> intro h <;> nlinarith

/-- The DistFlow second-order cone feasible set
$\{(S, v, l) \in \mathbb{C} \times \mathbb{R} \times \mathbb{R} \mid
\|[2 \Re(S), 2 \Im(S), l - v]^\top\|_2 \le l + v\}$ is convex over $\mathbb{R}$. -/
theorem convex_socpDistFlowSet :
    Convex ℝ {w : ℂ × ℝ × ℝ | SOCPDistFlowCondition w.1 w.2.1 w.2.2} := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb _
  change SOCPDistFlowCondition (a • w₁.1 + b • w₂.1) (a * w₁.2.1 + b * w₂.2.1)
    (a * w₁.2.2 + b * w₂.2.2)
  rw [Set.mem_ofPred_eq, socpDistFlowCondition_def] at hw₁ hw₂
  rw [socpDistFlowCondition_def]
  have hvec :
      socpDistFlowVec (a • w₁.1 + b • w₂.1) (a * w₁.2.1 + b * w₂.2.1) (a * w₁.2.2 + b * w₂.2.2) =
        a • socpDistFlowVec w₁.1 w₁.2.1 w₁.2.2 + b • socpDistFlowVec w₂.1 w₂.2.1 w₂.2.2 := by
    ext i
    match i with
    | ⟨0, _⟩ =>
      change 2 * (a • w₁.1 + b • w₂.1).re = a * (2 * w₁.1.re) + b * (2 * w₂.1.re)
      simp only [Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul]
      ring
    | ⟨1, _⟩ =>
      change 2 * (a • w₁.1 + b • w₂.1).im = a * (2 * w₁.1.im) + b * (2 * w₂.1.im)
      simp only [Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul]
      ring
    | ⟨2, _⟩ =>
      change (a * w₁.2.2 + b * w₂.2.2) - (a * w₁.2.1 + b * w₂.2.1) =
        a * (w₁.2.2 - w₁.2.1) + b * (w₂.2.2 - w₂.2.1)
      ring
  rw [hvec]
  calc
    ‖a • socpDistFlowVec w₁.1 w₁.2.1 w₁.2.2 + b • socpDistFlowVec w₂.1 w₂.2.1 w₂.2.2‖
      ≤ ‖a • socpDistFlowVec w₁.1 w₁.2.1 w₁.2.2‖ + ‖b • socpDistFlowVec w₂.1 w₂.2.1 w₂.2.2‖ :=
        norm_add_le _ _
    _ = a * ‖socpDistFlowVec w₁.1 w₁.2.1 w₁.2.2‖ + b * ‖socpDistFlowVec w₂.1 w₂.2.1 w₂.2.2‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * (w₁.2.2 + w₁.2.1) + b * (w₂.2.2 + w₂.2.1) :=
        add_le_add (mul_le_mul_of_nonneg_left hw₁ ha) (mul_le_mul_of_nonneg_left hw₂ hb)
    _ = (a * w₁.2.2 + b * w₂.2.2) + (a * w₁.2.1 + b * w₂.2.1) := by ring

/-- Multi-period SOCP-relaxed DistFlow branch apparent power constraint over a time window $W$. -/
@[expose] def SOCPDistFlowWindowConstraints {Bus : Type*} [DecidableEq Bus]
    (G : MicrogridNetwork Bus) (W : Finset ℕ) (X : DecisionTrajectory Bus) : Prop :=
  ∀ k ∈ W, ∀ e ∈ G.lines, SOCPDistFlowCondition (X.SLine e k) (X.v e.1 k) (X.lLine e k)

/-- Every trajectory satisfying the exact DistFlow apparent power equation along with voltage and
current nonnegativity on $\mathcal{T}$ satisfies `SOCPDistFlowWindowConstraints` on any subwindow
$W \subseteq \mathcal{T}$. -/
theorem socpDistFlowWindowConstraints_of_exact {Bus : Type*} [DecidableEq Bus]
    {G : MicrogridNetwork Bus} {params : SystemParams Bus} {W : Finset ℕ}
    {X : DecisionTrajectory Bus} (hW : W ⊆ timeHorizon params.T)
    (hApp : DistFlowBranchApparentPower G params X)
    (hVolt : VoltageConstraints G params X)
    (hCurr : CurrentConstraints G params X) :
    SOCPDistFlowWindowConstraints G W X := by
  intro k hk e he
  have hkT : k ∈ timeHorizon params.T := hW hk
  have hv0 : 0 ≤ X.v e.1 k := (hVolt k hkT e.1 (G.lines_sub e he).1).1
  have hl0 : 0 ≤ X.lLine e k := (hCurr k hkT e he).1
  rw [socpDistFlowCondition_iff hv0 hl0]
  exact (hApp k hkT e he).symm.le

/-! ### Section III: Lemma 1 — Convex SOC relaxation of reactive droop constraint -/

/-- Three-component Euclidean vector
$[\sqrt{v_i^*} - k_Q (q - Q_i^*),\; v,\; \tfrac{1}{2}]^\top \in \mathbb{R}^3$
appearing on the left-hand side of the second-order cone relaxation of the reactive droop
constraint $\sqrt{v_{i,t}} = \sqrt{v_i^*} - k_Q (\Im(s_{i,t}) - Q_i^*)$. -/
@[expose] noncomputable def droopSOCVec (vStar kQ qStar q v : ℝ) :
    PiLp 2 (fun _ : Fin 3 => ℝ) :=
  WithLp.toLp 2 ![Real.sqrt vStar - kQ * (q - qStar), v, 1 / 2]

/-- Second-order cone relaxation of the reactive droop constraint:
$\|[\sqrt{v_i^*} - k_Q (q - Q_i^*),\; v,\; \tfrac{1}{2}]^\top\|_2 \le v + \tfrac{1}{2}$. -/
@[expose] def DroopSOCCondition (vStar kQ qStar q v : ℝ) : Prop :=
  ‖droopSOCVec vStar kQ qStar q v‖ ≤ v + 1 / 2

/-- Unfolding lemma for `DroopSOCCondition`. -/
theorem droopSOCCondition_def (vStar kQ qStar q v : ℝ) :
    DroopSOCCondition vStar kQ qStar q v ↔ ‖droopSOCVec vStar kQ qStar q v‖ ≤ v + 1 / 2 :=
  Iff.rfl

/-- Exact algebraic equivalence for the droop SOC constraint:
$\|[\sqrt{v_i^*} - k_Q (q - Q_i^*),\; v,\; \tfrac{1}{2}]^\top\|_2 \le v + \tfrac{1}{2}$ holds if
and only if $(\sqrt{v_i^*} - k_Q (q - Q_i^*))^2 \le v$. -/
theorem droopSOCCondition_iff (vStar kQ qStar q v : ℝ) :
    DroopSOCCondition vStar kQ qStar q v ↔ (Real.sqrt vStar - kQ * (q - qStar)) ^ 2 ≤ v := by
  rw [droopSOCCondition_def, droopSOCVec]
  constructor
  · intro h
    have hv_half : 0 ≤ v + 1 / 2 := le_trans (norm_nonneg _) h
    have hsq := (euclidean3_norm_le_iff hv_half).mp h
    linarith
  · intro h
    have hv0 : 0 ≤ v := le_trans (sq_nonneg _) h
    have hv_half : 0 ≤ v + 1 / 2 := by linarith
    rw [euclidean3_norm_le_iff hv_half]
    linarith

/-- Soundness of the reactive droop second-order cone relaxation: any $(q, v)$ with $v \ge 0$
satisfying the exact droop equation $\sqrt{v} = \sqrt{v_i^*} - k_Q (q - Q_i^*)$ satisfies
`DroopSOCCondition`. -/
theorem lemma1_droopSOC_of_eq {vStar kQ qStar q v : ℝ} (hv : 0 ≤ v)
    (hEq : Real.sqrt v = Real.sqrt vStar - kQ * (q - qStar)) :
    DroopSOCCondition vStar kQ qStar q v := by
  rw [droopSOCCondition_iff, ← hEq, Real.sq_sqrt hv]

/-- The droop second-order cone feasible set
$\{(q, v) \in \mathbb{R}^2 \mid \mathrm{DroopSOCCondition}(v_i^*, k_Q, Q_i^*, q, v)\}$
is convex over $\mathbb{R}$. -/
theorem convex_droopSOCSet (vStar kQ qStar : ℝ) :
    Convex ℝ {p : ℝ × ℝ | DroopSOCCondition vStar kQ qStar p.1 p.2} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  change DroopSOCCondition vStar kQ qStar (a * p₁.1 + b * p₂.1) (a * p₁.2 + b * p₂.2)
  rw [Set.mem_ofPred_eq, droopSOCCondition_def] at hp₁ hp₂
  rw [droopSOCCondition_def]
  have hvec :
      droopSOCVec vStar kQ qStar (a * p₁.1 + b * p₂.1) (a * p₁.2 + b * p₂.2) =
        a • droopSOCVec vStar kQ qStar p₁.1 p₁.2 + b • droopSOCVec vStar kQ qStar p₂.1 p₂.2 := by
    ext i
    match i with
    | ⟨0, _⟩ =>
      change Real.sqrt vStar - kQ * (a * p₁.1 + b * p₂.1 - qStar) =
        a * (Real.sqrt vStar - kQ * (p₁.1 - qStar)) +
          b * (Real.sqrt vStar - kQ * (p₂.1 - qStar))
      calc
        Real.sqrt vStar - kQ * (a * p₁.1 + b * p₂.1 - qStar)
          = (a + b) * Real.sqrt vStar - kQ * (a * p₁.1 + b * p₂.1 - (a + b) * qStar) := by
            rw [hab, one_mul, one_mul]
        _ = a * (Real.sqrt vStar - kQ * (p₁.1 - qStar)) +
              b * (Real.sqrt vStar - kQ * (p₂.1 - qStar)) := by ring
    | ⟨1, _⟩ =>
      change a * p₁.2 + b * p₂.2 = a * p₁.2 + b * p₂.2
      rfl
    | ⟨2, _⟩ =>
      change (1 / 2 : ℝ) = a * (1 / 2) + b * (1 / 2)
      calc
        (1 / 2 : ℝ) = (a + b) * (1 / 2) := by rw [hab, one_mul]
        _ = a * (1 / 2) + b * (1 / 2) := by ring
  rw [hvec]
  calc
    ‖a • droopSOCVec vStar kQ qStar p₁.1 p₁.2 + b • droopSOCVec vStar kQ qStar p₂.1 p₂.2‖
      ≤ ‖a • droopSOCVec vStar kQ qStar p₁.1 p₁.2‖ +
          ‖b • droopSOCVec vStar kQ qStar p₂.1 p₂.2‖ := norm_add_le _ _
    _ = a * ‖droopSOCVec vStar kQ qStar p₁.1 p₁.2‖ +
          b * ‖droopSOCVec vStar kQ qStar p₂.1 p₂.2‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * (p₁.2 + 1 / 2) + b * (p₂.2 + 1 / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hp₁ ha) (mul_le_mul_of_nonneg_left hp₂ hb)
    _ = (a * p₁.2 + b * p₂.2) + (a + b) * (1 / 2) := by ring
    _ = (a * p₁.2 + b * p₂.2) + 1 / 2 := by rw [hab, one_mul]

/-- Multi-period convex-relaxed droop constraints over a time window $W$: active power frequency
droop equality, SOC-relaxed reactive power voltage droop inequality, and frequency regulation
bounds. -/
@[expose] def DroopSOCWindowConstraints {Bus : Type*} [DecidableEq Bus] (G : MicrogridNetwork Bus)
    (params : SystemParams Bus) (W : Finset ℕ) (X : DecisionTrajectory Bus) : Prop :=
  ∀ k ∈ W,
    (∀ i ∈ G.droopBuses,
      X.omega k = params.omegaStar i - params.kP * ((X.s i k).re - params.pStar i) ∧
      DroopSOCCondition (params.vStar i) params.kQ (params.qStar i) (X.s i k).im (X.v i k)) ∧
    params.omegaMin ≤ X.omega k ∧ X.omega k ≤ params.omegaMax

/-- Every trajectory satisfying the exact droop constraints and voltage nonnegativity on
$\mathcal{T}$ satisfies `DroopSOCWindowConstraints` on any subwindow $W \subseteq \mathcal{T}$. -/
theorem droopSOCWindowConstraints_of_droopConstraints {Bus : Type*} [DecidableEq Bus]
    {G : MicrogridNetwork Bus} {params : SystemParams Bus} {W : Finset ℕ}
    {X : DecisionTrajectory Bus} (hW : W ⊆ timeHorizon params.T)
    (hDroop : DroopConstraints G params X)
    (hVolt : VoltageConstraints G params X) :
    DroopSOCWindowConstraints G params W X := by
  rw [droopConstraints_iff] at hDroop
  intro k hk
  have hkT : k ∈ timeHorizon params.T := hW hk
  rcases hDroop k hkT with ⟨hBus, hMin, hMax⟩
  refine ⟨fun i hi => ?_, hMin, hMax⟩
  rcases hBus i hi with ⟨hFreq, hVoltEq⟩
  have hv0 : 0 ≤ X.v i k := (hVolt k hkT i (G.droop_sub hi)).1
  exact ⟨hFreq, lemma1_droopSOC_of_eq hv0 hVoltEq⟩

/-! ### Section III: Lemma 2 — Convex hull of the nonconvex ESS feasible region -/

/-- Nonconvex feasible set $\mathcal{P}_i^t \subseteq \mathbb{R} \times \mathbb{R}$ of ESS charge
and discharge powers $(P^{\mathrm{ch}}, P^{\mathrm{dis}})$ satisfying
$0 \le P^{\mathrm{dis}} \le \bar{P}^{\mathrm{dis}}_i$,
$0 \le P^{\mathrm{ch}} \le \bar{P}^{\mathrm{ch}}_i$, and the complementarity condition
$P^{\mathrm{ch}} P^{\mathrm{dis}} = 0$. -/
@[expose] def essFeasibleRegion (pChMax pDisMax : ℝ) : Set (ℝ × ℝ) :=
  {p | (0 ≤ p.2 ∧ p.2 ≤ pDisMax) ∧ (0 ≤ p.1 ∧ p.1 ≤ pChMax) ∧ p.1 * p.2 = 0}

/-- Membership in `essFeasibleRegion`. -/
@[simp, grind =]
theorem mem_essFeasibleRegion {pChMax pDisMax : ℝ} {p : ℝ × ℝ} :
    p ∈ essFeasibleRegion pChMax pDisMax ↔
      (0 ≤ p.2 ∧ p.2 ≤ pDisMax) ∧ (0 ≤ p.1 ∧ p.1 ≤ pChMax) ∧ p.1 * p.2 = 0 :=
  Iff.rfl

/-- Relaxed triangular ESS feasible region $\mathcal{P}_i^{t,\mathrm{conv}} \subseteq
\mathbb{R} \times \mathbb{R}$ defined by $P^{\mathrm{ch}} \ge 0$, $P^{\mathrm{dis}} \ge 0$, and
$P^{\mathrm{ch}} / \bar{P}^{\mathrm{ch}}_i + P^{\mathrm{dis}} / \bar{P}^{\mathrm{dis}}_i \le 1$. -/
@[expose] def essRelaxedRegion (pChMax pDisMax : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 / pChMax + p.2 / pDisMax ≤ 1}

/-- Membership in `essRelaxedRegion`. -/
@[simp, grind =]
theorem mem_essRelaxedRegion {pChMax pDisMax : ℝ} {p : ℝ × ℝ} :
    p ∈ essRelaxedRegion pChMax pDisMax ↔
      0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 / pChMax + p.2 / pDisMax ≤ 1 :=
  Iff.rfl

/-- The origin $(0, 0)$ belongs to the nonconvex ESS feasible region $\mathcal{P}_i^t$ whenever
$\bar{P}^{\mathrm{ch}}_i \ge 0$ and $\bar{P}^{\mathrm{dis}}_i \ge 0$. -/
theorem zero_mem_essFeasibleRegion {pChMax pDisMax : ℝ}
    (hCh : 0 ≤ pChMax) (hDis : 0 ≤ pDisMax) :
    (0, 0) ∈ essFeasibleRegion pChMax pDisMax := by
  simp [hCh, hDis]

/-- The maximum-discharge vertex $(0, \bar{P}^{\mathrm{dis}}_i)$ belongs to the nonconvex ESS
feasible region $\mathcal{P}_i^t$ whenever $\bar{P}^{\mathrm{ch}}_i \ge 0$ and
$\bar{P}^{\mathrm{dis}}_i \ge 0$. -/
theorem disMax_mem_essFeasibleRegion {pChMax pDisMax : ℝ}
    (hCh : 0 ≤ pChMax) (hDis : 0 ≤ pDisMax) :
    (0, pDisMax) ∈ essFeasibleRegion pChMax pDisMax := by
  simp [hCh, hDis]

/-- The maximum-charge vertex $(\bar{P}^{\mathrm{ch}}_i, 0)$ belongs to the nonconvex ESS feasible
region $\mathcal{P}_i^t$ whenever $\bar{P}^{\mathrm{ch}}_i \ge 0$ and
$\bar{P}^{\mathrm{dis}}_i \ge 0$. -/
theorem chMax_mem_essFeasibleRegion {pChMax pDisMax : ℝ}
    (hCh : 0 ≤ pChMax) (hDis : 0 ≤ pDisMax) :
    (pChMax, 0) ∈ essFeasibleRegion pChMax pDisMax := by
  simp [hCh, hDis]

/-- The relaxed ESS region $\mathcal{P}_i^{t,\mathrm{conv}}$ is a convex subset of
$\mathbb{R} \times \mathbb{R}$. -/
theorem convex_essRelaxedRegion {pChMax pDisMax : ℝ} :
    Convex ℝ (essRelaxedRegion pChMax pDisMax) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  rw [mem_essRelaxedRegion] at hp₁ hp₂ ⊢
  rcases hp₁ with ⟨h1x, h1y, h1s⟩
  rcases hp₂ with ⟨h2x, h2y, h2s⟩
  refine ⟨add_nonneg (mul_nonneg ha h1x) (mul_nonneg hb h2x),
    add_nonneg (mul_nonneg ha h1y) (mul_nonneg hb h2y), ?_⟩
  change (a * p₁.1 + b * p₂.1) / pChMax + (a * p₁.2 + b * p₂.2) / pDisMax ≤ 1
  have hlin :
      (a * p₁.1 + b * p₂.1) / pChMax + (a * p₁.2 + b * p₂.2) / pDisMax =
        a * (p₁.1 / pChMax + p₁.2 / pDisMax) + b * (p₂.1 / pChMax + p₂.2 / pDisMax) := by ring
  rw [hlin]
  nlinarith

/-- The nonconvex ESS feasible region $\mathcal{P}_i^t$ is contained in the relaxed triangle
$\mathcal{P}_i^{t,\mathrm{conv}}$. -/
theorem essFeasibleRegion_subset_essRelaxedRegion {pChMax pDisMax : ℝ}
    (hCh : 0 < pChMax) (hDis : 0 < pDisMax) :
    essFeasibleRegion pChMax pDisMax ⊆ essRelaxedRegion pChMax pDisMax := by
  intro p hp
  rw [mem_essFeasibleRegion] at hp
  rw [mem_essRelaxedRegion]
  rcases hp with ⟨⟨hy0, hyMax⟩, ⟨hx0, hxMax⟩, hmul⟩
  refine ⟨hx0, hy0, ?_⟩
  rcases mul_eq_zero.mp hmul with hx | hy
  · rw [hx, zero_div, zero_add]
    exact (div_le_one hDis).mpr hyMax
  · rw [hy, zero_div, add_zero]
    exact (div_le_one hCh).mpr hxMax

/-- The convex hull of $\mathcal{P}_i^t$ is contained in $\mathcal{P}_i^{t,\mathrm{conv}}$. -/
theorem convexHull_essFeasibleRegion_subset {pChMax pDisMax : ℝ}
    (hCh : 0 < pChMax) (hDis : 0 < pDisMax) :
    convexHull ℝ (essFeasibleRegion pChMax pDisMax) ⊆ essRelaxedRegion pChMax pDisMax :=
  convexHull_min (essFeasibleRegion_subset_essRelaxedRegion hCh hDis) convex_essRelaxedRegion

/-- Every point of $\mathcal{P}_i^{t,\mathrm{conv}}$ is a convex combination of the three vertices
$(0, 0)$, $(\bar{P}^{\mathrm{ch}}_i, 0)$, and $(0, \bar{P}^{\mathrm{dis}}_i)$ of
$\mathcal{P}_i^t$, so $\mathcal{P}_i^{t,\mathrm{conv}} \subseteq \mathrm{conv}(\mathcal{P}_i^t)$. -/
theorem essRelaxedRegion_subset_convexHull {pChMax pDisMax : ℝ}
    (hCh : 0 < pChMax) (hDis : 0 < pDisMax) :
    essRelaxedRegion pChMax pDisMax ⊆ convexHull ℝ (essFeasibleRegion pChMax pDisMax) := by
  intro p hp
  rw [mem_essRelaxedRegion] at hp
  rcases hp with ⟨hx0, hy0, hsum⟩
  have hConv : Convex ℝ (convexHull ℝ (essFeasibleRegion pChMax pDisMax)) :=
    convex_convexHull ℝ (essFeasibleRegion pChMax pDisMax)
  have h0 : (0, 0) ∈ convexHull ℝ (essFeasibleRegion pChMax pDisMax) :=
    subset_convexHull ℝ _ (zero_mem_essFeasibleRegion (le_of_lt hCh) (le_of_lt hDis))
  have h1 : (pChMax, 0) ∈ convexHull ℝ (essFeasibleRegion pChMax pDisMax) :=
    subset_convexHull ℝ _ (chMax_mem_essFeasibleRegion (le_of_lt hCh) (le_of_lt hDis))
  have h2 : (0, pDisMax) ∈ convexHull ℝ (essFeasibleRegion pChMax pDisMax) :=
    subset_convexHull ℝ _ (disMax_mem_essFeasibleRegion (le_of_lt hCh) (le_of_lt hDis))
  set a := p.1 / pChMax
  set b := p.2 / pDisMax
  have ha : 0 ≤ a := div_nonneg hx0 (le_of_lt hCh)
  have hb : 0 ≤ b := div_nonneg hy0 (le_of_lt hDis)
  by_cases hab0 : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    have hx : p.1 = 0 := by
      have : p.1 / pChMax * pChMax = 0 * pChMax := congrArg (· * pChMax) ha0
      rwa [div_mul_cancel₀ _ (ne_of_gt hCh), zero_mul] at this
    have hy : p.2 = 0 := by
      have : p.2 / pDisMax * pDisMax = 0 * pDisMax := congrArg (· * pDisMax) hb0
      rwa [div_mul_cancel₀ _ (ne_of_gt hDis), zero_mul] at this
    have hp0 : p = (0, 0) := Prod.ext hx hy
    rw [hp0]
    exact h0
  · have hab_pos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm hab0)
    have hq_mem :
        (a / (a + b)) • (pChMax, (0 : ℝ)) + (b / (a + b)) • ((0 : ℝ), pDisMax) ∈
          convexHull ℝ (essFeasibleRegion pChMax pDisMax) := by
      refine hConv h1 h2 (div_nonneg ha (le_of_lt hab_pos)) (div_nonneg hb (le_of_lt hab_pos)) ?_
      rw [← add_div, div_self (ne_of_gt hab_pos)]
    have hp_mem :
        (1 - (a + b)) • ((0 : ℝ), (0 : ℝ)) +
            (a + b) • ((a / (a + b)) • (pChMax, (0 : ℝ)) + (b / (a + b)) • ((0 : ℝ), pDisMax)) ∈
          convexHull ℝ (essFeasibleRegion pChMax pDisMax) :=
      hConv h0 hq_mem (by linarith) (le_of_lt hab_pos) (sub_add_cancel 1 (a + b))
    have hp_eq :
        (1 - (a + b)) • ((0 : ℝ), (0 : ℝ)) +
            (a + b) • ((a / (a + b)) • (pChMax, (0 : ℝ)) + (b / (a + b)) • ((0 : ℝ), pDisMax)) =
          p := by
      ext
      · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, add_zero, zero_add]
        rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hab_pos),
          div_mul_cancel₀ _ (ne_of_gt hCh)]
      · simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_zero, zero_add]
        rw [← mul_assoc, mul_div_cancel₀ _ (ne_of_gt hab_pos),
          div_mul_cancel₀ _ (ne_of_gt hDis)]
    rwa [hp_eq] at hp_mem

/-- Characterization of the convex hull of the nonconvex ESS feasible region: for strictly positive
charge and discharge power limits $\bar{P}^{\mathrm{ch}}_i > 0$ and $\bar{P}^{\mathrm{dis}}_i > 0$,
$\mathrm{conv}(\mathcal{P}_i^t) = \mathcal{P}_i^{t,\mathrm{conv}}$. -/
theorem convexHull_essFeasibleRegion_eq {pChMax pDisMax : ℝ}
    (hCh : 0 < pChMax) (hDis : 0 < pDisMax) :
    convexHull ℝ (essFeasibleRegion pChMax pDisMax) = essRelaxedRegion pChMax pDisMax :=
  Set.Subset.antisymm (convexHull_essFeasibleRegion_subset hCh hDis)
    (essRelaxedRegion_subset_convexHull hCh hDis)

/-- Minimality of the relaxed ESS triangle $\mathcal{P}_i^{t,\mathrm{conv}}$: any convex set
$S \subseteq \mathbb{R} \times \mathbb{R}$ containing the nonconvex ESS feasible region
$\mathcal{P}_i^t$ must contain $\mathcal{P}_i^{t,\mathrm{conv}}$. -/
theorem essRelaxedRegion_minimal_convex_superset {pChMax pDisMax : ℝ}
    (hCh : 0 < pChMax) (hDis : 0 < pDisMax) {S : Set (ℝ × ℝ)}
    (hConv : Convex ℝ S) (hSub : essFeasibleRegion pChMax pDisMax ⊆ S) :
    essRelaxedRegion pChMax pDisMax ⊆ S := by
  rw [← convexHull_essFeasibleRegion_eq hCh hDis]
  exact convexHull_min hSub hConv

/-- The midpoint $(\bar{P}^{\mathrm{ch}}_i / 2, \bar{P}^{\mathrm{dis}}_i / 2)$ of the hypotenuse of
$\mathcal{P}_i^{t,\mathrm{conv}}$ lies in the convex hull relaxation
$\mathcal{P}_i^{t,\mathrm{conv}}$ but violates the exact complementarity constraint
$P^{\mathrm{ch}} P^{\mathrm{dis}} = 0$ and therefore does not belong to $\mathcal{P}_i^t$. -/
theorem exists_cc_violating_in_essRelaxedRegion {pChMax pDisMax : ℝ}
    (hCh : 0 < pChMax) (hDis : 0 < pDisMax) :
    (pChMax / 2, pDisMax / 2) ∈ essRelaxedRegion pChMax pDisMax ∧
      (pChMax / 2, pDisMax / 2) ∉ essFeasibleRegion pChMax pDisMax ∧
      0 < (pChMax / 2) * (pDisMax / 2) := by
  have hpos : 0 < (pChMax / 2) * (pDisMax / 2) :=
    mul_pos (half_pos hCh) (half_pos hDis)
  refine ⟨?_, ?_, hpos⟩
  · rw [mem_essRelaxedRegion]
    refine ⟨le_of_lt (half_pos hCh), le_of_lt (half_pos hDis), ?_⟩
    have h1 : pChMax / 2 / pChMax = 1 / 2 := by
      rw [div_right_comm, div_self (ne_of_gt hCh)]
    have h2 : pDisMax / 2 / pDisMax = 1 / 2 := by
      rw [div_right_comm, div_self (ne_of_gt hDis)]
    linarith
  · rw [mem_essFeasibleRegion]
    intro hmem
    linarith [hmem.2.2]

/-- Multi-period convex-relaxed ESS charge/discharge constraints over a time window $W$:
$(P^{\mathrm{ch}}_{i,t}, P^{\mathrm{dis}}_{i,t}) \in
\mathcal{P}_i^{t,\mathrm{conv}}(\bar{P}^{\mathrm{ch}}_i, \bar{P}^{\mathrm{dis}}_i)$ for all
$t \in W$ and $i \in \mathcal{N}^{\mathrm{ESS}}$. -/
@[expose] def ESSRelaxedWindowConstraints {Bus : Type*} [DecidableEq Bus]
    (G : MicrogridNetwork Bus) (params : SystemParams Bus) (W : Finset ℕ)
    (X : DecisionTrajectory Bus) : Prop :=
  ∀ t ∈ W, ∀ i ∈ G.essBuses,
    (X.pCh i t, X.pDis i t) ∈ essRelaxedRegion (params.pChMax i) (params.pDisMax i)

/-- Every trajectory satisfying the exact ESS complementarity constraints on $\mathcal{T}$ also
satisfies the convex-relaxed ESS constraints `ESSRelaxedWindowConstraints` on any subwindow
$W \subseteq \mathcal{T}$. -/
theorem essRelaxedWindowConstraints_of_complementarity {Bus : Type*} [DecidableEq Bus]
    {G : MicrogridNetwork Bus} {params : SystemParams Bus} {W : Finset ℕ}
    {X : DecisionTrajectory Bus} (hW : W ⊆ timeHorizon params.T)
    (hCh : ∀ i ∈ G.essBuses, 0 < params.pChMax i)
    (hDis : ∀ i ∈ G.essBuses, 0 < params.pDisMax i)
    (hComp : ESSComplementarityConstraints G params X) :
    ESSRelaxedWindowConstraints G params W X := by
  intro t ht i hi
  exact essFeasibleRegion_subset_essRelaxedRegion (hCh i hi) (hDis i hi) (hComp t (hW ht) i hi)

/-! ### Section III: Post-hoc ESS complementarity recovery and SoC underestimate -/

/-- Post-hoc recovered charging power $\hat{P}^{\mathrm{ch}} \triangleq
[P^{\mathrm{ch}} - P^{\mathrm{dis}}]^+ = \max(P^{\mathrm{ch}} - P^{\mathrm{dis}}, 0)$. -/
@[expose] def recoveredPCh (pCh pDis : ℝ) : ℝ := max (pCh - pDis) 0

/-- Post-hoc recovered discharging power $\hat{P}^{\mathrm{dis}} \triangleq
[P^{\mathrm{dis}} - P^{\mathrm{ch}}]^+ = \max(P^{\mathrm{dis}} - P^{\mathrm{ch}}, 0)$. -/
@[expose] def recoveredPDis (pCh pDis : ℝ) : ℝ := max (pDis - pCh) 0

/-- Unfolding lemma for `recoveredPCh`. -/
theorem recoveredPCh_def (pCh pDis : ℝ) :
    recoveredPCh pCh pDis = max (pCh - pDis) 0 := rfl

/-- Unfolding lemma for `recoveredPDis`. -/
theorem recoveredPDis_def (pCh pDis : ℝ) :
    recoveredPDis pCh pDis = max (pDis - pCh) 0 := rfl

/-- The post-hoc recovered charge/discharge pair yields the exact same net ESS injection:
$\hat{P}^{\mathrm{dis}} - \hat{P}^{\mathrm{ch}} = P^{\mathrm{dis}} - P^{\mathrm{ch}}$. -/
theorem recoveredPDis_sub_recoveredPCh (pCh pDis : ℝ) :
    recoveredPDis pCh pDis - recoveredPCh pCh pDis = pDis - pCh := by
  rw [recoveredPDis_def, recoveredPCh_def]
  rcases le_total pCh pDis with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), sub_zero]
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring

/-- The post-hoc recovered discharge power never exceeds the relaxed discharge power whenever both
$P^{\mathrm{ch}} \ge 0$ and $P^{\mathrm{dis}} \ge 0$. -/
theorem recoveredPDis_le {pCh pDis : ℝ} (hCh : 0 ≤ pCh) (hDis : 0 ≤ pDis) :
    recoveredPDis pCh pDis ≤ pDis := by
  rw [recoveredPDis_def]
  exact max_le (by linarith) hDis

/-- If $(P^{\mathrm{ch}}, P^{\mathrm{dis}}) \in \mathcal{P}_i^{t,\mathrm{conv}}$, then the
post-hoc recovered pair $(\hat{P}^{\mathrm{ch}}, \hat{P}^{\mathrm{dis}})$ satisfies all exact ESS
power bounds and the complementarity constraint, i.e.,
$(\hat{P}^{\mathrm{ch}}, \hat{P}^{\mathrm{dis}}) \in \mathcal{P}_i^t$. -/
theorem recovered_mem_essFeasibleRegion {pChMax pDisMax pCh pDis : ℝ}
    (hCh : 0 < pChMax) (hDis : 0 < pDisMax)
    (hMem : (pCh, pDis) ∈ essRelaxedRegion pChMax pDisMax) :
    (recoveredPCh pCh pDis, recoveredPDis pCh pDis) ∈ essFeasibleRegion pChMax pDisMax := by
  rw [mem_essRelaxedRegion] at hMem
  rcases hMem with ⟨hpCh, hpDis, hsum⟩
  have hpCh_le : pCh ≤ pChMax := by
    have h1 : pCh / pChMax ≤ 1 := by
      have : 0 ≤ pDis / pDisMax := div_nonneg hpDis (le_of_lt hDis)
      linarith
    exact (div_le_one hCh).mp h1
  have hpDis_le : pDis ≤ pDisMax := by
    have h1 : pDis / pDisMax ≤ 1 := by
      have : 0 ≤ pCh / pChMax := div_nonneg hpCh (le_of_lt hCh)
      linarith
    exact (div_le_one hDis).mp h1
  rw [mem_essFeasibleRegion, recoveredPCh_def, recoveredPDis_def]
  refine ⟨⟨le_max_right _ _, max_le (by linarith) (le_of_lt hDis)⟩,
    ⟨le_max_right _ _, max_le (by linarith) (le_of_lt hCh)⟩, ?_⟩
  rcases le_total pCh pDis with h | h
  · rw [max_eq_right (sub_nonpos.mpr h), zero_mul]
  · rw [max_eq_right (sub_nonpos.mpr h), mul_zero]

/-- Post-hoc complementarity recovery SoC underestimate bound: starting from the same initial SoC
$\mathcal{S}_0 = \hat{\mathcal{S}}_0$, under nonnegative charge/discharge schedules with
efficiencies $\eta^{\mathrm{ch}}, \eta^{\mathrm{dis}} \in (0, 1]$ and $\Delta t \ge 0$, the
relaxed SoC trajectory underestimates the recovered complementary SoC trajectory at every step
$t \in \mathbb{N}$: $\mathcal{S}_t \le \hat{\mathcal{S}}_t$. -/
theorem ess_posthoc_soc_underestimate {S S_hat pCh pDis : ℕ → ℝ} {etaCh etaDis deltaT : ℝ}
    (hEtaCh : 0 < etaCh ∧ etaCh ≤ 1) (hEtaDis : 0 < etaDis ∧ etaDis ≤ 1)
    (hDt : 0 ≤ deltaT) (hNonneg : ∀ k, 0 ≤ pCh k ∧ 0 ≤ pDis k)
    (hInit : S 0 = S_hat 0)
    (hStep : ∀ k, S (k + 1) = S k + etaCh * pCh (k + 1) * deltaT -
      (1 / etaDis) * pDis (k + 1) * deltaT)
    (hStepHat : ∀ k, S_hat (k + 1) =
      S_hat k + etaCh * recoveredPCh (pCh (k + 1)) (pDis (k + 1)) * deltaT -
        (1 / etaDis) * recoveredPDis (pCh (k + 1)) (pDis (k + 1)) * deltaT) :
    ∀ t : ℕ, S t ≤ S_hat t := by
  have heta_le : etaCh ≤ 1 / etaDis := by
    have h1 : 1 ≤ 1 / etaDis := (one_le_div hEtaDis.1).mpr hEtaDis.2
    linarith [hEtaCh.2]
  intro t
  induction t with
  | zero => exact hInit.le
  | succ k ih =>
    rw [hStep k, hStepHat k]
    have hnet :
        recoveredPCh (pCh (k + 1)) (pDis (k + 1)) - recoveredPDis (pCh (k + 1)) (pDis (k + 1)) =
          pCh (k + 1) - pDis (k + 1) := by
      linarith [recoveredPDis_sub_recoveredPCh (pCh (k + 1)) (pDis (k + 1))]
    have hdis_le : recoveredPDis (pCh (k + 1)) (pDis (k + 1)) ≤ pDis (k + 1) :=
      recoveredPDis_le (hNonneg (k + 1)).1 (hNonneg (k + 1)).2
    have hdiff :
        (etaCh * recoveredPCh (pCh (k + 1)) (pDis (k + 1)) * deltaT -
            (1 / etaDis) * recoveredPDis (pCh (k + 1)) (pDis (k + 1)) * deltaT) -
          (etaCh * pCh (k + 1) * deltaT - (1 / etaDis) * pDis (k + 1) * deltaT) =
        deltaT * ((1 / etaDis - etaCh) *
          (pDis (k + 1) - recoveredPDis (pCh (k + 1)) (pDis (k + 1)))) := by
      have hsub :
          recoveredPCh (pCh (k + 1)) (pDis (k + 1)) - pCh (k + 1) =
            recoveredPDis (pCh (k + 1)) (pDis (k + 1)) - pDis (k + 1) := by
        linarith
      calc
        (etaCh * recoveredPCh (pCh (k + 1)) (pDis (k + 1)) * deltaT -
              (1 / etaDis) * recoveredPDis (pCh (k + 1)) (pDis (k + 1)) * deltaT) -
            (etaCh * pCh (k + 1) * deltaT - (1 / etaDis) * pDis (k + 1) * deltaT)
          = deltaT * (etaCh * (recoveredPCh (pCh (k + 1)) (pDis (k + 1)) - pCh (k + 1)) +
              (1 / etaDis) * (pDis (k + 1) - recoveredPDis (pCh (k + 1)) (pDis (k + 1)))) := by
            ring
        _ = deltaT * (etaCh * (recoveredPDis (pCh (k + 1)) (pDis (k + 1)) - pDis (k + 1)) +
              (1 / etaDis) * (pDis (k + 1) - recoveredPDis (pCh (k + 1)) (pDis (k + 1)))) := by
            rw [hsub]
        _ = deltaT * ((1 / etaDis - etaCh) *
              (pDis (k + 1) - recoveredPDis (pCh (k + 1)) (pDis (k + 1)))) := by ring
    have hnonneg :
        0 ≤ deltaT * ((1 / etaDis - etaCh) *
          (pDis (k + 1) - recoveredPDis (pCh (k + 1)) (pDis (k + 1)))) :=
      mul_nonneg hDt (mul_nonneg (sub_nonneg.mpr heta_le) (sub_nonneg.mpr hdis_le))
    linarith

/-! ### Section III: Receding-horizon MPC subproblem and convexity -/

variable {Bus : Type*} [DecidableEq Bus]

/-- Receding-horizon MPC look-ahead window $\{t, \dots, t + H - 1\} = \mathrm{Ico}(t, t + H)$
containing $H$ discrete time steps starting at step $t$. -/
@[expose] def mpcHorizon (t H : ℕ) : Finset ℕ := Finset.Ico t (t + H)

/-- Unfolding lemma for `mpcHorizon`. -/
theorem mpcHorizon_def (t H : ℕ) : mpcHorizon t H = Finset.Ico t (t + H) := rfl

/-- Membership in the MPC look-ahead horizon `mpcHorizon t H`. -/
@[simp, grind =]
theorem mem_mpcHorizon {t H k : ℕ} : k ∈ mpcHorizon t H ↔ t ≤ k ∧ k < t + H := Finset.mem_Ico

/-- The MPC look-ahead horizon $\{t, \dots, t + H - 1\}$ has cardinality $H$. -/
@[simp]
theorem card_mpcHorizon (t H : ℕ) : (mpcHorizon t H).card = H := by
  simp [mpcHorizon]

/-- When $1 \le H$, the starting time step $t$ belongs to `mpcHorizon t H`. -/
theorem left_mem_mpcHorizon {t H : ℕ} (hH : 1 ≤ H) : t ∈ mpcHorizon t H :=
  mem_mpcHorizon.mpr ⟨le_rfl, by omega⟩

/-- When $1 \le H$, the terminal time step $t + H - 1$ belongs to `mpcHorizon t H`. -/
theorem right_mem_mpcHorizon {t H : ℕ} (hH : 1 ≤ H) : t + H - 1 ∈ mpcHorizon t H :=
  mem_mpcHorizon.mpr ⟨by omega, by omega⟩

/-- When $1 \le H$, the MPC look-ahead horizon `mpcHorizon t H` is nonempty. -/
theorem mpcHorizon_nonempty {t H : ℕ} (hH : 1 ≤ H) : (mpcHorizon t H).Nonempty :=
  ⟨t, left_mem_mpcHorizon hH⟩

/-- When $t = 1$ and $H = T$, the MPC look-ahead window $\{1, \dots, T\}$ coincides with the full
planning horizon `timeHorizon T`. -/
theorem mpcHorizon_one_eq_timeHorizon (T : ℕ) : mpcHorizon 1 T = timeHorizon T := by
  ext k
  simp only [mem_mpcHorizon, mem_timeHorizon]
  omega

/-- Subhorizon MPC objective function
$J_t^H(X) = \sum_{k \in \{t, \dots, t +
  H - 1\}} \mathrm{stepObjective}(G, \mathrm{params}, X, k)$. -/
@[expose] def mpcObjective (G : MicrogridNetwork Bus) (params : SystemParams Bus) (t H : ℕ)
    (X : DecisionTrajectory Bus) : ℝ :=
  ∑ k ∈ mpcHorizon t H, stepObjective G params X k

/-- Unfolding lemma for `mpcObjective`. -/
theorem mpcObjective_def (G : MicrogridNetwork Bus) (params : SystemParams Bus) (t H : ℕ)
    (X : DecisionTrajectory Bus) :
    mpcObjective G params t H X = ∑ k ∈ mpcHorizon t H, stepObjective G params X k := rfl

/-- When $t = 1$ and $H = T$, the MPC subhorizon objective coincides with the full-horizon
objective $J_{\mathcal{T}}$. -/
theorem mpcObjective_one_eq_objective (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (X : DecisionTrajectory Bus) :
    mpcObjective G params 1 params.T X = objective G params X := by
  rw [mpcObjective_def, objective_def, mpcHorizon_one_eq_timeHorizon]

/-- Concavity of the MPC subhorizon objective under `ValidSystemParams` on any window
`mpcHorizon t H ⊆ timeHorizon params.T`. -/
theorem mpcObjective_combo_ge {G : MicrogridNetwork Bus} {params : SystemParams Bus}
    (hVal : ValidSystemParams G params) {t H : ℕ} (hSub : mpcHorizon t H ⊆ timeHorizon params.T)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (X Y : DecisionTrajectory Bus) :
    a * mpcObjective G params t H X + b * mpcObjective G params t H Y ≤
      mpcObjective G params t H (comboTrajectory a b X Y) := by
  simp only [mpcObjective_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun k hk => stepObjective_combo_ge hVal ha hb hab X Y (hSub hk))

/-- Complex DistFlow nodal power balance over an MPC look-ahead window $W$. -/
@[expose] def MPCDistFlowComplexBalance (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (W : Finset ℕ) (X : DecisionTrajectory Bus) : Prop :=
  ∀ k ∈ W, ∀ j ∈ G.buses,
    X.s j k =
      (∑ m ∈ G.outNeighbors j, X.SLine (j, m) k) -
        ∑ i ∈ G.inNeighbors j, (X.SLine (i, j) k - params.z (i, j) * (X.lLine (i, j) k : ℂ))

/-- Linear DistFlow branch voltage drop equation over an MPC look-ahead window $W$. -/
@[expose] def MPCDistFlowVoltageDrop (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (W : Finset ℕ) (X : DecisionTrajectory Bus) : Prop :=
  ∀ k ∈ W, ∀ e ∈ G.lines,
    X.v e.2 k =
      X.v e.1 k - 2 * (starRingEnd ℂ (params.z e) * X.SLine e k).re +
        Complex.normSq (params.z e) * X.lLine e k

/-- Conjunction of the linear DistFlow complex nodal balance and branch voltage drop equations
over an MPC look-ahead window $W$. -/
@[expose] def MPCLinearDistFlowConstraints (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (W : Finset ℕ) (X : DecisionTrajectory Bus) : Prop :=
  MPCDistFlowComplexBalance G params W X ∧ MPCDistFlowVoltageDrop G params W X

/-- Nodal squared voltage magnitude limits over an MPC look-ahead window $W$. -/
@[expose] def MPCVoltageConstraints (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (W : Finset ℕ) (X : DecisionTrajectory Bus) : Prop :=
  ∀ k ∈ W, ∀ i ∈ G.buses, 0 ≤ X.v i k ∧ params.vMin ≤ X.v i k ∧ X.v i k ≤ params.vMax

/-- Branch squared current magnitude limits over an MPC look-ahead window $W$. -/
@[expose] def MPCCurrentConstraints (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (W : Finset ℕ) (X : DecisionTrajectory Bus) : Prop :=
  ∀ k ∈ W, ∀ e ∈ G.lines, 0 ≤ X.lLine e k ∧ X.lLine e k ≤ params.lMax e

/-- Microturbine active power generation bounds over an MPC look-ahead window $W$. -/
@[expose] def MPCMTPowerBounds (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (W : Finset ℕ) (X : DecisionTrajectory Bus) : Prop :=
  ∀ k ∈ W, ∀ i ∈ G.mtBuses, params.pMTMin i ≤ (X.s i k).re ∧ (X.s i k).re ≤ params.pMTMax i

/-- Inter-step microturbine active power handoff fixing $\Re(s_{i,t-1})$ to `XPrev` when
$t \ne 1$. -/
@[expose] def MTRampHandoff (G : MicrogridNetwork Bus) (t : ℕ)
    (XPrev X : DecisionTrajectory Bus) : Prop :=
  t ≠ 1 → ∀ i ∈ G.mtBuses, (X.s i (t - 1)).re = (XPrev.s i (t - 1)).re

/-- Microturbine active power ramp constraints and inter-step handoff over an MPC look-ahead
window $W$ starting at step $t$. -/
@[expose] def MPCMTRampConstraints (G : MicrogridNetwork Bus) (params : SystemParams Bus) (t : ℕ)
    (W : Finset ℕ) (XPrev X : DecisionTrajectory Bus) : Prop :=
  MTRampHandoff G t XPrev X ∧
    (∀ i ∈ G.mtBuses, ∀ k ∈ W, k ≠ 1 →
      params.pMTRampDown ≤ (X.s i k).re - (X.s i (k - 1)).re ∧
        (X.s i k).re - (X.s i (k - 1)).re ≤ params.pMTRampUp) ∧
    (∀ i ∈ G.mtBuses, 1 ∈ W → (X.s i 1).re ≤ params.pMTRampUp)

/-- Inter-step microturbine fuel state handoff: at $t = 1$, $\zeta_{i,0} = E_i$; for $t \ne 1$,
$\zeta_{i,t-1}$ is fixed to the previous step's solution `XPrev.fuel i (t - 1)`. -/
@[expose] def MTFuelHandoff (G : MicrogridNetwork Bus) (params : SystemParams Bus) (t : ℕ)
    (XPrev X : DecisionTrajectory Bus) : Prop :=
  if t = 1 then
    ∀ i ∈ G.mtBuses, X.fuel i 0 = params.initFuel i
  else
    ∀ i ∈ G.mtBuses, X.fuel i (t - 1) = XPrev.fuel i (t - 1)

/-- At initial time step $t = 1$, `MTFuelHandoff` reduces to $\zeta_{i,0} = E_i$. -/
@[simp]
theorem mtFuelHandoff_one (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (XPrev X : DecisionTrajectory Bus) :
    MTFuelHandoff G params 1 XPrev X ↔ ∀ i ∈ G.mtBuses, X.fuel i 0 = params.initFuel i := by
  simp [MTFuelHandoff]

/-- For $t \ne 1$, `MTFuelHandoff` fixes $\zeta_{i,t-1} = \zeta^{\mathrm{prev}}_{i,t-1}$. -/
theorem mtFuelHandoff_of_ne_one (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    {t : ℕ} (ht : t ≠ 1) (XPrev X : DecisionTrajectory Bus) :
    MTFuelHandoff G params t XPrev X ↔
      ∀ i ∈ G.mtBuses, X.fuel i (t - 1) = XPrev.fuel i (t - 1) := by
  simp [MTFuelHandoff, ht]

/-- Microturbine fuel handoff, recursive evolution
$\zeta_{i,k} = \zeta_{i,k-1} - \tau_i \Re(s_{i,k})$ for $k \in \{t, \dots, t + H - 1\}$, and
terminal nonnegativity $\zeta_{i, t + H - 1} \ge 0$ when $1 \le H$. -/
@[expose] def MPCMTFuelConstraints (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (t H : ℕ) (XPrev X : DecisionTrajectory Bus) : Prop :=
  MTFuelHandoff G params t XPrev X ∧
    (∀ i ∈ G.mtBuses, ∀ k ∈ mpcHorizon t H,
      X.fuel i k = X.fuel i (k - 1) - params.tau i * (X.s i k).re) ∧
    (1 ≤ H → ∀ i ∈ G.mtBuses, 0 ≤ X.fuel i (t + H - 1))

/-- ESS net real power injection equation $\Re(s_{i,k}) = P^{\mathrm{dis}}_{i,k} -
P^{\mathrm{ch}}_{i,k}$ over an MPC look-ahead window $W$. -/
@[expose] def MPCESSNetInjectionConstraint (G : MicrogridNetwork Bus)
    (W : Finset ℕ) (X : DecisionTrajectory Bus) : Prop :=
  ∀ k ∈ W, ∀ i ∈ G.essBuses, (X.s i k).re = X.pDis i k - X.pCh i k

/-- Inter-step ESS state-of-charge handoff: at $t = 1$,
$\mathcal{S}_{i,0} = \mathcal{S}^{\mathrm{init}}_i$;
for $t \ne 1$, $\mathcal{S}_{i,t-1}$ is fixed to `XPrev.soc i (t - 1)`. -/
@[expose] def ESSSoCHandoff (G : MicrogridNetwork Bus) (params : SystemParams Bus) (t : ℕ)
    (XPrev X : DecisionTrajectory Bus) : Prop :=
  if t = 1 then
    ∀ i ∈ G.essBuses, X.soc i 0 = params.socInit i
  else
    ∀ i ∈ G.essBuses, X.soc i (t - 1) = XPrev.soc i (t - 1)

/-- At initial time step $t = 1$, `ESSSoCHandoff` reduces to
$\mathcal{S}_{i,0} = \mathcal{S}^{\mathrm{init}}_i$. -/
@[simp]
theorem essSoCHandoff_one (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (XPrev X : DecisionTrajectory Bus) :
    ESSSoCHandoff G params 1 XPrev X ↔ ∀ i ∈ G.essBuses, X.soc i 0 = params.socInit i := by
  simp [ESSSoCHandoff]

/-- For $t \ne 1$, `ESSSoCHandoff` fixes
$\mathcal{S}_{i,t-1} = \mathcal{S}^{\mathrm{prev}}_{i,t-1}$. -/
theorem essSoCHandoff_of_ne_one (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    {t : ℕ} (ht : t ≠ 1) (XPrev X : DecisionTrajectory Bus) :
    ESSSoCHandoff G params t XPrev X ↔
      ∀ i ∈ G.essBuses, X.soc i (t - 1) = XPrev.soc i (t - 1) := by
  simp [ESSSoCHandoff, ht]

/-- ESS state-of-charge handoff, recursive evolution
$\mathcal{S}_{i,k} = \mathcal{S}_{i,k-1} + \eta^{\mathrm{ch}}_i P^{\mathrm{ch}}_{i,k} \Delta t -
\frac{1}{\eta^{\mathrm{dis}}_i} P^{\mathrm{dis}}_{i,k} \Delta t$, and capacity bounds over
$\{t, \dots, t + H - 1\}$. -/
@[expose] def MPCESSSoCConstraints (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (t H : ℕ) (XPrev X : DecisionTrajectory Bus) : Prop :=
  ESSSoCHandoff G params t XPrev X ∧
    (∀ i ∈ G.essBuses, ∀ k ∈ mpcHorizon t H,
      X.soc i k =
        X.soc i (k - 1) + params.etaCh i * X.pCh i k * params.deltaT -
          (1 / params.etaDis i) * X.pDis i k * params.deltaT) ∧
    (∀ i ∈ G.essBuses, ∀ k ∈ mpcHorizon t H,
      params.socMin i ≤ X.soc i k ∧ X.soc i k ≤ params.socMax i)

/-- RES curtailment ratio bounds and forecast injection relation over an MPC look-ahead window
$W$. -/
@[expose] def MPCRESConstraints (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (W : Finset ℕ) (X : DecisionTrajectory Bus) : Prop :=
  ∀ k ∈ W, ∀ i ∈ G.resBuses,
    (0 ≤ X.kappa i k ∧ X.kappa i k ≤ 1) ∧
    (X.s i k).re = (1 - X.kappa i k) * params.pRESForecast i k

/-- Inverter reactive power capacity bounds over an MPC look-ahead window $W$. -/
@[expose] def MPCReactivePowerConstraints (G : MicrogridNetwork Bus) (params : SystemParams Bus)
    (W : Finset ℕ) (X : DecisionTrajectory Bus) : Prop :=
  ∀ k ∈ W, ∀ i ∈ G.inverterBuses, |(X.s i k).im| ≤ params.qMax i

/-- Inter-step load pickup ratio handoff fixing $\rho_{i,t-1}$ to `XPrev` when $t \ne 1$. -/
@[expose] def LoadHandoff (G : MicrogridNetwork Bus) (t : ℕ)
    (XPrev X : DecisionTrajectory Bus) : Prop :=
  t ≠ 1 → ∀ i ∈ G.loadBuses, X.rho i (t - 1) = XPrev.rho i (t - 1)

/-- Load pickup ratio bounds, constant power factor equations, almost-monotonicity, and
inter-step handoff over an MPC look-ahead window $W$ starting at step $t$. -/
@[expose] def MPCLoadConstraints (G : MicrogridNetwork Bus) (params : SystemParams Bus) (t : ℕ)
    (W : Finset ℕ) (XPrev X : DecisionTrajectory Bus) : Prop :=
  LoadHandoff G t XPrev X ∧
    (∀ k ∈ W, ∀ i ∈ G.loadBuses,
      (0 ≤ X.rho i k ∧ X.rho i k ≤ 1) ∧
      (X.s i k).re = -(X.rho i k * params.pLoadForecast i k) ∧
      (X.s i k).im = -(X.rho i k * params.qLoadForecast i k)) ∧
    (∀ i ∈ G.loadBuses, ∀ k ∈ W, k ≠ 1 → -params.epsilon ≤ X.rho i k - X.rho i (k - 1))

/-- Complete feasibility predicate for the convex-relaxed Model Predictive Control (MPC) look-ahead
subproblem over horizon $\{t, \dots, t + H - 1\}$ given prior trajectory `XPrev`
($\mathcal{X}_{t-1}$). -/
structure IsFeasibleMPCSubproblem (G : MicrogridNetwork Bus)
    (params : SystemParams Bus) (t H : ℕ)
    (XPrev X : DecisionTrajectory Bus) : Prop where
  /-- Linear DistFlow complex balance and voltage drop equations hold on `mpcHorizon t H`. -/
  linearDistFlow : MPCLinearDistFlowConstraints G params (mpcHorizon t H) X
  /-- SOCP-relaxed DistFlow branch apparent power constraints hold on `mpcHorizon t H`. -/
  socpDistFlow : SOCPDistFlowWindowConstraints G (mpcHorizon t H) X
  /-- Nodal squared voltage magnitude limits hold on `mpcHorizon t H`. -/
  voltage : MPCVoltageConstraints G params (mpcHorizon t H) X
  /-- Branch squared current magnitude limits hold on `mpcHorizon t H`. -/
  current : MPCCurrentConstraints G params (mpcHorizon t H) X
  /-- Microturbine active power output bounds hold on `mpcHorizon t H`. -/
  mtPower : MPCMTPowerBounds G params (mpcHorizon t H) X
  /-- Microturbine ramp-rate constraints and handoff hold on `mpcHorizon t H`. -/
  mtRamp : MPCMTRampConstraints G params t (mpcHorizon t H) XPrev X
  /-- Microturbine fuel handoff, recursive evolution, and terminal nonnegativity hold on
  `mpcHorizon t H`. -/
  mtFuel : MPCMTFuelConstraints G params t H XPrev X
  /-- ESS net active power injection identity holds on `mpcHorizon t H`. -/
  essInj : MPCESSNetInjectionConstraint G (mpcHorizon t H) X
  /-- ESS state-of-charge handoff, recursive evolution, and bounds hold on `mpcHorizon t H`. -/
  essSoC : MPCESSSoCConstraints G params t H XPrev X
  /-- Convex-hull-relaxed ESS charge/discharge triangle constraints hold on `mpcHorizon t H`. -/
  essRelaxed : ESSRelaxedWindowConstraints G params (mpcHorizon t H) X
  /-- RES curtailment bounds and forecast injection relation hold on `mpcHorizon t H`. -/
  res : MPCRESConstraints G params (mpcHorizon t H) X
  /-- Inverter reactive power capacity bounds hold on `mpcHorizon t H`. -/
  reactive : MPCReactivePowerConstraints G params (mpcHorizon t H) X
  /-- SOC-relaxed droop control and frequency regulation constraints hold on `mpcHorizon t H`. -/
  droopSOC : DroopSOCWindowConstraints G params (mpcHorizon t H) X
  /-- Load pickup bounds, constant power factor, almost-monotonicity, and handoff hold on
  `mpcHorizon t H`. -/
  load : MPCLoadConstraints G params t (mpcHorizon t H) XPrev X

/-- A trajectory $X^*$ is an optimal solution to the look-ahead MPC subproblem at step $t$ with
window length $H$ if it is feasible for `IsFeasibleMPCSubproblem` and maximizes `mpcObjective`
among all feasible look-ahead trajectories. -/
@[expose] def IsOptimalMPCSubproblem (G : MicrogridNetwork Bus)
    (params : SystemParams Bus) (t H : ℕ)
    (XPrev XStar : DecisionTrajectory Bus) : Prop :=
  IsFeasibleMPCSubproblem G params t H XPrev XStar ∧
    ∀ X : DecisionTrajectory Bus,
      IsFeasibleMPCSubproblem G params t H XPrev X →
        mpcObjective G params t H X ≤ mpcObjective G params t H XStar

/-- Unfolding equivalence for `IsOptimalMPCSubproblem`. -/
@[simp, grind =]
theorem isOptimalMPCSubproblem_iff (G : MicrogridNetwork Bus)
    (params : SystemParams Bus) (t H : ℕ)
    (XPrev XStar : DecisionTrajectory Bus) :
    IsOptimalMPCSubproblem G params t H XPrev XStar ↔
      IsFeasibleMPCSubproblem G params t H XPrev XStar ∧
        ∀ X : DecisionTrajectory Bus,
          IsFeasibleMPCSubproblem G params t H XPrev X →
            mpcObjective G params t H X ≤ mpcObjective G params t H XStar :=
  Iff.rfl

/-! ### Relaxation soundness and convexity of the MPC feasible set -/

/-- Any exact full-horizon feasible trajectory of `IsFeasibleLoadRestoration` with positive ESS
power limits is feasible for the convex-relaxed MPC subproblem on any subwindow
`mpcHorizon t H ⊆ timeHorizon params.T` (with `XPrev = X` and nonnegative subwindow terminal
fuel). -/
theorem isFeasibleMPCSubproblem_of_loadRestoration
    {G : MicrogridNetwork Bus} {params : SystemParams Bus}
    {t H : ℕ} {X : DecisionTrajectory Bus}
    (hSub : mpcHorizon t H ⊆ timeHorizon params.T)
    (hCh : ∀ i ∈ G.essBuses, 0 < params.pChMax i)
    (hDis : ∀ i ∈ G.essBuses, 0 < params.pDisMax i)
    (hFuelTerm : 1 ≤ H → ∀ i ∈ G.mtBuses, 0 ≤ X.fuel i (t + H - 1))
    (hFeas : IsFeasibleLoadRestoration G params X) :
    IsFeasibleMPCSubproblem G params t H X X := by
  refine
    { linearDistFlow :=
        ⟨fun k hk j hj => hFeas.distFlow.1 k (hSub hk) j hj,
          fun k hk e he => hFeas.distFlow.2.1 k (hSub hk) e he⟩
      socpDistFlow :=
        socpDistFlowWindowConstraints_of_exact hSub hFeas.distFlow.2.2 hFeas.voltage hFeas.current
      voltage := fun k hk i hi => hFeas.voltage k (hSub hk) i hi
      current := fun k hk e he => hFeas.current k (hSub hk) e he
      mtPower := fun k hk i hi => hFeas.mtPower k (hSub hk) i hi
      mtRamp := ⟨fun _ _ _ => rfl,
        fun i hi k hk hne => hFeas.mtRamp.1 i hi k (hSub hk) hne,
        fun i hi h1 => hFeas.mtRamp.2 i hi (hSub h1)⟩
      mtFuel := ⟨?_, fun i hi k hk => (hFeas.mtFuel i hi).2.1 k (hSub hk), hFuelTerm⟩
      essInj := fun k hk i hi => hFeas.essInj k (hSub hk) i hi
      essSoC := ⟨?_, fun i hi k hk => (hFeas.essSoC i hi).2.1 k (hSub hk),
        fun i hi k hk => (hFeas.essSoC i hi).2.2 k (hSub hk)⟩
      essRelaxed := essRelaxedWindowConstraints_of_complementarity hSub hCh hDis hFeas.essComp
      res := fun k hk i hi => hFeas.res k (hSub hk) i hi
      reactive := fun k hk i hi => hFeas.reactive k (hSub hk) i hi
      droopSOC := droopSOCWindowConstraints_of_droopConstraints hSub hFeas.droop hFeas.voltage
      load := ⟨fun _ _ _ => rfl,
        fun k hk i hi => hFeas.load.1 k (hSub hk) i hi,
        fun i hi k hk hne => hFeas.load.2 i hi k (hSub hk) hne⟩ }
  · unfold MTFuelHandoff
    split_ifs
    · intro i hi; exact (hFeas.mtFuel i hi).1
    · intro _ _; rfl
  · unfold ESSSoCHandoff
    split_ifs
    · intro i hi; exact (hFeas.essSoC i hi).1
    · intro _ _; rfl

/-- One-shot specialization ($t = 1$, $H = T$): every exact full-horizon feasible trajectory with
positive ESS power limits is feasible for the first full-horizon MPC subproblem without any extra
terminal fuel assumption. -/
theorem isFeasibleMPCSubproblem_one_shot_of_loadRestoration
    {G : MicrogridNetwork Bus} {params : SystemParams Bus}
    {X : DecisionTrajectory Bus}
    (hCh : ∀ i ∈ G.essBuses, 0 < params.pChMax i)
    (hDis : ∀ i ∈ G.essBuses, 0 < params.pDisMax i)
    (hFeas : IsFeasibleLoadRestoration G params X) :
    IsFeasibleMPCSubproblem G params 1 params.T X X :=
  isFeasibleMPCSubproblem_of_loadRestoration (by rw [mpcHorizon_one_eq_timeHorizon]) hCh hDis
    (fun _ i hi => by
      have hterm : 1 + params.T - 1 = params.T := Nat.add_sub_cancel_left 1 params.T
      rw [hterm]
      exact (hFeas.mtFuel i hi).2.2)
    hFeas

private theorem convex_combo_self {a b c : ℝ} (hab : a + b = 1) : a * c + b * c = c := by
  calc a * c + b * c = (a + b) * c := by ring
    _ = c := by rw [hab, one_mul]

private theorem le_convex_combo {a b c x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hx : c ≤ x) (hy : c ≤ y) :
    c ≤ a * x + b * y := by
  calc c = a * c + b * c := (convex_combo_self hab).symm
    _ ≤ a * x + b * y :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

private theorem convex_combo_le {a b c x y : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hx : x ≤ c) (hy : y ≤ c) :
    a * x + b * y ≤ c := by
  calc a * x + b * y ≤ a * c + b * c :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = c := convex_combo_self hab

private theorem le_convex_combo_sub {a b c x₁ x₀ y₁ y₀ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hx : c ≤ x₁ - x₀) (hy : c ≤ y₁ - y₀) :
    c ≤ (a * x₁ + b * y₁) - (a * x₀ + b * y₀) := by
  have hsub : (a * x₁ + b * y₁) - (a * x₀ + b * y₀) = a * (x₁ - x₀) + b * (y₁ - y₀) := by ring
  rw [hsub]; exact le_convex_combo ha hb hab hx hy

private theorem convex_combo_sub_le {a b c x₁ x₀ y₁ y₀ : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hx : x₁ - x₀ ≤ c) (hy : y₁ - y₀ ≤ c) :
    (a * x₁ + b * y₁) - (a * x₀ + b * y₀) ≤ c := by
  have hsub : (a * x₁ + b * y₁) - (a * x₀ + b * y₀) = a * (x₁ - x₀) + b * (y₁ - y₀) := by ring
  rw [hsub]; exact convex_combo_le ha hb hab hx hy

private theorem mpcLinearDistFlow_combo {G : MicrogridNetwork Bus} {params : SystemParams Bus}
    {W : Finset ℕ} {X Y : DecisionTrajectory Bus} {a b : ℝ}
    (hX : MPCLinearDistFlowConstraints G params W X)
    (hY : MPCLinearDistFlowConstraints G params W Y) :
    MPCLinearDistFlowConstraints G params W (comboTrajectory a b X Y) := by
  refine ⟨?_, ?_⟩
  · intro k hk j hj
    have h1 := hX.1 k hk j hj
    have h2 := hY.1 k hk j hj
    simp only [comboTrajectory_s, comboTrajectory_SLine, comboTrajectory_lLine,
      Complex.ofReal_add, Complex.ofReal_mul]
    have hout :
        ∑ m ∈ G.outNeighbors j, ((a : ℂ) * X.SLine (j, m) k + (b : ℂ) * Y.SLine (j, m) k) =
          (a : ℂ) * (∑ m ∈ G.outNeighbors j, X.SLine (j, m) k) +
            (b : ℂ) * (∑ m ∈ G.outNeighbors j, Y.SLine (j, m) k) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hin :
        ∑ i ∈ G.inNeighbors j,
            ((a : ℂ) * X.SLine (i, j) k + (b : ℂ) * Y.SLine (i, j) k -
              params.z (i, j) * ((a : ℂ) * (X.lLine (i, j) k : ℂ) +
                (b : ℂ) * (Y.lLine (i, j) k : ℂ))) =
          (a : ℂ) * (∑ i ∈ G.inNeighbors j,
              (X.SLine (i, j) k - params.z (i, j) * (X.lLine (i, j) k : ℂ))) +
            (b : ℂ) * (∑ i ∈ G.inNeighbors j,
              (Y.SLine (i, j) k - params.z (i, j) * (Y.lLine (i, j) k : ℂ))) := by
      have hterm : ∀ i,
          (a : ℂ) * X.SLine (i, j) k + (b : ℂ) * Y.SLine (i, j) k -
              params.z (i, j) * ((a : ℂ) * (X.lLine (i, j) k : ℂ) +
                (b : ℂ) * (Y.lLine (i, j) k : ℂ)) =
            (a : ℂ) * (X.SLine (i, j) k - params.z (i, j) * (X.lLine (i, j) k : ℂ)) +
              (b : ℂ) * (Y.SLine (i, j) k - params.z (i, j) * (Y.lLine (i, j) k : ℂ)) :=
        fun _ => by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hout, hin, h1, h2]
    ring
  · intro k hk e he
    have h1 := hX.2 k hk e he
    have h2 := hY.2 k hk e he
    have hre :
        (starRingEnd ℂ (params.z e) *
            ((a : ℂ) * X.SLine e k + (b : ℂ) * Y.SLine e k)).re =
          a * (starRingEnd ℂ (params.z e) * X.SLine e k).re +
            b * (starRingEnd ℂ (params.z e) * Y.SLine e k).re := by
      have hmul :
          starRingEnd ℂ (params.z e) * ((a : ℂ) * X.SLine e k + (b : ℂ) * Y.SLine e k) =
            (a : ℂ) * (starRingEnd ℂ (params.z e) * X.SLine e k) +
              (b : ℂ) * (starRingEnd ℂ (params.z e) * Y.SLine e k) := by ring
      rw [hmul, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    simp only [comboTrajectory_v, comboTrajectory_SLine, comboTrajectory_lLine, hre, h1, h2]
    ring

private theorem mpcDroopSOC_combo {G : MicrogridNetwork Bus} {params : SystemParams Bus}
    {W : Finset ℕ} {X Y : DecisionTrajectory Bus} {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hX : DroopSOCWindowConstraints G params W X)
    (hY : DroopSOCWindowConstraints G params W Y) :
    DroopSOCWindowConstraints G params W (comboTrajectory a b X Y) := by
  intro k hk
  rcases hX k hk with ⟨hBusX, hMinX, hMaxX⟩
  rcases hY k hk with ⟨hBusY, hMinY, hMaxY⟩
  refine ⟨fun i hi => ⟨?_, ?_⟩, ?_, ?_⟩
  · have h1 := (hBusX i hi).1
    have h2 := (hBusY i hi).1
    simp only [comboTrajectory_omega, comboTrajectory_s, Complex.add_re, Complex.re_ofReal_mul,
      h1, h2]
    calc
      a * (params.omegaStar i - params.kP * ((X.s i k).re - params.pStar i)) +
          b * (params.omegaStar i - params.kP * ((Y.s i k).re - params.pStar i))
        = (a + b) * params.omegaStar i -
            params.kP * (a * (X.s i k).re + b * (Y.s i k).re - (a + b) * params.pStar i) := by ring
      _ = params.omegaStar i -
            params.kP * (a * (X.s i k).re + b * (Y.s i k).re - params.pStar i) := by
          rw [hab, one_mul, one_mul]
  · have h1 : ((X.s i k).im, X.v i k) ∈
        {p : ℝ × ℝ | DroopSOCCondition (params.vStar i) params.kQ (params.qStar i) p.1 p.2} :=
      (hBusX i hi).2
    have h2 : ((Y.s i k).im, Y.v i k) ∈
        {p : ℝ × ℝ | DroopSOCCondition (params.vStar i) params.kQ (params.qStar i) p.1 p.2} :=
      (hBusY i hi).2
    have hcomb := convex_droopSOCSet (params.vStar i) params.kQ (params.qStar i) h1 h2 ha hb hab
    simpa only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, comboTrajectory_s,
      comboTrajectory_v, Complex.add_im, Complex.im_ofReal_mul] using hcomb
  · simp only [comboTrajectory_omega]
    exact le_convex_combo ha hb hab hMinX hMinY
  · simp only [comboTrajectory_omega]
    exact convex_combo_le ha hb hab hMaxX hMaxY

/-- The feasible set of the convex-relaxed Model Predictive Control look-ahead subproblem
`IsFeasibleMPCSubproblem` is convex: for any $a, b \ge 0$ with $a + b = 1$, if $X$ and $Y$ are
both feasible for the MPC subproblem at step $t$ (with the same prior trajectory `XPrev`), then
their convex combination `comboTrajectory a b X Y` is also feasible. -/
theorem isFeasibleMPCSubproblem_combo
    {G : MicrogridNetwork Bus} {params : SystemParams Bus}
    {t H : ℕ} {XPrev X Y : DecisionTrajectory Bus}
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hX : IsFeasibleMPCSubproblem G params t H XPrev X)
    (hY : IsFeasibleMPCSubproblem G params t H XPrev Y) :
    IsFeasibleMPCSubproblem G params t H XPrev (comboTrajectory a b X Y) := by
  refine
    { linearDistFlow := mpcLinearDistFlow_combo hX.linearDistFlow hY.linearDistFlow
      socpDistFlow := fun k hk e he => by
        have hx : (X.SLine e k, X.v e.1 k, X.lLine e k) ∈
            {w : ℂ × ℝ × ℝ | SOCPDistFlowCondition w.1 w.2.1 w.2.2} := hX.socpDistFlow k hk e he
        have hy : (Y.SLine e k, Y.v e.1 k, Y.lLine e k) ∈
            {w : ℂ × ℝ × ℝ | SOCPDistFlowCondition w.1 w.2.1 w.2.2} := hY.socpDistFlow k hk e he
        have hc := convex_socpDistFlowSet hx hy ha hb hab
        simpa only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
          Complex.real_smul, comboTrajectory_SLine, comboTrajectory_v, comboTrajectory_lLine]
          using hc
      voltage := fun k hk i hi => by
        simp only [comboTrajectory_v]
        exact ⟨le_convex_combo ha hb hab (hX.voltage k hk i hi).1 (hY.voltage k hk i hi).1,
          le_convex_combo ha hb hab (hX.voltage k hk i hi).2.1 (hY.voltage k hk i hi).2.1,
          convex_combo_le ha hb hab (hX.voltage k hk i hi).2.2 (hY.voltage k hk i hi).2.2⟩
      current := fun k hk e he => by
        simp only [comboTrajectory_lLine]
        exact ⟨le_convex_combo ha hb hab (hX.current k hk e he).1 (hY.current k hk e he).1,
          convex_combo_le ha hb hab (hX.current k hk e he).2 (hY.current k hk e he).2⟩
      mtPower := fun k hk i hi => by
        simp only [comboTrajectory_s, Complex.add_re, Complex.re_ofReal_mul]
        exact ⟨le_convex_combo ha hb hab (hX.mtPower k hk i hi).1 (hY.mtPower k hk i hi).1,
          convex_combo_le ha hb hab (hX.mtPower k hk i hi).2 (hY.mtPower k hk i hi).2⟩
      mtRamp := ⟨fun hne i hi => by
          simp only [comboTrajectory_s, Complex.add_re, Complex.re_ofReal_mul,
            hX.mtRamp.1 hne i hi, hY.mtRamp.1 hne i hi]
          exact convex_combo_self hab,
        fun i hi k hk hne => by
          simp only [comboTrajectory_s, Complex.add_re, Complex.re_ofReal_mul]
          exact ⟨le_convex_combo_sub ha hb hab
              (hX.mtRamp.2.1 i hi k hk hne).1 (hY.mtRamp.2.1 i hi k hk hne).1,
            convex_combo_sub_le ha hb hab
              (hX.mtRamp.2.1 i hi k hk hne).2 (hY.mtRamp.2.1 i hi k hk hne).2⟩,
        fun i hi h1 => by
          simp only [comboTrajectory_s, Complex.add_re, Complex.re_ofReal_mul]
          exact convex_combo_le ha hb hab (hX.mtRamp.2.2 i hi h1) (hY.mtRamp.2.2 i hi h1)⟩
      mtFuel := ⟨?_, fun i hi k hk => by
          simp only [comboTrajectory_fuel, comboTrajectory_s, Complex.add_re,
            Complex.re_ofReal_mul, hX.mtFuel.2.1 i hi k hk, hY.mtFuel.2.1 i hi k hk]
          ring,
        fun hH i hi => by
          simp only [comboTrajectory_fuel]
          exact le_convex_combo ha hb hab (hX.mtFuel.2.2 hH i hi) (hY.mtFuel.2.2 hH i hi)⟩
      essInj := fun k hk i hi => by
        simp only [comboTrajectory_s, comboTrajectory_pDis, comboTrajectory_pCh, Complex.add_re,
          Complex.re_ofReal_mul, hX.essInj k hk i hi, hY.essInj k hk i hi]
        ring
      essSoC := ⟨?_, fun i hi k hk => by
          simp only [comboTrajectory_soc, comboTrajectory_pCh, comboTrajectory_pDis,
            hX.essSoC.2.1 i hi k hk, hY.essSoC.2.1 i hi k hk]
          ring,
        fun i hi k hk => by
          simp only [comboTrajectory_soc]
          exact ⟨le_convex_combo ha hb hab
              (hX.essSoC.2.2 i hi k hk).1 (hY.essSoC.2.2 i hi k hk).1,
            convex_combo_le ha hb hab
              (hX.essSoC.2.2 i hi k hk).2 (hY.essSoC.2.2 i hi k hk).2⟩⟩
      essRelaxed := fun k hk i hi => by
        have hc := convex_essRelaxedRegion (hX.essRelaxed k hk i hi) (hY.essRelaxed k hk i hi)
          ha hb hab
        simpa only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, comboTrajectory_pCh,
          comboTrajectory_pDis] using hc
      res := fun k hk i hi => by
        rcases hX.res k hk i hi with ⟨⟨hx0, hx1⟩, hxP⟩
        rcases hY.res k hk i hi with ⟨⟨hy0, hy1⟩, hyP⟩
        refine ⟨(by
            simp only [comboTrajectory_kappa]
            exact ⟨le_convex_combo ha hb hab hx0 hy0, convex_combo_le ha hb hab hx1 hy1⟩), ?_⟩
        simp only [comboTrajectory_s, comboTrajectory_kappa, Complex.add_re,
          Complex.re_ofReal_mul, hxP, hyP]
        have h1 : (1 : ℝ) - (a * X.kappa i k + b * Y.kappa i k) =
            a * (1 - X.kappa i k) + b * (1 - Y.kappa i k) := by
          have : a + b = 1 := hab
          linarith
        rw [h1]; ring
      reactive := fun k hk i hi => by
        simp only [comboTrajectory_s, Complex.add_im, Complex.im_ofReal_mul]
        exact abs_le.mpr
          ⟨le_convex_combo ha hb hab (abs_le.mp (hX.reactive k hk i hi)).1
            (abs_le.mp (hY.reactive k hk i hi)).1,
           convex_combo_le ha hb hab (abs_le.mp (hX.reactive k hk i hi)).2
            (abs_le.mp (hY.reactive k hk i hi)).2⟩
      droopSOC := mpcDroopSOC_combo ha hb hab hX.droopSOC hY.droopSOC
      load := ⟨fun hne i hi => by
          simp only [comboTrajectory_rho, hX.load.1 hne i hi, hY.load.1 hne i hi]
          exact convex_combo_self hab,
        fun k hk i hi => by
          rcases hX.load.2.1 k hk i hi with ⟨⟨hx0, hx1⟩, hxP, hxQ⟩
          rcases hY.load.2.1 k hk i hi with ⟨⟨hy0, hy1⟩, hyP, hyQ⟩
          refine ⟨(by
              simp only [comboTrajectory_rho]
              exact ⟨le_convex_combo ha hb hab hx0 hy0, convex_combo_le ha hb hab hx1 hy1⟩),
            ?_, ?_⟩
          · simp only [comboTrajectory_s, comboTrajectory_rho, Complex.add_re,
              Complex.re_ofReal_mul, hxP, hyP]
            ring
          · simp only [comboTrajectory_s, comboTrajectory_rho, Complex.add_im,
              Complex.im_ofReal_mul, hxQ, hyQ]
            ring,
        fun i hi k hk hne => by
          simp only [comboTrajectory_rho]
          exact le_convex_combo_sub ha hb hab
            (hX.load.2.2 i hi k hk hne) (hY.load.2.2 i hi k hk hne)⟩ }
  · by_cases ht1 : t = 1
    · subst ht1
      have hx := (mtFuelHandoff_one G params XPrev X).mp hX.mtFuel.1
      have hy := (mtFuelHandoff_one G params XPrev Y).mp hY.mtFuel.1
      rw [mtFuelHandoff_one]
      intro i hi
      simp only [comboTrajectory_fuel, hx i hi, hy i hi]
      exact convex_combo_self hab
    · have hx := (mtFuelHandoff_of_ne_one G params ht1 XPrev X).mp hX.mtFuel.1
      have hy := (mtFuelHandoff_of_ne_one G params ht1 XPrev Y).mp hY.mtFuel.1
      rw [mtFuelHandoff_of_ne_one G params ht1]
      intro i hi
      simp only [comboTrajectory_fuel, hx i hi, hy i hi]
      exact convex_combo_self hab
  · by_cases ht1 : t = 1
    · subst ht1
      have hx := (essSoCHandoff_one G params XPrev X).mp hX.essSoC.1
      have hy := (essSoCHandoff_one G params XPrev Y).mp hY.essSoC.1
      rw [essSoCHandoff_one]
      intro i hi
      simp only [comboTrajectory_soc, hx i hi, hy i hi]
      exact convex_combo_self hab
    · have hx := (essSoCHandoff_of_ne_one G params ht1 XPrev X).mp hX.essSoC.1
      have hy := (essSoCHandoff_of_ne_one G params ht1 XPrev Y).mp hY.essSoC.1
      rw [essSoCHandoff_of_ne_one G params ht1]
      intro i hi
      simp only [comboTrajectory_soc, hx i hi, hy i hi]
      exact convex_combo_self hab

end Papers.arxiv_2111_02054
