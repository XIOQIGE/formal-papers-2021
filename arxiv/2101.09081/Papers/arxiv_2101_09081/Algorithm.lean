module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yekini Shehu, Olaniyi S. Iyiola, Xiao-Huan
   Li, Qiao-Li Dong, "Convergence Analysis of Projection Method for Variational Inequalities",
   arXiv:2101.09081 (v1), https://arxiv.org/abs/2101.09081, DOI:
   https://doi.org/10.1007/s40314-019-0955-9. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_09081.Preliminaries

/-!
# Inertial Projection-Type Algorithm and Armijo Line Search

This module formalizes Section 3 (`\label{Sec:Method}`) of Yekini Shehu, Olaniyi S. Iyiola,
Xiao-Huan Li, and Qiao-Li Dong, *Convergence Analysis of Projection Method for Variational
Inequalities* (`arXiv:2101.09081v1`), establishing the inertial parameter schedule and algebraic
dissipation bounds, the projected residual mapping, termination and feasibility of the Armijo
backtracking line search, the affine-feasible and ambient formulations of the inertial
projection-type iteration, the separating half-space properties of the Armijo anchor, and a
two-dimensional counterexample witnessing how unconstrained half-space projection leaves a proper
closed affine subspace and stalls the Armijo search.

## Main declarations

- **Inertial parameter schedule and dissipation algebra**:
  - `Papers.«arxiv-2101.09081».IsAdmissibleParamSchedule`,
    `Papers.«arxiv-2101.09081».isAdmissibleParamSchedule_def`,
    `Papers.«arxiv-2101.09081».isAdmissibleParamSchedule_iff`,
    `Papers.«arxiv-2101.09081».IsAdmissibleParamSchedule.beta_pos`,
    `Papers.«arxiv-2101.09081».IsAdmissibleParamSchedule.delta_pos`,
    `Papers.«arxiv-2101.09081».IsAdmissibleParamSchedule.sigma_pos`,
    `Papers.«arxiv-2101.09081».IsAdmissibleParamSchedule.alphaSeq_nonneg`,
    `Papers.«arxiv-2101.09081».IsAdmissibleParamSchedule.alphaSeq_mono`,
    `Papers.«arxiv-2101.09081».IsAdmissibleParamSchedule.alphaSeq_le`,
    `Papers.«arxiv-2101.09081».IsAdmissibleParamSchedule.alpha_lt_one`,
    `Papers.«arxiv-2101.09081».IsAdmissibleParamSchedule.alpha_nonneg`,
    `Papers.«arxiv-2101.09081».IsAdmissibleParamSchedule.one_sub_alpha_pos`,
    `Papers.«arxiv-2101.09081».IsAdmissibleParamSchedule.alpha_add_delta_sigma_pos`,
    `Papers.«arxiv-2101.09081».IsAdmissibleParamSchedule.alphaSeq_add_delta_sigma_pos`,
    `Papers.«arxiv-2101.09081».IsAdmissibleParamSchedule.delta_bound`,
    `Papers.«arxiv-2101.09081».IsAdmissibleParamSchedule.beta_bound`,
    `Papers.«arxiv-2101.09081».IsAdmissibleParamSchedule.alpha_lt_one_third`: admissibility
    conditions on $\{\alpha_n\}, \alpha, \beta, \delta, \sigma$ and the sharp inertial upper
    bound $\alpha < 1 / 3$.
  - `Papers.«arxiv-2101.09081».inertialRho`, `Papers.«arxiv-2101.09081».inertialRho_def`,
    `Papers.«arxiv-2101.09081».inertialRho_apply`,
    `Papers.«arxiv-2101.09081».inertialLambda`, `Papers.«arxiv-2101.09081».inertialLambda_def`,
    `Papers.«arxiv-2101.09081».inertialLambda_apply`, `Papers.«arxiv-2101.09081».inertialLambda_eq`,
    `Papers.«arxiv-2101.09081».IsAdmissibleParamSchedule.inertialLambda_nonneg`,
    `Papers.«arxiv-2101.09081».IsAdmissibleParamSchedule.inertialLambda_le`,
    `Papers.«arxiv-2101.09081».IsAdmissibleParamSchedule.step_dissipation_le_neg_beta`,
    `Papers.«arxiv-2101.09081».isAdmissibleParamSchedule_one_fifth`,
    `Papers.«arxiv-2101.09081».isAdmissibleParamSchedule_zero`: auxiliary inertial coefficients
    $\rho_n, \lambda_n$, uniform Lyapunov dissipation bound, and explicit parameter witnesses.
- **Projected residual mapping**:
  - `Papers.«arxiv-2101.09081».viResidual`, `Papers.«arxiv-2101.09081».viResidual_def`,
    `Papers.«arxiv-2101.09081».viResidual_apply`,
    `Papers.«arxiv-2101.09081».viResidual_eq_zero_iff_mem_viSolSet`,
    `Papers.«arxiv-2101.09081».norm_viResidual_sq_le_inner`: residual $r(x) = x - P_C(x - F(x))$,
    solution characterization $r(x) = 0 \iff x \in \mathrm{SOL}$, and inner-product lower bound
    $\|r(x)\|^2 \le \langle F(x), r(x)\rangle$ for $x \in C$.
- **Armijo backtracking line search and separating half-spaces**:
  - `Papers.«arxiv-2101.09081».armijoSet`, `Papers.«arxiv-2101.09081».armijoSet_def`,
    `Papers.«arxiv-2101.09081».mem_armijoSet_iff_viResidual`,
    `Papers.«arxiv-2101.09081».mem_armijoSet_iff`,
    `Papers.«arxiv-2101.09081».armijoExp`, `Papers.«arxiv-2101.09081».armijoExp_def`,
    `Papers.«arxiv-2101.09081».armijoStepSize`, `Papers.«arxiv-2101.09081».armijoStepSize_def`,
    `Papers.«arxiv-2101.09081».armijoStepSize_apply`,
    `Papers.«arxiv-2101.09081».armijoPoint`, `Papers.«arxiv-2101.09081».armijoPoint_def`,
    `Papers.«arxiv-2101.09081».armijoPoint_apply`,
    `Papers.«arxiv-2101.09081».armijoTrial_mem`, `Papers.«arxiv-2101.09081».armijoSet_nonempty`,
    `Papers.«arxiv-2101.09081».armijoExp_mem_armijoSet`,
    `Papers.«arxiv-2101.09081».armijoPoint_inner_ge`,
    `Papers.«arxiv-2101.09081».lt_of_lt_armijoExp`, `Papers.«arxiv-2101.09081».armijoPoint_mem`,
    `Papers.«arxiv-2101.09081».armijoStepSize_nonneg`,
    `Papers.«arxiv-2101.09081».armijoStepSize_pos`,
    `Papers.«arxiv-2101.09081».armijoStepSize_le_one`.
  - `Papers.«arxiv-2101.09081».sepFunc`, `Papers.«arxiv-2101.09081».sepFunc_def`,
    `Papers.«arxiv-2101.09081».sepFunc_apply`,
    `Papers.«arxiv-2101.09081».sepHalfspaceAt`, `Papers.«arxiv-2101.09081».sepHalfspaceAt_def`,
    `Papers.«arxiv-2101.09081».mem_sepHalfspaceAt_iff_sepFunc`,
    `Papers.«arxiv-2101.09081».mem_sepHalfspaceAt_iff`,
    `Papers.«arxiv-2101.09081».self_mem_sepHalfspaceAt`,
    `Papers.«arxiv-2101.09081».sepHalfspaceAt_nonempty`,
    `Papers.«arxiv-2101.09081».isClosed_sepHalfspaceAt`,
    `Papers.«arxiv-2101.09081».convex_sepHalfspaceAt`,
    `Papers.«arxiv-2101.09081».abs_sepFunc_sub_le`.
- **Inertial projection-type iteration and separating half-space estimates**:
  - `Papers.«arxiv-2101.09081».algSeq`, `Papers.«arxiv-2101.09081».algW`,
    `Papers.«arxiv-2101.09081».algZ`, `Papers.«arxiv-2101.09081».algM`,
    `Papers.«arxiv-2101.09081».algEta`, `Papers.«arxiv-2101.09081».algY`,
    `Papers.«arxiv-2101.09081».algHalfspace`, `Papers.«arxiv-2101.09081».rawAlgSeq`,
    `Papers.«arxiv-2101.09081».rawAlgW`,
    `Papers.«arxiv-2101.09081».algSeq_univ_eq_rawAlgSeq`,
    `Papers.«arxiv-2101.09081».algW_univ_eq_rawAlgW`, `Papers.«arxiv-2101.09081».algSeq_mem`,
    `Papers.«arxiv-2101.09081».algW_mem`, `Papers.«arxiv-2101.09081».algZ_mem`,
    `Papers.«arxiv-2101.09081».algY_mem`, `Papers.«arxiv-2101.09081».algSeq_congr_on`.
  - `Papers.«arxiv-2101.09081».half_mul_norm_sub_sq_le_sepFunc_algW`,
    `Papers.«arxiv-2101.09081».sepFunc_algW_pos_of_ne`,
    `Papers.«arxiv-2101.09081».sepFunc_le_zero_of_mem_viSolSet_of_pseudoMonotone`,
    `Papers.«arxiv-2101.09081».sepFunc_le_zero_of_mem_viSolSet`,
    `Papers.«arxiv-2101.09081».mem_inter_algHalfspace_of_mem_viSolSet_of_pseudoMonotone`,
    `Papers.«arxiv-2101.09081».mem_inter_algHalfspace_of_mem_viSolSet`,
    `Papers.«arxiv-2101.09081».exists_counterexample_rawAlgSeq_proper_affine`.

## Source correspondence

Anchored to `YN_Weak-PseudoVI_012018__1_.tex` (`arXiv:2101.09081v1`,
Section 3 `\label{Sec:Method}`):

- Assumption 3.1 (`\label{Ass:VI}`): represented directly on theorem signatures via a nonempty
  closed affine subspace `C : AffineSubspace ℝ H`, monotonicity
  (`GameTheory.IsMonotoneOperatorOn` or `GameTheory.IsPseudoMonotoneOperatorOn`),
  `Papers.«arxiv-2101.09081».IsUniformContinuousOnBounded` / `ContinuousOn`, and
  `(GameTheory.viSolSet (C : Set H) F).Nonempty`.
- Assumption 3.2 (`\label{Ass:Parameters}`, together with `\eqref{asu8}`, `\eqref{asu9}`,
  `\eqref{asu11}`): `Papers.«arxiv-2101.09081».IsAdmissibleParamSchedule`,
  `Papers.«arxiv-2101.09081».IsAdmissibleParamSchedule.alpha_lt_one_third`,
  `Papers.«arxiv-2101.09081».inertialRho`, `Papers.«arxiv-2101.09081».inertialLambda`,
  `Papers.«arxiv-2101.09081».inertialLambda_eq`,
  `Papers.«arxiv-2101.09081».IsAdmissibleParamSchedule.inertialLambda_nonneg`,
  `Papers.«arxiv-2101.09081».IsAdmissibleParamSchedule.inertialLambda_le`,
  `Papers.«arxiv-2101.09081».IsAdmissibleParamSchedule.step_dissipation_le_neg_beta`,
  `Papers.«arxiv-2101.09081».isAdmissibleParamSchedule_one_fifth`,
  `Papers.«arxiv-2101.09081».isAdmissibleParamSchedule_zero`.
- Residual equation and inequality (`\eqref{load2}`): `Papers.«arxiv-2101.09081».viResidual`,
  `Papers.«arxiv-2101.09081».viResidual_eq_zero_iff_mem_viSolSet`,
  `Papers.«arxiv-2101.09081».norm_viResidual_sq_le_inner`.
- Algorithm 1 (`\label{Alg:AlgL}`, `\eqref{ee31}`, `\eqref{e31}`, `\eqref{ego}`) and Remark 3.3(c)
  (`\label{Rem:Simple}`): `Papers.«arxiv-2101.09081».armijoSet`,
  `Papers.«arxiv-2101.09081».armijoExp`, `Papers.«arxiv-2101.09081».armijoStepSize`,
  `Papers.«arxiv-2101.09081».armijoPoint`, `Papers.«arxiv-2101.09081».armijoSet_nonempty`,
  `Papers.«arxiv-2101.09081».armijoPoint_inner_ge`, `Papers.«arxiv-2101.09081».sepFunc`,
  `Papers.«arxiv-2101.09081».sepHalfspaceAt`, `Papers.«arxiv-2101.09081».algSeq`,
  `Papers.«arxiv-2101.09081».algW`, `Papers.«arxiv-2101.09081».algZ`,
  `Papers.«arxiv-2101.09081».algM`, `Papers.«arxiv-2101.09081».algEta`,
  `Papers.«arxiv-2101.09081».algY`, `Papers.«arxiv-2101.09081».algHalfspace`,
  `Papers.«arxiv-2101.09081».rawAlgSeq`, `Papers.«arxiv-2101.09081».rawAlgW`,
  `Papers.«arxiv-2101.09081».algSeq_univ_eq_rawAlgSeq`, `Papers.«arxiv-2101.09081».algSeq_mem`,
  `Papers.«arxiv-2101.09081».algW_mem`, `Papers.«arxiv-2101.09081».algZ_mem`,
  `Papers.«arxiv-2101.09081».algY_mem`, `Papers.«arxiv-2101.09081».algSeq_congr_on`.
- Lemma 3.4 (`\label{new2}`): `Papers.«arxiv-2101.09081».half_mul_norm_sub_sq_le_sepFunc_algW`,
  `Papers.«arxiv-2101.09081».sepFunc_algW_pos_of_ne`,
  `Papers.«arxiv-2101.09081».sepFunc_le_zero_of_mem_viSolSet_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».sepFunc_le_zero_of_mem_viSolSet`,
  `Papers.«arxiv-2101.09081».mem_inter_algHalfspace_of_mem_viSolSet_of_pseudoMonotone`,
  `Papers.«arxiv-2101.09081».mem_inter_algHalfspace_of_mem_viSolSet`.

## Formalization notes

- **Statement discrepancy in Algorithm 1 Step 4 (`\label{Alg:AlgL}`, `\eqref{e31}`,
  `arXiv:2101.09081v1`, lines 344–351)**:
  Step 4 defines $x_{n+1} = P_{C_n}(w_n)$ where $C_n = \{x : \langle F(y_n), x - y_n\rangle \le 0\}$
  is an unconstrained closed half-space in the ambient Hilbert space $H$, while Assumption 3.1
  (`\label{Ass:VI}`) allows $C$ to be any nonempty closed affine subset of $H$ and $F : C \to H$ to
  be defined on $C$. When $C \subsetneq H$ is a proper closed affine subspace and $F(y_n)$ has a
  nonzero component orthogonal to the direction of $C$, projecting $w_n \in C$ onto $C_n$ moves
  $x_{n+1}$ out of $C$; consequently $w_{n+1}$ also leaves $C$, the feasible residual bound
  `\eqref{load2}` ($\langle F(w), r(w)\rangle \ge \|r(w)\|^2$ for $w \in C$) no longer applies at
  $w_{n+1}$, and the Armijo backtracking set in Step 3 (`\eqref{ee31}`) can be empty even when
  $r(w_{n+1}) \neq 0$ and $F$ is globally monotone and Lipschitz continuous on $H$. This is
  witnessed on `EuclideanSpace ℝ (Fin 2)` by
  `Papers.«arxiv-2101.09081».exists_counterexample_rawAlgSeq_proper_affine` (`rawAlgSeq` leaves $C$
  at $n = 2$ and `armijoSet` at $w_2$ is empty despite $r(w_2) \neq 0$). Replacing $P_{C_n}(w_n)$
  by the affine-constrained half-space projection $P_{C \cap C_n}(w_n)$
  (`Papers.«arxiv-2101.09081».algSeq`) keeps all iterates, inertial points, and Armijo trial points
  in $C$, depends on $F$ only through its values on $C$
  (`Papers.«arxiv-2101.09081».algSeq_congr_on`), preserves every Fejér and sublevel-distance
  inequality because $\mathrm{SOL} \subseteq C \cap C_n$ and
  $\mathrm{dist}(w_n, C \cap C_n) \ge \mathrm{dist}(w_n, C_n)$, and coincides with
  `Papers.«arxiv-2101.09081».rawAlgSeq` when $C = H$
  (`Papers.«arxiv-2101.09081».algSeq_univ_eq_rawAlgSeq`).
-/

public section

namespace Papers.arxiv_2101_09081

open Filter Set Topology
open scoped InnerProductSpace

/-! ### Inertial Parameter Schedule and Dissipation Algebra -/

section InertialParameters

/-- Admissibility conditions on an inertial parameter sequence `αSeq : ℕ → ℝ` and scalar constants
`α, β, δ, σ : ℝ`: positivity of `β, δ, σ`, nonnegativity and nondecreasing monotonicity of `αSeq`
bounded above by `α < 1`, and the coupled quadratic-rational dissipation inequalities between
`α, β, δ, σ`. -/
@[expose] def IsAdmissibleParamSchedule (αSeq : ℕ → ℝ) (α β δ σ : ℝ) : Prop :=
  0 < β ∧ 0 < δ ∧ 0 < σ ∧ (∀ n, 0 ≤ αSeq n) ∧ (∀ n, αSeq n ≤ αSeq (n + 1)) ∧
    (∀ n, αSeq n ≤ α) ∧ α < 1 ∧
    (α * (1 + α) * (α + δ * σ) + α * σ * δ * (α + δ * σ)) / σ < δ ∧
    β < δ * σ / (α + δ * σ) - α * (1 + α) - α * σ * δ

theorem isAdmissibleParamSchedule_def (αSeq : ℕ → ℝ) (α β δ σ : ℝ) :
    IsAdmissibleParamSchedule αSeq α β δ σ =
      (0 < β ∧ 0 < δ ∧ 0 < σ ∧ (∀ n, 0 ≤ αSeq n) ∧ (∀ n, αSeq n ≤ αSeq (n + 1)) ∧
        (∀ n, αSeq n ≤ α) ∧ α < 1 ∧
        (α * (1 + α) * (α + δ * σ) + α * σ * δ * (α + δ * σ)) / σ < δ ∧
        β < δ * σ / (α + δ * σ) - α * (1 + α) - α * σ * δ) := rfl

@[simp, grind =]
theorem isAdmissibleParamSchedule_iff {αSeq : ℕ → ℝ} {α β δ σ : ℝ} :
    IsAdmissibleParamSchedule αSeq α β δ σ ↔
      0 < β ∧ 0 < δ ∧ 0 < σ ∧ (∀ n, 0 ≤ αSeq n) ∧ (∀ n, αSeq n ≤ αSeq (n + 1)) ∧
        (∀ n, αSeq n ≤ α) ∧ α < 1 ∧
        (α * (1 + α) * (α + δ * σ) + α * σ * δ * (α + δ * σ)) / σ < δ ∧
        β < δ * σ / (α + δ * σ) - α * (1 + α) - α * σ * δ := Iff.rfl

/-- Positivity `0 < β` under `IsAdmissibleParamSchedule`. -/
theorem IsAdmissibleParamSchedule.beta_pos {αSeq : ℕ → ℝ} {α β δ σ : ℝ}
    (h : IsAdmissibleParamSchedule αSeq α β δ σ) : 0 < β := h.1

/-- Positivity `0 < δ` under `IsAdmissibleParamSchedule`. -/
theorem IsAdmissibleParamSchedule.delta_pos {αSeq : ℕ → ℝ} {α β δ σ : ℝ}
    (h : IsAdmissibleParamSchedule αSeq α β δ σ) : 0 < δ := h.2.1

/-- Positivity `0 < σ` under `IsAdmissibleParamSchedule`. -/
theorem IsAdmissibleParamSchedule.sigma_pos {αSeq : ℕ → ℝ} {α β δ σ : ℝ}
    (h : IsAdmissibleParamSchedule αSeq α β δ σ) : 0 < σ := h.2.2.1

/-- Termwise nonnegativity `0 ≤ αSeq n` under `IsAdmissibleParamSchedule`. -/
theorem IsAdmissibleParamSchedule.alphaSeq_nonneg {αSeq : ℕ → ℝ} {α β δ σ : ℝ}
    (h : IsAdmissibleParamSchedule αSeq α β δ σ) (n : ℕ) : 0 ≤ αSeq n := h.2.2.2.1 n

/-- Stepwise monotonicity `αSeq n ≤ αSeq (n + 1)` under `IsAdmissibleParamSchedule`. -/
theorem IsAdmissibleParamSchedule.alphaSeq_mono {αSeq : ℕ → ℝ} {α β δ σ : ℝ}
    (h : IsAdmissibleParamSchedule αSeq α β δ σ) (n : ℕ) : αSeq n ≤ αSeq (n + 1) :=
  h.2.2.2.2.1 n

/-- Uniform upper bound `αSeq n ≤ α` under `IsAdmissibleParamSchedule`. -/
theorem IsAdmissibleParamSchedule.alphaSeq_le {αSeq : ℕ → ℝ} {α β δ σ : ℝ}
    (h : IsAdmissibleParamSchedule αSeq α β δ σ) (n : ℕ) : αSeq n ≤ α := h.2.2.2.2.2.1 n

/-- Strict upper bound `α < 1` under `IsAdmissibleParamSchedule`. -/
theorem IsAdmissibleParamSchedule.alpha_lt_one {αSeq : ℕ → ℝ} {α β δ σ : ℝ}
    (h : IsAdmissibleParamSchedule αSeq α β δ σ) : α < 1 := h.2.2.2.2.2.2.1

/-- Upper bound condition `(α * (1 + α) * (α + δ * σ) + α * σ * δ * (α + δ * σ)) / σ < δ` under
`IsAdmissibleParamSchedule`. -/
theorem IsAdmissibleParamSchedule.delta_bound {αSeq : ℕ → ℝ} {α β δ σ : ℝ}
    (h : IsAdmissibleParamSchedule αSeq α β δ σ) :
    (α * (1 + α) * (α + δ * σ) + α * σ * δ * (α + δ * σ)) / σ < δ := h.2.2.2.2.2.2.2.1

/-- Strict dissipation margin `β < δ * σ / (α + δ * σ) - α * (1 + α) - α * σ * δ` under
`IsAdmissibleParamSchedule`. -/
theorem IsAdmissibleParamSchedule.beta_bound {αSeq : ℕ → ℝ} {α β δ σ : ℝ}
    (h : IsAdmissibleParamSchedule αSeq α β δ σ) :
    β < δ * σ / (α + δ * σ) - α * (1 + α) - α * σ * δ := h.2.2.2.2.2.2.2.2

/-- Nonnegativity `0 ≤ α` under `IsAdmissibleParamSchedule`. -/
theorem IsAdmissibleParamSchedule.alpha_nonneg {αSeq : ℕ → ℝ} {α β δ σ : ℝ}
    (h : IsAdmissibleParamSchedule αSeq α β δ σ) : 0 ≤ α :=
  (h.alphaSeq_nonneg 0).trans (h.alphaSeq_le 0)

/-- Positivity `0 < 1 - α` under `IsAdmissibleParamSchedule`. -/
theorem IsAdmissibleParamSchedule.one_sub_alpha_pos {αSeq : ℕ → ℝ} {α β δ σ : ℝ}
    (h : IsAdmissibleParamSchedule αSeq α β δ σ) : 0 < 1 - α :=
  sub_pos.mpr h.alpha_lt_one

/-- Positivity `0 < α + δ * σ` under `IsAdmissibleParamSchedule`. -/
theorem IsAdmissibleParamSchedule.alpha_add_delta_sigma_pos {αSeq : ℕ → ℝ} {α β δ σ : ℝ}
    (h : IsAdmissibleParamSchedule αSeq α β δ σ) : 0 < α + δ * σ :=
  add_pos_of_nonneg_of_pos h.alpha_nonneg (mul_pos h.delta_pos h.sigma_pos)

/-- Positivity `0 < αSeq n + δ * σ` for every index `n` under `IsAdmissibleParamSchedule`. -/
theorem IsAdmissibleParamSchedule.alphaSeq_add_delta_sigma_pos {αSeq : ℕ → ℝ} {α β δ σ : ℝ}
    (h : IsAdmissibleParamSchedule αSeq α β δ σ) (n : ℕ) : 0 < αSeq n + δ * σ :=
  add_pos_of_nonneg_of_pos (h.alphaSeq_nonneg n) (mul_pos h.delta_pos h.sigma_pos)

/-- Every admissible inertial parameter bound satisfies `α < 1 / 3`. -/
theorem IsAdmissibleParamSchedule.alpha_lt_one_third {αSeq : ℕ → ℝ} {α β δ σ : ℝ}
    (h : IsAdmissibleParamSchedule αSeq α β δ σ) : α < 1 / 3 := by
  have hmul : (α * (1 + α) + α * σ * δ) * (α + δ * σ) < δ * σ := by
    have hd := (div_lt_iff₀ h.sigma_pos).mp h.delta_bound
    linarith
  have hid : δ * σ - (α * (1 + α) + α * σ * δ) * (α + δ * σ) =
      (1 - 3 * α) * (α + δ * σ) - α * (α + δ * σ - 1) ^ 2 := by ring
  have hsq : 0 ≤ α * (α + δ * σ - 1) ^ 2 := mul_nonneg h.alpha_nonneg (sq_nonneg _)
  have hpos : 0 < (1 - 3 * α) * (α + δ * σ) := by linarith
  have h13 : 0 < 1 - 3 * α := pos_of_mul_pos_left hpos h.alpha_add_delta_sigma_pos.le
  linarith

/-- Auxiliary Young-inequality weight `ρ_n = 1 / (α_n + δ * σ)` used in the inertial Lyapunov
analysis. -/
noncomputable def inertialRho (αn δ σ : ℝ) : ℝ := 1 / (αn + δ * σ)

theorem inertialRho_def (αn δ σ : ℝ) : inertialRho αn δ σ = 1 / (αn + δ * σ) := by rfl

@[simp, grind =]
theorem inertialRho_apply (αn δ σ : ℝ) : inertialRho αn δ σ = (αn + δ * σ)⁻¹ :=
  one_div (αn + δ * σ)

/-- Auxiliary inertial Lyapunov coefficient
`λ_n = α_n * (1 + α_n) + α_n * ((1 - α_n * ρ_n) / ρ_n)`. -/
noncomputable def inertialLambda (αn δ σ : ℝ) : ℝ :=
  αn * (1 + αn) + αn * ((1 - αn * inertialRho αn δ σ) / inertialRho αn δ σ)

theorem inertialLambda_def (αn δ σ : ℝ) :
    inertialLambda αn δ σ =
      αn * (1 + αn) + αn * ((1 - αn * inertialRho αn δ σ) / inertialRho αn δ σ) := by rfl

@[simp, grind =]
theorem inertialLambda_apply (αn δ σ : ℝ) :
    inertialLambda αn δ σ =
      αn * (1 + αn) + αn * ((1 - αn * (αn + δ * σ)⁻¹) / (αn + δ * σ)⁻¹) := by
  simp only [inertialLambda_def, inertialRho_apply]

/-- Algebraic simplification `inertialLambda αn δ σ = αn * (1 + αn) + αn * σ * δ` whenever
`0 < αn + δ * σ`. -/
theorem inertialLambda_eq {αn δ σ : ℝ} (h : 0 < αn + δ * σ) :
    inertialLambda αn δ σ = αn * (1 + αn) + αn * σ * δ := by
  have hne : αn + δ * σ ≠ 0 := h.ne'
  rw [inertialLambda_def, inertialRho_def]
  field_simp [hne]
  ring

/-- Nonnegativity `0 ≤ inertialLambda (αSeq n) δ σ` under `IsAdmissibleParamSchedule`. -/
theorem IsAdmissibleParamSchedule.inertialLambda_nonneg {αSeq : ℕ → ℝ} {α β δ σ : ℝ}
    (h : IsAdmissibleParamSchedule αSeq α β δ σ) (n : ℕ) :
    0 ≤ inertialLambda (αSeq n) δ σ := by
  rw [inertialLambda_eq (h.alphaSeq_add_delta_sigma_pos n)]
  have hα := h.alphaSeq_nonneg n
  have hδ := h.delta_pos
  have hσ := h.sigma_pos
  positivity

/-- Uniform upper bound `inertialLambda (αSeq n) δ σ ≤ α * (1 + α) + α * σ * δ` under
`IsAdmissibleParamSchedule`. -/
theorem IsAdmissibleParamSchedule.inertialLambda_le {αSeq : ℕ → ℝ} {α β δ σ : ℝ}
    (h : IsAdmissibleParamSchedule αSeq α β δ σ) (n : ℕ) :
    inertialLambda (αSeq n) δ σ ≤ α * (1 + α) + α * σ * δ := by
  rw [inertialLambda_eq (h.alphaSeq_add_delta_sigma_pos n)]
  have hα₀ := h.alphaSeq_nonneg n
  have hα_le := h.alphaSeq_le n
  have hσδ : 0 ≤ σ * δ := mul_nonneg h.sigma_pos.le h.delta_pos.le
  nlinarith

/-- Stepwise Lyapunov dissipation bound
`αSeq n * inertialRho (αSeq n) δ σ - 1 + inertialLambda (αSeq (n + 1)) δ σ ≤ -β` under
`IsAdmissibleParamSchedule`. -/
theorem IsAdmissibleParamSchedule.step_dissipation_le_neg_beta {αSeq : ℕ → ℝ} {α β δ σ : ℝ}
    (h : IsAdmissibleParamSchedule αSeq α β δ σ) (n : ℕ) :
    αSeq n * inertialRho (αSeq n) δ σ - 1 + inertialLambda (αSeq (n + 1)) δ σ ≤ -β := by
  have hden_n : 0 < αSeq n + δ * σ := h.alphaSeq_add_delta_sigma_pos n
  have hden_α : 0 < α + δ * σ := h.alpha_add_delta_sigma_pos
  have hδσ : 0 ≤ δ * σ := mul_nonneg h.delta_pos.le h.sigma_pos.le
  have hrew : αSeq n * inertialRho (αSeq n) δ σ - 1 = -(δ * σ / (αSeq n + δ * σ)) := by
    rw [inertialRho_def]
    field_simp [hden_n.ne']
    ring
  have hdiv_le : δ * σ / (α + δ * σ) ≤ δ * σ / (αSeq n + δ * σ) :=
    div_le_div_of_nonneg_left hδσ hden_n (by linarith [h.alphaSeq_le n])
  have hlam := h.inertialLambda_le (n + 1)
  have hβ := h.beta_bound
  linarith

/-- Concrete strictly positive inertial parameter witness: constant schedule `αSeq = fun _ ↦ 1 / 5`
with `α = 1 / 5`, `β = 1 / 5`, `δ = 8 / 5`, `σ = 1 / 2` satisfies `αSeq n ∈ (0, 1)`, `σ ∈ (0, 1)`,
and `IsAdmissibleParamSchedule`. -/
theorem isAdmissibleParamSchedule_one_fifth :
    (∀ n : ℕ, (fun _ : ℕ ↦ (1 / 5 : ℝ)) n ∈ Ioo (0 : ℝ) 1) ∧
      (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 ∧
      IsAdmissibleParamSchedule (fun _ ↦ 1 / 5) (1 / 5) (1 / 5) (8 / 5) (1 / 2) := by
  rw [isAdmissibleParamSchedule_iff]
  norm_num

/-- Concrete zero-inertia parameter witnesses: `αSeq = 0` is admissible both with `α = 0` and with
`α = 1 / 5` for `β = 1 / 5`, `δ = 8 / 5`, `σ = 1 / 2`. -/
theorem isAdmissibleParamSchedule_zero :
    IsAdmissibleParamSchedule 0 0 (1 / 5) (8 / 5) (1 / 2) ∧
      IsAdmissibleParamSchedule 0 (1 / 5) (1 / 5) (8 / 5) (1 / 2) := by
  simp only [isAdmissibleParamSchedule_iff, Pi.zero_apply]
  norm_num

end InertialParameters

/-! ### Projected Residual Mapping -/

section ResidualMapping

variable {H : Type*} [NormedAddCommGroup H]

/-- Projected variational inequality residual `r(x) = x - P_C(x - F x)` associated with a subset
`C : Set H` and operator `F : H → H`. -/
noncomputable def viResidual (C : Set H) (F : H → H) (x : H) : H :=
  x - Metric.nearestPointProj C (x - F x)

theorem viResidual_def (C : Set H) (F : H → H) (x : H) :
    viResidual C F x = x - Metric.nearestPointProj C (x - F x) := by rfl

@[simp, grind =]
theorem viResidual_apply (C : Set H) (F : H → H) (x : H) :
    viResidual C F x = x - Metric.nearestPointProj C (x - F x) := by rfl

section InnerProductResidual

variable [InnerProductSpace ℝ H]

/-- In a complete real inner product space, for any nonempty closed convex subset `C`, the residual
`viResidual C F x` vanishes if and only if `x` belongs to `GameTheory.viSolSet C F`. -/
theorem viResidual_eq_zero_iff_mem_viSolSet [CompleteSpace H] {C : Set H} (hC_ne : C.Nonempty)
    (hC_closed : IsClosed C) (hC_conv : Convex ℝ C) {F : H → H} {x : H} :
    viResidual C F x = 0 ↔ x ∈ GameTheory.viSolSet C F := by
  rw [viResidual_def, sub_eq_zero, eq_comm,
    mem_viSolSet_iff_nearestPointProj_eq hC_ne hC_closed hC_conv one_pos, one_smul]

/-- Residual inner-product lower bound: in a complete real inner product space, for a closed convex
set `C`, every feasible point `x ∈ C` satisfies
`‖viResidual C F x‖ ^ 2 ≤ ⟪F x, viResidual C F x⟫_ℝ`. -/
theorem norm_viResidual_sq_le_inner [CompleteSpace H] {C : Set H} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {F : H → H} {x : H} (hx : x ∈ C) :
    ‖viResidual C F x‖ ^ 2 ≤ ⟪F x, viResidual C F x⟫_ℝ := by
  have h := norm_sub_nearestPointProj_sq_le_inner ⟨x, hx⟩ hC_closed hC_conv hx (x - F x)
  rwa [sub_sub_cancel, ← viResidual_def] at h

end InnerProductResidual

end ResidualMapping

/-! ### Armijo Backtracking Line Search and Separating Half-Spaces -/

section ArmijoAndHalfspace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Set of nonnegative integer exponents `m : ℕ` satisfying the Armijo sufficient inner-product
condition
`(σ / 2) * ‖viResidual C F w‖ ^ 2 ≤ ⟪F (w - (γ ^ m) • viResidual C F w), viResidual C F w⟫_ℝ`. -/
@[expose] def armijoSet (C : Set H) (F : H → H) (σ γ : ℝ) (w : H) : Set ℕ :=
  {m : ℕ | (σ / 2) * ‖viResidual C F w‖ ^ 2 ≤
    ⟪F (w - (γ ^ m) • viResidual C F w), viResidual C F w⟫_ℝ}

theorem armijoSet_def (C : Set H) (F : H → H) (σ γ : ℝ) (w : H) :
    armijoSet C F σ γ w =
      {m : ℕ | (σ / 2) * ‖viResidual C F w‖ ^ 2 ≤
        ⟪F (w - (γ ^ m) • viResidual C F w), viResidual C F w⟫_ℝ} := rfl

theorem mem_armijoSet_iff_viResidual {C : Set H} {F : H → H} {σ γ : ℝ} {w : H} {m : ℕ} :
    m ∈ armijoSet C F σ γ w ↔
      (σ / 2) * ‖viResidual C F w‖ ^ 2 ≤
        ⟪F (w - (γ ^ m) • viResidual C F w), viResidual C F w⟫_ℝ := Iff.rfl

@[simp, grind =]
theorem mem_armijoSet_iff {C : Set H} {F : H → H} {σ γ : ℝ} {w : H} {m : ℕ} :
    m ∈ armijoSet C F σ γ w ↔
      (σ / 2) * ‖w - Metric.nearestPointProj C (w - F w)‖ ^ 2 ≤
        ⟪F (w - (γ ^ m) • (w - Metric.nearestPointProj C (w - F w))),
          w - Metric.nearestPointProj C (w - F w)⟫_ℝ := Iff.rfl

/-- Smallest nonnegative integer exponent `m_n = sInf (armijoSet C F σ γ w)` selected by the Armijo
backtracking rule. -/
noncomputable def armijoExp (C : Set H) (F : H → H) (σ γ : ℝ) (w : H) : ℕ :=
  sInf (armijoSet C F σ γ w)

theorem armijoExp_def (C : Set H) (F : H → H) (σ γ : ℝ) (w : H) :
    armijoExp C F σ γ w = sInf (armijoSet C F σ γ w) := by rfl

/-- Armijo step size `η = γ ^ armijoExp C F σ γ w`. -/
noncomputable def armijoStepSize (C : Set H) (F : H → H) (σ γ : ℝ) (w : H) : ℝ :=
  γ ^ armijoExp C F σ γ w

theorem armijoStepSize_def (C : Set H) (F : H → H) (σ γ : ℝ) (w : H) :
    armijoStepSize C F σ γ w = γ ^ armijoExp C F σ γ w := by rfl

@[simp, grind =]
theorem armijoStepSize_apply (C : Set H) (F : H → H) (σ γ : ℝ) (w : H) :
    armijoStepSize C F σ γ w = γ ^ armijoExp C F σ γ w := by rfl

/-- Armijo search point `y = w - armijoStepSize C F σ γ w • viResidual C F w`. -/
noncomputable def armijoPoint (C : Set H) (F : H → H) (σ γ : ℝ) (w : H) : H :=
  w - armijoStepSize C F σ γ w • viResidual C F w

theorem armijoPoint_def (C : Set H) (F : H → H) (σ γ : ℝ) (w : H) :
    armijoPoint C F σ γ w = w - armijoStepSize C F σ γ w • viResidual C F w := by rfl

@[simp, grind =]
theorem armijoPoint_apply (C : Set H) (F : H → H) (σ γ : ℝ) (w : H) :
    armijoPoint C F σ γ w =
      w - (γ ^ armijoExp C F σ γ w) • (w - Metric.nearestPointProj C (w - F w)) := by rfl

/-- Nonnegativity of `armijoStepSize C F σ γ w` when `0 ≤ γ`. -/
theorem armijoStepSize_nonneg {C : Set H} {F : H → H} {σ γ : ℝ} (hγ : 0 ≤ γ) (w : H) :
    0 ≤ armijoStepSize C F σ γ w := pow_nonneg hγ _

/-- Strict positivity of `armijoStepSize C F σ γ w` when `0 < γ`. -/
theorem armijoStepSize_pos {C : Set H} {F : H → H} {σ γ : ℝ} (hγ : 0 < γ) (w : H) :
    0 < armijoStepSize C F σ γ w := pow_pos hγ _

/-- Unit upper bound `armijoStepSize C F σ γ w ≤ 1` when `0 ≤ γ` and `γ ≤ 1`. -/
theorem armijoStepSize_le_one {C : Set H} {F : H → H} {σ γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (w : H) : armijoStepSize C F σ γ w ≤ 1 := pow_le_one₀ hγ₀ hγ₁

/-- Every exponent `m` strictly below `armijoExp C F σ γ w` violates the Armijo inequality. -/
theorem lt_of_lt_armijoExp {C : Set H} {F : H → H} {σ γ : ℝ} {w : H} {m : ℕ}
    (hm : m < armijoExp C F σ γ w) :
    ⟪F (w - (γ ^ m) • viResidual C F w), viResidual C F w⟫_ℝ <
      (σ / 2) * ‖viResidual C F w‖ ^ 2 := by
  rw [armijoExp_def] at hm
  have hnot : m ∉ armijoSet C F σ γ w := fun hmem ↦ hm.not_ge (Nat.sInf_le hmem)
  exact lt_of_not_ge (hnot ∘ mem_armijoSet_iff_viResidual.mpr)

/-- Convex-combination feasibility of Armijo trial points: for `w ∈ C` and `γ ∈ [0, 1]`, every
trial point `w - (γ ^ m) • viResidual C F w` lies in `C`. -/
theorem armijoTrial_mem [CompleteSpace H] {C : Set H} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {F : H → H} {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {w : H} (hw : w ∈ C)
    (m : ℕ) : w - (γ ^ m) • viResidual C F w ∈ C := by
  have hz : Metric.nearestPointProj C (w - F w) ∈ C :=
    nearestPointProj_mem_of_isClosed_convex ⟨w, hw⟩ hC_closed hC_conv (w - F w)
  have hpow₀ : 0 ≤ γ ^ m := pow_nonneg hγ₀ m
  have hpow₁ : γ ^ m ≤ 1 := pow_le_one₀ hγ₀ hγ₁
  have hcomb : w - (γ ^ m) • viResidual C F w =
      (1 - γ ^ m) • w + (γ ^ m) • Metric.nearestPointProj C (w - F w) := by
    rw [viResidual_def, sub_smul, one_smul, smul_sub]
    abel
  rw [hcomb]
  exact hC_conv hw hz (sub_nonneg.mpr hpow₁) hpow₀ (sub_add_cancel 1 (γ ^ m))

/-- Feasibility of the selected Armijo point `armijoPoint C F σ γ w ∈ C` whenever `w ∈ C` and
`γ ∈ [0, 1]`. -/
theorem armijoPoint_mem [CompleteSpace H] {C : Set H} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {F : H → H} {σ γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {w : H}
    (hw : w ∈ C) : armijoPoint C F σ γ w ∈ C := by
  rw [armijoPoint_def, armijoStepSize_def]
  exact armijoTrial_mem hC_closed hC_conv hγ₀ hγ₁ hw _

/-- Finite termination of the Armijo backtracking line search: if `C` is closed and convex, `F` is
continuous on `C`, `σ < 2`, `0 ≤ γ < 1`, and `w ∈ C`, then `armijoSet C F σ γ w` is nonempty. -/
theorem armijoSet_nonempty [CompleteSpace H] {C : Set H} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {F : H → H} (hF_cont : ContinuousOn F C) {σ γ : ℝ}
    (hσ : σ < 2) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {w : H} (hw : w ∈ C) :
    (armijoSet C F σ γ w).Nonempty := by
  set r := viResidual C F w
  by_cases hr : r = 0
  · refine ⟨0, mem_armijoSet_iff_viResidual.mpr ?_⟩
    change (σ / 2) * ‖r‖ ^ 2 ≤ ⟪F (w - (γ ^ 0) • r), r⟫_ℝ
    rw [hr]
    simp
  · have hr_sq : 0 < ‖r‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hr)
    have hstrict : (σ / 2) * ‖r‖ ^ 2 < ⟪F w, r⟫_ℝ := by
      have h1 : (σ / 2) * ‖r‖ ^ 2 < 1 * ‖r‖ ^ 2 :=
        mul_lt_mul_of_pos_right (by linarith) hr_sq
      linarith [norm_viResidual_sq_le_inner hC_closed hC_conv (F := F) hw]
    let u : ℕ → H := fun m ↦ w - (γ ^ m) • r
    have hpow : Tendsto (fun m : ℕ ↦ γ ^ m) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁
    have hu_lim : Tendsto u atTop (𝓝 w) := by
      simpa [u] using tendsto_const_nhds.sub (hpow.smul_const r)
    have hu_mem : ∀ m, u m ∈ C := armijoTrial_mem hC_closed hC_conv hγ₀ hγ₁.le hw
    have hu_within : Tendsto u atTop (𝓝[C] w) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Eventually.of_forall hu_mem⟩
    have hF_lim : Tendsto (fun m ↦ F (u m)) atTop (𝓝 (F w)) :=
      (hF_cont w hw).tendsto.comp hu_within
    have hinner_lim : Tendsto (fun m ↦ ⟪F (u m), r⟫_ℝ) atTop (𝓝 ⟪F w, r⟫_ℝ) :=
      hF_lim.inner tendsto_const_nhds
    obtain ⟨m, hm⟩ := (hinner_lim.eventually (Ioi_mem_nhds hstrict)).exists
    exact ⟨m, mem_armijoSet_iff_viResidual.mpr hm.le⟩

/-- Under `ContinuousOn F C`, `σ < 2`, `0 ≤ γ < 1`, and `w ∈ C`, the minimal exponent
`armijoExp C F σ γ w` belongs to `armijoSet C F σ γ w`. -/
theorem armijoExp_mem_armijoSet [CompleteSpace H] {C : Set H} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {F : H → H} (hF_cont : ContinuousOn F C) {σ γ : ℝ}
    (hσ : σ < 2) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {w : H} (hw : w ∈ C) :
    armijoExp C F σ γ w ∈ armijoSet C F σ γ w :=
  Nat.sInf_mem (armijoSet_nonempty hC_closed hC_conv hF_cont hσ hγ₀ hγ₁ hw)

/-- Sufficient inner-product bound `(σ / 2) * ‖viResidual C F w‖ ^ 2 ≤ ⟪F (armijoPoint C F σ γ w),
viResidual C F w⟫_ℝ` satisfied by the Armijo point when `w ∈ C`. -/
theorem armijoPoint_inner_ge [CompleteSpace H] {C : Set H} (hC_closed : IsClosed C)
    (hC_conv : Convex ℝ C) {F : H → H} (hF_cont : ContinuousOn F C) {σ γ : ℝ}
    (hσ : σ < 2) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {w : H} (hw : w ∈ C) :
    (σ / 2) * ‖viResidual C F w‖ ^ 2 ≤
      ⟪F (armijoPoint C F σ γ w), viResidual C F w⟫_ℝ := by
  rw [armijoPoint_def, armijoStepSize_def]
  exact mem_armijoSet_iff_viResidual.mp
    (armijoExp_mem_armijoSet hC_closed hC_conv hF_cont hσ hγ₀ hγ₁ hw)

/-- Affine separating functional `h_y(x) = ⟪F y, x - y⟫_ℝ` anchored at `y : H`. -/
@[expose] def sepFunc (F : H → H) (y x : H) : ℝ := ⟪F y, x - y⟫_ℝ

theorem sepFunc_def (F : H → H) (y x : H) : sepFunc F y x = ⟪F y, x - y⟫_ℝ := rfl

@[simp, grind =]
theorem sepFunc_apply (F : H → H) (y x : H) : sepFunc F y x = ⟪F y, x - y⟫_ℝ := rfl

/-- Global `‖F y‖`-Lipschitz bound `|sepFunc F y u - sepFunc F y v| ≤ ‖F y‖ * ‖u - v‖` for the
affine separating functional `sepFunc F y`. -/
theorem abs_sepFunc_sub_le (F : H → H) (y u v : H) :
    |sepFunc F y u - sepFunc F y v| ≤ ‖F y‖ * ‖u - v‖ := by
  rw [sepFunc_def, sepFunc_def, ← inner_sub_right]
  have hsub : (u - y) - (v - y) = u - v := by abel
  rw [hsub]
  exact abs_real_inner_le_norm (F y) (u - v)

/-- Separating closed half-space `{x : H | sepFunc F y x ≤ 0}` anchored at `y : H`. -/
@[expose] def sepHalfspaceAt (F : H → H) (y : H) : Set H := {x : H | sepFunc F y x ≤ 0}

theorem sepHalfspaceAt_def (F : H → H) (y : H) :
    sepHalfspaceAt F y = {x : H | sepFunc F y x ≤ 0} := rfl

theorem mem_sepHalfspaceAt_iff_sepFunc {F : H → H} {y x : H} :
    x ∈ sepHalfspaceAt F y ↔ sepFunc F y x ≤ 0 := Iff.rfl

@[simp, grind =]
theorem mem_sepHalfspaceAt_iff {F : H → H} {y x : H} :
    x ∈ sepHalfspaceAt F y ↔ ⟪F y, x - y⟫_ℝ ≤ 0 := Iff.rfl

/-- The anchor `y` belongs to `sepHalfspaceAt F y`. -/
theorem self_mem_sepHalfspaceAt (F : H → H) (y : H) : y ∈ sepHalfspaceAt F y := by simp

/-- Every separating half-space `sepHalfspaceAt F y` is nonempty. -/
theorem sepHalfspaceAt_nonempty (F : H → H) (y : H) : (sepHalfspaceAt F y).Nonempty :=
  ⟨y, self_mem_sepHalfspaceAt F y⟩

/-- Every separating half-space `sepHalfspaceAt F y` is closed. -/
theorem isClosed_sepHalfspaceAt (F : H → H) (y : H) : IsClosed (sepHalfspaceAt F y) :=
  isClosed_le (continuous_const.inner (continuous_id.sub continuous_const)) continuous_const

/-- Every separating half-space `sepHalfspaceAt F y` is convex. -/
theorem convex_sepHalfspaceAt (F : H → H) (y : H) : Convex ℝ (sepHalfspaceAt F y) := by
  intro u hu v hv a b ha hb hab
  rw [mem_sepHalfspaceAt_iff] at hu hv ⊢
  have hcomb : a • u + b • v - y = a • (u - y) + b • (v - y) := by
    calc a • u + b • v - y = a • u + b • v - (a + b) • y := by rw [hab, one_smul]
      _ = a • (u - y) + b • (v - y) := by
          rw [add_smul, smul_sub, smul_sub]
          abel
  rw [hcomb, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha hu) (mul_nonpos_of_nonneg_of_nonpos hb hv)

end ArmijoAndHalfspace

/-! ### Inertial Projection-Type Iteration: Affine-Feasible and Ambient Sequences -/

section AlgorithmSequences

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Affine-feasible iterate sequence $\{x_n\}_{n \ge 0}$ generated by the inertial projection-type
algorithm with initial condition $x_0 = x_1$ and half-space intersection step
$x_{n+1} = P_{C \cap C_n}(w_n)$ for $n \ge 1$. -/
noncomputable def algSeq (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) (n : ℕ) : H :=
  ((Nat.rec (motive := fun _ ↦ H × H) (x₀, x₀) fun k p ↦
    let w := p.2 + αSeq (k + 1) • (p.2 - p.1)
    (p.2, Metric.nearestPointProj (C ∩ sepHalfspaceAt F (armijoPoint C F σ γ w)) w)) n).1

private noncomputable def algPair (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) :
    ℕ → H × H :=
  Nat.rec (motive := fun _ ↦ H × H) (x₀, x₀) fun k p ↦
    let w := p.2 + αSeq (k + 1) • (p.2 - p.1)
    (p.2, Metric.nearestPointProj (C ∩ sepHalfspaceAt F (armijoPoint C F σ γ w)) w)

private lemma algPair_succ (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) (k : ℕ) :
    algPair C F αSeq σ γ x₀ (k + 1) =
      let w := (algPair C F αSeq σ γ x₀ k).2 +
        αSeq (k + 1) • ((algPair C F αSeq σ γ x₀ k).2 - (algPair C F αSeq σ γ x₀ k).1)
      ((algPair C F αSeq σ γ x₀ k).2,
        Metric.nearestPointProj (C ∩ sepHalfspaceAt F (armijoPoint C F σ γ w)) w) := rfl

/-- Inertial extrapolation sequence $w_n = x_n + \alpha_n (x_n - x_{n-1})$ associated with
`algSeq`. -/
noncomputable def algW (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) (n : ℕ) : H :=
  algSeq C F αSeq σ γ x₀ n +
    αSeq n • (algSeq C F αSeq σ γ x₀ n - algSeq C F αSeq σ γ x₀ (n - 1))

theorem algW_def (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) (n : ℕ) :
    algW C F αSeq σ γ x₀ n =
      algSeq C F αSeq σ γ x₀ n +
        αSeq n • (algSeq C F αSeq σ γ x₀ n - algSeq C F αSeq σ γ x₀ (n - 1)) := by rfl

@[grind =]
theorem algW_apply (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) (n : ℕ) :
    algW C F αSeq σ γ x₀ n =
      algSeq C F αSeq σ γ x₀ n +
        αSeq n • (algSeq C F αSeq σ γ x₀ n - algSeq C F αSeq σ γ x₀ (n - 1)) := by rfl

/-- Projected forward step $z_n = P_C(w_n - F(w_n))$ associated with `algSeq`. -/
noncomputable def algZ (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) (n : ℕ) : H :=
  Metric.nearestPointProj C (algW C F αSeq σ γ x₀ n - F (algW C F αSeq σ γ x₀ n))

theorem algZ_def (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) (n : ℕ) :
    algZ C F αSeq σ γ x₀ n =
      Metric.nearestPointProj C (algW C F αSeq σ γ x₀ n - F (algW C F αSeq σ γ x₀ n)) := by rfl

@[simp, grind =]
theorem algZ_apply (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) (n : ℕ) :
    algZ C F αSeq σ γ x₀ n =
      Metric.nearestPointProj C (algW C F αSeq σ γ x₀ n - F (algW C F αSeq σ γ x₀ n)) := by rfl

/-- Armijo exponent $m_n$ at $w_n$ along `algSeq`. -/
noncomputable def algM (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) (n : ℕ) : ℕ :=
  armijoExp C F σ γ (algW C F αSeq σ γ x₀ n)

theorem algM_def (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) (n : ℕ) :
    algM C F αSeq σ γ x₀ n = armijoExp C F σ γ (algW C F αSeq σ γ x₀ n) := by rfl

@[simp, grind =]
theorem algM_apply (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) (n : ℕ) :
    algM C F αSeq σ γ x₀ n = armijoExp C F σ γ (algW C F αSeq σ γ x₀ n) := by rfl

/-- Armijo step size $\eta_n = \gamma^{m_n}$ at $w_n$ along `algSeq`. -/
noncomputable def algEta (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) (n : ℕ) : ℝ :=
  armijoStepSize C F σ γ (algW C F αSeq σ γ x₀ n)

theorem algEta_def (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) (n : ℕ) :
    algEta C F αSeq σ γ x₀ n = armijoStepSize C F σ γ (algW C F αSeq σ γ x₀ n) := by rfl

@[simp, grind =]
theorem algEta_apply (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) (n : ℕ) :
    algEta C F αSeq σ γ x₀ n = γ ^ armijoExp C F σ γ (algW C F αSeq σ γ x₀ n) := by rfl

/-- Armijo anchor $y_n = w_n - \eta_n r(w_n)$ along `algSeq`. -/
noncomputable def algY (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) (n : ℕ) : H :=
  armijoPoint C F σ γ (algW C F αSeq σ γ x₀ n)

theorem algY_def (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) (n : ℕ) :
    algY C F αSeq σ γ x₀ n = armijoPoint C F σ γ (algW C F αSeq σ γ x₀ n) := by rfl

@[simp, grind =]
theorem algY_apply (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) (n : ℕ) :
    algY C F αSeq σ γ x₀ n =
      algW C F αSeq σ γ x₀ n -
        (γ ^ armijoExp C F σ γ (algW C F αSeq σ γ x₀ n)) •
          (algW C F αSeq σ γ x₀ n -
            Metric.nearestPointProj C
              (algW C F αSeq σ γ x₀ n - F (algW C F αSeq σ γ x₀ n))) := by rfl

/-- Separating half-space $C_n = \{x : \langle F(y_n), x - y_n\rangle \le 0\}$ at iteration $n$. -/
noncomputable def algHalfspace (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H)
    (n : ℕ) : Set H :=
  sepHalfspaceAt F (algY C F αSeq σ γ x₀ n)

theorem algHalfspace_def (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) (n : ℕ) :
    algHalfspace C F αSeq σ γ x₀ n = sepHalfspaceAt F (algY C F αSeq σ γ x₀ n) := by rfl

theorem mem_algHalfspace_iff_sepFunc {C : Set H} {F : H → H} {αSeq : ℕ → ℝ} {σ γ : ℝ} {x₀ x : H}
    {n : ℕ} :
    x ∈ algHalfspace C F αSeq σ γ x₀ n ↔ sepFunc F (algY C F αSeq σ γ x₀ n) x ≤ 0 := Iff.rfl

@[simp, grind =]
theorem mem_algHalfspace_iff {C : Set H} {F : H → H} {αSeq : ℕ → ℝ} {σ γ : ℝ} {x₀ x : H}
    {n : ℕ} :
    x ∈ algHalfspace C F αSeq σ γ x₀ n ↔
      ⟪F (armijoPoint C F σ γ (algW C F αSeq σ γ x₀ n)),
        x - armijoPoint C F σ γ (algW C F αSeq σ γ x₀ n)⟫_ℝ ≤ 0 := by
  simp only [algHalfspace_def, mem_sepHalfspaceAt_iff, algY_def]

@[simp, grind =]
theorem algSeq_zero (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) :
    algSeq C F αSeq σ γ x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem algSeq_one (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) :
    algSeq C F αSeq σ γ x₀ 1 = x₀ := by rfl

@[simp, grind =]
theorem algW_zero (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) :
    algW C F αSeq σ γ x₀ 0 = x₀ := by simp [algW_def]

@[simp, grind =]
theorem algW_one (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) :
    algW C F αSeq σ γ x₀ 1 = x₀ := by simp [algW_def]

/-- Projection recurrence `algSeq C F αSeq σ γ x₀ (n + 1) = P_{C ∩ C_n}(w_n)` for all `1 ≤ n`. -/
theorem algSeq_succ_of_one_le (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) {n : ℕ}
    (hn : 1 ≤ n) :
    algSeq C F αSeq σ γ x₀ (n + 1) =
      Metric.nearestPointProj (C ∩ algHalfspace C F αSeq σ γ x₀ n)
        (algW C F αSeq σ γ x₀ n) := by
  cases n with
  | zero => omega
  | succ _ => rfl

/-- Residual identity `viResidual C F (algW C F αSeq σ γ x₀ n) = algW ... n - algZ ... n`. -/
theorem viResidual_algW (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) (n : ℕ) :
    viResidual C F (algW C F αSeq σ γ x₀ n) =
      algW C F αSeq σ γ x₀ n - algZ C F αSeq σ γ x₀ n := by rfl

/-- Representation `algY C F αSeq σ γ x₀ n = w_n - η_n • (w_n - z_n)`. -/
theorem algY_eq_sub_smul (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) (n : ℕ) :
    algY C F αSeq σ γ x₀ n =
      algW C F αSeq σ γ x₀ n -
        algEta C F αSeq σ γ x₀ n • (algW C F αSeq σ γ x₀ n - algZ C F αSeq σ γ x₀ n) := by rfl

/-- Every separating half-space `algHalfspace C F αSeq σ γ x₀ n` is closed. -/
theorem isClosed_algHalfspace (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) (n : ℕ) :
    IsClosed (algHalfspace C F αSeq σ γ x₀ n) := isClosed_sepHalfspaceAt F _

/-- Every separating half-space `algHalfspace C F αSeq σ γ x₀ n` is convex. -/
theorem convex_algHalfspace (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) (n : ℕ) :
    Convex ℝ (algHalfspace C F αSeq σ γ x₀ n) := convex_sepHalfspaceAt F _

/-- The Armijo anchor `algY C F αSeq σ γ x₀ n` belongs to `algHalfspace C F αSeq σ γ x₀ n`. -/
theorem algY_mem_algHalfspace (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) (n : ℕ) :
    algY C F αSeq σ γ x₀ n ∈ algHalfspace C F αSeq σ γ x₀ n := self_mem_sepHalfspaceAt F _

/-- Literal ambient-half-space iterate sequence generated by projecting $w_n$ onto the
unconstrained half-space $C_n = \{x : \langle F(y_n), x - y_n\rangle \le 0\}$ rather than
$C \cap C_n$. -/
noncomputable def rawAlgSeq (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) (n : ℕ) :
    H :=
  ((Nat.rec (motive := fun _ ↦ H × H) (x₀, x₀) fun k p ↦
    let w := p.2 + αSeq (k + 1) • (p.2 - p.1)
    (p.2, Metric.nearestPointProj (sepHalfspaceAt F (armijoPoint C F σ γ w)) w)) n).1

/-- Inertial extrapolation sequence associated with `rawAlgSeq`. -/
noncomputable def rawAlgW (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) (n : ℕ) : H :=
  rawAlgSeq C F αSeq σ γ x₀ n +
    αSeq n • (rawAlgSeq C F αSeq σ γ x₀ n - rawAlgSeq C F αSeq σ γ x₀ (n - 1))

theorem rawAlgW_def (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) (n : ℕ) :
    rawAlgW C F αSeq σ γ x₀ n =
      rawAlgSeq C F αSeq σ γ x₀ n +
        αSeq n • (rawAlgSeq C F αSeq σ γ x₀ n - rawAlgSeq C F αSeq σ γ x₀ (n - 1)) := by rfl

@[grind =]
theorem rawAlgW_apply (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) (n : ℕ) :
    rawAlgW C F αSeq σ γ x₀ n =
      rawAlgSeq C F αSeq σ γ x₀ n +
        αSeq n • (rawAlgSeq C F αSeq σ γ x₀ n - rawAlgSeq C F αSeq σ γ x₀ (n - 1)) := by rfl

@[simp, grind =]
theorem rawAlgSeq_zero (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) :
    rawAlgSeq C F αSeq σ γ x₀ 0 = x₀ := by rfl

@[simp, grind =]
theorem rawAlgSeq_one (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) :
    rawAlgSeq C F αSeq σ γ x₀ 1 = x₀ := by rfl

@[simp, grind =]
theorem rawAlgW_zero (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) :
    rawAlgW C F αSeq σ γ x₀ 0 = x₀ := by simp [rawAlgW_def]

@[simp, grind =]
theorem rawAlgW_one (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) :
    rawAlgW C F αSeq σ γ x₀ 1 = x₀ := by simp [rawAlgW_def]

/-- Ambient half-space recurrence for `rawAlgSeq` when `1 ≤ n`. -/
theorem rawAlgSeq_succ_of_one_le (C : Set H) (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H)
    {n : ℕ} (hn : 1 ≤ n) :
    rawAlgSeq C F αSeq σ γ x₀ (n + 1) =
      Metric.nearestPointProj
        (sepHalfspaceAt F (armijoPoint C F σ γ (rawAlgW C F αSeq σ γ x₀ n)))
        (rawAlgW C F αSeq σ γ x₀ n) := by
  cases n with
  | zero => omega
  | succ _ => rfl

/-- When the feasible set is the entire space `Set.univ`, `algSeq` coincides identically with the
ambient sequence `rawAlgSeq`. -/
theorem algSeq_univ_eq_rawAlgSeq (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) :
    algSeq univ F αSeq σ γ x₀ = rawAlgSeq univ F αSeq σ γ x₀ := by
  funext n
  simp only [algSeq, rawAlgSeq, univ_inter]

/-- When the feasible set is `Set.univ`, `algW` coincides identically with `rawAlgW`. -/
theorem algW_univ_eq_rawAlgW (F : H → H) (αSeq : ℕ → ℝ) (σ γ : ℝ) (x₀ : H) :
    algW univ F αSeq σ γ x₀ = rawAlgW univ F αSeq σ γ x₀ := by
  funext n
  simp [algW_def, rawAlgW_def, algSeq_univ_eq_rawAlgSeq]

end AlgorithmSequences

/-! ### Affine Feasibility, Domain Congruence, and Separating Half-Space Estimates -/

section AffineFeasibilityAndLemma34

private lemma affine_extrapolation_mem {H : Type*} [AddCommGroup H] [Module ℝ H]
    {C : AffineSubspace ℝ H} {u v : H} (hu : u ∈ C) (hv : v ∈ C) (a : ℝ) :
    u + a • (u - v) ∈ C := by
  have hdir : a • (u -ᵥ v) ∈ C.direction :=
    C.direction.smul_mem a (AffineSubspace.vsub_mem_direction hu hv)
  have hvadd : (a • (u -ᵥ v)) +ᵥ u ∈ C := AffineSubspace.vadd_mem_of_mem_direction hdir hu
  simpa [vsub_eq_sub, vadd_eq_add, add_comm] using hvadd

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma algPair_mem {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H))
    {F : H → H} {αSeq : ℕ → ℝ} {σ γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {x₀ : H} (hx₀ : x₀ ∈ C) :
    ∀ k, (algPair (C : Set H) F αSeq σ γ x₀ k).1 ∈ C ∧
      (algPair (C : Set H) F αSeq σ γ x₀ k).2 ∈ C := by
  intro k
  induction k with
  | zero => exact ⟨hx₀, hx₀⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    set w := (algPair (C : Set H) F αSeq σ γ x₀ k).2 +
      αSeq (k + 1) • ((algPair (C : Set H) F αSeq σ γ x₀ k).2 -
        (algPair (C : Set H) F αSeq σ γ x₀ k).1)
    have hw : w ∈ (C : Set H) := affine_extrapolation_mem ih.2 ih.1 (αSeq (k + 1))
    set y := armijoPoint (C : Set H) F σ γ w
    have hyC : y ∈ (C : Set H) := armijoPoint_mem hC_closed C.convex hγ₀ hγ₁ hw
    have hyK : y ∈ (C : Set H) ∩ sepHalfspaceAt F y := ⟨hyC, self_mem_sepHalfspaceAt F y⟩
    have hK_closed : IsClosed ((C : Set H) ∩ sepHalfspaceAt F y) :=
      hC_closed.inter (isClosed_sepHalfspaceAt F y)
    have hK_conv : Convex ℝ ((C : Set H) ∩ sepHalfspaceAt F y) :=
      C.convex.inter (convex_sepHalfspaceAt F y)
    exact (nearestPointProj_mem_of_isClosed_convex ⟨y, hyK⟩ hK_closed hK_conv w).1

/-- Affine feasibility of `algSeq`: for any closed affine subspace `C`, starting point `x₀ ∈ C`,
and `γ ∈ [0, 1]`, every iterate `algSeq (C : Set H) F αSeq σ γ x₀ n` belongs to `C`. -/
theorem algSeq_mem {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    {αSeq : ℕ → ℝ} {σ γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {x₀ : H} (hx₀ : x₀ ∈ C) (n : ℕ) :
    algSeq (C : Set H) F αSeq σ γ x₀ n ∈ (C : Set H) :=
  (algPair_mem hC_closed hγ₀ hγ₁ hx₀ n).1

/-- Affine feasibility of inertial extrapolation points: every `algW (C : Set H) F αSeq σ γ x₀ n`
belongs to `(C : Set H)`. -/
theorem algW_mem {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    {αSeq : ℕ → ℝ} {σ γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {x₀ : H} (hx₀ : x₀ ∈ C) (n : ℕ) :
    algW (C : Set H) F αSeq σ γ x₀ n ∈ (C : Set H) :=
  affine_extrapolation_mem (algSeq_mem hC_closed hγ₀ hγ₁ hx₀ n)
    (algSeq_mem hC_closed hγ₀ hγ₁ hx₀ (n - 1)) (αSeq n)

/-- Feasibility of the projected forward point `algZ (C : Set H) F αSeq σ γ x₀ n ∈ (C : Set H)`. -/
theorem algZ_mem {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    {αSeq : ℕ → ℝ} {σ γ : ℝ} {x₀ : H} (hx₀ : x₀ ∈ C) (n : ℕ) :
    algZ (C : Set H) F αSeq σ γ x₀ n ∈ (C : Set H) :=
  nearestPointProj_mem_of_isClosed_convex ⟨x₀, hx₀⟩ hC_closed C.convex _

/-- Feasibility of the Armijo anchor `algY (C : Set H) F αSeq σ γ x₀ n ∈ (C : Set H)`. -/
theorem algY_mem {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H)) {F : H → H}
    {αSeq : ℕ → ℝ} {σ γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {x₀ : H} (hx₀ : x₀ ∈ C) (n : ℕ) :
    algY (C : Set H) F αSeq σ γ x₀ n ∈ (C : Set H) :=
  armijoPoint_mem hC_closed C.convex hγ₀ hγ₁ (algW_mem hC_closed hγ₀ hγ₁ hx₀ n)

/-- Nonemptiness of `(C : Set H) ∩ algHalfspace (C : Set H) F αSeq σ γ x₀ n` witnessed by
`algY`. -/
theorem inter_algHalfspace_nonempty {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H))
    {F : H → H} {αSeq : ℕ → ℝ} {σ γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {x₀ : H} (hx₀ : x₀ ∈ C)
    (n : ℕ) :
    ((C : Set H) ∩ algHalfspace (C : Set H) F αSeq σ γ x₀ n).Nonempty :=
  ⟨algY (C : Set H) F αSeq σ γ x₀ n, algY_mem hC_closed hγ₀ hγ₁ hx₀ n,
    algY_mem_algHalfspace (C : Set H) F αSeq σ γ x₀ n⟩

/-- Membership of `algSeq (C : Set H) F αSeq σ γ x₀ (n + 1)` in
`(C : Set H) ∩ algHalfspace (C : Set H) F αSeq σ γ x₀ n` for `1 ≤ n`. -/
theorem algSeq_succ_mem_inter_algHalfspace {C : AffineSubspace ℝ H}
    (hC_closed : IsClosed (C : Set H)) {F : H → H} {αSeq : ℕ → ℝ} {σ γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ ≤ 1) {x₀ : H} (hx₀ : x₀ ∈ C) {n : ℕ} (hn : 1 ≤ n) :
    algSeq (C : Set H) F αSeq σ γ x₀ (n + 1) ∈
      (C : Set H) ∩ algHalfspace (C : Set H) F αSeq σ γ x₀ n := by
  rw [algSeq_succ_of_one_le _ _ _ _ _ _ hn]
  exact nearestPointProj_mem_of_isClosed_convex
    (inter_algHalfspace_nonempty hC_closed hγ₀ hγ₁ hx₀ n)
    (hC_closed.inter (isClosed_algHalfspace _ _ _ _ _ _ n))
    (C.convex.inter (convex_algHalfspace _ _ _ _ _ _ n)) _

/-- Domain congruence of `algSeq`: if two ambient operators `F₁` and `F₂` agree on a closed affine
subspace `C`, then `algSeq` started from any `x₀ ∈ C` with `γ ∈ [0, 1]` generates identical
sequences for `F₁` and `F₂`. -/
theorem algSeq_congr_on {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H))
    {F₁ F₂ : H → H} (hF : EqOn F₁ F₂ (C : Set H)) {αSeq : ℕ → ℝ} {σ γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {x₀ : H} (hx₀ : x₀ ∈ C) :
    algSeq (C : Set H) F₁ αSeq σ γ x₀ = algSeq (C : Set H) F₂ αSeq σ γ x₀ := by
  have hpair : ∀ k, algPair (C : Set H) F₁ αSeq σ γ x₀ k =
      algPair (C : Set H) F₂ αSeq σ γ x₀ k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk_mem := algPair_mem (F := F₁) (αSeq := αSeq) (σ := σ) hC_closed hγ₀ hγ₁ hx₀ k
      set w := (algPair (C : Set H) F₁ αSeq σ γ x₀ k).2 +
        αSeq (k + 1) • ((algPair (C : Set H) F₁ αSeq σ γ x₀ k).2 -
          (algPair (C : Set H) F₁ αSeq σ γ x₀ k).1)
      have hw : w ∈ (C : Set H) := affine_extrapolation_mem hk_mem.2 hk_mem.1 (αSeq (k + 1))
      have hr : viResidual (C : Set H) F₁ w = viResidual (C : Set H) F₂ w := by
        rw [viResidual_def, viResidual_def, hF hw]
      have hset : armijoSet (C : Set H) F₁ σ γ w = armijoSet (C : Set H) F₂ σ γ w := by
        ext m
        rw [mem_armijoSet_iff_viResidual, mem_armijoSet_iff_viResidual, ← hr]
        rw [hF (armijoTrial_mem hC_closed C.convex hγ₀ hγ₁ hw m)]
      have hy : armijoPoint (C : Set H) F₁ σ γ w = armijoPoint (C : Set H) F₂ σ γ w := by
        rw [armijoPoint_def, armijoPoint_def, armijoStepSize_def, armijoStepSize_def,
          armijoExp_def, armijoExp_def, hset, hr]
      have hy_mem : armijoPoint (C : Set H) F₂ σ γ w ∈ (C : Set H) :=
        armijoPoint_mem hC_closed C.convex hγ₀ hγ₁ hw
      have hhalf : sepHalfspaceAt F₁ (armijoPoint (C : Set H) F₁ σ γ w) =
          sepHalfspaceAt F₂ (armijoPoint (C : Set H) F₂ σ γ w) := by
        rw [hy]
        ext u
        rw [mem_sepHalfspaceAt_iff, mem_sepHalfspaceAt_iff, hF hy_mem]
      rw [algPair_succ, algPair_succ]
      dsimp only
      rw [← ih, hhalf]
  funext n
  exact congrArg Prod.fst (hpair n)

/-- Separating functional lower bound at `algW`:
`(σ * η_n / 2) * ‖w_n - z_n‖ ^ 2 ≤ h_n(w_n)`. -/
theorem half_mul_norm_sub_sq_le_sepFunc_algW {C : AffineSubspace ℝ H}
    (hC_closed : IsClosed (C : Set H)) {F : H → H} (hF_cont : ContinuousOn F (C : Set H))
    {αSeq : ℕ → ℝ} {σ γ : ℝ} (hσ : σ < 2) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) {x₀ : H} (hx₀ : x₀ ∈ C)
    (n : ℕ) :
    (σ * algEta (C : Set H) F αSeq σ γ x₀ n / 2) *
      ‖algW (C : Set H) F αSeq σ γ x₀ n - algZ (C : Set H) F αSeq σ γ x₀ n‖ ^ 2 ≤
        sepFunc F (algY (C : Set H) F αSeq σ γ x₀ n) (algW (C : Set H) F αSeq σ γ x₀ n) := by
  set w := algW (C : Set H) F αSeq σ γ x₀ n
  set z := algZ (C : Set H) F αSeq σ γ x₀ n
  set η := algEta (C : Set H) F αSeq σ γ x₀ n
  set y := algY (C : Set H) F αSeq σ γ x₀ n
  have hw : w ∈ (C : Set H) := algW_mem hC_closed hγ₀ hγ₁.le hx₀ n
  have harmijo := armijoPoint_inner_ge hC_closed C.convex hF_cont hσ hγ₀ hγ₁ hw
  rw [← algY_def, viResidual_algW] at harmijo
  have hη : 0 ≤ η := armijoStepSize_nonneg hγ₀ w
  have hsub : w - y = η • (w - z) := by
    dsimp only [y]
    rw [algY_eq_sub_smul, sub_sub_cancel]
  rw [sepFunc_def, hsub, real_inner_smul_right]
  calc (σ * η / 2) * ‖w - z‖ ^ 2
      = η * ((σ / 2) * ‖w - z‖ ^ 2) := by ring
    _ ≤ η * ⟪F y, w - z⟫_ℝ := mul_le_mul_of_nonneg_left harmijo hη

/-- Strict positivity `0 < h_n(w_n)` whenever `w_n ≠ z_n`, `0 < σ < 2`, and `0 < γ < 1`. -/
theorem sepFunc_algW_pos_of_ne {C : AffineSubspace ℝ H} (hC_closed : IsClosed (C : Set H))
    {F : H → H} (hF_cont : ContinuousOn F (C : Set H)) {αSeq : ℕ → ℝ} {σ γ : ℝ}
    (hσ₀ : 0 < σ) (hσ₂ : σ < 2) (hγ₀ : 0 < γ) (hγ₁ : γ < 1) {x₀ : H} (hx₀ : x₀ ∈ C) {n : ℕ}
    (hne : algW (C : Set H) F αSeq σ γ x₀ n ≠ algZ (C : Set H) F αSeq σ γ x₀ n) :
    0 < sepFunc F (algY (C : Set H) F αSeq σ γ x₀ n) (algW (C : Set H) F αSeq σ γ x₀ n) := by
  have hη : 0 < algEta (C : Set H) F αSeq σ γ x₀ n := armijoStepSize_pos hγ₀ _
  have hsq : 0 < ‖algW (C : Set H) F αSeq σ γ x₀ n - algZ (C : Set H) F αSeq σ γ x₀ n‖ ^ 2 :=
    sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  have hpos : 0 < (σ * algEta (C : Set H) F αSeq σ γ x₀ n / 2) *
      ‖algW (C : Set H) F αSeq σ γ x₀ n - algZ (C : Set H) F αSeq σ γ x₀ n‖ ^ 2 :=
    mul_pos (half_pos (mul_pos hσ₀ hη)) hsq
  exact hpos.trans_le
    (half_mul_norm_sub_sq_le_sepFunc_algW hC_closed hF_cont hσ₂ hγ₀.le hγ₁ hx₀ n)

/-- For a pseudo-monotone operator `F` on `C`, every solution
`xStar ∈ GameTheory.viSolSet (C : Set H) F` satisfies `sepFunc F (algY ... n) xStar ≤ 0`. -/
theorem sepFunc_le_zero_of_mem_viSolSet_of_pseudoMonotone {C : AffineSubspace ℝ H}
    (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn (C : Set H) F) {αSeq : ℕ → ℝ} {σ γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {x₀ : H} (hx₀ : x₀ ∈ C) {xStar : H}
    (hxStar : xStar ∈ GameTheory.viSolSet (C : Set H) F) (n : ℕ) :
    sepFunc F (algY (C : Set H) F αSeq σ γ x₀ n) xStar ≤ 0 := by
  set y := algY (C : Set H) F αSeq σ γ x₀ n
  have hy : y ∈ (C : Set H) := algY_mem hC_closed hγ₀ hγ₁ hx₀ n
  have hminty := hF_pmon.minty_of_isVariationalInequalitySol
    (GameTheory.mem_viSolSet_iff.mp hxStar) hy
  have hneg : xStar - y = -(y - xStar) := by abel
  rw [sepFunc_def, hneg, inner_neg_right]
  linarith

/-- For a monotone operator `F` on `C`, every solution
`xStar ∈ GameTheory.viSolSet (C : Set H) F` satisfies `sepFunc F (algY ... n) xStar ≤ 0`. -/
theorem sepFunc_le_zero_of_mem_viSolSet {C : AffineSubspace ℝ H}
    (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_mon : GameTheory.IsMonotoneOperatorOn (C : Set H) F) {αSeq : ℕ → ℝ} {σ γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {x₀ : H} (hx₀ : x₀ ∈ C) {xStar : H}
    (hxStar : xStar ∈ GameTheory.viSolSet (C : Set H) F) (n : ℕ) :
    sepFunc F (algY (C : Set H) F αSeq σ γ x₀ n) xStar ≤ 0 :=
  sepFunc_le_zero_of_mem_viSolSet_of_pseudoMonotone hC_closed hF_mon.isPseudoMonotoneOperatorOn
    hγ₀ hγ₁ hx₀ hxStar n

/-- For a pseudo-monotone operator `F` on `C`, every solution
`xStar ∈ GameTheory.viSolSet (C : Set H) F` belongs to
`(C : Set H) ∩ algHalfspace (C : Set H) F αSeq σ γ x₀ n` at every iteration `n`. -/
theorem mem_inter_algHalfspace_of_mem_viSolSet_of_pseudoMonotone {C : AffineSubspace ℝ H}
    (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_pmon : GameTheory.IsPseudoMonotoneOperatorOn (C : Set H) F) {αSeq : ℕ → ℝ} {σ γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {x₀ : H} (hx₀ : x₀ ∈ C) {xStar : H}
    (hxStar : xStar ∈ GameTheory.viSolSet (C : Set H) F) (n : ℕ) :
    xStar ∈ (C : Set H) ∩ algHalfspace (C : Set H) F αSeq σ γ x₀ n :=
  ⟨mem_of_mem_viSolSet hxStar, mem_algHalfspace_iff_sepFunc.mpr
    (sepFunc_le_zero_of_mem_viSolSet_of_pseudoMonotone hC_closed hF_pmon hγ₀ hγ₁ hx₀ hxStar n)⟩

/-- For a monotone operator `F` on `C`, every solution
`xStar ∈ GameTheory.viSolSet (C : Set H) F` belongs to
`(C : Set H) ∩ algHalfspace (C : Set H) F αSeq σ γ x₀ n` at every iteration `n`. -/
theorem mem_inter_algHalfspace_of_mem_viSolSet {C : AffineSubspace ℝ H}
    (hC_closed : IsClosed (C : Set H)) {F : H → H}
    (hF_mon : GameTheory.IsMonotoneOperatorOn (C : Set H) F) {αSeq : ℕ → ℝ} {σ γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {x₀ : H} (hx₀ : x₀ ∈ C) {xStar : H}
    (hxStar : xStar ∈ GameTheory.viSolSet (C : Set H) F) (n : ℕ) :
    xStar ∈ (C : Set H) ∩ algHalfspace (C : Set H) F αSeq σ γ x₀ n :=
  mem_inter_algHalfspace_of_mem_viSolSet_of_pseudoMonotone hC_closed
    hF_mon.isPseudoMonotoneOperatorOn hγ₀ hγ₁ hx₀ hxStar n

end AffineFeasibilityAndLemma34

/-! ### Proper-Affine Counterexample for Unconstrained Half-Space Projection -/

section ProperAffineCounterexample

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private lemma inner_e2 (u v : E2) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

private lemma norm_sq_e2 (u : E2) : ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_e2, sq, sq]

/-- Concrete witness on `EuclideanSpace ℝ (Fin 2)` satisfying all problem and parameter assumptions
with a proper closed affine subspace `C = {u | u 1 = 0}`, a globally monotone Lipschitz operator
`F`, nonempty solution set `GameTheory.viSolSet (C : Set _) F`, and `x₀ ∈ C`, for which the
unconstrained ambient-half-space sequence `rawAlgSeq` leaves `C` at step `2`, has nonzero residual
at `rawAlgW ... 2`, and produces an empty Armijo backtracking set
`armijoSet ... (rawAlgW ... 2) = ∅`. -/
theorem exists_counterexample_rawAlgSeq_proper_affine :
    ∃ (C : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)))
      (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (αSeq : ℕ → ℝ) (α β δ σ γ : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)),
      (C : Set (EuclideanSpace ℝ (Fin 2))).Nonempty ∧
      IsClosed (C : Set (EuclideanSpace ℝ (Fin 2))) ∧
      GameTheory.IsMonotoneOperatorOn univ F ∧
      IsUniformContinuousOnBounded univ F ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈
        GameTheory.viSolSet (C : Set (EuclideanSpace ℝ (Fin 2))) F ∧
      IsAdmissibleParamSchedule αSeq α β δ σ ∧
      (∀ n, αSeq n ∈ Ioo 0 1) ∧
      σ ∈ Ioo 0 1 ∧
      γ ∈ Ioo 0 1 ∧
      x₀ ∈ C ∧
      rawAlgSeq (C : Set (EuclideanSpace ℝ (Fin 2))) F αSeq σ γ x₀ 2 ∉
        (C : Set (EuclideanSpace ℝ (Fin 2))) ∧
      viResidual (C : Set (EuclideanSpace ℝ (Fin 2))) F
        (rawAlgW (C : Set (EuclideanSpace ℝ (Fin 2))) F αSeq σ γ x₀ 2) ≠ 0 ∧
      armijoSet (C : Set (EuclideanSpace ℝ (Fin 2))) F σ γ
        (rawAlgW (C : Set (EuclideanSpace ℝ (Fin 2))) F αSeq σ γ x₀ 2) = ∅ := by
  let S : Submodule ℝ E2 :=
    { carrier := {u : E2 | u 1 = 0}
      add_mem' := fun {a b} ha hb ↦ by
        simp only [mem_ofPred_eq, PiLp.add_apply] at ha hb ⊢
        linarith
      zero_mem' := by simp
      smul_mem' := fun c {a} ha ↦ by
        simp only [mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at ha ⊢
        rw [ha, mul_zero] }
  let C : AffineSubspace ℝ E2 := S.toAffineSubspace
  have hC_coe : (C : Set E2) = {u : E2 | u 1 = 0} := Submodule.coe_toAffineSubspace S
  have hmem_C (u : E2) : u ∈ C ↔ u 1 = 0 := Iff.rfl
  have hC_closed : IsClosed (C : Set E2) := by
    rw [hC_coe]
    exact isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1) continuous_const
  have hC_ne : (C : Set E2).Nonempty := ⟨0, by simp [hC_coe]⟩
  let F : E2 → E2 := fun u ↦ WithLp.toLp 2 ![(1 / 10 : ℝ) * u 0, -1]
  have hF0 (u : E2) : F u 0 = (1 / 10 : ℝ) * u 0 := rfl
  have hF1 (u : E2) : F u 1 = -1 := rfl
  have hF_mon : GameTheory.IsMonotoneOperatorOn univ F := by
    refine GameTheory.isMonotoneOperatorOn_iff.mpr fun u _ v _ ↦ ?_
    rw [inner_e2]
    simp only [PiLp.sub_apply, hF0, hF1]
    have hsq : (1 / 10 : ℝ) * u 0 - 1 / 10 * v 0 = (1 / 10) * (u 0 - v 0) := by ring
    have h1 : (-1 : ℝ) - -1 = 0 := by ring
    rw [hsq, h1, zero_mul, add_zero, mul_assoc]
    exact mul_nonneg (by norm_num) (mul_self_nonneg _)
  have hF_lip : IsLipschitzOperatorOn univ (1 / 10) F := by
    refine isLipschitzOperatorOn_iff.mpr fun u _ v _ ↦ ?_
    have hsq : ‖F u - F v‖ ^ 2 ≤ ((1 / 10 : ℝ) * ‖u - v‖) ^ 2 := by
      rw [norm_sq_e2, mul_pow, norm_sq_e2]
      simp only [PiLp.sub_apply, hF0, hF1]
      nlinarith [sq_nonneg (u 1 - v 1)]
    have hnonneg : 0 ≤ (1 / 10 : ℝ) * ‖u - v‖ := mul_nonneg (by norm_num) (norm_nonneg _)
    nlinarith [norm_nonneg (F u - F v)]
  have hF_uc : IsUniformContinuousOnBounded univ F := hF_lip.isUniformContinuousOnBounded
  have h0_sol : (0 : E2) ∈ GameTheory.viSolSet (C : Set E2) F := by
    refine mem_viSolSet_iff.mpr ⟨by simp [hC_coe], fun y hy ↦ ?_⟩
    rw [hC_coe, mem_ofPred_eq] at hy
    rw [sub_zero, inner_e2]
    simp [hF0, hF1, hy]
  have hproj_C (u : E2) : Metric.nearestPointProj (C : Set E2) u = WithLp.toLp 2 ![u 0, 0] := by
    symm
    refine (eq_nearestPointProj_iff_inner_le_zero hC_ne hC_closed C.convex).mpr ⟨?_, fun y hy ↦ ?_⟩
    · simp [hC_coe]
    · rw [hC_coe, mem_ofPred_eq] at hy
      rw [inner_e2]
      simp [hy]
  let αSeq : ℕ → ℝ := fun _ ↦ 1 / 5
  let x₀ : E2 := WithLp.toLp 2 ![1, 0]
  have hx₀ : x₀ ∈ C := by simp [hmem_C, x₀]
  have hparam := isAdmissibleParamSchedule_one_fifth
  have hr_x₀ : viResidual (C : Set E2) F x₀ = WithLp.toLp 2 ![1 / 10, 0] := by
    rw [viResidual_def, hproj_C]
    ext i
    fin_cases i <;> simp [x₀, hF0]
  have h0_armijo : 0 ∈ armijoSet (C : Set E2) F (1 / 2) (1 / 2) x₀ := by
    rw [mem_armijoSet_iff_viResidual, hr_x₀, pow_zero, one_smul, norm_sq_e2, inner_e2]
    simp only [PiLp.sub_apply, hF0, hF1]
    simp only [x₀, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hexp_x₀ : armijoExp (C : Set E2) F (1 / 2) (1 / 2) x₀ = 0 :=
    Nat.sInf_eq_zero.mpr (Or.inl h0_armijo)
  let y₁ : E2 := WithLp.toLp 2 ![9 / 10, 0]
  have hy₁_eq : armijoPoint (C : Set E2) F (1 / 2) (1 / 2) x₀ = y₁ := by
    rw [armijoPoint_def, armijoStepSize_def, hexp_x₀, pow_zero, one_smul, hr_x₀]
    ext i
    fin_cases i
    · simp only [PiLp.sub_apply, x₀, y₁]
      norm_num
    · simp [x₀, y₁]
  let x₂ : E2 := WithLp.toLp 2 ![100729 / 100810, 90 / 10081]
  have hx₂_proj : Metric.nearestPointProj (sepHalfspaceAt F y₁) x₀ = x₂ := by
    symm
    refine (eq_nearestPointProj_iff_inner_le_zero (sepHalfspaceAt_nonempty F y₁)
      (isClosed_sepHalfspaceAt F y₁) (convex_sepHalfspaceAt F y₁)).mpr ⟨?_, fun u hu ↦ ?_⟩
    · rw [mem_sepHalfspaceAt_iff, inner_e2]
      simp only [PiLp.sub_apply, hF0, hF1, x₂, y₁, Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
    · rw [mem_sepHalfspaceAt_iff, inner_e2] at hu
      simp only [PiLp.sub_apply, hF0, hF1, y₁, Matrix.cons_val_zero, Matrix.cons_val_one] at hu
      rw [inner_e2]
      simp only [PiLp.sub_apply, x₀, x₂, Matrix.cons_val_zero, Matrix.cons_val_one]
      linarith
  have hraw2 : rawAlgSeq (C : Set E2) F αSeq (1 / 2) (1 / 2) x₀ 2 = x₂ := by
    rw [rawAlgSeq_succ_of_one_le _ _ _ _ _ _ le_rfl, rawAlgW_one, hy₁_eq, hx₂_proj]
  have hx₂_notMem : rawAlgSeq (C : Set E2) F αSeq (1 / 2) (1 / 2) x₀ 2 ∉ (C : Set E2) := by
    rw [hraw2, hC_coe, mem_ofPred_eq]
    simp [x₂]
  let w₂ : E2 := rawAlgW (C : Set E2) F αSeq (1 / 2) (1 / 2) x₀ 2
  have hw₂_0 : w₂ 0 = 251782 / 252025 := by
    simp only [w₂, rawAlgW_def, hraw2, αSeq, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul, x₂, x₀, Matrix.cons_val_zero]
    norm_num
  have hw₂_1 : w₂ 1 = 108 / 10081 := by
    simp only [w₂, rawAlgW_def, hraw2, αSeq, PiLp.add_apply, PiLp.smul_apply,
      PiLp.sub_apply, smul_eq_mul, x₂, x₀, Matrix.cons_val_one]
    norm_num
  let r₂ : E2 := viResidual (C : Set E2) F w₂
  have hr₂_0 : r₂ 0 = 251782 / 2520250 := by
    simp only [r₂, viResidual_def, hproj_C, PiLp.sub_apply, hF0, hw₂_0, Matrix.cons_val_zero]
    norm_num
  have hr₂_1 : r₂ 1 = 108 / 10081 := by
    simp only [r₂, viResidual_def, hproj_C, PiLp.sub_apply, hw₂_1, Matrix.cons_val_one]
    norm_num
  have hr₂_ne : r₂ ≠ 0 := by
    intro h0
    have h1 : r₂ 1 = 0 := by simp [h0]
    linarith [hr₂_1]
  have harmijo_empty : armijoSet (C : Set E2) F (1 / 2) (1 / 2) w₂ = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun m hm ↦ ?_
    rw [mem_armijoSet_iff_viResidual] at hm
    change ((1 / 2 : ℝ) / 2) * ‖r₂‖ ^ 2 ≤ ⟪F (w₂ - ((1 / 2 : ℝ) ^ m) • r₂), r₂⟫_ℝ at hm
    have hlhs : 0 ≤ ((1 / 2 : ℝ) / 2) * ‖r₂‖ ^ 2 := by positivity
    rw [inner_e2] at hm
    simp only [hF0, hF1, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hw₂_0, hr₂_0, hr₂_1] at hm
    have hpow : 0 ≤ (1 / 2 : ℝ) ^ m := by positivity
    linarith
  exact ⟨C, F, αSeq, 1 / 5, 1 / 5, 8 / 5, 1 / 2, 1 / 2, x₀, hC_ne, hC_closed, hF_mon, hF_uc,
    h0_sol, hparam.2.2, hparam.1, hparam.2.1, by norm_num, hx₀, hx₂_notMem, hr₂_ne, harmijo_empty⟩

end ProperAffineCounterexample

end Papers.arxiv_2101_09081
