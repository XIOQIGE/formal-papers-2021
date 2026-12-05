module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafal Wisniewski, Manuela L. Bujorianu,
   "Safe Dynamic Programming", arXiv:2109.03307 (arXiv:2109.03307v1),
   https://arxiv.org/abs/2109.03307. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_03307.CountableMarkov
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.Probability.ConditionalProbability

/-!
# Markov Decision Processes, Coupled Path Laws, and Taboo Operators

This module formalizes Section V of Rafal Wisniewski and Manuela L. Bujorianu,
*Safe Dynamic Programming* (`arXiv:2109.03307v1`), in Lean under standard Lean axioms:
stationary stochastic policies and the standard simplex, tensor linearity of the induced transition
matrix, the coupled state-action trajectory measure `mdpPathLaw` with state-marginal equivalence and
the MDP Markov and stationarity identities, and the MDP taboo/Laplacian/Green operators (both
finite-dimensional matrices and countable-state `tsum` kernels).

## Main declarations

* `Papers.«arxiv-2109.03307».Policy`, `Papers.«arxiv-2109.03307».purePolicy`,
  `Papers.«arxiv-2109.03307».policyMatrix`, `Papers.«arxiv-2109.03307».pmfEquivStdSimplex`,
  `Papers.«arxiv-2109.03307».inducedTransition`, `Papers.«arxiv-2109.03307».mdpTransitionMatrix`,
  `Papers.«arxiv-2109.03307».mdpTransitionLinearMap`,
  `Papers.«arxiv-2109.03307».sum_policyMatrix_row_tsum`,
  `Papers.«arxiv-2109.03307».inducedTransition_toReal_eq_tsum`
* `Papers.«arxiv-2109.03307».mdpInitPMF`, `Papers.«arxiv-2109.03307».mdpStepPMF`,
  `Papers.«arxiv-2109.03307».mdpPathLaw`, `Papers.«arxiv-2109.03307».mdpPointLaw`,
  `Papers.«arxiv-2109.03307».mdpPathLaw_map_fst_eq_chainLaw`,
  `Papers.«arxiv-2109.03307».mdpPathLaw_markov_property`,
  `Papers.«arxiv-2109.03307».mdpPathLaw_stationary_control`
* `Papers.«arxiv-2109.03307».mdpTabooMatrix`, `Papers.«arxiv-2109.03307».mdpLaplacian`,
  `Papers.«arxiv-2109.03307».mdpGreenOp`, `Papers.«arxiv-2109.03307».mdpGreenKernel`

## Source correspondence

* `\label{Sec.MDP}` — `Policy`, `purePolicy`, `policyMatrix`, `pmfEquivStdSimplex`,
  `inducedTransition`, `mdpTransitionMatrix`, `mdpTransitionLinearMap`.
* `\label{Markov_MDP}` — `mdpPathLaw`, `mdpPointLaw`, `mdpPathLaw_map_fst_eq_chainLaw`,
  `mdpPathLaw_markov_property`, `mdpPathLaw_stationary_control`.
* `\label{Eq.PolicyMatrix}` — `policyMatrix`, `sum_policyMatrix_row`,
  `sum_policyMatrix_row_tsum`, `sum_controlTransition_row`, `sum_controlTransition_row_tsum`,
  `pmfEquivStdSimplex`.
* `\label{total_TP}` — `inducedTransition_toReal_eq_sum`,
  `inducedTransition_toReal_eq_tsum`, `mdpTransitionMatrix_apply`,
  `mdpTransitionMatrix_apply_tsum`.
* `\label{Eq.PisAffine}` — `mdpTransitionMatrix_eq_diag3_1_tensorContract22`,
  `mdpTransitionMatrix_eq_diag3_1_tensorContract23`, `mdpTransitionLinearMap`.
* `\label{Eq.DefGreen}` — `mdpTabooMatrix`, `mdpLaplacian`, `mdpGreenOp`, `mdpGreenKernel`.

## Formalization notes

* In Section V, `\label{Eq.PisAffine}` writes `P(π) = diag₁(π ⊗_{(2,3)} P_c)`. Because `P_c`
  is indexed as `(i, u, j) ∈ X × U × X` with action `u` in the second slot, contracting the
  second index of `π` against the action index of `P_c` is `\otimes_{(2,2)}`
  (`tensorContract22`); `\otimes_{(2,3)}` (`tensorContract23`) matches the swapped index order
  `(i, j, u)`. Both representations are proved here.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Matrix
open scoped ENNReal Topology

namespace Papers.arxiv_2109_03307

/-! ### Section V: Markov Decision Processes -/

/-- Stationary stochastic policy `π : X → PMF U` mapping each state `i` to an action law `π i`. -/
abbrev Policy (X U : Type*) := X → PMF U

/-- Deterministic (pure) stationary policy `i ↦ δ_{d(i)}` induced by `d : X → U`. -/
def purePolicy {X U : Type*} (d : X → U) : Policy X U := fun i ↦ PMF.pure (d i)
theorem purePolicy_def {X U : Type*} (d : X → U) :
    purePolicy d = fun i ↦ PMF.pure (d i) := by rfl
@[simp, grind =] theorem purePolicy_apply {X U : Type*} (d : X → U) (i : X) :
    purePolicy d i = PMF.pure (d i) := by rfl

/-- Real policy matrix `π_{iu} = (π i u).toReal` (`\label{Eq.PolicyMatrix}`). -/
def policyMatrix {X U : Type*} (π : Policy X U) : Matrix X U ℝ :=
  Matrix.of fun i u ↦ (π i u).toReal
theorem policyMatrix_def {X U : Type*} (π : Policy X U) :
    policyMatrix π = Matrix.of fun i u ↦ (π i u).toReal := by rfl
@[simp, grind =] theorem policyMatrix_apply {X U : Type*} (π : Policy X U) (i : X) (u : U) :
    policyMatrix π i u = (π i u).toReal := by rfl
theorem policyMatrix_nonneg {X U : Type*} (π : Policy X U) (i : X) (u : U) :
    0 ≤ policyMatrix π i u := ENNReal.toReal_nonneg
theorem policyMatrix_le_one {X U : Type*} (π : Policy X U) (i : X) (u : U) :
    policyMatrix π i u ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one (π i) u)

theorem policyMatrix_purePolicy {X U : Type*} [DecidableEq U]
    (d : X → U) (i : X) (u : U) :
    policyMatrix (purePolicy d) i u = if u = d i then 1 else 0 := by
  rw [policyMatrix_apply, purePolicy_apply, PMF.pure_apply]
  by_cases h : u = d i <;> simp [h]

private theorem ennreal_hasSum_toReal_mdp {α : Type*} {f : α → ℝ≥0∞} (hf : ∑' x, f x ≠ ⊤) :
    HasSum (fun x ↦ (f x).toReal) (∑' x, f x).toReal := by
  have hnt : ∀ x, f x ≠ ⊤ := ne_top_of_tsum_ne_top hf
  let g : α → NNReal := fun x ↦ (f x).toNNReal
  have hg_eq : f = fun x ↦ (g x : ℝ≥0∞) := funext fun x ↦ (ENNReal.coe_toNNReal (hnt x)).symm
  have hs : Summable g := ENNReal.tsum_coe_ne_top_iff_summable.1 (hg_eq ▸ hf)
  rw [hg_eq, ← ENNReal.coe_tsum hs, ENNReal.coe_toReal]
  simpa [g] using NNReal.hasSum_coe.2 hs.hasSum

/-- Each row of `policyMatrix π` is summable and sums to `1` over arbitrary `U`
(`\label{Sec.MDP}`, Remark 1). -/
theorem summable_policyMatrix_row {X U : Type*} (π : Policy X U) (i : X) :
    Summable fun u : U ↦ policyMatrix π i u :=
  (ennreal_hasSum_toReal_mdp (by rw [(π i).tsum_coe]; exact ENNReal.one_ne_top)).summable

theorem sum_policyMatrix_row_tsum {X U : Type*} (π : Policy X U) (i : X) :
    ∑' u : U, policyMatrix π i u = 1 := by
  have h := (ennreal_hasSum_toReal_mdp (by rw [(π i).tsum_coe]; exact ENNReal.one_ne_top)).tsum_eq
  simpa [(π i).tsum_coe] using h

/-- Each row of `policyMatrix π` sums to `1` (`\label{Sec.MDP}`, Remark 1). -/
theorem sum_policyMatrix_row {X U : Type*} [Fintype U] (π : Policy X U) (i : X) :
    ∑ u : U, policyMatrix π i u = 1 := by
  simpa [tsum_fintype] using sum_policyMatrix_row_tsum π i

/-- Canonical bijection between `PMF U` and the standard simplex `Convexity.StdSimplex ℝ U`
over a finite action space `U`. -/
def pmfEquivStdSimplex {U : Type*} [Fintype U] : PMF U ≃ Convexity.StdSimplex ℝ U where
  toFun p :=
    { weights := Finsupp.equivFunOnFinite.symm fun u ↦ (p u).toReal
      nonneg := fun u ↦ by simp [ENNReal.toReal_nonneg]
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        have h1 : ∑ u : U, p u = 1 := by simpa [tsum_fintype] using p.tsum_coe
        have h2 := congrArg ENNReal.toReal h1
        rw [ENNReal.toReal_sum (fun u _ ↦ PMF.apply_ne_top p u), ENNReal.toReal_one] at h2
        simpa using h2 }
  invFun w :=
    ⟨fun u ↦ ENNReal.ofReal (w.weights u), by
      have h1 : ∑ u : U, ENNReal.ofReal (w.weights u) = 1 := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ w.weights_nonneg u), w.total_of_fintype,
          ENNReal.ofReal_one]
      simpa [h1] using hasSum_fintype (fun u : U ↦ ENNReal.ofReal (w.weights u))⟩
  left_inv p := PMF.ext fun u ↦ by
    change ENNReal.ofReal (p u).toReal = p u
    exact ENNReal.ofReal_toReal (PMF.apply_ne_top p u)
  right_inv w := Convexity.StdSimplex.ext (Finsupp.ext fun u ↦ by
    change (ENNReal.ofReal (w.weights u)).toReal = w.weights u
    exact ENNReal.toReal_ofReal (w.weights_nonneg u))

@[simp, grind =] theorem pmfEquivStdSimplex_weights_apply {U : Type*} [Fintype U]
    (p : PMF U) (u : U) : (pmfEquivStdSimplex p).weights u = (p u).toReal := by
  change (Finsupp.equivFunOnFinite.symm fun u ↦ (p u).toReal) u = (p u).toReal
  simp

theorem pmfEquivStdSimplex_symm_apply {U : Type*} [Fintype U]
    (w : Convexity.StdSimplex ℝ U) (u : U) :
    (pmfEquivStdSimplex.symm w) u = ENNReal.ofReal (w.weights u) := by
  rfl

theorem policyMatrix_row_mem_range_stdSimplex {X U : Type*} [Finite U]
    (π : Policy X U) (i : X) :
    (fun u ↦ policyMatrix π i u) ∈
      Set.range (fun t : Convexity.StdSimplex ℝ U ↦ (t.weights : U → ℝ)) := by
  have := Fintype.ofFinite U
  exact ⟨pmfEquivStdSimplex (π i), funext fun u ↦ by simp⟩

/-- State transition kernel induced by a stationary policy `π`: `(π i).bind (P_c i)`. -/
def inducedTransition {X U : Type*} (P_c : X → U → PMF X) (π : Policy X U) : X → PMF X :=
  fun i ↦ (π i).bind (P_c i)
theorem inducedTransition_def {X U : Type*} (P_c : X → U → PMF X) (π : Policy X U) :
    inducedTransition P_c π = fun i ↦ (π i).bind (P_c i) := by rfl
@[simp, grind =] theorem inducedTransition_apply {X U : Type*} (P_c : X → U → PMF X)
    (π : Policy X U) (i : X) : inducedTransition P_c π i = (π i).bind (P_c i) := by rfl
theorem inducedTransition_purePolicy {X U : Type*} (P_c : X → U → PMF X)
    (d : X → U) (i : X) : inducedTransition P_c (purePolicy d) i = P_c i (d i) := by
  rw [inducedTransition_apply, purePolicy_apply, PMF.pure_bind]

/-- Countable/arbitrary-action law of total probability for `inducedTransition`
(`\label{total_TP}`). -/
theorem summable_inducedTransition_mul {X U : Type*} (P_c : X → U → PMF X)
    (π : Policy X U) (i j : X) : Summable fun u : U ↦ (π i u).toReal * (P_c i u j).toReal := by
  have hne : ∑' u : U, π i u * P_c i u j ≠ ⊤ := by
    rw [← PMF.bind_apply]; exact PMF.apply_ne_top _ _
  simpa only [ENNReal.toReal_mul] using (ennreal_hasSum_toReal_mdp hne).summable

theorem inducedTransition_toReal_eq_tsum {X U : Type*} (P_c : X → U → PMF X)
    (π : Policy X U) (i j : X) :
    (inducedTransition P_c π i j).toReal = ∑' u : U, (π i u).toReal * (P_c i u j).toReal := by
  have hne : ∑' u : U, π i u * P_c i u j ≠ ⊤ := by
    rw [← PMF.bind_apply]; exact PMF.apply_ne_top _ _
  have hhas := (ennreal_hasSum_toReal_mdp hne).tsum_eq
  rw [inducedTransition_apply, PMF.bind_apply, ← hhas]
  exact tsum_congr fun u ↦ ENNReal.toReal_mul

/-- Law of total probability for the induced transition probabilities (`\label{total_TP}`). -/
theorem inducedTransition_toReal_eq_sum {X U : Type*} [Fintype U]
    (P_c : X → U → PMF X) (π : Policy X U) (i j : X) :
    (inducedTransition P_c π i j).toReal = ∑ u : U, (π i u).toReal * (P_c i u j).toReal := by
  simpa [tsum_fintype] using inducedTransition_toReal_eq_tsum P_c π i j

/-- Transition probability matrix `P(π)` induced by policy `π` (`\label{total_TP}`). -/
def mdpTransitionMatrix {X U : Type*} (P_c : X → U → PMF X) (π : Policy X U) : Matrix X X ℝ :=
  transitionMatrix (inducedTransition P_c π)
theorem mdpTransitionMatrix_def {X U : Type*} (P_c : X → U → PMF X) (π : Policy X U) :
    mdpTransitionMatrix P_c π = transitionMatrix (inducedTransition P_c π) := by rfl
@[simp, grind =] theorem mdpTransitionMatrix_apply_toReal {X U : Type*}
    (P_c : X → U → PMF X) (π : Policy X U) (i j : X) :
    mdpTransitionMatrix P_c π i j = (inducedTransition P_c π i j).toReal := by
  rw [mdpTransitionMatrix_def, transitionMatrix_apply]
theorem mdpTransitionMatrix_apply_tsum {X U : Type*}
    (P_c : X → U → PMF X) (π : Policy X U) (i j : X) :
    mdpTransitionMatrix P_c π i j = ∑' u : U, policyMatrix π i u * (P_c i u j).toReal := by
  rw [mdpTransitionMatrix_apply_toReal, inducedTransition_toReal_eq_tsum]; rfl
theorem mdpTransitionMatrix_apply {X U : Type*} [Fintype U]
    (P_c : X → U → PMF X) (π : Policy X U) (i j : X) :
    mdpTransitionMatrix P_c π i j = ∑ u : U, policyMatrix π i u * (P_c i u j).toReal := by
  rw [mdpTransitionMatrix_apply_toReal, inducedTransition_toReal_eq_sum]; rfl
theorem mdpTransitionMatrix_nonneg {X U : Type*} (P_c : X → U → PMF X) (π : Policy X U)
    (i j : X) : 0 ≤ mdpTransitionMatrix P_c π i j := by
  rw [mdpTransitionMatrix_apply_toReal]; exact ENNReal.toReal_nonneg

/-- Remark 1 on arbitrary state spaces: for each `(i, u)`, the controlled transition weights are
summable and sum to `1` over `X`. -/
theorem summable_controlTransition_row {X U : Type*} (P_c : X → U → PMF X) (i : X) (u : U) :
    Summable fun j : X ↦ (P_c i u j).toReal :=
  (ennreal_hasSum_toReal_mdp (by rw [(P_c i u).tsum_coe]; exact ENNReal.one_ne_top)).summable

theorem sum_controlTransition_row_tsum {X U : Type*} (P_c : X → U → PMF X) (i : X) (u : U) :
    ∑' j : X, (P_c i u j).toReal = 1 := by
  have h := (ennreal_hasSum_toReal_mdp
    (by rw [(P_c i u).tsum_coe]; exact ENNReal.one_ne_top)).tsum_eq
  simpa [(P_c i u).tsum_coe] using h

/-- Remark 1: for each `(i, u)`, the controlled transition weights sum to `1` over `X`. -/
theorem sum_controlTransition_row {X U : Type*} [Fintype X] (P_c : X → U → PMF X) (i : X)
    (u : U) : ∑ j : X, (P_c i u j).toReal = 1 := by
  simpa [tsum_fintype] using sum_controlTransition_row_tsum P_c i u

theorem summable_mdpTransitionMatrix_row {X U : Type*} (P_c : X → U → PMF X)
    (π : Policy X U) (i : X) : Summable fun j : X ↦ mdpTransitionMatrix P_c π i j := by
  simp_rw [mdpTransitionMatrix_apply_toReal]
  exact (ennreal_hasSum_toReal_mdp
    (by rw [(inducedTransition P_c π i).tsum_coe]; exact ENNReal.one_ne_top)).summable

theorem sum_mdpTransitionMatrix_row_tsum {X U : Type*} (P_c : X → U → PMF X)
    (π : Policy X U) (i : X) : ∑' j : X, mdpTransitionMatrix P_c π i j = 1 := by
  simp_rw [mdpTransitionMatrix_apply_toReal]
  have h := (ennreal_hasSum_toReal_mdp
    (by rw [(inducedTransition P_c π i).tsum_coe]; exact ENNReal.one_ne_top)).tsum_eq
  rwa [(inducedTransition P_c π i).tsum_coe, ENNReal.toReal_one] at h

theorem sum_mdpTransitionMatrix_row {X U : Type*} [Fintype X] (P_c : X → U → PMF X)
    (π : Policy X U) (i : X) : ∑ j : X, mdpTransitionMatrix P_c π i j = 1 := by
  simpa [tsum_fintype] using sum_mdpTransitionMatrix_row_tsum P_c π i

/-- Tensor representation of `P(π)` contracting the second index of `π` against the action index
of `P_c` (`\label{Eq.PisAffine}` with slot `(2, 2)`). -/
theorem mdpTransitionMatrix_eq_diag3_1_tensorContract22 {X U : Type*} [Fintype U]
    (P_c : X → U → PMF X) (π : Policy X U) :
    mdpTransitionMatrix P_c π =
      diag3_1 (tensorContract22 (policyMatrix π) fun i u j ↦ (P_c i u j).toReal) := by
  ext i j; rw [mdpTransitionMatrix_apply, diag3_1_tensorContract22_apply]

/-- Swapped-index `\otimes_{(2,3)}` tensor representation matching `\label{Eq.PisAffine}`. -/
theorem mdpTransitionMatrix_eq_diag3_1_tensorContract23 {X U : Type*} [Fintype U]
    (P_c : X → U → PMF X) (π : Policy X U) :
    mdpTransitionMatrix P_c π =
      diag3_1 (tensorContract23 (policyMatrix π) fun i j u ↦ (P_c i u j).toReal) := by
  ext i j; rw [mdpTransitionMatrix_apply, diag3_1_tensorContract23_apply]

/-- Ambient linear operator `M ↦ diag₁(M ⊗_{(2,2)} P_c)` establishing linearity of `π ↦ P(π)`. -/
def mdpTransitionLinearMap {X U : Type*} [Fintype U] (P_c : X → U → PMF X) :
    Matrix X U ℝ →ₗ[ℝ] Matrix X X ℝ where
  toFun M := diag3_1 (tensorContract22 M fun i u j ↦ (P_c i u j).toReal)
  map_add' M₁ M₂ := diag3_1_tensorContract22_add M₁ M₂ _
  map_smul' c M := diag3_1_tensorContract22_smul c M _

@[simp, grind =] theorem mdpTransitionLinearMap_apply {X U : Type*} [Fintype U]
    (P_c : X → U → PMF X) (M : Matrix X U ℝ) (i j : X) :
    mdpTransitionLinearMap P_c M i j = ∑ u : U, M i u * (P_c i u j).toReal := by
  change diag3_1 (tensorContract22 M fun i u j ↦ (P_c i u j).toReal) i j = _
  exact diag3_1_tensorContract22_apply M _ i j

theorem mdpTransitionLinearMap_policyMatrix {X U : Type*} [Fintype U]
    (P_c : X → U → PMF X) (π : Policy X U) :
    mdpTransitionLinearMap P_c (policyMatrix π) = mdpTransitionMatrix P_c π :=
  (mdpTransitionMatrix_eq_diag3_1_tensorContract22 P_c π).symm

section CoupledPathLaw

variable {X U : Type*}

/-- Initial state-action joint PMF `(x, u) ↦ μ(x) π_{xu}` on `X × U`. -/
def mdpInitPMF (μ : PMF X) (π : Policy X U) : PMF (X × U) :=
  μ.bind fun x ↦ (π x).map fun u ↦ (x, u)
theorem mdpInitPMF_def (μ : PMF X) (π : Policy X U) :
    mdpInitPMF μ π = μ.bind fun x ↦ (π x).map fun u ↦ (x, u) := by rfl
@[simp, grind =] theorem mdpInitPMF_apply (μ : PMF X) (π : Policy X U) (x : X) (u : U) :
    mdpInitPMF μ π (x, u) = μ x * π x u := by
  rw [mdpInitPMF_def, PMF.bind_apply]
  refine (tsum_eq_single x (fun x' hx' ↦ ?_)).trans ?_
  · rw [PMF.map_apply, tsum_eq_zero_iff.2 (fun u' ↦ ite_eq_right (fun h ↦
      False.elim (hx' (congrArg Prod.fst h).symm))), mul_zero]
  · rw [PMF.map_apply, tsum_eq_single u (fun u' hu' ↦ ite_eq_right (fun h ↦
      False.elim (hu' (congrArg Prod.snd h).symm)))]
    simp

/-- One-step coupled state-action kernel `(x, u) ↦ ((x', u') ↦ P_c(x, u, x') π_{x'u'})`. -/
def mdpStepPMF (P_c : X → U → PMF X) (π : Policy X U) : X × U → PMF (X × U) :=
  fun xu ↦ (P_c xu.1 xu.2).bind fun x' ↦ (π x').map fun u' ↦ (x', u')
theorem mdpStepPMF_def (P_c : X → U → PMF X) (π : Policy X U) :
    mdpStepPMF P_c π = fun xu ↦ (P_c xu.1 xu.2).bind fun x' ↦ (π x').map fun u' ↦ (x', u') := by
  rfl
@[simp, grind =] theorem mdpStepPMF_apply (P_c : X → U → PMF X) (π : Policy X U)
    (xu : X × U) (x' : X) (u' : U) :
    mdpStepPMF P_c π xu (x', u') = P_c xu.1 xu.2 x' * π x' u' := by
  rw [mdpStepPMF_def, PMF.bind_apply]
  refine (tsum_eq_single x' (fun y hy ↦ ?_)).trans ?_
  · rw [PMF.map_apply, tsum_eq_zero_iff.2 (fun v ↦ ite_eq_right (fun h ↦
      False.elim (hy (congrArg Prod.fst h).symm))), mul_zero]
  · rw [PMF.map_apply, tsum_eq_single u' (fun v hv ↦ ite_eq_right (fun h ↦
      False.elim (hv (congrArg Prod.snd h).symm)))]
    simp

variable [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]
variable [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U]

/-- Coupled state-action path law on `ℕ → X × U` for initial law `μ`, kernel `P_c`, and `π`. -/
def mdpPathLaw (μ : PMF X) (P_c : X → U → PMF X) (π : Policy X U) : Measure (ℕ → X × U) :=
  chainLaw (mdpInitPMF μ π).toMeasure (mdpStepPMF P_c π)
theorem mdpPathLaw_def (μ : PMF X) (P_c : X → U → PMF X) (π : Policy X U) :
    mdpPathLaw μ P_c π = chainLaw (mdpInitPMF μ π).toMeasure (mdpStepPMF P_c π) := by rfl

instance instIsProbabilityMeasureMdpPathLaw (μ : PMF X) (P_c : X → U → PMF X) (π : Policy X U) :
    IsProbabilityMeasure (mdpPathLaw μ P_c π) := by
  rw [mdpPathLaw_def]; infer_instance

/-- Coupled state-action path law started from state `i : X`. -/
def mdpPointLaw (P_c : X → U → PMF X) (π : Policy X U) (i : X) : Measure (ℕ → X × U) :=
  mdpPathLaw (PMF.pure i) P_c π
theorem mdpPointLaw_def (P_c : X → U → PMF X) (π : Policy X U) (i : X) :
    mdpPointLaw P_c π i = mdpPathLaw (PMF.pure i) P_c π := by rfl

instance instIsProbabilityMeasureMdpPointLaw (P_c : X → U → PMF X) (π : Policy X U) (i : X) :
    IsProbabilityMeasure (mdpPointLaw P_c π i) :=
  instIsProbabilityMeasureMdpPathLaw (PMF.pure i) P_c π

omit [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]
  [MeasurableSpace U] [DiscreteMeasurableSpace U] [Countable U] in
private theorem tsum_action_prefix_mdp {n : ℕ} (μ : PMF X) (P_c : X → U → PMF X) (π : Policy X U)
    (w : Fin (n + 1) → X) (f : U → ℝ≥0∞) :
    ∑' u : Fin (n + 1) → U,
      (μ (w 0) * π (w 0) (u 0)) *
        (∏ i : Fin n, P_c (w i.castSucc) (u i.castSucc) (w i.succ) * π (w i.succ) (u i.succ)) *
        f (u (Fin.last n)) =
      (μ (w 0) * ∏ i : Fin n, inducedTransition P_c π (w i.castSucc) (w i.succ)) *
        ∑' a : U, π (w (Fin.last n)) a * f a := by
  induction n generalizing f with
  | zero =>
    let e0 : (Fin 1 → U) ≃ U := ⟨fun u ↦ u 0, fun a _ ↦ a,
      fun u ↦ funext fun i ↦ by rw [Fin.fin_one_eq_zero i], fun _ ↦ rfl⟩
    rw [← e0.tsum_eq]
    simp only [e0, Fin.prod_univ_zero, mul_one, Equiv.coe_fn_mk, Fin.last_zero]
    simp_rw [mul_assoc, ENNReal.tsum_mul_left]
  | succ n ih =>
    let eS : (Fin (n + 2) → U) ≃ (Fin (n + 1) → U) × U :=
      ⟨fun u ↦ (Fin.init u, u (Fin.last (n + 1))), fun p ↦ Fin.snoc p.1 p.2,
        fun u ↦ Fin.snoc_init_self u,
        fun p ↦ Prod.ext (by ext i; simp [Fin.init]) (by simp)⟩
    rw [← eS.symm.tsum_eq, tsum_prod']
    have hsplit : ∀ (u₀ : Fin (n + 1) → U) (a : U),
        (μ (w 0) * π (w 0) (eS.symm (u₀, a) 0)) *
          (∏ i : Fin (n + 1), P_c (w i.castSucc) (eS.symm (u₀, a) i.castSucc) (w i.succ) *
            π (w i.succ) (eS.symm (u₀, a) i.succ)) *
          f (eS.symm (u₀, a) (Fin.last (n + 1))) =
        ((μ (w 0) * π (w 0) (u₀ 0)) *
          (∏ i : Fin n, P_c (w i.castSucc.castSucc) (u₀ i.castSucc) (w i.castSucc.succ) *
            π (w i.castSucc.succ) (u₀ i.succ)) *
          P_c (w (Fin.last n).castSucc) (u₀ (Fin.last n)) (w (Fin.last (n + 1)))) *
          (π (w (Fin.last (n + 1))) a * f a) := fun u₀ a ↦ by
      have h0 : eS.symm (u₀, a) 0 = u₀ 0 := by
        dsimp [eS]; rw [← Fin.castSucc_zero, Fin.snoc_castSucc]
      have hlast : eS.symm (u₀, a) (Fin.last (n + 1)) = a := by simp [eS]
      rw [h0, hlast, Fin.prod_univ_castSucc]
      have hp : ∏ i : Fin n,
          P_c (w i.castSucc.castSucc) (eS.symm (u₀, a) i.castSucc.castSucc) (w i.castSucc.succ) *
            π (w i.castSucc.succ) (eS.symm (u₀, a) i.castSucc.succ) =
          ∏ i : Fin n,
            P_c (w i.castSucc.castSucc) (u₀ i.castSucc) (w i.castSucc.succ) *
              π (w i.castSucc.succ) (u₀ i.succ) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        have h1 : eS.symm (u₀, a) i.castSucc.castSucc = u₀ i.castSucc := by simp [eS]
        have h2 : eS.symm (u₀, a) i.castSucc.succ = u₀ i.succ := by
          dsimp [eS]; rw [← Fin.castSucc_succ, Fin.snoc_castSucc]
        rw [h1, h2]
      have hcs : eS.symm (u₀, a) (Fin.last n).castSucc = u₀ (Fin.last n) := by simp [eS]
      have hsuc : eS.symm (u₀, a) (Fin.last n).succ = a := by
        rw [Fin.succ_last]; simp [eS]
      rw [hp, hcs, hsuc, Fin.succ_last]; ring
    simp_rw [hsplit, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    have ih' := ih (fun k ↦ w k.castSucc)
      (fun b ↦ P_c (w (Fin.last n).castSucc) b (w (Fin.last (n + 1))))
    have hcs_w : ∀ i : Fin n,
        (fun k : Fin (n + 1) ↦ w k.castSucc) i.succ = w i.castSucc.succ := fun i ↦ by
      simp [Fin.castSucc_succ]
    simp only [hcs_w, Fin.castSucc_zero] at ih'
    rw [ih', Fin.prod_univ_castSucc, Fin.succ_last, mul_assoc (μ (w 0))]
    congr 3

/-- **State-marginal equivalence**: pushing forward `mdpPathLaw μ P_c π` along the state
trajectory `ω ↦ (ω t).1` yields `chainLaw μ.toMeasure (inducedTransition P_c π)`. -/
theorem mdpPathLaw_map_fst_eq_chainLaw (μ : PMF X) (P_c : X → U → PMF X) (π : Policy X U) :
    (mdpPathLaw μ P_c π).map (fun ω t ↦ (ω t).1) =
      chainLaw μ.toMeasure (inducedTransition P_c π) := by
  have hm_fst : ∀ t : ℕ, Measurable (fun ω : ℕ → X × U ↦ (ω t).1) := fun t ↦ by fun_prop
  have hlaw : HasLaw (fun ω t ↦ (ω t).1) (chainLaw μ.toMeasure (inducedTransition P_c π))
      (mdpPathLaw μ P_c π) := by
    rw [chainLaw_def, TauCeti.Probability.hasLaw_markovChainLaw_iff_prefixLaw_singleton
      μ.toMeasure (Kernel.ofPMF (inducedTransition P_c π)) (fun t ↦ (hm_fst t).aemeasurable)]
    intro n w
    have hpre : ((fun (ω : ℕ → X × U) (i : Fin (n + 1)) ↦ (ω i.1).1) ⁻¹' {w}) =
        ⋃ u : Fin (n + 1) → U,
          (fun (ω : ℕ → X × U) (i : Fin (n + 1)) ↦ ω i.1) ⁻¹' {fun i ↦ (w i, u i)} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, funext_iff]
      refine ⟨fun h ↦ ⟨fun i ↦ (ω i.1).2, fun i ↦ Prod.ext (h i) rfl⟩, ?_⟩
      rintro ⟨u, hu⟩ i; exact congrArg Prod.fst (hu i)
    have hdisj : Pairwise (Disjoint on fun u : Fin (n + 1) → U ↦
        (fun (ω : ℕ → X × U) (i : Fin (n + 1)) ↦ ω i.1) ⁻¹' {fun i ↦ (w i, u i)}) := by
      intro u₁ u₂ hne; refine Set.disjoint_left.2 fun ω h₁ h₂ ↦ hne (funext fun i ↦ ?_)
      have e1 := congrArg Prod.snd (congrFun h₁ i)
      have e2 := congrArg Prod.snd (congrFun h₂ i)
      exact e1.symm.trans e2
    have hmeas : ∀ u : Fin (n + 1) → U, MeasurableSet
        ((fun (ω : ℕ → X × U) (i : Fin (n + 1)) ↦ ω i.1) ⁻¹' {fun i ↦ (w i, u i)}) := fun u ↦
      (measurableSet_singleton _).preimage (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1)
    rw [TauCeti.Probability.prefixLaw_def, TauCeti.Probability.blockLaw_def,
      Measure.map_apply (measurable_pi_iff.2 fun i ↦ hm_fst i.1) (measurableSet_singleton w),
      hpre, measure_iUnion hdisj hmeas]
    have hterm : ∀ u : Fin (n + 1) → U,
        mdpPathLaw μ P_c π ((fun (ω : ℕ → X × U) (i : Fin (n + 1)) ↦ ω i.1) ⁻¹'
          {fun i ↦ (w i, u i)}) =
        (μ (w 0) * π (w 0) (u 0)) *
          ∏ i : Fin n, P_c (w i.castSucc) (u i.castSucc) (w i.succ) *
            π (w i.succ) (u i.succ) := fun u ↦ by
      rw [← Measure.map_apply (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1)
        (measurableSet_singleton _), mdpPathLaw_def, chainLaw_def]
      have hp := TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton
        (mdpInitPMF μ π).toMeasure (Kernel.ofPMF (mdpStepPMF P_c π)) n (fun i ↦ (w i, u i))
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mdpInitPMF_apply] at hp
      simpa [Kernel.ofPMF_apply_singleton, mdpStepPMF_apply] using hp
    simp_rw [hterm]
    have hsum := tsum_action_prefix_mdp μ P_c π w (fun _ ↦ 1)
    simp only [mul_one] at hsum
    have hpi1 : ∑' a : U, π (w (Fin.last n)) a = 1 := (π (w (Fin.last n))).tsum_coe
    rw [hsum, hpi1, mul_one, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    congr 1; exact Finset.prod_congr rfl fun i _ ↦ (Kernel.ofPMF_apply_singleton _ _ _).symm
  exact hlaw.map_eq

theorem mdpPointLaw_map_fst_eq_chainPointLaw (P_c : X → U → PMF X) (π : Policy X U) (i : X) :
    (mdpPointLaw P_c π i).map (fun ω t ↦ (ω t).1) =
      chainPointLaw (inducedTransition P_c π) i := by
  rw [mdpPointLaw_def, mdpPathLaw_map_fst_eq_chainLaw, PMF.toMeasure_pure, chainLaw_dirac]

private theorem mdpPathLaw_inter_fst_succ (μ : PMF X) (P_c : X → U → PMF X) (π : Policy X U)
    {t : ℕ} {A : Set (ℕ → X × U)} (hA : MeasurableSet[pathFiltration (X × U) t] A)
    (xu : X × U) (j : X) :
    mdpPathLaw μ P_c π (A ∩ {ω | ω t = xu} ∩ {ω | (ω (t + 1)).1 = j}) =
      mdpPathLaw μ P_c π (A ∩ {ω | ω t = xu}) * P_c xu.1 xu.2 j := by
  let B : Set (ℕ → X × U) := A ∩ {ω | ω t = xu}
  have hB : MeasurableSet[pathFiltration (X × U) t] B :=
    hA.inter ((adapted_coord (X × U) t) (measurableSet_singleton xu))
  have hunion : B ∩ {ω | (ω (t + 1)).1 = j} = ⋃ u' : U, B ∩ {ω | ω (t + 1) = (j, u')} := by
    ext ω; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨(ω (t + 1)).2, h1, Prod.ext h2 rfl⟩, ?_⟩
    rintro ⟨u', h1, h2⟩; exact ⟨h1, congrArg Prod.fst h2⟩
  have hdisj : Pairwise (Disjoint on fun u' : U ↦ B ∩ {ω | ω (t + 1) = (j, u')}) := by
    intro u₁ u₂ hne; refine Set.disjoint_left.2 fun ω h₁ h₂ ↦ hne ?_
    exact congrArg Prod.snd (h₁.2.symm.trans h₂.2)
  have hmeas : ∀ u' : U, MeasurableSet (B ∩ {ω | ω (t + 1) = (j, u')}) := fun u' ↦
    ((pathFiltration (X × U)).le t _ hB).inter
      ((measurableSet_singleton (j, u')).preimage (measurable_pi_apply (t + 1)))
  rw [hunion, measure_iUnion hdisj hmeas]
  have hstep : ∀ u' : U,
      mdpPathLaw μ P_c π (B ∩ {ω | ω (t + 1) = (j, u')}) =
        mdpPathLaw μ P_c π B * (P_c xu.1 xu.2 j * π j u') := fun u' ↦ by
    rw [mdpPathLaw_def, chainLaw_inter_eval_succ _ _ hB (j, u')]
    refine (tsum_eq_single xu (fun y hy ↦ ?_)).trans ?_
    · have hempty : B ∩ {ω | ω t = y} = ∅ := by
        ext ω; simp only [B, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_and]; exact fun h hy' ↦ hy (hy'.symm.trans h.2)
      simp [hempty]
    · have hinter : B ∩ {ω | ω t = xu} = B := by
        ext ω; simp only [B, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
      rw [hinter, mdpStepPMF_apply]
  simp_rw [hstep, ENNReal.tsum_mul_left, (π j).tsum_coe, mul_one]; rfl

/-- **MDP Markov property** (`\label{Markov_MDP}`): conditioned on the full state-action history
up to time `t`, the law of `X_{t+1} = j` equals the transition weight `P_c i_t u_t j` and agrees
with conditioning only on `(X_t, U_t) = (i_t, u_t)`. -/
theorem mdpPathLaw_markov_property (μ : PMF X) (P_c : X → U → PMF X) (π : Policy X U)
    {t : ℕ} (hist : Fin (t + 1) → X × U) (j : X)
    (hc : mdpPathLaw μ P_c π {ω | ∀ k : Fin (t + 1), ω k.1 = hist k} ≠ 0) :
    (mdpPathLaw μ P_c π)[{ω | (ω (t + 1)).1 = j} | {ω | ∀ k : Fin (t + 1), ω k.1 = hist k}] =
        P_c (hist (Fin.last t)).1 (hist (Fin.last t)).2 j ∧
      (mdpPathLaw μ P_c π)[{ω | (ω (t + 1)).1 = j} | {ω | ∀ k : Fin (t + 1), ω k.1 = hist k}] =
        (mdpPathLaw μ P_c π)[{ω | (ω (t + 1)).1 = j} | {ω | ω t = hist (Fin.last t)}] := by
  let Hhist : Set (ℕ → X × U) := {ω | ∀ k : Fin (t + 1), ω k.1 = hist k}
  let Hstep : Set (ℕ → X × U) := {ω | ω t = hist (Fin.last t)}
  have hsub : Hhist ⊆ Hstep := fun ω hω ↦ hω (Fin.last t)
  have hcstep : mdpPathLaw μ P_c π Hstep ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.2 hc) (measure_mono hsub))
  have hm_hist : MeasurableSet[pathFiltration (X × U) t] Hhist := by
    rw [show Hhist = ⋂ k : Fin (t + 1), (fun ω : ℕ → X × U ↦ ω k.1) ⁻¹' {hist k} by
      ext ω; simp [Hhist]]
    exact MeasurableSet.iInter fun k ↦ (pathFiltration (X × U)).mono (Nat.lt_succ_iff.1 k.2) _
      ((adapted_coord (X × U) k.1) (measurableSet_singleton (hist k)))
  have hm_step : MeasurableSet[pathFiltration (X × U) t] Hstep :=
    (adapted_coord (X × U) t) (measurableSet_singleton (hist (Fin.last t)))
  have h1 : (mdpPathLaw μ P_c π)[{ω | (ω (t + 1)).1 = j} | Hhist] =
      P_c (hist (Fin.last t)).1 (hist (Fin.last t)).2 j := by
    rw [ProbabilityTheory.cond_apply ((pathFiltration (X × U)).le t _ hm_hist)]
    have hH : Hhist ∩ {ω | (ω (t + 1)).1 = j} = Hhist ∩ Hstep ∩ {ω | (ω (t + 1)).1 = j} := by
      rw [Set.inter_eq_self_of_subset_left hsub]
    rw [hH, mdpPathLaw_inter_fst_succ μ P_c π hm_hist (hist (Fin.last t)) j,
      Set.inter_eq_self_of_subset_left hsub, ← mul_assoc,
      ENNReal.inv_mul_cancel hc (measure_ne_top _ _), one_mul]
  have h2 : (mdpPathLaw μ P_c π)[{ω | (ω (t + 1)).1 = j} | Hstep] =
      P_c (hist (Fin.last t)).1 (hist (Fin.last t)).2 j := by
    rw [ProbabilityTheory.cond_apply ((pathFiltration (X × U)).le t _ hm_step)]
    have hS := mdpPathLaw_inter_fst_succ μ P_c π (t := t) MeasurableSet.univ (hist (Fin.last t)) j
    simp only [Set.univ_inter] at hS
    rw [hS, ← mul_assoc, ENNReal.inv_mul_cancel hcstep (measure_ne_top _ _), one_mul]
  exact ⟨h1, h1.trans h2.symm⟩

private theorem mdpPathLaw_eval_pair (μ : PMF X) (P_c : X → U → PMF X) (π : Policy X U)
    (t : ℕ) (i : X) (u : U) :
    mdpPathLaw μ P_c π {ω | (ω t).1 = i ∧ (ω t).2 = u} =
      mdpPathLaw μ P_c π {ω | (ω t).1 = i} * π i u := by
  have heq : {ω : ℕ → X × U | (ω t).1 = i ∧ (ω t).2 = u} = {ω | ω t = (i, u)} := by
    ext ω; simp [Prod.ext_iff]
  have hunion : {ω : ℕ → X × U | (ω t).1 = i} = ⋃ v : U, {ω | ω t = (i, v)} := by
    ext ω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨(ω t).2, Prod.ext h rfl⟩, fun ⟨v, hv⟩ ↦ congrArg Prod.fst hv⟩
  have hdisj : Pairwise (Disjoint on fun v : U ↦ {ω : ℕ → X × U | ω t = (i, v)}) := by
    intro v₁ v₂ hne
    exact Set.disjoint_left.2 fun ω h₁ h₂ ↦ hne (congrArg Prod.snd (h₁.symm.trans h₂))
  have hmeas : ∀ v : U, MeasurableSet {ω : ℕ → X × U | ω t = (i, v)} := fun v ↦
    (measurableSet_singleton (i, v)).preimage (measurable_pi_apply t)
  cases t with
  | zero =>
    have h0 : ∀ v : U, mdpPathLaw μ P_c π {ω | ω 0 = (i, v)} = μ i * π i v := fun v ↦ by
      rw [mdpPathLaw_def, chainLaw_eval_zero,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mdpInitPMF_apply]
    rw [heq, h0 u, hunion, measure_iUnion hdisj hmeas]
    simp_rw [h0, ENNReal.tsum_mul_left, (π i).tsum_coe, mul_one]
  | succ t =>
    have hsucc : ∀ v : U, mdpPathLaw μ P_c π {ω | ω (t + 1) = (i, v)} =
        (∑' xu : X × U, mdpPathLaw μ P_c π {ω | ω t = xu} * P_c xu.1 xu.2 i) * π i v := fun v ↦ by
      have hu := chainLaw_inter_eval_succ (mdpInitPMF μ π).toMeasure (mdpStepPMF P_c π)
        (t := t) (A := Set.univ) MeasurableSet.univ (i, v)
      simp only [Set.univ_inter] at hu
      rw [mdpPathLaw_def, hu]; simp_rw [← mdpPathLaw_def, mdpStepPMF_apply, ← mul_assoc,
        ENNReal.tsum_mul_right]
    rw [heq, hsucc u, hunion, measure_iUnion hdisj hmeas]
    simp_rw [hsucc, ENNReal.tsum_mul_left, (π i).tsum_coe, mul_one]

/-- **Stationary control law** (`\label{Sec.MDP}`): the conditional probability of selecting
action `u` given state `i` at time `t` equals `π i u` and is independent of `t`. -/
theorem mdpPathLaw_stationary_control (μ : PMF X) (P_c : X → U → PMF X) (π : Policy X U)
    (t : ℕ) (i : X) (u : U) (hc : mdpPathLaw μ P_c π {ω | (ω t).1 = i} ≠ 0) :
    (mdpPathLaw μ P_c π)[{ω | (ω t).2 = u} | {ω | (ω t).1 = i}] = π i u := by
  have hm : MeasurableSet {ω : ℕ → X × U | (ω t).1 = i} :=
    (measurableSet_singleton i).preimage (measurable_fst.comp (measurable_pi_apply t))
  rw [ProbabilityTheory.cond_apply hm]
  change (mdpPathLaw μ P_c π {ω | (ω t).1 = i})⁻¹ *
    mdpPathLaw μ P_c π {ω | (ω t).1 = i ∧ (ω t).2 = u} = π i u
  rw [mdpPathLaw_eval_pair, ← mul_assoc, ENNReal.inv_mul_cancel hc (measure_ne_top _ _), one_mul]

theorem mdpPathLaw_stationary_control_eq_zero (μ : PMF X) (P_c : X → U → PMF X) (π : Policy X U)
    (t : ℕ) (i : X) (u : U) (hct : mdpPathLaw μ P_c π {ω | (ω t).1 = i} ≠ 0)
    (hc0 : mdpPathLaw μ P_c π {ω | (ω 0).1 = i} ≠ 0) :
    (mdpPathLaw μ P_c π)[{ω | (ω t).2 = u} | {ω | (ω t).1 = i}] =
      (mdpPathLaw μ P_c π)[{ω | (ω 0).2 = u} | {ω | (ω 0).1 = i}] := by
  rw [mdpPathLaw_stationary_control μ P_c π t i u hct,
    mdpPathLaw_stationary_control μ P_c π 0 i u hc0]

end CoupledPathLaw

section MDPTabooLaplacianGreen

variable {X U : Type*}

/-- Taboo transition matrix `Q(π) = (p_{ij}(π))_{i, j ∈ H}` for policy `π`. -/
def mdpTabooMatrix (P_c : X → U → PMF X) (H : Set X) (π : Policy X U) : Matrix H H ℝ :=
  tabooMatrix (inducedTransition P_c π) H
theorem mdpTabooMatrix_def (P_c : X → U → PMF X) (H : Set X) (π : Policy X U) :
    mdpTabooMatrix P_c H π = tabooMatrix (inducedTransition P_c π) H := by rfl
@[simp, grind =] theorem mdpTabooMatrix_apply (P_c : X → U → PMF X) (H : Set X) (π : Policy X U)
    (i j : H) : mdpTabooMatrix P_c H π i j = (inducedTransition P_c π i.1 j.1).toReal := by
  rw [mdpTabooMatrix_def, tabooMatrix_apply]
theorem mdpTabooMatrix_apply_tsum (P_c : X → U → PMF X) (H : Set X) (π : Policy X U)
    (i j : H) :
    mdpTabooMatrix P_c H π i j = ∑' u : U, policyMatrix π i.1 u * (P_c i.1 u j.1).toReal := by
  rw [mdpTabooMatrix_apply, inducedTransition_toReal_eq_tsum]; rfl
theorem mdpTabooMatrix_apply_sum [Fintype U] (P_c : X → U → PMF X) (H : Set X) (π : Policy X U)
    (i j : H) :
    mdpTabooMatrix P_c H π i j = ∑ u : U, policyMatrix π i.1 u * (P_c i.1 u j.1).toReal := by
  rw [mdpTabooMatrix_apply, inducedTransition_toReal_eq_sum]; rfl
theorem mdpTabooMatrix_nonneg (P_c : X → U → PMF X) (H : Set X) (π : Policy X U) (i j : H) :
    0 ≤ mdpTabooMatrix P_c H π i j := by rw [mdpTabooMatrix_def]; exact tabooMatrix_nonneg _ H i j
theorem summable_mdpTabooMatrix_row (P_c : X → U → PMF X) (H : Set X) (π : Policy X U) (i : H) :
    Summable fun j : H ↦ mdpTabooMatrix P_c H π i j := by
  simp_rw [mdpTabooMatrix_apply, ← mdpTransitionMatrix_apply_toReal]
  exact (summable_mdpTransitionMatrix_row P_c π i.1).comp_injective Subtype.coe_injective
theorem tsum_mdpTabooMatrix_row_le_one (P_c : X → U → PMF X) (H : Set X) (π : Policy X U)
    (i : H) : ∑' j : H, mdpTabooMatrix P_c H π i j ≤ 1 := by
  simp_rw [mdpTabooMatrix_apply, ← mdpTransitionMatrix_apply_toReal]
  have hs : Summable fun j : H ↦ mdpTransitionMatrix P_c π i.1 j.1 :=
    (summable_mdpTransitionMatrix_row P_c π i.1).comp_injective Subtype.coe_injective
  exact (hs.tsum_le_tsum_of_inj Subtype.val Subtype.coe_injective
    (fun _ _ ↦ mdpTransitionMatrix_nonneg P_c π _ _) (fun _ ↦ le_rfl)
    (summable_mdpTransitionMatrix_row P_c π i.1)).trans_eq
    (sum_mdpTransitionMatrix_row_tsum P_c π i.1)
theorem mdpTabooMatrix_mulVec_nonneg (P_c : X → U → PMF X) (H : Set X) [Fintype H] (π : Policy X U)
    {v : H → ℝ} (hv : 0 ≤ v) : 0 ≤ mdpTabooMatrix P_c H π *ᵥ v := by
  rw [mdpTabooMatrix_def]; exact tabooMatrix_mulVec_nonneg _ H hv
theorem mdpTabooMatrix_mulVec_mono (P_c : X → U → PMF X) (H : Set X) [Fintype H] (π : Policy X U)
    {u v : H → ℝ} (huv : u ≤ v) : mdpTabooMatrix P_c H π *ᵥ u ≤ mdpTabooMatrix P_c H π *ᵥ v := by
  rw [mdpTabooMatrix_def]; exact tabooMatrix_mulVec_mono _ H huv
theorem sum_mdpTabooMatrix_row_le_one (P_c : X → U → PMF X) (H : Set X) [Fintype H]
    (π : Policy X U) (i : H) : ∑ j : H, mdpTabooMatrix P_c H π i j ≤ 1 := by
  simp_rw [mdpTabooMatrix_def]; exact sum_tabooMatrix_row_le_one _ H i

/-- Discrete Laplacian `Δ(π) = I_H - Q(π)` on taboo set `H`. -/
def mdpLaplacian [DecidableEq X] (P_c : X → U → PMF X) (H : Set X) (π : Policy X U) :
    Matrix H H ℝ := 1 - mdpTabooMatrix P_c H π
theorem mdpLaplacian_def [DecidableEq X] (P_c : X → U → PMF X) (H : Set X) (π : Policy X U) :
    mdpLaplacian P_c H π = 1 - mdpTabooMatrix P_c H π := by rfl
@[simp, grind =] theorem mdpLaplacian_apply [DecidableEq X] (P_c : X → U → PMF X) (H : Set X)
    (π : Policy X U) (i j : H) :
    mdpLaplacian P_c H π i j =
      (if i = j then 1 else 0) - (inducedTransition P_c π i.1 j.1).toReal := by
  simp [mdpLaplacian_def, Matrix.one_apply]
theorem mdpLaplacian_mulVec [DecidableEq X] (P_c : X → U → PMF X) (H : Set X) [Fintype H]
    (π : Policy X U) (v : H → ℝ) :
    mdpLaplacian P_c H π *ᵥ v = v - mdpTabooMatrix P_c H π *ᵥ v := by
  rw [mdpLaplacian_def, Matrix.sub_mulVec, Matrix.one_mulVec]

/-- MDP Green (occupation) operator `G(π) = ∑' k, Q(π)^k` on `H` (`\label{Eq.DefGreen}`). -/
def mdpGreenOp [DecidableEq X] (P_c : X → U → PMF X) (H : Set X) [Fintype H] (π : Policy X U) :
    Matrix H H ℝ := greenOp (inducedTransition P_c π) H
theorem mdpGreenOp_def [DecidableEq X] (P_c : X → U → PMF X) (H : Set X) [Fintype H]
    (π : Policy X U) : mdpGreenOp P_c H π = greenOp (inducedTransition P_c π) H := by rfl
@[simp, grind =] theorem mdpGreenOp_apply [DecidableEq X] (P_c : X → U → PMF X) (H : Set X)
    [Fintype H] (π : Policy X U) (i j : H) :
    mdpGreenOp P_c H π i j = ∑' k : ℕ, (mdpTabooMatrix P_c H π ^ k) i j := by
  rw [mdpGreenOp_def, greenOp_apply, mdpTabooMatrix_def]
theorem mdpGreenOp_nonneg [DecidableEq X] (P_c : X → U → PMF X) (H : Set X) [Fintype H]
    (π : Policy X U) (i j : H) : 0 ≤ mdpGreenOp P_c H π i j := by
  rw [mdpGreenOp_def]; exact greenOp_nonneg _ H i j
theorem mdpGreenOp_mulVec_nonneg [DecidableEq X] (P_c : X → U → PMF X) (H : Set X) [Fintype H]
    (π : Policy X U) {f : H → ℝ} (hf : 0 ≤ f) : 0 ≤ mdpGreenOp P_c H π *ᵥ f := by
  rw [mdpGreenOp_def]; exact greenOp_mulVec_nonneg _ H hf
theorem mdpGreenOp_mulVec_mono [DecidableEq X] (P_c : X → U → PMF X) (H : Set X) [Fintype H]
    (π : Policy X U) {f g : H → ℝ} (hfg : f ≤ g) :
    mdpGreenOp P_c H π *ᵥ f ≤ mdpGreenOp P_c H π *ᵥ g := by
  rw [mdpGreenOp_def]; exact greenOp_mulVec_mono _ H hfg

section CountableGreenKernel

variable [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X]

/-- Countable-state MDP Green kernel `G(π)(i, j) = ∑' t, Q^t(i, j)` (`\label{Eq.DefGreen}`). -/
def mdpGreenKernel (P_c : X → U → PMF X) (H : Set X) (π : Policy X U) (i j : H) : ℝ :=
  greenKernel (inducedTransition P_c π) H i j

theorem mdpGreenKernel_def (P_c : X → U → PMF X) (H : Set X) (π : Policy X U) (i j : H) :
    mdpGreenKernel P_c H π i j = greenKernel (inducedTransition P_c π) H i j := by rfl

theorem mdpGreenKernel_nonneg (P_c : X → U → PMF X) (H : Set X) (π : Policy X U) (i j : H) :
    0 ≤ mdpGreenKernel P_c H π i j :=
  greenKernel_nonneg (inducedTransition P_c π) H i j

theorem mdpGreenKernel_eq_mdpGreenOp [DecidableEq X] (P_c : X → U → PMF X) (H : Set X)
    [Fintype H] (π : Policy X U) (i j : H) :
    mdpGreenKernel P_c H π i j = mdpGreenOp P_c H π i j := by
  rw [mdpGreenKernel_def, mdpGreenOp_def]; exact greenKernel_eq_greenOp _ H i j

theorem IsTabooTransientOn.summable_mdpTabooKernelPow {P_c : X → U → PMF X} {H : Set X}
    {π : Policy X U} (hT : IsTabooTransientOn (inducedTransition P_c π) H) (i j : H) :
    Summable fun t : ℕ ↦ tabooKernelPow (inducedTransition P_c π) H t i j :=
  hT.summable_tabooKernelPow i j

theorem mdpGreenKernel_eq_one_add_tsum_left [DecidableEq X] {P_c : X → U → PMF X} {H : Set X}
    {π : Policy X U} (hT : IsTabooTransientOn (inducedTransition P_c π) H) (i j : H) :
    mdpGreenKernel P_c H π i j =
      (if i = j then 1 else 0) +
        ∑' m : H, mdpTabooMatrix P_c H π i m * mdpGreenKernel P_c H π m j := by
  simpa [mdpGreenKernel_def, mdpTabooMatrix_apply] using greenKernel_eq_one_add_tsum_left hT i j

theorem mdpGreenKernel_eq_one_add_tsum_right [DecidableEq X] {P_c : X → U → PMF X} {H : Set X}
    {π : Policy X U} (hT : IsTabooTransientOn (inducedTransition P_c π) H) (i j : H) :
    mdpGreenKernel P_c H π i j =
      (if i = j then 1 else 0) +
        ∑' m : H, mdpGreenKernel P_c H π i m * mdpTabooMatrix P_c H π m j := by
  simpa [mdpGreenKernel_def, mdpTabooMatrix_apply] using greenKernel_eq_one_add_tsum_right hT i j

end CountableGreenKernel

section TransientBridges

variable [MeasurableSpace X] [DiscreteMeasurableSpace X] [Countable X] [DecidableEq X]

theorem mdpGreenOp_eq_one_add_mdpTabooMatrix_mul {P_c : X → U → PMF X} {H : Set X} [Fintype H]
    {π : Policy X U} (hT : IsTabooTransientOn (inducedTransition P_c π) H) :
    mdpGreenOp P_c H π = 1 + mdpTabooMatrix P_c H π * mdpGreenOp P_c H π := by
  rw [mdpGreenOp_def, mdpTabooMatrix_def]; exact greenOp_eq_one_add_tabooMatrix_mul hT

theorem mdpGreenOp_eq_one_add_mul_mdpTabooMatrix {P_c : X → U → PMF X} {H : Set X} [Fintype H]
    {π : Policy X U} (hT : IsTabooTransientOn (inducedTransition P_c π) H) :
    mdpGreenOp P_c H π = 1 + mdpGreenOp P_c H π * mdpTabooMatrix P_c H π := by
  rw [mdpGreenOp_def, mdpTabooMatrix_def]; exact greenOp_eq_one_add_mul_tabooMatrix hT

theorem mdpLaplacian_mul_mdpGreenOp {P_c : X → U → PMF X} {H : Set X} [Fintype H]
    {π : Policy X U} (hT : IsTabooTransientOn (inducedTransition P_c π) H) :
    mdpLaplacian P_c H π * mdpGreenOp P_c H π = 1 := by
  rw [mdpLaplacian_def, mdpTabooMatrix_def, mdpGreenOp_def]
  exact one_sub_tabooMatrix_mul_greenOp hT

theorem mdpGreenOp_mul_mdpLaplacian {P_c : X → U → PMF X} {H : Set X} [Fintype H]
    {π : Policy X U} (hT : IsTabooTransientOn (inducedTransition P_c π) H) :
    mdpGreenOp P_c H π * mdpLaplacian P_c H π = 1 := by
  rw [mdpLaplacian_def, mdpTabooMatrix_def, mdpGreenOp_def]
  exact greenOp_mul_one_sub_tabooMatrix hT

theorem isUnit_mdpLaplacian {P_c : X → U → PMF X} {H : Set X} [Fintype H]
    {π : Policy X U} (hT : IsTabooTransientOn (inducedTransition P_c π) H) :
    IsUnit (mdpLaplacian P_c H π) := by
  rw [mdpLaplacian_def, mdpTabooMatrix_def]; exact isUnit_one_sub_tabooMatrix hT

theorem mdpLaplacian_mulVec_eq_iff {P_c : X → U → PMF X} {H : Set X} [Fintype H]
    {π : Policy X U} (hT : IsTabooTransientOn (inducedTransition P_c π) H) {v b : H → ℝ} :
    mdpLaplacian P_c H π *ᵥ v = b ↔ v = mdpGreenOp P_c H π *ᵥ b := by
  rw [mdpLaplacian_def, mdpTabooMatrix_def, mdpGreenOp_def]
  exact one_sub_tabooMatrix_mulVec_eq_iff hT

theorem eq_add_mdpTabooMatrix_mulVec_iff {P_c : X → U → PMF X} {H : Set X} [Fintype H]
    {π : Policy X U} (hT : IsTabooTransientOn (inducedTransition P_c π) H) {v b : H → ℝ} :
    v = b + mdpTabooMatrix P_c H π *ᵥ v ↔ v = mdpGreenOp P_c H π *ᵥ b := by
  rw [mdpTabooMatrix_def, mdpGreenOp_def]; exact eq_add_tabooMatrix_mulVec_iff hT

theorem tendsto_mdpGreenOp_mulVec_of_rec {P_c : X → U → PMF X} {H : Set X} [Fintype H]
    {π : Policy X U} (hT : IsTabooTransientOn (inducedTransition P_c π) H)
    {b v₀ : H → ℝ} {v : ℕ → H → ℝ} (h0 : v 0 = v₀)
    (hstep : ∀ n : ℕ, v (n + 1) = b + mdpTabooMatrix P_c H π *ᵥ v n) :
    Tendsto v atTop (𝓝 (mdpGreenOp P_c H π *ᵥ b)) := by
  rw [mdpGreenOp_def]; exact tendsto_greenOp_mulVec_of_rec hT h0 hstep

end TransientBridges

end MDPTabooLaplacianGreen

end Papers.arxiv_2109_03307
