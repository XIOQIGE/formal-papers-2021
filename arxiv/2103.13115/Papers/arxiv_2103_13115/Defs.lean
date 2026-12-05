module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shisheng Cui, Barbara Franci,
Sergio Grammatico, Uday V. Shanbhag, Mathias Staudigl, "A relaxed-inertial
forward-backward-forward algorithm for Stochastic Generalized Nash equilibrium
seeking", arXiv:2103.13115 (v1), https://arxiv.org/abs/2103.13115.
Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md.
-/

public import PaperLib.Optimization.Conic.ProperCone
public import PaperLib.Optimization.VariationalAnalysis.HilbertClarke
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.GameTheory.ConcaveGame
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Coupled Composite Generalized Nash Game Model and Standing Assumptions

Formalizes the Euclidean strategy spaces, orthant normal-cone complementarity, coupled composite
game structure, feasible correspondences, pseudogradient operator, and Standing Assumptions 1–4 of
Section II.A ("Generalized Nash equilibrium problems") of Shisheng Cui, Barbara Franci,
Sergio Grammatico, Uday V. Shanbhag, and Mathias Staudigl, *"A relaxed-inertial
forward-backward-forward algorithm for Stochastic Generalized Nash equilibrium seeking"*
(`arXiv:2103.13115v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_13115.AgentSpace`, `Papers.arxiv_2103_13115.CollectivePrimalSpace`,
  `Papers.arxiv_2103_13115.CouplingSpace`,
  `Papers.arxiv_2103_13115.mem_convexNormalCone_nonnegOrthant_iff`,
  `Papers.arxiv_2103_13115.mem_convexNormalCone_nonnegOrthant_iff_mul_eq_zero`.
- `Papers.arxiv_2103_13115.CoupledCompositeGame` and its operators `updateAction`, `totalCost`,
  `localDomain`, `collectiveDomain`, `totalCouplingRhs`, `collectiveCouplingMap`,
  `couplingResidual`, `collectiveFeasibleSet`, `agentFeasibleSet`, and `pseudogradient`.
- `Papers.arxiv_2103_13115.CoupledCompositeGame.IsStandingAssumption1`,
  `Papers.arxiv_2103_13115.CoupledCompositeGame.IsStandingAssumption2`,
  `Papers.arxiv_2103_13115.CoupledCompositeGame.IsStandingAssumption3`,
  `Papers.arxiv_2103_13115.CoupledCompositeGame.IsStandingAssumption4`.

## Source correspondence

Anchored to `Fast-main_v8.tex`, Section II.A (lines 562–632):

- Eq. (1) (lines 567–573): `CoupledCompositeGame.totalCost`,
  `CoupledCompositeGame.localDomain`, `CoupledCompositeGame.collectiveDomain`,
  `CoupledCompositeGame.IsStandingAssumption1`.
- Standing Assumption 2 (lines 578–581): `CoupledCompositeGame.IsStandingAssumption2`.
- Eq. (2) (lines 584–591): `CoupledCompositeGame.collectiveCouplingMap`,
  `CoupledCompositeGame.totalCouplingRhs`, `CoupledCompositeGame.couplingResidual`,
  `CoupledCompositeGame.collectiveFeasibleSet`, `CoupledCompositeGame.agentFeasibleSet`,
  `CoupledCompositeGame.mem_agentFeasibleSet_iff_updateAction_mem`.
- Standing Assumption 3 (lines 594–596): `CoupledCompositeGame.IsStandingAssumption3`.
- Standing Assumption 4, Eq. (5) (lines 619–631): `CoupledCompositeGame.pseudogradient`,
  `CoupledCompositeGame.IsStandingAssumption4`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_13115

open Filter GameTheory Set Topology
open scoped InnerProductSpace NNReal Pointwise

/-! ### Euclidean primal/coupling spaces and orthant normal cone complementarity -/

section SpacesAndOrthant

/-- Local Euclidean strategy space $\mathbb{R}^{d_i}$ of agent $i \in \{0, \dots, N - 1\}$. -/
abbrev AgentSpace {N : ℕ} (d : Fin N → ℕ) (i : Fin N) : Type := EuclideanSpace ℝ (Fin (d i))

/-- Collective primal Euclidean space $\prod_{i=1}^N \mathbb{R}^{d_i}$ with $\ell^2$ inner
product. -/
abbrev CollectivePrimalSpace {N : ℕ} (d : Fin N → ℕ) : Type :=
  PiLp 2 (fun i : Fin N ↦ EuclideanSpace ℝ (Fin (d i)))

/-- Euclidean coupling constraint space $\mathbb{R}^m$. -/
abbrev CouplingSpace (m : ℕ) : Type := EuclideanSpace ℝ (Fin m)

/-- Standard basis vectors in `CouplingSpace m` have nonnegative coordinates. -/
theorem euclideanSpace_single_one_nonneg {m : ℕ} (r s : Fin m) :
    0 ≤ (EuclideanSpace.single r (1 : ℝ) : CouplingSpace m) s := by
  classical rw [EuclideanSpace.single, PiLp.single_apply]; split_ifs <;> norm_num

private lemma sum_eq_zero_iff_of_nonpos {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, f i ≤ 0) : (∑ i ∈ s, f i) = 0 ↔ ∀ i ∈ s, f i = 0 := by
  simpa only [Finset.sum_neg_distrib, neg_eq_zero] using
    Finset.sum_eq_zero_iff_of_nonneg (s := s) (f := fun i ↦ -f i)
      (fun i hi ↦ neg_nonneg.mpr (hf i hi))

/-- Complementarity characterization of the convex normal cone of
`ProperCone.nonnegOrthant (Fin m)`:
$y \in \mathrm{N}_{\mathbb{R}^m_{\ge 0}}(\lambda^\star)$ iff
$\lambda^\star \in \mathbb{R}^m_{\ge 0}$, $y_r \le 0$ for all $r$, and
$\langle \lambda^\star, y \rangle = 0$. -/
theorem mem_convexNormalCone_nonnegOrthant_iff {m : ℕ} {lamStar y : CouplingSpace m} :
    y ∈ VariationalAnalysis.convexNormalCone
        (ProperCone.nonnegOrthant (Fin m) : Set (CouplingSpace m)) lamStar ↔
      lamStar ∈ ProperCone.nonnegOrthant (Fin m) ∧
        (∀ r : Fin m, y r ≤ 0) ∧ ⟪lamStar, y⟫_ℝ = 0 := by
  rw [VariationalAnalysis.mem_convexNormalCone_iff]
  refine ⟨fun ⟨hlam, hcone⟩ ↦ ⟨hlam, ?_, ?_⟩, fun ⟨hlam, hy, hinner⟩ ↦ ⟨hlam, fun z hz ↦ ?_⟩⟩
  · intro r
    have hle := hcone (lamStar + EuclideanSpace.single r (1 : ℝ))
      (ProperCone.mem_nonnegOrthant_iff.mpr fun s ↦
        add_nonneg (ProperCone.mem_nonnegOrthant_iff.mp hlam s)
          (euclideanSpace_single_one_nonneg r s))
    rwa [add_sub_cancel_left, EuclideanSpace.inner_single_right, one_mul] at hle
  · have h0 := hcone 0 (ProperCone.nonnegOrthant (Fin m)).zero_mem
    rw [zero_sub, inner_neg_right, real_inner_comm] at h0
    have h2 := hcone ((2 : ℝ) • lamStar)
      ((ProperCone.nonnegOrthant (Fin m)).smul_mem hlam zero_le_two)
    rw [show (2 : ℝ) • lamStar - lamStar = lamStar by module, real_inner_comm] at h2
    linarith
  · rw [inner_sub_right, real_inner_comm lamStar y, hinner, sub_zero, PiLp.inner_apply]
    exact Finset.sum_nonpos fun r _ ↦
      mul_nonpos_of_nonneg_of_nonpos (ProperCone.mem_nonnegOrthant_iff.mp hz r) (hy r)

/-- Coordinatewise complementarity characterization of
`VariationalAnalysis.convexNormalCone (ProperCone.nonnegOrthant (Fin m)) lamStar`:
$\lambda^\star_r \ge 0$, $y_r \le 0$, and $\lambda^\star_r y_r = 0$ for all $r$. -/
theorem mem_convexNormalCone_nonnegOrthant_iff_mul_eq_zero {m : ℕ} {lamStar y : CouplingSpace m} :
    y ∈ VariationalAnalysis.convexNormalCone
        (ProperCone.nonnegOrthant (Fin m) : Set (CouplingSpace m)) lamStar ↔
      lamStar ∈ ProperCone.nonnegOrthant (Fin m) ∧
        (∀ r : Fin m, y r ≤ 0) ∧ ∀ r : Fin m, lamStar r * y r = 0 := by
  rw [mem_convexNormalCone_nonnegOrthant_iff]
  refine and_congr_right fun hlam ↦ and_congr_right fun hy ↦ ?_
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [sum_eq_zero_iff_of_nonpos
    (fun r _ ↦ mul_nonpos_of_nonpos_of_nonneg (hy r) (ProperCone.mem_nonnegOrthant_iff.mp hlam r))]
  simp [mul_comm]

end SpacesAndOrthant

/-! ### Coupled composite games, feasible correspondences, and pseudogradients -/

/-- An $N$-player coupled composite generalized Nash game with agent strategy dimensions
`d : Fin N → ℕ` and shared affine coupling dimension `m : ℕ`. -/
@[ext]
structure CoupledCompositeGame (N : ℕ) (d : Fin N → ℕ) (m : ℕ) where
  /-- Smooth cost component $f_i(u_i, \mathbf{u}_{-i})$ of agent $i$. -/
  smoothCost : Fin N → CollectivePrimalSpace d → ℝ
  /-- Local extended-real nonsmooth cost component $g_i(u_i)$ of agent $i$. -/
  nonsmoothCost : ∀ i : Fin N, AgentSpace d i → EReal
  /-- Continuous linear coupling operator $D_i : \mathbb{R}^{d_i} \to \mathbb{R}^m$ of agent $i$. -/
  couplingBlock : ∀ i : Fin N, AgentSpace d i →L[ℝ] CouplingSpace m
  /-- Local coupling right-hand side contribution $b_i \in \mathbb{R}^m$ of agent $i$. -/
  couplingRhs : Fin N → CouplingSpace m

namespace CoupledCompositeGame

section OperatorsAndFeasibility

variable {N : ℕ} {d : Fin N → ℕ} {m : ℕ} (G : CoupledCompositeGame N d m)

/-- Unilateral action update $(u_i', \mathbf{u}_{-i})$ in `CollectivePrimalSpace d`. -/
def updateAction :
    CoupledCompositeGame N d m → CollectivePrimalSpace d → (i : Fin N) → AgentSpace d i →
      CollectivePrimalSpace d :=
  fun _ u i ui ↦ WithLp.toLp 2 (Function.update (WithLp.ofLp u) i ui)

/-- Definitional unfolding of `CoupledCompositeGame.updateAction`. -/
theorem updateAction_def (u : CollectivePrimalSpace d) (i : Fin N) (ui : AgentSpace d i) :
    G.updateAction u i ui = WithLp.toLp 2 (Function.update (WithLp.ofLp u) i ui) := by rfl

@[simp, grind =]
theorem updateAction_apply_self (u : CollectivePrimalSpace d) (i : Fin N) (ui : AgentSpace d i) :
    G.updateAction u i ui i = ui := by simp [updateAction]

@[simp, grind =]
theorem updateAction_apply_of_ne (u : CollectivePrimalSpace d) {i j : Fin N} (ui : AgentSpace d i)
    (hij : j ≠ i) : G.updateAction u i ui j = u j := by simp [updateAction, hij]

/-- Updating agent $i$'s coordinate with its current action $u_i$ leaves `u` unchanged. -/
@[simp, grind =]
theorem updateAction_self (u : CollectivePrimalSpace d) (i : Fin N) :
    G.updateAction u i (u i) = u := by
  ext j k; by_cases hji : j = i <;> [subst hji; skip] <;> simp [*]

/-- Consecutive unilateral updates at the same agent $i$ overwrite the earlier update. -/
@[simp, grind =]
theorem updateAction_idem (u : CollectivePrimalSpace d) (i : Fin N) (ui ui' : AgentSpace d i) :
    G.updateAction (G.updateAction u i ui) i ui' = G.updateAction u i ui' := by
  ext j k; by_cases hji : j = i <;> [subst hji; skip] <;> simp [*]

/-- Sum difference across a unilateral update collapses to the updated coordinate $i$. -/
theorem sum_updateAction_sub {α : Type*} [AddCommGroup α]
    (f : ∀ j : Fin N, AgentSpace d j → α) (u : CollectivePrimalSpace d) (i : Fin N)
    (ui : AgentSpace d i) :
    (∑ j : Fin N, f j (G.updateAction u i ui j)) - (∑ j : Fin N, f j (u j)) =
      f i ui - f i (u i) := by
  rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h0 : ∑ j ∈ Finset.univ.erase i, (f j (G.updateAction u i ui j) - f j (u j)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      rw [G.updateAction_apply_of_ne u ui (Finset.ne_of_mem_erase hj), sub_self]
  rw [h0, add_zero, G.updateAction_apply_self]

/-- Composite extended-real objective $J_i(u_i, \mathbf{u}_{-i}) = f_i(\mathbf{u}) + g_i(u_i)$ of
agent $i$. -/
noncomputable def totalCost (i : Fin N) (u : CollectivePrimalSpace d) : EReal :=
  (G.smoothCost i u : EReal) + G.nonsmoothCost i (u i)

/-- Definitional unfolding of `CoupledCompositeGame.totalCost`. -/
theorem totalCost_def :
    G.totalCost = fun i u ↦ (G.smoothCost i u : EReal) + G.nonsmoothCost i (u i) := by rfl

@[simp, grind =]
theorem totalCost_apply (i : Fin N) (u : CollectivePrimalSpace d) :
    G.totalCost i u = (G.smoothCost i u : EReal) + G.nonsmoothCost i (u i) := by rfl

/-- Local effective domain $\mathsf{U}_i = \mathrm{dom}(g_i) = \{u_i \mid g_i(u_i) \neq +\infty\}$.
-/
def localDomain (i : Fin N) : Set (AgentSpace d i) := {ui | G.nonsmoothCost i ui ≠ ⊤}

/-- Definitional unfolding of `CoupledCompositeGame.localDomain`. -/
theorem localDomain_def (i : Fin N) : G.localDomain i = {ui | G.nonsmoothCost i ui ≠ ⊤} := by rfl

/-- Collective product domain $\mathsf{U} = \prod_{i=1}^N \mathsf{U}_i$. -/
def collectiveDomain : Set (CollectivePrimalSpace d) := {u | ∀ i : Fin N, u i ∈ G.localDomain i}

/-- Definitional unfolding of `CoupledCompositeGame.collectiveDomain`. -/
theorem collectiveDomain_def :
    G.collectiveDomain = {u | ∀ i : Fin N, u i ∈ G.localDomain i} := by rfl

private lemma collectiveDomain_eq_piLpStrategySet :
    G.collectiveDomain = piLpStrategySet G.localDomain := rfl

/-- Aggregate coupling right-hand side $b = \sum_{i=1}^N b_i \in \mathbb{R}^m$. -/
def totalCouplingRhs : CouplingSpace m := ∑ i : Fin N, G.couplingRhs i

/-- Definitional unfolding of `CoupledCompositeGame.totalCouplingRhs`. -/
theorem totalCouplingRhs_def : G.totalCouplingRhs = ∑ i : Fin N, G.couplingRhs i := by rfl

@[simp, grind =]
theorem totalCouplingRhs_apply (r : Fin m) :
    G.totalCouplingRhs r = ∑ i : Fin N, G.couplingRhs i r := by
  simp [totalCouplingRhs, WithLp.ofLp_sum]

/-- Collective continuous linear coupling map $D\mathbf{u} = \sum_{i=1}^N D_i u_i$. -/
noncomputable def collectiveCouplingMap : CollectivePrimalSpace d →L[ℝ] CouplingSpace m :=
  ∑ i : Fin N, (G.couplingBlock i).comp (PiLp.proj (𝕜 := ℝ) 2 (AgentSpace d) i)

/-- Definitional unfolding of `CoupledCompositeGame.collectiveCouplingMap`. -/
theorem collectiveCouplingMap_def :
    G.collectiveCouplingMap =
      ∑ i : Fin N, (G.couplingBlock i).comp (PiLp.proj (𝕜 := ℝ) 2 (AgentSpace d) i) := by rfl

@[simp, grind =]
theorem collectiveCouplingMap_apply (u : CollectivePrimalSpace d) :
    G.collectiveCouplingMap u = ∑ i : Fin N, G.couplingBlock i (u i) := by
  simp [collectiveCouplingMap]

/-- Unilateral difference identity $D(u_i', \mathbf{u}_{-i}) - D\mathbf{u} = D_i(u_i' - u_i)$. -/
theorem collectiveCouplingMap_updateAction_sub (u : CollectivePrimalSpace d) (i : Fin N)
    (ui : AgentSpace d i) :
    G.collectiveCouplingMap (G.updateAction u i ui) - G.collectiveCouplingMap u =
      G.couplingBlock i (ui - u i) := by
  rw [collectiveCouplingMap_apply, collectiveCouplingMap_apply,
    G.sum_updateAction_sub (fun j w ↦ G.couplingBlock j w) u i ui, ← map_sub]

@[simp, grind =]
theorem collectiveCouplingMap_adjoint_apply (lam : CouplingSpace m) (i : Fin N) :
    G.collectiveCouplingMap.adjoint lam i = (G.couplingBlock i).adjoint lam := by
  apply ext_inner_right ℝ; intro vi
  let v : CollectivePrimalSpace d := G.updateAction 0 i vi
  have hv_map : G.collectiveCouplingMap v = G.couplingBlock i vi := by
    simpa [v] using G.collectiveCouplingMap_updateAction_sub 0 i vi
  have hv_inner : ⟪G.collectiveCouplingMap.adjoint lam, v⟫_ℝ =
      ⟪G.collectiveCouplingMap.adjoint lam i, vi⟫_ℝ := by
    have h := G.sum_updateAction_sub
      (fun j w ↦ ⟪G.collectiveCouplingMap.adjoint lam j, w⟫_ℝ) 0 i vi
    rw [PiLp.inner_apply]; simpa [v] using h
  rw [← hv_inner, ContinuousLinearMap.adjoint_inner_left, hv_map,
    ContinuousLinearMap.adjoint_inner_left]

/-- Affine coupling residual $D\mathbf{u} - b \in \mathbb{R}^m$. -/
noncomputable def couplingResidual (u : CollectivePrimalSpace d) : CouplingSpace m :=
  G.collectiveCouplingMap u - G.totalCouplingRhs

/-- Definitional unfolding of `CoupledCompositeGame.couplingResidual`. -/
theorem couplingResidual_def :
    G.couplingResidual = fun u ↦ G.collectiveCouplingMap u - G.totalCouplingRhs := by rfl

/-- Evaluation formula for `CoupledCompositeGame.couplingResidual`. -/
theorem couplingResidual_eq (u : CollectivePrimalSpace d) :
    G.couplingResidual u = G.collectiveCouplingMap u - G.totalCouplingRhs := by rfl

@[simp, grind =]
theorem couplingResidual_apply (u : CollectivePrimalSpace d) (r : Fin m) :
    G.couplingResidual u r =
      (∑ i : Fin N, G.couplingBlock i (u i) r) - ∑ i : Fin N, G.couplingRhs i r := by
  simp [couplingResidual, WithLp.ofLp_sum]

/-- Unilateral difference identity $(D(u_i', \mathbf{u}_{-i}) - b) - (D\mathbf{u} - b) =
D_i(u_i' - u_i)$. -/
theorem couplingResidual_updateAction_sub (u : CollectivePrimalSpace d) (i : Fin N)
    (ui : AgentSpace d i) :
    G.couplingResidual (G.updateAction u i ui) - G.couplingResidual u =
      G.couplingBlock i (ui - u i) := by
  rw [couplingResidual_eq, couplingResidual_eq, sub_sub_sub_cancel_right]
  exact G.collectiveCouplingMap_updateAction_sub u i ui

/-- Affine combination preservation for `G.couplingResidual` when $a + b = 1$. -/
theorem couplingResidual_affine_comb (u v : CollectivePrimalSpace d) {a b : ℝ} (hab : a + b = 1) :
    G.couplingResidual (a • u + b • v) = a • G.couplingResidual u + b • G.couplingResidual v := by
  rw [couplingResidual_eq, couplingResidual_eq, couplingResidual_eq, map_add, map_smul, map_smul,
    smul_sub, smul_sub]
  conv_lhs => rw [show G.totalCouplingRhs = a • G.totalCouplingRhs + b • G.totalCouplingRhs by
    rw [← add_smul, hab, one_smul]]
  abel

/-- Collective coupled feasible set
$\boldsymbol{\mathcal{C}} = \{\mathbf{u} \in \mathsf{U} \mid D\mathbf{u} - b \le \mathbf{0}_m\}$. -/
def collectiveFeasibleSet : Set (CollectivePrimalSpace d) :=
  {u ∈ G.collectiveDomain | ∀ r : Fin m, G.couplingResidual u r ≤ 0}

/-- Definitional unfolding of `CoupledCompositeGame.collectiveFeasibleSet`. -/
theorem collectiveFeasibleSet_def :
    G.collectiveFeasibleSet =
      {u ∈ G.collectiveDomain | ∀ r : Fin m, G.couplingResidual u r ≤ 0} := by rfl

/-- Agent $i$'s unilateral feasible action set $\mathcal{C}_i(\mathbf{u}_{-i})$. -/
def agentFeasibleSet (i : Fin N) (u : CollectivePrimalSpace d) : Set (AgentSpace d i) :=
  {ui ∈ G.localDomain i | ∀ r : Fin m,
    (G.couplingBlock i ui - G.couplingRhs i) r ≤
      (∑ j ∈ Finset.univ.erase i, (G.couplingRhs j - G.couplingBlock j (u j))) r}

/-- Definitional unfolding of `CoupledCompositeGame.agentFeasibleSet`. -/
theorem agentFeasibleSet_def (i : Fin N) (u : CollectivePrimalSpace d) :
    G.agentFeasibleSet i u =
      {ui ∈ G.localDomain i | ∀ r : Fin m,
        (G.couplingBlock i ui - G.couplingRhs i) r ≤
          (∑ j ∈ Finset.univ.erase i, (G.couplingRhs j - G.couplingBlock j (u j))) r} := by rfl

/-- The game pseudogradient operator
$F(\mathbf{u}) = \mathrm{col}(\nabla_{u_1} f_1(\mathbf{u}), \dots, \nabla_{u_N} f_N(\mathbf{u}))$.
-/
noncomputable def pseudogradient (u : CollectivePrimalSpace d) : CollectivePrimalSpace d :=
  WithLp.toLp 2 (fun i ↦ gradient (fun ui ↦ G.smoothCost i (G.updateAction u i ui)) (u i))

/-- Definitional unfolding of `CoupledCompositeGame.pseudogradient`. -/
theorem pseudogradient_def :
    G.pseudogradient = fun u ↦
      WithLp.toLp 2 (fun i ↦ gradient (fun ui ↦ G.smoothCost i (G.updateAction u i ui)) (u i)) := by
  rfl

@[simp, grind =]
theorem pseudogradient_apply (u : CollectivePrimalSpace d) (i : Fin N) :
    G.pseudogradient u i = gradient (fun ui ↦ G.smoothCost i (G.updateAction u i ui)) (u i) := by
  rfl

/-- Inner product expansion for `G.pseudogradient`. -/
theorem inner_pseudogradient_left (u v : CollectivePrimalSpace d) :
    ⟪G.pseudogradient u, v⟫_ℝ = ∑ i : Fin N, ⟪G.pseudogradient u i, v i⟫_ℝ := by
  rw [PiLp.inner_apply]

end OperatorsAndFeasibility

section FeasibilityMembership

variable {N : ℕ} {d : Fin N → ℕ} {m : ℕ} {G : CoupledCompositeGame N d m}

@[simp, grind =]
theorem mem_localDomain_iff {i : Fin N} {ui : AgentSpace d i} :
    ui ∈ G.localDomain i ↔ G.nonsmoothCost i ui ≠ ⊤ := by rfl

@[grind =]
theorem mem_collectiveDomain_iff {u : CollectivePrimalSpace d} :
    u ∈ G.collectiveDomain ↔ ∀ i : Fin N, u i ∈ G.localDomain i := by rfl

/-- Updating coordinate $i$ of $u \in \mathsf{U}$ with $u_i' \in \mathsf{U}_i$ stays in
$\mathsf{U}$. -/
theorem updateAction_mem_collectiveDomain {u : CollectivePrimalSpace d}
    (hu : u ∈ G.collectiveDomain) {i : Fin N} {ui : AgentSpace d i} (hui : ui ∈ G.localDomain i) :
    G.updateAction u i ui ∈ G.collectiveDomain := by
  intro j
  by_cases hji : j = i
  · subst hji; simpa using hui
  · simpa [hji] using hu j

@[simp, grind =]
theorem mem_collectiveFeasibleSet_iff {u : CollectivePrimalSpace d} :
    u ∈ G.collectiveFeasibleSet ↔
      u ∈ G.collectiveDomain ∧ ∀ r : Fin m, G.couplingResidual u r ≤ 0 := by rfl

@[simp, grind =]
theorem mem_agentFeasibleSet_iff {i : Fin N} {u : CollectivePrimalSpace d} {ui : AgentSpace d i} :
    ui ∈ G.agentFeasibleSet i u ↔
      ui ∈ G.localDomain i ∧ ∀ r : Fin m,
        (G.couplingBlock i ui - G.couplingRhs i) r ≤
          (∑ j ∈ Finset.univ.erase i, (G.couplingRhs j - G.couplingBlock j (u j))) r := by rfl

private lemma agent_coupling_le_iff_couplingResidual_nonpos (u : CollectivePrimalSpace d)
    (i : Fin N) (ui : AgentSpace d i) (r : Fin m) :
    (G.couplingBlock i ui - G.couplingRhs i) r ≤
      (∑ j ∈ Finset.univ.erase i, (G.couplingRhs j - G.couplingBlock j (u j))) r ↔
      G.couplingResidual (G.updateAction u i ui) r ≤ 0 := by
  rw [couplingResidual_apply, ← Finset.sum_sub_distrib,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), updateAction_apply_self]
  have hrest : ∑ j ∈ Finset.univ.erase i,
      (G.couplingBlock j (G.updateAction u i ui j) r - G.couplingRhs j r) =
        -∑ j ∈ Finset.univ.erase i, (G.couplingRhs j r - G.couplingBlock j (u j) r) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [updateAction_apply_of_ne G u ui (Finset.ne_of_mem_erase hj), neg_sub]
  rw [hrest]
  simp only [PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply]
  constructor <;> intro h <;> linarith

/-- Unconditional equivalence characterizing membership of `G.updateAction u i ui` in
`G.collectiveFeasibleSet`. -/
theorem updateAction_mem_collectiveFeasibleSet_iff {u : CollectivePrimalSpace d} {i : Fin N}
    {ui : AgentSpace d i} :
    G.updateAction u i ui ∈ G.collectiveFeasibleSet ↔
      ui ∈ G.agentFeasibleSet i u ∧ ∀ j : Fin N, j ≠ i → u j ∈ G.localDomain j := by
  rw [mem_collectiveFeasibleSet_iff, mem_collectiveDomain_iff, mem_agentFeasibleSet_iff]
  simp_rw [agent_coupling_le_iff_couplingResidual_nonpos u i ui]
  refine ⟨fun ⟨hdom, hres⟩ ↦ ⟨⟨by simpa using hdom i, hres⟩,
      fun j hj ↦ by simpa [hj] using hdom j⟩,
    fun ⟨⟨hui, hres⟩, hother⟩ ↦ ⟨fun j ↦ ?_, hres⟩⟩
  by_cases hji : j = i
  · subst hji; simpa using hui
  · simpa [hji] using hother j hji

/-- When all other agents' actions lie in their local domains (`∀ j ≠ i, u j ∈ G.localDomain j`),
`ui ∈ G.agentFeasibleSet i u` iff `G.updateAction u i ui ∈ G.collectiveFeasibleSet`. -/
theorem mem_agentFeasibleSet_iff_updateAction_mem {u : CollectivePrimalSpace d} {i : Fin N}
    {ui : AgentSpace d i} (hu : ∀ j : Fin N, j ≠ i → u j ∈ G.localDomain j) :
    ui ∈ G.agentFeasibleSet i u ↔ G.updateAction u i ui ∈ G.collectiveFeasibleSet := by
  rw [updateAction_mem_collectiveFeasibleSet_iff]
  exact ⟨fun h ↦ ⟨h, hu⟩, fun h ↦ h.1⟩

/-- Simultaneous unilateral feasibility `∀ i, u i ∈ G.agentFeasibleSet i u` is unconditionally
equivalent to collective feasibility `u ∈ G.collectiveFeasibleSet` for all `N : ℕ`. -/
theorem forall_mem_agentFeasibleSet_iff_mem_collectiveFeasibleSet {u : CollectivePrimalSpace d} :
    (∀ i : Fin N, u i ∈ G.agentFeasibleSet i u) ↔ u ∈ G.collectiveFeasibleSet := by
  refine ⟨fun h ↦ ⟨fun i ↦ (h i).1, fun r ↦ ?_⟩, fun hu i ↦ ?_⟩
  · cases N with
    | zero => simp
    | succ _ =>
      simpa using (agent_coupling_le_iff_couplingResidual_nonpos u 0 (u 0) r).mp ((h 0).2 r)
  · rw [G.mem_agentFeasibleSet_iff_updateAction_mem (fun j _ ↦ hu.1 j), updateAction_self]
    exact hu

end FeasibilityMembership

/-! ### Standing Assumptions 1–4 and feasible-set regularity -/

section StandingAssumptions

variable {N : ℕ} {d : Fin N → ℕ} {m : ℕ}

/-- **Standing Assumption 1**: each $g_i$ is proper, epigraphically convex, and lower
semicontinuous, and its effective domain $\mathsf{U}_i = \mathrm{dom}(g_i)$ is compact and convex.
-/
def IsStandingAssumption1 (G : CoupledCompositeGame N d m) : Prop :=
  ∀ i : Fin N,
    VariationalAnalysis.IsProperPotential (G.nonsmoothCost i) ∧
    Convex ℝ {q : AgentSpace d i × ℝ | G.nonsmoothCost i q.1 ≤ (q.2 : EReal)} ∧
    LowerSemicontinuous (G.nonsmoothCost i) ∧
    IsCompact (G.localDomain i) ∧
    Convex ℝ (G.localDomain i)

/-- Definitional unfolding of `CoupledCompositeGame.IsStandingAssumption1`. -/
theorem isStandingAssumption1_def (G : CoupledCompositeGame N d m) :
    G.IsStandingAssumption1 =
      (∀ i : Fin N,
        VariationalAnalysis.IsProperPotential (G.nonsmoothCost i) ∧
        Convex ℝ {q : AgentSpace d i × ℝ | G.nonsmoothCost i q.1 ≤ (q.2 : EReal)} ∧
        LowerSemicontinuous (G.nonsmoothCost i) ∧
        IsCompact (G.localDomain i) ∧
        Convex ℝ (G.localDomain i)) := by rfl

@[simp, grind =]
theorem isStandingAssumption1_iff {G : CoupledCompositeGame N d m} :
    G.IsStandingAssumption1 ↔
      ∀ i : Fin N,
        VariationalAnalysis.IsProperPotential (G.nonsmoothCost i) ∧
        Convex ℝ {q : AgentSpace d i × ℝ | G.nonsmoothCost i q.1 ≤ (q.2 : EReal)} ∧
        LowerSemicontinuous (G.nonsmoothCost i) ∧
        IsCompact (G.localDomain i) ∧
        Convex ℝ (G.localDomain i) := by rfl

section SA1Geometry
variable {G : CoupledCompositeGame N d m}

/-- Under Standing Assumption 1, $g_i$ never takes $-\infty$. -/
theorem IsStandingAssumption1.ne_bot (h : G.IsStandingAssumption1) (i : Fin N)
    (ui : AgentSpace d i) : G.nonsmoothCost i ui ≠ ⊥ := by exact (h i).1.ne_bot ui

/-- Nonemptiness of $\mathsf{U}_i$ deduced from properness of $g_i$. -/
theorem IsStandingAssumption1.nonempty_localDomain (h : G.IsStandingAssumption1) (i : Fin N) :
    (G.localDomain i).Nonempty := by exact (h i).1.exists_ne_top

/-- Nonemptiness of $\mathsf{U}$ under Standing Assumption 1. -/
theorem IsStandingAssumption1.nonempty_collectiveDomain (h : G.IsStandingAssumption1) :
    G.collectiveDomain.Nonempty := by
  rw [G.collectiveDomain_eq_piLpStrategySet]; exact nonempty_piLpStrategySet h.nonempty_localDomain

/-- Convexity of $\mathsf{U}$ under Standing Assumption 1. -/
theorem IsStandingAssumption1.convex_collectiveDomain (h : G.IsStandingAssumption1) :
    Convex ℝ G.collectiveDomain := by
  rw [G.collectiveDomain_eq_piLpStrategySet]
  exact convex_piLpStrategySet fun i ↦ (h i).2.2.2.2

/-- Compactness of $\mathsf{U}$ under Standing Assumption 1. -/
theorem IsStandingAssumption1.isCompact_collectiveDomain (h : G.IsStandingAssumption1) :
    IsCompact G.collectiveDomain := by
  rw [G.collectiveDomain_eq_piLpStrategySet]
  exact isCompact_piLpStrategySet fun i ↦ (h i).2.2.2.1

/-- Closedness of the affine coupling halfspace intersection
$\{\mathbf{u} \mid \forall r,\, (D\mathbf{u} - b)_r \le 0\}$. -/
theorem isClosed_couplingResidual_nonpos (G : CoupledCompositeGame N d m) :
    IsClosed {u : CollectivePrimalSpace d | ∀ r : Fin m, G.couplingResidual u r ≤ 0} := by
  have heq : {u : CollectivePrimalSpace d | ∀ r : Fin m, G.couplingResidual u r ≤ 0} =
      ⋂ r : Fin m, {u : CollectivePrimalSpace d | G.couplingResidual u r ≤ 0} := by ext u; simp
  rw [heq]
  exact isClosed_iInter fun r ↦ isClosed_le
    ((PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) r).comp
      (G.collectiveCouplingMap.continuous.sub continuous_const)) continuous_const

/-- Convexity of $\boldsymbol{\mathcal{C}}$ under Standing Assumption 1. -/
theorem IsStandingAssumption1.convex_collectiveFeasibleSet (h : G.IsStandingAssumption1) :
    Convex ℝ G.collectiveFeasibleSet := by
  rintro u ⟨hu, hru⟩ v ⟨hv, hrv⟩ a b ha hb hab
  refine ⟨h.convex_collectiveDomain hu hv ha hb hab, fun r ↦ ?_⟩
  rw [G.couplingResidual_affine_comb u v hab]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hru r))
    (mul_nonpos_of_nonneg_of_nonpos hb (hrv r))

/-- Compactness of $\boldsymbol{\mathcal{C}}$ under Standing Assumption 1. -/
theorem IsStandingAssumption1.isCompact_collectiveFeasibleSet (h : G.IsStandingAssumption1) :
    IsCompact G.collectiveFeasibleSet := by
  exact h.isCompact_collectiveDomain.inter_right G.isClosed_couplingResidual_nonpos

end SA1Geometry

/-- **Standing Assumption 2**: for every agent $i$ and profile $\mathbf{u}$,
$u_i' \mapsto f_i(u_i', \mathbf{u}_{-i})$ is convex on $\mathbb{R}^{d_i}$ and $C^1$. -/
def IsStandingAssumption2 (G : CoupledCompositeGame N d m) : Prop :=
  ∀ (i : Fin N) (u : CollectivePrimalSpace d),
    ConvexOn ℝ Set.univ (fun ui ↦ G.smoothCost i (G.updateAction u i ui)) ∧
    ContDiff ℝ 1 (fun ui ↦ G.smoothCost i (G.updateAction u i ui))

/-- Definitional unfolding of `CoupledCompositeGame.IsStandingAssumption2`. -/
theorem isStandingAssumption2_def (G : CoupledCompositeGame N d m) :
    G.IsStandingAssumption2 =
      (∀ (i : Fin N) (u : CollectivePrimalSpace d),
        ConvexOn ℝ Set.univ (fun ui ↦ G.smoothCost i (G.updateAction u i ui)) ∧
        ContDiff ℝ 1 (fun ui ↦ G.smoothCost i (G.updateAction u i ui))) := by rfl

@[simp, grind =]
theorem isStandingAssumption2_iff {G : CoupledCompositeGame N d m} :
    G.IsStandingAssumption2 ↔
      ∀ (i : Fin N) (u : CollectivePrimalSpace d),
        ConvexOn ℝ Set.univ (fun ui ↦ G.smoothCost i (G.updateAction u i ui)) ∧
        ContDiff ℝ 1 (fun ui ↦ G.smoothCost i (G.updateAction u i ui)) := by rfl

/-- Unilateral Fréchet differentiability of $f_i(\cdot, \mathbf{u}_{-i})$ under Standing
Assumption 2. -/
theorem IsStandingAssumption2.differentiable {G : CoupledCompositeGame N d m}
    (h : G.IsStandingAssumption2) (i : Fin N) (u : CollectivePrimalSpace d) :
    Differentiable ℝ (fun ui ↦ G.smoothCost i (G.updateAction u i ui)) := by
  exact ((h i u).2).differentiable one_ne_zero

/-- First-order convex gradient inequality $f_i(\mathbf{u}) + \langle \nabla_{u_i} f_i(\mathbf{u}),
u_i' - u_i \rangle \le f_i(u_i', \mathbf{u}_{-i})$ under Standing Assumption 2. -/
theorem IsStandingAssumption2.smoothCost_add_inner_pseudogradient_le
    {G : CoupledCompositeGame N d m} (h : G.IsStandingAssumption2) (i : Fin N)
    (u : CollectivePrimalSpace d) (ui : AgentSpace d i) :
    G.smoothCost i u + ⟪G.pseudogradient u i, ui - u i⟫_ℝ ≤
      G.smoothCost i (G.updateAction u i ui) := by
  let φ : AgentSpace d i → ℝ := fun w ↦ G.smoothCost i (G.updateAction u i w)
  have hgrad : HasGradientAt φ (G.pseudogradient u i) (u i) :=
    ((h.differentiable i u) (u i)).hasGradientAt
  have hl : HasDerivAt (fun t : ℝ ↦ u i + t • (ui - u i)) (ui - u i) 0 := by
    simpa only [zero_add, one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const (ui - u i)).const_add (u i)
  have hf0 : HasFDerivAt φ (InnerProductSpace.toDual ℝ (AgentSpace d i) (G.pseudogradient u i))
      (u i + (0 : ℝ) • (ui - u i)) := by
    simpa only [zero_smul, add_zero] using hasGradientAt_iff_hasFDerivAt.mp hgrad
  have hline : HasDerivAt (fun t : ℝ ↦ φ (u i + t • (ui - u i)))
      ⟪G.pseudogradient u i, ui - u i⟫_ℝ 0 := by
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hf0.comp_hasDerivAt 0 hl
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hline).mono_left
    (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt (mem_Ioi.mp ht))
  have hle : ⟪G.pseudogradient u i, ui - u i⟫_ℝ ≤ φ ui - φ (u i) := by
    refine le_of_tendsto hslope ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [slope_def_field]; simp only [zero_smul, add_zero, sub_zero]; rw [div_le_iff₀ ht.1]
    have hcomb : u i + t • (ui - u i) = (1 - t) • u i + t • ui := by
      rw [smul_sub, sub_smul, one_smul]; abel
    have hineq := (h i u).1.2 (mem_univ (u i)) (mem_univ ui) (sub_nonneg.mpr ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    rw [← hcomb, smul_eq_mul, smul_eq_mul] at hineq; linarith
  have hφ_self : φ (u i) = G.smoothCost i u := by simp [φ]
  linarith

/-- **Standing Assumption 3**: Slater's constraint qualification on $\mathsf{U}$, asserting
$\exists \mathbf{u} \in \mathsf{U}$ with $(D\mathbf{u} - b)_r < 0$ for every $r$. -/
def IsStandingAssumption3 (G : CoupledCompositeGame N d m) : Prop :=
  ∃ u ∈ G.collectiveDomain, ∀ r : Fin m, G.couplingResidual u r < 0

/-- Definitional unfolding of `CoupledCompositeGame.IsStandingAssumption3`. -/
theorem isStandingAssumption3_def (G : CoupledCompositeGame N d m) :
    G.IsStandingAssumption3 =
      (∃ u ∈ G.collectiveDomain, ∀ r : Fin m, G.couplingResidual u r < 0) := by rfl

@[simp, grind =]
theorem isStandingAssumption3_iff {G : CoupledCompositeGame N d m} :
    G.IsStandingAssumption3 ↔
      ∃ u ∈ G.collectiveDomain, ∀ r : Fin m, G.couplingResidual u r < 0 := by
  rfl

/-- Slater feasibility implies nonemptiness of $\boldsymbol{\mathcal{C}}$. -/
theorem IsStandingAssumption3.nonempty_collectiveFeasibleSet {G : CoupledCompositeGame N d m}
    (h : G.IsStandingAssumption3) : G.collectiveFeasibleSet.Nonempty := by
  let ⟨u, hu, hlt⟩ := h; exact ⟨u, hu, fun r ↦ (hlt r).le⟩

/-- When `m = 0`, Standing Assumption 1 automatically implies Standing Assumption 3. -/
theorem IsStandingAssumption1.isStandingAssumption3_zero {G : CoupledCompositeGame N d 0}
    (h : G.IsStandingAssumption1) : G.IsStandingAssumption3 := by
  let ⟨u, hu⟩ := h.nonempty_collectiveDomain; exact ⟨u, hu, fun r ↦ Fin.elim0 r⟩

/-- **Standing Assumption 4**: monotonicity and $\ell$-Lipschitz continuity of `G.pseudogradient`.
-/
def IsStandingAssumption4 (G : CoupledCompositeGame N d m) (ℓ : ℝ≥0) : Prop :=
  IsMonotoneOperator G.pseudogradient ∧ LipschitzWith ℓ G.pseudogradient

/-- Definitional unfolding of `CoupledCompositeGame.IsStandingAssumption4`. -/
theorem isStandingAssumption4_def (G : CoupledCompositeGame N d m) (ℓ : ℝ≥0) :
    G.IsStandingAssumption4 ℓ =
      (IsMonotoneOperator G.pseudogradient ∧ LipschitzWith ℓ G.pseudogradient) := by rfl

@[simp, grind =]
theorem isStandingAssumption4_iff {G : CoupledCompositeGame N d m} {ℓ : ℝ≥0} :
    G.IsStandingAssumption4 ℓ ↔
      IsMonotoneOperator G.pseudogradient ∧ LipschitzWith ℓ G.pseudogradient := by rfl

/-- Continuity of `G.pseudogradient` under Standing Assumption 4. -/
theorem IsStandingAssumption4.continuous {G : CoupledCompositeGame N d m} {ℓ : ℝ≥0}
    (h : G.IsStandingAssumption4 ℓ) : Continuous G.pseudogradient := by exact h.2.continuous

end StandingAssumptions

end CoupledCompositeGame

end Papers.arxiv_2103_13115
