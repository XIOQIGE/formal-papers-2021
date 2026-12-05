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

public import Papers.arxiv_2103_13115.Defs

import PaperLib.Optimization.Conic.Duality
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint

/-!
# Generalized Nash Equilibria, Variational KKT Characterization, and Existence

Formalizes generalized Nash equilibria (GNE), shared-multiplier Karush–Kuhn–Tucker (KKT)
variational pairs, variational generalized Nash equilibria (v-GNE), KKT sufficiency, and existence
of v-GNEs via Brouwer's fixed-point theorem and Slater hyperplane separation for Section II.A of
Shisheng Cui, Barbara Franci, Sergio Grammatico, Uday V. Shanbhag, and Mathias Staudigl,
*"A relaxed-inertial forward-backward-forward algorithm for Stochastic Generalized Nash equilibrium
seeking"* (`arXiv:2103.13115v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2103_13115.CoupledCompositeGame.IsGNE`,
  `Papers.arxiv_2103_13115.CoupledCompositeGame.isGNE_iff_forall_le_sInf`,
  `Papers.arxiv_2103_13115.CoupledCompositeGame.IsKKTVariationalPair`,
  `Papers.arxiv_2103_13115.CoupledCompositeGame.IsVariationalGNE`,
  `Papers.arxiv_2103_13115.CoupledCompositeGame.IsKKTVariationalPair.isGNE`,
  `Papers.arxiv_2103_13115.CoupledCompositeGame.IsVariationalGNE.isGNE`,
  `Papers.arxiv_2103_13115.CoupledCompositeGame.exists_isVariationalGNE`,
  `Papers.arxiv_2103_13115.CoupledCompositeGame.exists_isVariationalGNE_and_isGNE`.

## Source correspondence

Anchored to `Fast-main_v8.tex`, Section II.A (lines 598–643):

- Eq. (4) (lines 598–608): `CoupledCompositeGame.IsGNE`,
  `CoupledCompositeGame.isGNE_iff_forall_le_sInf`.
- Eq. (6) (lines 635–642): `CoupledCompositeGame.IsKKTVariationalPair`,
  `CoupledCompositeGame.IsVariationalGNE`, `CoupledCompositeGame.IsKKTVariationalPair.isGNE`,
  `CoupledCompositeGame.IsVariationalGNE.isGNE`, `CoupledCompositeGame.exists_isVariationalGNE`,
  `CoupledCompositeGame.exists_isVariationalGNE_and_isGNE`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2103_13115

open Filter Set Topology
open scoped InnerProductSpace NNReal Pointwise

namespace CoupledCompositeGame

/-! ### Generalized Nash equilibria, variational KKT pairs, sufficiency, and existence -/

section EquilibriaAndMainTheorems

variable {N : ℕ} {d : Fin N → ℕ} {m : ℕ}

/-- A collective action $\mathbf{u}^\star$ is a **generalized Nash equilibrium** (GNE) of `G` if
$\mathbf{u}^\star \in \boldsymbol{\mathcal{C}}$ and no unilateral feasible action
$u_i \in \mathcal{C}_i(\mathbf{u}^\star_{-i})$ reduces $J_i$. -/
def IsGNE (G : CoupledCompositeGame N d m) (uStar : CollectivePrimalSpace d) : Prop :=
  uStar ∈ G.collectiveFeasibleSet ∧
  ∀ i : Fin N, ∀ ui ∈ G.agentFeasibleSet i uStar,
    G.totalCost i uStar ≤ G.totalCost i (G.updateAction uStar i ui)

/-- Definitional unfolding of `CoupledCompositeGame.IsGNE`. -/
theorem isGNE_def (G : CoupledCompositeGame N d m) (uStar : CollectivePrimalSpace d) :
    G.IsGNE uStar =
      (uStar ∈ G.collectiveFeasibleSet ∧
        ∀ i : Fin N, ∀ ui ∈ G.agentFeasibleSet i uStar,
          G.totalCost i uStar ≤ G.totalCost i (G.updateAction uStar i ui)) := by rfl

@[simp, grind =]
theorem isGNE_iff {G : CoupledCompositeGame N d m} {uStar : CollectivePrimalSpace d} :
    G.IsGNE uStar ↔
      uStar ∈ G.collectiveFeasibleSet ∧
        ∀ i : Fin N, ∀ ui ∈ G.agentFeasibleSet i uStar,
          G.totalCost i uStar ≤ G.totalCost i (G.updateAction uStar i ui) := by rfl

/-- Equivalence of `CoupledCompositeGame.IsGNE` with the `EReal` infimum formulation
$J_i(u_i^\star, \mathbf{u}^\star_{-i}) \le \inf \{J_i(u_i, \mathbf{u}^\star_{-i}) \mid u_i \in
\mathcal{C}_i(\mathbf{u}^\star_{-i})\}$. -/
theorem isGNE_iff_forall_le_sInf {G : CoupledCompositeGame N d m}
    {uStar : CollectivePrimalSpace d} :
    G.IsGNE uStar ↔
      uStar ∈ G.collectiveFeasibleSet ∧
      ∀ i : Fin N,
        G.totalCost i uStar ≤
          sInf (G.totalCost i '' (G.updateAction uStar i '' G.agentFeasibleSet i uStar)) := by
  rw [isGNE_iff]
  refine and_congr_right fun _ ↦ forall_congr' fun i ↦ ?_
  rw [← Set.image_comp, le_sInf_iff]
  simp only [Function.comp_def, mem_image, forall_exists_index, and_imp]
  exact ⟨fun h _ ui hui hEq ↦ hEq ▸ h ui hui, fun h ui hui ↦ h _ ui hui rfl⟩

/-- Unilateral feasibility formulation of `CoupledCompositeGame.IsGNE`. -/
theorem isGNE_iff_forall_mem_agentFeasibleSet {G : CoupledCompositeGame N d m}
    {uStar : CollectivePrimalSpace d} :
    G.IsGNE uStar ↔
      (∀ i : Fin N, uStar i ∈ G.agentFeasibleSet i uStar) ∧
      ∀ i : Fin N, ∀ ui ∈ G.agentFeasibleSet i uStar,
        G.totalCost i uStar ≤ G.totalCost i (G.updateAction uStar i ui) := by
  rw [isGNE_iff, forall_mem_agentFeasibleSet_iff_mem_collectiveFeasibleSet]

/-- Shared-multiplier **KKT variational pair** $(\mathbf{u}^\star, \lambda^\star)$:
$\lambda^\star \in \mathbb{R}^m_{\ge 0}$,
$-(\nabla_{u_i} f_i(\mathbf{u}^\star) + D_i^\top \lambda^\star) \in \partial g_i(u_i^\star)$ for
all $i$, and $D\mathbf{u}^\star - b \in \mathrm{N}_{\mathbb{R}^m_{\ge 0}}(\lambda^\star)$. -/
def IsKKTVariationalPair (G : CoupledCompositeGame N d m)
    (uStar : CollectivePrimalSpace d) (lamStar : CouplingSpace m) : Prop :=
  lamStar ∈ ProperCone.nonnegOrthant (Fin m) ∧
  (∀ i : Fin N,
    -(G.pseudogradient uStar i + (G.couplingBlock i).adjoint lamStar) ∈
      TauCeti.subdifferential (innerₗ (AgentSpace d i)) (G.nonsmoothCost i) (uStar i)) ∧
  G.couplingResidual uStar ∈
    VariationalAnalysis.convexNormalCone
      (ProperCone.nonnegOrthant (Fin m) : Set (CouplingSpace m)) lamStar

/-- Definitional unfolding of `CoupledCompositeGame.IsKKTVariationalPair`. -/
theorem isKKTVariationalPair_def (G : CoupledCompositeGame N d m)
    (uStar : CollectivePrimalSpace d) (lamStar : CouplingSpace m) :
    G.IsKKTVariationalPair uStar lamStar =
      (lamStar ∈ ProperCone.nonnegOrthant (Fin m) ∧
        (∀ i : Fin N,
          -(G.pseudogradient uStar i + (G.couplingBlock i).adjoint lamStar) ∈
            TauCeti.subdifferential (innerₗ (AgentSpace d i)) (G.nonsmoothCost i) (uStar i)) ∧
        G.couplingResidual uStar ∈
          VariationalAnalysis.convexNormalCone
            (ProperCone.nonnegOrthant (Fin m) : Set (CouplingSpace m)) lamStar) := by rfl

@[simp, grind =]
theorem isKKTVariationalPair_iff {G : CoupledCompositeGame N d m}
    {uStar : CollectivePrimalSpace d} {lamStar : CouplingSpace m} :
    G.IsKKTVariationalPair uStar lamStar ↔
      lamStar ∈ ProperCone.nonnegOrthant (Fin m) ∧
        (∀ i : Fin N,
          -(G.pseudogradient uStar i + (G.couplingBlock i).adjoint lamStar) ∈
            TauCeti.subdifferential (innerₗ (AgentSpace d i)) (G.nonsmoothCost i) (uStar i)) ∧
        G.couplingResidual uStar ∈
          VariationalAnalysis.convexNormalCone
            (ProperCone.nonnegOrthant (Fin m) : Set (CouplingSpace m)) lamStar := by rfl

/-- Set-inclusion formulation of `CoupledCompositeGame.IsKKTVariationalPair`:
$0 \in \{\nabla_{u_i} f_i(\mathbf{u}^\star)\} + \partial g_i(u_i^\star) +
\{D_i^\top \lambda^\star\}$ and
$0 \in \mathrm{N}_{\mathbb{R}^m_{\ge 0}}(\lambda^\star) - \{D\mathbf{u}^\star - b\}$. -/
theorem isKKTVariationalPair_iff_zero_mem {G : CoupledCompositeGame N d m}
    {uStar : CollectivePrimalSpace d} {lamStar : CouplingSpace m} :
    G.IsKKTVariationalPair uStar lamStar ↔
      lamStar ∈ ProperCone.nonnegOrthant (Fin m) ∧
      (∀ i : Fin N,
        (0 : AgentSpace d i) ∈
          ({G.pseudogradient uStar i} : Set (AgentSpace d i)) +
            TauCeti.subdifferential (innerₗ (AgentSpace d i)) (G.nonsmoothCost i) (uStar i) +
            {(G.couplingBlock i).adjoint lamStar}) ∧
      (0 : CouplingSpace m) ∈
        VariationalAnalysis.convexNormalCone
            (ProperCone.nonnegOrthant (Fin m) : Set (CouplingSpace m)) lamStar -
          {G.couplingResidual uStar} := by
  rw [isKKTVariationalPair_iff]
  refine and_congr_right fun _ ↦ and_congr (forall_congr' fun i ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩) ?_
  · exact Set.mem_add.mpr ⟨G.pseudogradient uStar i +
        -(G.pseudogradient uStar i + (G.couplingBlock i).adjoint lamStar),
      Set.mem_add.mpr ⟨_, rfl, _, h, rfl⟩, _, rfl, by abel⟩
  · obtain ⟨w, hw, _, rfl, hw0⟩ := Set.mem_add.mp h
    obtain ⟨_, rfl, sg, hsg, rfl⟩ := Set.mem_add.mp hw
    have hsg_eq : sg = -(G.pseudogradient uStar i + (G.couplingBlock i).adjoint lamStar) := by
      calc sg = (G.pseudogradient uStar i + sg + (G.couplingBlock i).adjoint lamStar) -
          (G.pseudogradient uStar i + (G.couplingBlock i).adjoint lamStar) := by abel
        _ = _ := by rw [hw0, zero_sub]
    rwa [← hsg_eq]
  · simp [sub_eq_zero]

/-- Collective feasibility $\mathbf{u}^\star \in \boldsymbol{\mathcal{C}}$ of any KKT variational
pair. -/
theorem IsKKTVariationalPair.mem_collectiveFeasibleSet {G : CoupledCompositeGame N d m}
    {uStar : CollectivePrimalSpace d} {lamStar : CouplingSpace m}
    (h : G.IsKKTVariationalPair uStar lamStar) : uStar ∈ G.collectiveFeasibleSet := by
  exact mem_collectiveFeasibleSet_iff.mpr
    ⟨mem_collectiveDomain_iff.mpr fun i ↦ mem_localDomain_iff.mpr
      (TauCeti.ne_top_of_mem_subdifferential (innerₗ (AgentSpace d i)) (h.2.1 i)),
    (mem_convexNormalCone_nonnegOrthant_iff.mp h.2.2).2.1⟩

/-- Inner-product complementarity $\langle \lambda^\star, D\mathbf{u}^\star - b \rangle = 0$ for a
KKT variational pair. -/
theorem IsKKTVariationalPair.inner_couplingResidual_eq_zero {G : CoupledCompositeGame N d m}
    {uStar : CollectivePrimalSpace d} {lamStar : CouplingSpace m}
    (h : G.IsKKTVariationalPair uStar lamStar) : ⟪lamStar, G.couplingResidual uStar⟫_ℝ = 0 := by
  exact (mem_convexNormalCone_nonnegOrthant_iff.mp h.2.2).2.2

/-- Coordinatewise complementarity $\lambda^\star_r (D\mathbf{u}^\star - b)_r = 0$ for a KKT
variational pair. -/
theorem IsKKTVariationalPair.mul_couplingResidual_eq_zero {G : CoupledCompositeGame N d m}
    {uStar : CollectivePrimalSpace d} {lamStar : CouplingSpace m}
    (h : G.IsKKTVariationalPair uStar lamStar) (r : Fin m) :
    lamStar r * G.couplingResidual uStar r = 0 := by
  exact (mem_convexNormalCone_nonnegOrthant_iff_mul_eq_zero.mp h.2.2).2.2 r

/-- A collective action $\mathbf{u}^\star$ is a **variational generalized Nash equilibrium**
(v-GNE) of `G` if $\exists \lambda^\star \in \mathbb{R}^m_{\ge 0}$ forming a KKT variational pair
$(\mathbf{u}^\star, \lambda^\star)$. -/
def IsVariationalGNE (G : CoupledCompositeGame N d m) (uStar : CollectivePrimalSpace d) : Prop :=
  ∃ lamStar : CouplingSpace m, G.IsKKTVariationalPair uStar lamStar

/-- Definitional unfolding of `CoupledCompositeGame.IsVariationalGNE`. -/
theorem isVariationalGNE_def (G : CoupledCompositeGame N d m) (uStar : CollectivePrimalSpace d) :
    G.IsVariationalGNE uStar =
      ∃ lamStar : CouplingSpace m, G.IsKKTVariationalPair uStar lamStar := by rfl

@[simp, grind =]
theorem isVariationalGNE_iff {G : CoupledCompositeGame N d m} {uStar : CollectivePrimalSpace d} :
    G.IsVariationalGNE uStar ↔
      ∃ lamStar : CouplingSpace m, G.IsKKTVariationalPair uStar lamStar := by rfl

/-- **KKT sufficiency**: under Standing Assumption 2, every KKT variational pair
$(\mathbf{u}^\star, \lambda^\star)$ yields a generalized Nash equilibrium $\mathbf{u}^\star$. -/
theorem IsKKTVariationalPair.isGNE {G : CoupledCompositeGame N d m}
    {uStar : CollectivePrimalSpace d} {lamStar : CouplingSpace m}
    (hKKT : G.IsKKTVariationalPair uStar lamStar) (hSA2 : G.IsStandingAssumption2) :
    G.IsGNE uStar := by
  have huStar_feas := hKKT.mem_collectiveFeasibleSet
  refine isGNE_iff.mpr ⟨huStar_feas, fun i ui hui ↦ ?_⟩
  let u' : CollectivePrimalSpace d := G.updateAction uStar i ui
  have hu'_feas : u' ∈ G.collectiveFeasibleSet :=
    (G.mem_agentFeasibleSet_iff_updateAction_mem
      (fun j _ ↦ mem_collectiveDomain_iff.mp (mem_collectiveFeasibleSet_iff.mp huStar_feas).1 j)).mp
      hui
  rw [mem_agentFeasibleSet_iff, mem_localDomain_iff] at hui
  have hsub := hKKT.2.1 i
  have h_uStar_bot := TauCeti.ne_bot_of_mem_subdifferential (innerₗ (AgentSpace d i)) hsub
  have h_uStar_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ (AgentSpace d i)) hsub
  have h_ui_bot := TauCeti.apply_ne_bot_of_mem_subdifferential (innerₗ (AgentSpace d i)) hsub ui
  have h_g := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
    (innerₗ (AgentSpace d i)) hsub hui.1
  rw [innerₗ_apply_apply, inner_neg_right, inner_add_right, ← real_inner_comm (ui - uStar i),
    ← real_inner_comm (ui - uStar i), ContinuousLinearMap.adjoint_inner_left] at h_g
  have h_coup : ⟪lamStar, G.couplingBlock i (ui - uStar i)⟫_ℝ ≤ 0 := by
    rw [← G.couplingResidual_updateAction_sub uStar i ui, inner_sub_right,
      hKKT.inner_couplingResidual_eq_zero, sub_zero, PiLp.inner_apply]
    exact Finset.sum_nonpos fun r _ ↦
      mul_nonpos_of_nonpos_of_nonneg ((mem_collectiveFeasibleSet_iff.mp hu'_feas).2 r)
        (ProperCone.mem_nonnegOrthant_iff.mp hKKT.1 r)
  have h_f := hSA2.smoothCost_add_inner_pseudogradient_le i uStar ui
  rw [totalCost_apply, totalCost_apply, show u' i = ui from G.updateAction_apply_self uStar i ui,
    ← EReal.coe_toReal h_uStar_top h_uStar_bot, ← EReal.coe_toReal hui.1 h_ui_bot,
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- Every variational generalized Nash equilibrium is a generalized Nash equilibrium under Standing
Assumption 2. -/
theorem IsVariationalGNE.isGNE {G : CoupledCompositeGame N d m}
    {uStar : CollectivePrimalSpace d} (hv : G.IsVariationalGNE uStar)
    (hSA2 : G.IsStandingAssumption2) : G.IsGNE uStar := by
  let ⟨_, hKKT⟩ := hv; exact hKKT.isGNE hSA2

/-! #### Constrained aggregate nonsmooth potential and existence of variational GNE -/

private noncomputable def constrainedPotential (G : CoupledCompositeGame N d m)
    (u : CollectivePrimalSpace d) : EReal :=
  (∑ i : Fin N, G.nonsmoothCost i (u i)) +
    VariationalAnalysis.charIndicator
      {v : CollectivePrimalSpace d | ∀ r : Fin m, G.couplingResidual v r ≤ 0} u

private lemma ereal_add_ne_bot {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) : a + b ≠ ⊥ := by
  rw [ne_eq, EReal.add_eq_bot_iff]; tauto

private lemma ereal_add_ne_top_iff {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊥) :
    a + b ≠ ⊤ ↔ a ≠ ⊤ ∧ b ≠ ⊤ := by rw [ne_eq, EReal.add_eq_top_iff]; tauto

private lemma sum_element_eq_zero_iff_of_nonpos {ι : Type*} {s : Finset ι} {f : ι → ℝ}
    (hf : ∀ i ∈ s, f i ≤ 0) : (∑ i ∈ s, f i) = 0 ↔ ∀ i ∈ s, f i = 0 := by
  simpa only [Finset.sum_neg_distrib, neg_eq_zero] using
    Finset.sum_eq_zero_iff_of_nonneg (s := s) (f := fun i ↦ -f i)
      (fun i hi ↦ neg_nonneg.mpr (hf i hi))

private lemma sum_nonsmoothCost_props {G : CoupledCompositeGame N d m}
    (hSA1 : G.IsStandingAssumption1) (s : Finset (Fin N)) (u : CollectivePrimalSpace d) :
    (∑ i ∈ s, G.nonsmoothCost i (u i)) ≠ ⊥ ∧
      ((∑ i ∈ s, G.nonsmoothCost i (u i)) ≠ ⊤ ↔ ∀ i ∈ s, G.nonsmoothCost i (u i) ≠ ⊤) ∧
      ((∀ i ∈ s, G.nonsmoothCost i (u i) ≠ ⊤) →
        (∑ i ∈ s, G.nonsmoothCost i (u i)) =
          ((∑ i ∈ s, (G.nonsmoothCost i (u i)).toReal : ℝ) : EReal)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    refine ⟨?_, ?_, fun htop ↦ ?_⟩
    · rw [Finset.sum_insert ha]; exact ereal_add_ne_bot (hSA1.ne_bot a (u a)) ih.1
    · rw [Finset.sum_insert ha, ereal_add_ne_top_iff (hSA1.ne_bot a (u a)) ih.1, ih.2.1,
        Finset.forall_mem_insert]
    · rw [Finset.forall_mem_insert] at htop
      rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih.2.2 htop.2,
        EReal.coe_toReal htop.1 (hSA1.ne_bot a (u a))]

private lemma constrainedPotential_ne_top_iff {G : CoupledCompositeGame N d m}
    (hSA1 : G.IsStandingAssumption1) {u : CollectivePrimalSpace d} :
    G.constrainedPotential u ≠ ⊤ ↔ u ∈ G.collectiveFeasibleSet := by
  have hs := sum_nonsmoothCost_props hSA1 Finset.univ u
  rw [constrainedPotential,
    ereal_add_ne_top_iff hs.1 (VariationalAnalysis.charIndicator_ne_bot _ u),
    hs.2.1, ne_eq, VariationalAnalysis.charIndicator_eq_top_iff, not_not]
  simp [mem_collectiveFeasibleSet_iff, mem_collectiveDomain_iff]

private lemma constrainedPotential_of_mem {G : CoupledCompositeGame N d m}
    (hSA1 : G.IsStandingAssumption1) {u : CollectivePrimalSpace d}
    (hu : u ∈ G.collectiveFeasibleSet) :
    G.constrainedPotential u = ((∑ i : Fin N, (G.nonsmoothCost i (u i)).toReal : ℝ) : EReal) := by
  rw [mem_collectiveFeasibleSet_iff, mem_collectiveDomain_iff] at hu
  rw [constrainedPotential, VariationalAnalysis.charIndicator_of_mem hu.2, add_zero]
  exact (sum_nonsmoothCost_props hSA1 Finset.univ u).2.2 fun i _ ↦
    mem_localDomain_iff.mp (hu.1 i)

private lemma toReal_nonsmoothCost_convex_comb_le {G : CoupledCompositeGame N d m}
    (hSA1 : G.IsStandingAssumption1) {u v : CollectivePrimalSpace d}
    (hu : u ∈ G.collectiveDomain) (hv : v ∈ G.collectiveDomain)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (i : Fin N) :
    (G.nonsmoothCost i ((a • u + b • v) i)).toReal ≤
      a * (G.nonsmoothCost i (u i)).toReal + b * (G.nonsmoothCost i (v i)).toReal := by
  have hui : G.nonsmoothCost i (u i) ≠ ⊤ :=
    mem_localDomain_iff.mp (mem_collectiveDomain_iff.mp hu i)
  have hvi : G.nonsmoothCost i (v i) ≠ ⊤ :=
    mem_localDomain_iff.mp (mem_collectiveDomain_iff.mp hv i)
  have hpu : (u i, (G.nonsmoothCost i (u i)).toReal) ∈
      {q : AgentSpace d i × ℝ | G.nonsmoothCost i q.1 ≤ (q.2 : EReal)} := by
    change G.nonsmoothCost i (u i) ≤ _; rw [EReal.coe_toReal hui (hSA1.ne_bot i (u i))]
  have hpv : (v i, (G.nonsmoothCost i (v i)).toReal) ∈
      {q : AgentSpace d i × ℝ | G.nonsmoothCost i q.1 ≤ (q.2 : EReal)} := by
    change G.nonsmoothCost i (v i) ≤ _; rw [EReal.coe_toReal hvi (hSA1.ne_bot i (v i))]
  have hcomb := (isStandingAssumption1_iff.mp hSA1 i).2.1 hpu hpv ha hb hab
  change G.nonsmoothCost i (a • u i + b • v i) ≤
    ((a * (G.nonsmoothCost i (u i)).toReal + b * (G.nonsmoothCost i (v i)).toReal : ℝ) : EReal)
    at hcomb
  have hw := mem_localDomain_iff.mp
    (mem_collectiveDomain_iff.mp (hSA1.convex_collectiveDomain hu hv ha hb hab) i)
  rwa [show a • u i + b • v i = (a • u + b • v) i from rfl,
    ← EReal.coe_toReal hw (hSA1.ne_bot i _), EReal.coe_le_coe_iff] at hcomb

private lemma convex_epigraph_constrainedPotential {G : CoupledCompositeGame N d m}
    (hSA1 : G.IsStandingAssumption1) :
    Convex ℝ {q : CollectivePrimalSpace d × ℝ | G.constrainedPotential q.1 ≤ (q.2 : EReal)} := by
  rintro ⟨u, s⟩ hus ⟨v, t⟩ hvt a b ha hb hab
  change G.constrainedPotential u ≤ (s : EReal) at hus
  change G.constrainedPotential v ≤ (t : EReal) at hvt
  have hu : u ∈ G.collectiveFeasibleSet :=
    (constrainedPotential_ne_top_iff hSA1).mp (ne_top_of_le_ne_top (EReal.coe_ne_top s) hus)
  have hv : v ∈ G.collectiveFeasibleSet :=
    (constrainedPotential_ne_top_iff hSA1).mp (ne_top_of_le_ne_top (EReal.coe_ne_top t) hvt)
  have hw := hSA1.convex_collectiveFeasibleSet hu hv ha hb hab
  rw [constrainedPotential_of_mem hSA1 hu, EReal.coe_le_coe_iff] at hus
  rw [constrainedPotential_of_mem hSA1 hv, EReal.coe_le_coe_iff] at hvt
  change G.constrainedPotential (a • u + b • v) ≤ ((a * s + b * t : ℝ) : EReal)
  rw [constrainedPotential_of_mem hSA1 hw, EReal.coe_le_coe_iff]
  calc ∑ i : Fin N, (G.nonsmoothCost i ((a • u + b • v) i)).toReal
      ≤ ∑ i : Fin N,
          (a * (G.nonsmoothCost i (u i)).toReal + b * (G.nonsmoothCost i (v i)).toReal) :=
        Finset.sum_le_sum fun i _ ↦ toReal_nonsmoothCost_convex_comb_le hSA1
          (mem_collectiveFeasibleSet_iff.mp hu).1 (mem_collectiveFeasibleSet_iff.mp hv).1
          ha hb hab i
    _ = a * (∑ i : Fin N, (G.nonsmoothCost i (u i)).toReal) +
          b * (∑ i : Fin N, (G.nonsmoothCost i (v i)).toReal) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ a * s + b * t :=
        add_le_add (mul_le_mul_of_nonneg_left hus ha) (mul_le_mul_of_nonneg_left hvt hb)

private lemma lowerSemicontinuous_constrainedPotential {G : CoupledCompositeGame N d m}
    (hSA1 : G.IsStandingAssumption1) : LowerSemicontinuous G.constrainedPotential := by
  have hlsc_add {f g : CollectivePrimalSpace d → EReal} (hf : LowerSemicontinuous f)
      (hg : LowerSemicontinuous g) (hfb : ∀ u, f u ≠ ⊥) (hgb : ∀ u, g u ≠ ⊥) :
      LowerSemicontinuous (fun u ↦ f u + g u) :=
    hf.add' hg fun u ↦ EReal.continuousAt_add (.inr (hgb u)) (.inl (hfb u))
  have hlsc_sum : ∀ s : Finset (Fin N),
      LowerSemicontinuous (fun u : CollectivePrimalSpace d ↦ ∑ i ∈ s, G.nonsmoothCost i (u i)) := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty => simpa using lowerSemicontinuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact hlsc_add
        (((isStandingAssumption1_iff.mp hSA1 a).2.2.1).comp
          (PiLp.continuous_apply 2 (AgentSpace d) a)) ih
        (fun u ↦ hSA1.ne_bot a (u a)) (fun u ↦ (sum_nonsmoothCost_props hSA1 s u).1)
  exact hlsc_add (hlsc_sum Finset.univ)
    (VariationalAnalysis.lowerSemicontinuous_charIndicator_iff.mpr
      G.isClosed_couplingResidual_nonpos)
    (fun u ↦ (sum_nonsmoothCost_props hSA1 Finset.univ u).1)
    (VariationalAnalysis.charIndicator_ne_bot _)

private lemma exists_collective_vi_of_standingAssumptions {G : CoupledCompositeGame N d m}
    (hSA1 : G.IsStandingAssumption1) (hSA3 : G.IsStandingAssumption3)
    {ℓ : ℝ≥0} (hSA4 : G.IsStandingAssumption4 ℓ) :
    ∃ uStar ∈ G.collectiveFeasibleSet, ∀ u ∈ G.collectiveFeasibleSet,
      0 ≤ (∑ i : Fin N, (G.nonsmoothCost i (u i)).toReal) -
            (∑ i : Fin N, (G.nonsmoothCost i (uStar i)).toReal) +
            ⟪G.pseudogradient uStar, u - uStar⟫_ℝ := by
  obtain ⟨u₀, hu₀⟩ := hSA3.nonempty_collectiveFeasibleSet
  have hprop : VariationalAnalysis.IsProperPotential G.constrainedPotential :=
    ⟨fun u ↦ ereal_add_ne_bot (sum_nonsmoothCost_props hSA1 Finset.univ u).1
      (VariationalAnalysis.charIndicator_ne_bot _ u),
      u₀, (constrainedPotential_ne_top_iff hSA1).mpr hu₀⟩
  have hconv := convex_epigraph_constrainedPotential hSA1
  have hlsc := lowerSemicontinuous_constrainedPotential hSA1
  let Φ : CollectivePrimalSpace d → CollectivePrimalSpace d :=
    fun u ↦ VariationalAnalysis.proximalOp G.constrainedPotential 1 (u - G.pseudogradient u)
  have hΦ_cont : Continuous Φ :=
    (VariationalAnalysis.lipschitzWith_one_proximalOp hprop hconv hlsc zero_lt_one).continuous.comp
      (continuous_id.sub hSA4.continuous)
  have hΦ_maps : MapsTo Φ G.collectiveFeasibleSet G.collectiveFeasibleSet := fun u _ ↦
    (constrainedPotential_ne_top_iff hSA1).mp
      (VariationalAnalysis.apply_proximalOp_ne_top hprop hconv hlsc zero_lt_one
        (u - G.pseudogradient u))
  let f : C(G.collectiveFeasibleSet, G.collectiveFeasibleSet) :=
    ⟨hΦ_maps.restrict Φ _ _, hΦ_cont.continuousOn.mapsToRestrict hΦ_maps⟩
  obtain ⟨xStar, hxStar⟩ := TauCeti.brouwerFixedPoint_compactConvex
    hSA1.isCompact_collectiveFeasibleSet hSA1.convex_collectiveFeasibleSet ⟨u₀, hu₀⟩ f
  let uStar : CollectivePrimalSpace d := xStar.1
  have huStar_mem : uStar ∈ G.collectiveFeasibleSet := xStar.2
  have hsub := (VariationalAnalysis.eq_proximalOp_iff_mem_subdifferential
    hprop hconv hlsc zero_lt_one).mp (congrArg Subtype.val hxStar).symm
  simp only [NNReal.coe_one, inv_one, one_smul, sub_sub_cancel_left] at hsub
  refine ⟨uStar, huStar_mem, fun u hu ↦ ?_⟩
  have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential
    (innerₗ (CollectivePrimalSpace d)) hsub ((constrainedPotential_ne_top_iff hSA1).mpr hu)
  rw [constrainedPotential_of_mem hSA1 huStar_mem, constrainedPotential_of_mem hSA1 hu,
    EReal.toReal_coe, EReal.toReal_coe, innerₗ_apply_apply, inner_neg_right,
    real_inner_comm (G.pseudogradient uStar) (u - uStar)] at hineq
  linarith

private lemma nonneg_of_forall_pos_add_mul_nonneg {a b : ℝ}
    (h : ∀ t : ℝ, 0 < t → 0 ≤ a + b * t) : 0 ≤ b := by
  by_contra hb; push Not at hb
  have h1 := h ((|a| + 1) / (-b)) (div_pos (by positivity) (by linarith))
  have h2 : b * ((|a| + 1) / (-b)) = -(|a| + 1) := by have hne : b ≠ 0 := hb.ne; field_simp [hne]
  linarith [le_abs_self a]

/-- **Existence of a variational generalized Nash equilibrium**: under Standing Assumptions 1, 3,
and 4, `G` admits a variational generalized Nash equilibrium `uStar : CollectivePrimalSpace d`. -/
theorem exists_isVariationalGNE {G : CoupledCompositeGame N d m}
    (hSA1 : G.IsStandingAssumption1) (hSA3 : G.IsStandingAssumption3)
    {ℓ : ℝ≥0} (hSA4 : G.IsStandingAssumption4 ℓ) :
    ∃ uStar : CollectivePrimalSpace d, G.IsVariationalGNE uStar := by
  obtain ⟨uStar, huStar_feas_mem, hvi⟩ :=
    exists_collective_vi_of_standingAssumptions hSA1 hSA3 hSA4
  have huStar_feas := mem_collectiveFeasibleSet_iff.mp huStar_feas_mem
  let ψ : CollectivePrimalSpace d → ℝ := fun u ↦
    (∑ i : Fin N, (G.nonsmoothCost i (u i)).toReal) -
      (∑ i : Fin N, (G.nonsmoothCost i (uStar i)).toReal) +
      ⟪G.pseudogradient uStar, u - uStar⟫_ℝ
  have hψ_self : ψ uStar = 0 := by simp [ψ]
  have hψ_conv : ∀ {u v : CollectivePrimalSpace d},
      u ∈ G.collectiveDomain → v ∈ G.collectiveDomain →
      ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → a + b = 1 → ψ (a • u + b • v) ≤ a * ψ u + b * ψ v := by
    intro u v hu hv a b ha hb hab
    have hsum_le : (∑ i : Fin N, (G.nonsmoothCost i ((a • u + b • v) i)).toReal) ≤
        a * (∑ i : Fin N, (G.nonsmoothCost i (u i)).toReal) +
          b * (∑ i : Fin N, (G.nonsmoothCost i (v i)).toReal) := by
      calc ∑ i : Fin N, (G.nonsmoothCost i ((a • u + b • v) i)).toReal
          ≤ ∑ i : Fin N,
              (a * (G.nonsmoothCost i (u i)).toReal + b * (G.nonsmoothCost i (v i)).toReal) :=
            Finset.sum_le_sum fun i _ ↦
              toReal_nonsmoothCost_convex_comb_le hSA1 hu hv ha hb hab i
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hlin : ⟪G.pseudogradient uStar, (a • u + b • v) - uStar⟫_ℝ =
        a * ⟪G.pseudogradient uStar, u - uStar⟫_ℝ +
          b * ⟪G.pseudogradient uStar, v - uStar⟫_ℝ := by
      have hsub_eq : (a • u + b • v) - uStar = a • (u - uStar) + b • (v - uStar) := by
        rw [smul_sub, smul_sub]; conv_lhs => rw [← one_smul ℝ uStar, ← hab, add_smul]
        abel
      rw [hsub_eq, inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have hc : (∑ i : Fin N, (G.nonsmoothCost i (uStar i)).toReal) =
        a * (∑ i : Fin N, (G.nonsmoothCost i (uStar i)).toReal) +
          b * (∑ i : Fin N, (G.nonsmoothCost i (uStar i)).toReal) := by
      rw [← add_mul, hab, one_mul]
    dsimp only [ψ]; linarith
  let S : Set (WithLp 2 (CouplingSpace m × ℝ)) :=
    {p | ∃ u ∈ G.collectiveDomain,
      (∀ r : Fin m, G.couplingResidual u r ≤ p.ofLp.1 r) ∧ ψ u < p.ofLp.2}
  have hS_ne : S.Nonempty :=
    ⟨WithLp.toLp 2 (G.couplingResidual uStar, 1), uStar, huStar_feas.1,
      fun _ ↦ le_rfl, by simp [hψ_self]⟩
  have h0_notMem : (0 : WithLp 2 (CouplingSpace m × ℝ)) ∉ S := by
    rintro ⟨u, hu_dom, hu_res, hu_lt⟩
    linarith [hvi u (mem_collectiveFeasibleSet_iff.mpr ⟨hu_dom, hu_res⟩),
      show (0 : WithLp 2 (CouplingSpace m × ℝ)).ofLp.2 = 0 from rfl]
  have hS_conv : Convex ℝ S := by
    rintro p₁ ⟨u₁, hu₁, hr₁, ht₁⟩ p₂ ⟨u₂, hu₂, hr₂, ht₂⟩ a b ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; subst hab; simpa using ⟨u₂, hu₂, hr₂, ht₂⟩
    · rcases eq_or_lt_of_le hb with rfl | hb_pos
      · rw [add_zero] at hab; subst hab; simpa using ⟨u₁, hu₁, hr₁, ht₁⟩
      · refine ⟨a • u₁ + b • u₂, hSA1.convex_collectiveDomain hu₁ hu₂ ha hb hab, fun r ↦ ?_, ?_⟩
        · rw [G.couplingResidual_affine_comb u₁ u₂ hab]
          exact add_le_add (mul_le_mul_of_nonneg_left (hr₁ r) ha)
            (mul_le_mul_of_nonneg_left (hr₂ r) hb)
        · exact (hψ_conv hu₁ hu₂ ha hb hab).trans_lt
            (add_lt_add (mul_lt_mul_of_pos_left ht₁ ha_pos) (mul_lt_mul_of_pos_left ht₂ hb_pos))
  have : FiniteDimensional ℝ (WithLp 2 (CouplingSpace m × ℝ)) :=
    (WithLp.linearEquiv 2 ℝ (CouplingSpace m × ℝ)).symm.finiteDimensional
  obtain ⟨v, hv_ne, hv_sep⟩ := Convex.exists_ne_zero_forall_inner_nonneg hS_conv hS_ne h0_notMem
  let lam0 : CouplingSpace m := v.ofLp.1
  let μ0 : ℝ := v.ofLp.2
  have hv_inner : ∀ (y : CouplingSpace m) (t : ℝ), WithLp.toLp 2 (y, t) ∈ S →
      0 ≤ ⟪lam0, y⟫_ℝ + μ0 * t := fun y t hmem ↦ by
    have h := hv_sep (WithLp.toLp 2 (y, t)) hmem
    rw [WithLp.prod_inner_apply] at h; simpa [lam0, μ0, mul_comm] using h
  have hlam0_nonneg : lam0 ∈ ProperCone.nonnegOrthant (Fin m) :=
    ProperCone.mem_nonnegOrthant_iff.mpr fun r ↦
      nonneg_of_forall_pos_add_mul_nonneg
        (a := ⟪lam0, G.couplingResidual uStar⟫_ℝ + μ0) fun t ht ↦ by
        have hsep := hv_inner (G.couplingResidual uStar + t • EuclideanSpace.single r (1 : ℝ)) 1
          ⟨uStar, huStar_feas.1, fun s ↦ le_add_of_nonneg_right
            (mul_nonneg ht.le (euclideanSpace_single_one_nonneg r s)), by simp [hψ_self]⟩
        rw [inner_add_right, inner_smul_right, EuclideanSpace.inner_single_right, one_mul,
          mul_one, RCLike.conj_to_real] at hsep
        linarith
  have hμ0_nonneg : 0 ≤ μ0 :=
    nonneg_of_forall_pos_add_mul_nonneg (a := ⟪lam0, G.couplingResidual uStar⟫_ℝ) fun t ht ↦
      hv_inner (G.couplingResidual uStar) t
        ⟨uStar, huStar_feas.1, fun _ ↦ le_rfl, by simpa [hψ_self] using ht⟩
  have hμ0_pos : 0 < μ0 := by
    rcases eq_or_lt_of_le hμ0_nonneg with hμ0_zero | hpos
    · exfalso
      obtain ⟨uSlater, huS_dom, huS_lt⟩ := isStandingAssumption3_iff.mp hSA3
      have hsep := hv_inner (G.couplingResidual uSlater) (ψ uSlater + 1)
        ⟨uSlater, huS_dom, fun _ ↦ le_rfl, by linarith⟩
      rw [← hμ0_zero, zero_mul, add_zero, PiLp.inner_apply] at hsep
      have hnonpos : ∀ r ∈ (Finset.univ : Finset (Fin m)),
          G.couplingResidual uSlater r * lam0 r ≤ 0 :=
        fun r _ ↦ mul_nonpos_of_nonpos_of_nonneg (huS_lt r).le
          (ProperCone.mem_nonnegOrthant_iff.mp hlam0_nonneg r)
      have hsum_zero : (∑ r : Fin m, G.couplingResidual uSlater r * lam0 r) = 0 :=
        le_antisymm (Finset.sum_nonpos hnonpos) hsep
      have hlam0_eq_zero : lam0 = 0 := by
        ext r
        exact (mul_eq_zero.mp
          ((sum_element_eq_zero_iff_of_nonpos hnonpos).mp hsum_zero r
            (Finset.mem_univ r))).resolve_left (huS_lt r).ne
      exact hv_ne (WithLp.ofLp_injective 2 (Prod.ext hlam0_eq_zero hμ0_zero.symm))
    · exact hpos
  let lamStar : CouplingSpace m := μ0⁻¹ • lam0
  have hlamStar_mem : lamStar ∈ ProperCone.nonnegOrthant (Fin m) :=
    (ProperCone.nonnegOrthant (Fin m)).smul_mem hlam0_nonneg (inv_nonneg.mpr hμ0_pos.le)
  have hlagr : ∀ u ∈ G.collectiveDomain, 0 ≤ ψ u + ⟪lamStar, G.couplingResidual u⟫_ℝ := by
    intro u hu; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hsep := hv_inner (G.couplingResidual u) (ψ u + ε) ⟨u, hu, fun _ ↦ le_rfl, by linarith⟩
    have hmul := mul_le_mul_of_nonneg_left hsep (inv_nonneg.mpr hμ0_pos.le)
    have hcalc : μ0⁻¹ * (⟪lam0, G.couplingResidual u⟫_ℝ + μ0 * (ψ u + ε)) =
        ψ u + ⟪lamStar, G.couplingResidual u⟫_ℝ + ε := by
      dsimp [lamStar]; rw [real_inner_smul_left]; field_simp [hμ0_pos.ne']; ring
    linarith
  have hcomp_zero : ⟪lamStar, G.couplingResidual uStar⟫_ℝ = 0 :=
    le_antisymm
      (by
        rw [PiLp.inner_apply]
        exact Finset.sum_nonpos fun r _ ↦ mul_nonpos_of_nonpos_of_nonneg (huStar_feas.2 r)
          (ProperCone.mem_nonnegOrthant_iff.mp hlamStar_mem r))
      (by simpa [hψ_self] using hlagr uStar huStar_feas.1)
  refine ⟨uStar, lamStar, isKKTVariationalPair_iff.mpr ⟨hlamStar_mem, fun i ↦ ?_,
    mem_convexNormalCone_nonnegOrthant_iff.mpr ⟨hlamStar_mem, huStar_feas.2, hcomp_zero⟩⟩⟩
  have huStar_dom_i : G.nonsmoothCost i (uStar i) ≠ ⊤ :=
    mem_localDomain_iff.mp (mem_collectiveDomain_iff.mp huStar_feas.1 i)
  refine (TauCeti.mem_subdifferential_iff_forall_toReal_add_le
    (innerₗ (AgentSpace d i)) (hSA1.ne_bot i) huStar_dom_i).mpr fun ui hui ↦ ?_
  let u : CollectivePrimalSpace d := G.updateAction uStar i ui
  have hlu := hlagr u (G.updateAction_mem_collectiveDomain huStar_feas.1
    (mem_localDomain_iff.mpr hui))
  have hsum_diff : (∑ j : Fin N, (G.nonsmoothCost j (u j)).toReal) -
      (∑ j : Fin N, (G.nonsmoothCost j (uStar j)).toReal) =
        (G.nonsmoothCost i ui).toReal - (G.nonsmoothCost i (uStar i)).toReal :=
    G.sum_updateAction_sub (fun j w ↦ (G.nonsmoothCost j w).toReal) uStar i ui
  have hgrad_diff : ⟪G.pseudogradient uStar, u - uStar⟫_ℝ =
      ⟪G.pseudogradient uStar i, ui - uStar i⟫_ℝ := by
    have h := G.sum_updateAction_sub (fun j w ↦ ⟪G.pseudogradient uStar j, w⟫_ℝ) uStar i ui
    rw [inner_sub_right, PiLp.inner_apply, PiLp.inner_apply, inner_sub_right]
    exact h
  have hcoup_diff : ⟪lamStar, G.couplingResidual u⟫_ℝ =
      ⟪(G.couplingBlock i).adjoint lamStar, ui - uStar i⟫_ℝ := by
    have hres : G.couplingResidual u =
        G.couplingResidual uStar + G.couplingBlock i (ui - uStar i) := by
      rw [← G.couplingResidual_updateAction_sub uStar i ui]; dsimp [u]; abel
    rw [hres, inner_add_right, hcomp_zero, zero_add, ContinuousLinearMap.adjoint_inner_left]
  dsimp only [ψ] at hlu
  rw [hsum_diff, hgrad_diff, hcoup_diff] at hlu
  rw [innerₗ_apply_apply, inner_neg_right, inner_add_right, ← real_inner_comm (ui - uStar i),
    ← real_inner_comm (ui - uStar i)]
  linarith

/-- Under Standing Assumptions 1–4, `G` admits a profile `uStar` that is simultaneously a
variational generalized Nash equilibrium and a generalized Nash equilibrium. -/
theorem exists_isVariationalGNE_and_isGNE {G : CoupledCompositeGame N d m}
    (hSA1 : G.IsStandingAssumption1) (hSA2 : G.IsStandingAssumption2)
    (hSA3 : G.IsStandingAssumption3) {ℓ : ℝ≥0} (hSA4 : G.IsStandingAssumption4 ℓ) :
    ∃ uStar : CollectivePrimalSpace d, G.IsVariationalGNE uStar ∧ G.IsGNE uStar := by
  obtain ⟨uStar, hv⟩ := G.exists_isVariationalGNE hSA1 hSA3 hSA4
  exact ⟨uStar, hv, hv.isGNE hSA2⟩

end EquilibriaAndMainTheorems

end CoupledCompositeGame

end Papers.arxiv_2103_13115
