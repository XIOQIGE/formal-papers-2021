module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bobo Hua, Wendi Xu, "Existence of ground
   state solutions to some Nonlinear Schr\"{o}dinger equations on lattice graphs",
   arXiv:2108.00711, https://arxiv.org/abs/2108.00711. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_00711.PeriodicGroundState

/-!
# Bounded Potential Well Ground States for Discrete Nonlinear Schrödinger Equations

Existence of ground-state solutions to the autonomous discrete nonlinear Schrödinger equation
$-\Delta u + P(x) u = g(u)$ ($u \in H^1(G)$) with bounded potential wells $0 < P_0 \le P(x) \le
P_\infty$ tending to $P_\infty$ at infinity on integer lattices $\mathbb{Z}^d$ and general locally
finite quasi-transitive graphs, together with sharpness and Palais–Smale counterexamples:

1. **Bounded potential wells (`IsBoundedPotentialWellAt`, `IsBoundedPotentialWell`)**:
   cofinite-limit definition on arbitrary vertex types, automatic `IsBoundedPositivePotential` on
   nonempty graphs, exact `sInf`/`sSup` characterization on infinite vertex sets, and metric
   specializations along `Combinatorics.Grid.intL1Norm`, `Combinatorics.Grid.intLInfNorm`, and
   connected-graph distance `SimpleGraph.dist`.
2. **Point-mass Fréchet residual & automorphism Laplacian equivariance**:
   equivariance of `combLaplacian` along graph automorphisms and uniform control of the pointwise
   PDE residual $|-\Delta u(z) + P(z) u(z) - f(z, u(z))|$ by $\|D\Phi(u)\|_{(H^1_P)^*}$ under
   bounded degree.
3. **Bounded potential well ground states on quasi-transitive graphs**:
   attainment of `TauCeti.nehariInfimum` and `IsGroundStateSolution` on arbitrary nonempty locally
   finite graphs admitting a quasi-transitive group action without connectivity or
   vertex-transitivity hypotheses, splitting on $c = c_\infty$ versus $c < c_\infty$ and cutting off
   cofinite-escaped weak limits via `sobolevRestrictComp`.
4. **Bounded potential well ground states on $\mathbb{Z}^d$**:
   unconditional attainment for all dimensions $d \in \mathbb{N}$ along `intL1Norm` and the
   `sInf`/`sSup` formulation for $d > 0$.
5. **Intended-domain witnesses, potential-hill sharpness, and $K_2$ Palais–Smale counterexample**:
   the non-periodic radial potential well $2 - (\|x\|_1 + 1)^{-1}$ on $\mathbb{Z}^d$ with strictly
   sub-threshold ground-state energy on $\mathbb{Z}^2$, failure of `IsBoundedPotentialWell` for
   `intLatticeHillPotential`, a non-shift-invariant bounded potential well on the
   non-vertex-transitive graph `biInfiniteCombGraph`, and a concrete graph-Sobolev counterexample on
   `completeGraph (Fin 2)` to unguarded radial Palais–Smale projection outside the Nehari manifold.

## Main declarations

* `GraphSchrodinger.bddBelow_and_bddAbove_range_of_tendsto_cofinite`,
  `GraphSchrodinger.IsBoundedPotentialWellAt`, `GraphSchrodinger.IsBoundedPotentialWell`,
  `GraphSchrodinger.IsBoundedPotentialWellAt.limit_pos`,
  `GraphSchrodinger.IsBoundedPotentialWellAt.isBoundedPositivePotential`,
  `GraphSchrodinger.IsBoundedPotentialWell.isBoundedPositivePotential`,
  `GraphSchrodinger.isBoundedPotentialWellAt_of_sInf_sSup`,
  `GraphSchrodinger.isBoundedPotentialWellAt_iff_sInf_sSup_of_infinite`,
  `GraphSchrodinger.isBoundedPotentialWellAt_intLattice_l1_iff`,
  `GraphSchrodinger.isBoundedPotentialWellAt_intLattice_lInf_iff`,
  `GraphSchrodinger.isBoundedPotentialWellAt_connected_dist_iff`.
* `GraphSchrodinger.combLaplacian_comp_symm`, `GraphSchrodinger.abs_pointwise_residual_le_fderiv`.
* `GraphSchrodinger.exists_nehari_minimizer_of_isQuasiTransitiveAction_of_potentialWell`,
  `GraphSchrodinger.exists_groundStateSolution_of_isQuasiTransitiveAction_of_potentialWell`,
  `GraphSchrodinger.exists_groundStateSolution_of_subgroup_aut_of_potentialWell`,
  `GraphSchrodinger.exists_groundStateSolution_of_isQuasiTransitive_of_potentialWell`,
  `GraphSchrodinger.exists_groundStateSolution_of_isQuasiTransitive_of_potentialWell_sSup`,
  `GraphSchrodinger.exists_groundStateSolution_of_connected_tendsto_dist`.
* `GraphSchrodinger.exists_groundStateSolution_intLattice_of_isBoundedPotentialWell`,
  `GraphSchrodinger.exists_groundStateSolution_intLattice_potentialWell`,
  `GraphSchrodinger.exists_groundStateSolution_intLattice_potentialWell_sSup`.
* `GraphSchrodinger.intLatticeWellPotential`,
  `GraphSchrodinger.isBoundedPotentialWellAt_intLatticeWellPotential`,
  `GraphSchrodinger.isBoundedPotentialWell_intLatticeWellPotential`,
  `GraphSchrodinger.not_isLatticePeriodic_intLatticeWellPotential`,
  `GraphSchrodinger.exists_groundStateSolution_intLatticeWellPotential`,
  `GraphSchrodinger.not_isBoundedPotentialWell_intLatticeHillPotential`,
  `GraphSchrodinger.exists_bounded_limit_potential_without_groundStateSolution`,
  `GraphSchrodinger.combWellPotential`, `GraphSchrodinger.anisotropicK2Cubic`,
  `GraphSchrodinger.isBoundedPotentialWellAt_combWellPotential`,
  `GraphSchrodinger.exists_groundStateSolution_combWellPotential`,
  `GraphSchrodinger.exists_bounded_palaisSmale_not_spherePalaisSmale_completeGraph_fin2`.

## Source correspondence

Read against `NLS.tex` (B. Hua and W. Xu):
* Section 1 (`\label{thm2}`, `\label{thm3}`, lines 140–160) and Section 5 (lines 441–504):
  `GraphSchrodinger.bddBelow_and_bddAbove_range_of_tendsto_cofinite`,
  `GraphSchrodinger.IsBoundedPotentialWellAt`, `GraphSchrodinger.IsBoundedPotentialWell`,
  `GraphSchrodinger.isBoundedPotentialWellAt_of_sInf_sSup`,
  `GraphSchrodinger.isBoundedPotentialWellAt_iff_sInf_sSup_of_infinite`,
  `GraphSchrodinger.isBoundedPotentialWellAt_intLattice_l1_iff`,
  `GraphSchrodinger.isBoundedPotentialWellAt_intLattice_lInf_iff`,
  `GraphSchrodinger.isBoundedPotentialWellAt_connected_dist_iff`,
  `GraphSchrodinger.combLaplacian_comp_symm`, `GraphSchrodinger.abs_pointwise_residual_le_fderiv`,
  `GraphSchrodinger.exists_nehari_minimizer_of_isQuasiTransitiveAction_of_potentialWell`,
  `GraphSchrodinger.exists_groundStateSolution_of_isQuasiTransitiveAction_of_potentialWell`,
  `GraphSchrodinger.exists_groundStateSolution_of_subgroup_aut_of_potentialWell`,
  `GraphSchrodinger.exists_groundStateSolution_of_isQuasiTransitive_of_potentialWell`,
  `GraphSchrodinger.exists_groundStateSolution_of_isQuasiTransitive_of_potentialWell_sSup`,
  `GraphSchrodinger.exists_groundStateSolution_of_connected_tendsto_dist`,
  `GraphSchrodinger.exists_groundStateSolution_intLattice_of_isBoundedPotentialWell`,
  `GraphSchrodinger.exists_groundStateSolution_intLattice_potentialWell`,
  `GraphSchrodinger.exists_groundStateSolution_intLattice_potentialWell_sSup`,
  `GraphSchrodinger.intLatticeWellPotential`, `GraphSchrodinger.combWellPotential`,
  `GraphSchrodinger.exists_groundStateSolution_intLatticeWellPotential`,
  `GraphSchrodinger.not_isBoundedPotentialWell_intLatticeHillPotential`,
  `GraphSchrodinger.exists_bounded_limit_potential_without_groundStateSolution`,
  `GraphSchrodinger.exists_groundStateSolution_combWellPotential`.
* Section 3 (`\label{prop5}`, lines 309–315): `GraphSchrodinger.anisotropicK2Cubic`,
  `GraphSchrodinger.exists_bounded_palaisSmale_not_spherePalaisSmale_completeGraph_fin2`.

## Formalization notes

1. In `NLS.tex` Section 5 (lines 453–455), the proof splits on $V \equiv V_\infty$ versus $V <
   V_\infty$ on some subset and asserts strict inequality $\Phi_\infty(s u) > \Phi(s u)$ for a limit
   minimizer $u \in \mathcal{N}_\infty$, which implicitly assumes $\mathrm{supp}(u)$ meets $\{x :
   V(x) < V_\infty\}$ (e.g. via unique continuation or connectedness). Here we split directly on the
   exact energy comparison $c = c_\infty$ versus $c < c_\infty$ and use `sobolevRestrictComp` to
   handle disconnected quasi-transitive graphs unconditionally.
2. In `NLS.tex` Proposition 3.7(i) (`\label{prop5}`, line 312), the converse claim that a bounded
   Palais–Smale sequence $\{u_n\}$ for $\Phi$ projects via $u_n / \|u_n\|$ to a Palais–Smale
   sequence for $\Psi$ omits the hypothesis $u_n \in \mathcal{N}$ (used at line 729 via $\|u_n\| \ge
   \delta$). `exists_bounded_palaisSmale_not_spherePalaisSmale_completeGraph_fin2` refutes the
   unguarded literal reading directly on `WeightedSobolevH1 (completeGraph (Fin 2)) P`.
-/

@[expose] public section
open Filter Set Topology
open scoped InnerProductSpace
namespace Papers.arxiv_2108_00711
noncomputable section

/-! ### 1. Bounded Potential Wells -/
section BoundedPotentialWell

/-- A potential `P : V → ℝ` is a *bounded potential well* at asymptotic level `P_inf : ℝ` if `P` is
uniformly bounded below away from zero, bounded above everywhere by `P_inf`, and converges to
`P_inf` along `Filter.cofinite`. -/
def IsBoundedPotentialWellAt {V : Type*} (P : V → ℝ) (P_inf : ℝ) : Prop :=
  (∃ P₀ > (0 : ℝ), ∀ x : V, P₀ ≤ P x) ∧
    (∀ x : V, P x ≤ P_inf) ∧ Tendsto P Filter.cofinite (𝓝 P_inf)
/-- Definitional equality for `GraphSchrodinger.IsBoundedPotentialWellAt`. -/
theorem isBoundedPotentialWellAt_def {V : Type*} (P : V → ℝ) (P_inf : ℝ) :
    IsBoundedPotentialWellAt P P_inf = ((∃ P₀ > (0 : ℝ), ∀ x : V, P₀ ≤ P x) ∧
      (∀ x : V, P x ≤ P_inf) ∧ Tendsto P Filter.cofinite (𝓝 P_inf)) := rfl
/-- Unfolding characterization of `GraphSchrodinger.IsBoundedPotentialWellAt`. -/
@[simp, grind =] theorem isBoundedPotentialWellAt_iff {V : Type*} {P : V → ℝ} {P_inf : ℝ} :
    IsBoundedPotentialWellAt P P_inf ↔ (∃ P₀ > (0 : ℝ), ∀ x : V, P₀ ≤ P x) ∧
      (∀ x : V, P x ≤ P_inf) ∧ Tendsto P Filter.cofinite (𝓝 P_inf) := Iff.rfl

/-- A potential `P : V → ℝ` is a *bounded potential well* if it satisfies
`IsBoundedPotentialWellAt P P_inf` for some asymptotic level `P_inf : ℝ`. -/
def IsBoundedPotentialWell {V : Type*} (P : V → ℝ) : Prop :=
  ∃ P_inf : ℝ, IsBoundedPotentialWellAt P P_inf
/-- Definitional equality for `GraphSchrodinger.IsBoundedPotentialWell`. -/
theorem isBoundedPotentialWell_def {V : Type*} (P : V → ℝ) :
    IsBoundedPotentialWell P = ∃ P_inf : ℝ, IsBoundedPotentialWellAt P P_inf := rfl
/-- Unfolding characterization of `GraphSchrodinger.IsBoundedPotentialWell`. -/
@[simp, grind =] theorem isBoundedPotentialWell_iff {V : Type*} {P : V → ℝ} :
    IsBoundedPotentialWell P ↔ ∃ P_inf : ℝ, IsBoundedPotentialWellAt P P_inf := Iff.rfl

/-- On a nonempty vertex type, the asymptotic level `P_inf` of a bounded potential well is strictly
positive. -/
theorem IsBoundedPotentialWellAt.limit_pos {V : Type*} [Nonempty V] {P : V → ℝ} {P_inf : ℝ}
    (h : IsBoundedPotentialWellAt P P_inf) : 0 < P_inf := by
  obtain ⟨x₀⟩ := ‹Nonempty V›
  obtain ⟨⟨P₀, hP₀, hlow⟩, hhigh, -⟩ := h
  exact hP₀.trans_le ((hlow x₀).trans (hhigh x₀))
/-- On a nonempty vertex type, every bounded potential well at level `P_inf` satisfies
`IsBoundedPositivePotential`. -/
theorem IsBoundedPotentialWellAt.isBoundedPositivePotential {V : Type*} [Nonempty V] {P : V → ℝ}
    {P_inf : ℝ} (h : IsBoundedPotentialWellAt P P_inf) : IsBoundedPositivePotential P :=
  ⟨h.1, ⟨P_inf, h.limit_pos, h.2.1⟩⟩
/-- On a nonempty vertex type, every bounded potential well satisfies
`IsBoundedPositivePotential`. -/
theorem IsBoundedPotentialWell.isBoundedPositivePotential {V : Type*} [Nonempty V] {P : V → ℝ}
    (h : IsBoundedPotentialWell P) : IsBoundedPositivePotential P :=
  let ⟨_, hP⟩ := h; hP.isBoundedPositivePotential

/-- Every real-valued function converging to a finite limit along `Filter.cofinite` has range
bounded both below and above. -/
theorem bddBelow_and_bddAbove_range_of_tendsto_cofinite {V : Type*} {P : V → ℝ} {P_inf : ℝ}
    (hlim : Tendsto P Filter.cofinite (𝓝 P_inf)) :
    BddBelow (Set.range P) ∧ BddAbove (Set.range P) := by
  let S : Set V := P ⁻¹' Metric.ball P_inf 1
  have hSc_fin : Sᶜ.Finite := Filter.mem_cofinite.mp (hlim (Metric.ball_mem_nhds P_inf zero_lt_one))
  obtain ⟨m, hm⟩ := (hSc_fin.image P).bddBelow
  obtain ⟨M, hM⟩ := (hSc_fin.image P).bddAbove
  refine ⟨⟨min (P_inf - 1) m, ?_⟩, ⟨max (P_inf + 1) M, ?_⟩⟩
  · rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ S
    · rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hx
      exact (min_le_left _ _).trans (by linarith [(abs_lt.mp hx).1])
    · exact (min_le_right _ _).trans (hm (Set.mem_image_of_mem P hx))
  · rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ S
    · rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hx
      exact (by linarith [(abs_lt.mp hx).2] : P x ≤ P_inf + 1).trans (le_max_left _ _)
    · exact (hM (Set.mem_image_of_mem P hx)).trans (le_max_right _ _)

/-- On any vertex type `V` (finite or infinite), if `0 < P₀ ≤ sInf (Set.range P)`,
`sSup (Set.range P) = P_inf`, and `Tendsto P Filter.cofinite (𝓝 P_inf)`, then `P` satisfies
`IsBoundedPotentialWellAt P P_inf`. -/
theorem isBoundedPotentialWellAt_of_sInf_sSup {V : Type*} {P : V → ℝ} {P₀ P_inf : ℝ}
    (hP₀ : 0 < P₀) (hlow : P₀ ≤ sInf (Set.range P)) (hsup : sSup (Set.range P) = P_inf)
    (hlim : Tendsto P Filter.cofinite (𝓝 P_inf)) :
    IsBoundedPotentialWellAt P P_inf := by
  obtain ⟨hbdd_low, hbdd_up⟩ := bddBelow_and_bddAbove_range_of_tendsto_cofinite hlim
  refine ⟨⟨P₀, hP₀, fun x ↦ hlow.trans (csInf_le hbdd_low (Set.mem_range_self x))⟩,
    fun x ↦ hsup ▸ le_csSup hbdd_up (Set.mem_range_self x), hlim⟩

/-- On an infinite vertex type `V`, `IsBoundedPotentialWellAt P P_inf` is equivalent to
`0 < sInf (Set.range P)`, `sSup (Set.range P) = P_inf`, and `Tendsto P Filter.cofinite (𝓝 P_inf)`
(where `BddBelow` and `BddAbove` of `Set.range P` hold automatically from `hlim`). -/
theorem isBoundedPotentialWellAt_iff_sInf_sSup_of_infinite {V : Type*} [Infinite V] {P : V → ℝ}
    {P_inf : ℝ} :
    IsBoundedPotentialWellAt P P_inf ↔
      0 < sInf (Set.range P) ∧ sSup (Set.range P) = P_inf ∧
        Tendsto P Filter.cofinite (𝓝 P_inf) := by
  refine ⟨fun ⟨⟨P₀, hP₀, hlow⟩, hhigh, hlim⟩ ↦ ?_,
    fun ⟨hinf_pos, hsup_eq, hlim⟩ ↦
      isBoundedPotentialWellAt_of_sInf_sSup hinf_pos le_rfl hsup_eq hlim⟩
  have hbdd_up : BddAbove (Set.range P) := ⟨P_inf, by rintro _ ⟨x, rfl⟩; exact hhigh x⟩
  have hinf_pos : 0 < sInf (Set.range P) :=
    hP₀.trans_le (le_csInf (Set.range_nonempty P) (by rintro _ ⟨x, rfl⟩; exact hlow x))
  have hsup_le : sSup (Set.range P) ≤ P_inf :=
    csSup_le (Set.range_nonempty P) (by rintro _ ⟨x, rfl⟩; exact hhigh x)
  have hle_sup : P_inf ≤ sSup (Set.range P) :=
    le_of_tendsto' hlim fun x ↦ le_csSup hbdd_up (Set.mem_range_self x)
  exact ⟨hinf_pos, le_antisymm hsup_le hle_sup, hlim⟩

/-- Integer-lattice `intL1Norm` characterization of `IsBoundedPotentialWellAt` in positive dimension
`0 < d`, matching `0 < inf P ≤ sup P = P_inf` and `lim_{\|x\|_1 → ∞} P(x) = P_inf`. -/
theorem isBoundedPotentialWellAt_intLattice_l1_iff {d : ℕ} (hd : 0 < d)
    {P : (Fin d → ℤ) → ℝ} {P_inf : ℝ} :
    IsBoundedPotentialWellAt P P_inf ↔
      0 < sInf (Set.range P) ∧ sSup (Set.range P) = P_inf ∧
        Tendsto P (atTop.comap Combinatorics.Grid.intL1Norm) (𝓝 P_inf) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [isBoundedPotentialWellAt_iff_sInf_sSup_of_infinite,
    Combinatorics.Grid.cofinite_eq_comap_intL1Norm d]
/-- Integer-lattice `intLInfNorm` characterization of `IsBoundedPotentialWellAt` in positive
dimension `0 < d`, matching `0 < inf P ≤ sup P = P_inf` and `lim_{\|x\|_∞ → ∞} P(x) = P_inf`. -/
theorem isBoundedPotentialWellAt_intLattice_lInf_iff {d : ℕ} (hd : 0 < d)
    {P : (Fin d → ℤ) → ℝ} {P_inf : ℝ} :
    IsBoundedPotentialWellAt P P_inf ↔
      0 < sInf (Set.range P) ∧ sSup (Set.range P) = P_inf ∧
        Tendsto P (atTop.comap Combinatorics.Grid.intLInfNorm) (𝓝 P_inf) := by
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  rw [isBoundedPotentialWellAt_iff_sInf_sSup_of_infinite,
    Combinatorics.Grid.cofinite_eq_comap_intLInfNorm d]
/-- Connected locally finite infinite graph distance characterization of `IsBoundedPotentialWellAt`
along `fun x ↦ G.dist x x₀`. -/
theorem isBoundedPotentialWellAt_connected_dist_iff {V : Type*} [Infinite V]
    {G : SimpleGraph V} [G.LocallyFinite] (hconn : G.Connected) (x₀ : V)
    {P : V → ℝ} {P_inf : ℝ} :
    IsBoundedPotentialWellAt P P_inf ↔
      0 < sInf (Set.range P) ∧ sSup (Set.range P) = P_inf ∧
        Tendsto P (atTop.comap (fun x ↦ G.dist x x₀)) (𝓝 P_inf) := by
  rw [isBoundedPotentialWellAt_iff_sInf_sSup_of_infinite,
    cofinite_eq_comap_dist_of_connected hconn x₀]
end BoundedPotentialWell

/-! ### 2. Point-Mass Fréchet Residual and Automorphism Laplacian Equivariance -/
section PointMassResidual
/-- Pointwise equivariance of the combinatorial Laplacian `combLaplacian` under pullback by a graph
automorphism `σ : G ≃g G`. -/
theorem combLaplacian_comp_symm {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (σ : G ≃g G) (u : V → ℝ) (x : V) :
    combLaplacian G (fun y ↦ u (σ.symm y)) x = combLaplacian G u (σ.symm x) := by
  rw [combLaplacian_def, combLaplacian_def]
  refine Finset.sum_equiv σ.symm.toEquiv (fun y ↦ ?_) (fun _ _ ↦ rfl)
  rw [G.mem_neighborFinset, G.mem_neighborFinset]
  exact σ.symm.map_adj_iff.symm

/-- On a locally finite graph `G` of bounded degree `d` with potential `P ≤ c₂` (`0 < c₂`), the
pointwise PDE residual at any vertex `z : V` is controlled by the dual norm of
`fderiv ℝ (schrodingerFunctional G P f) u` via testing against the Dirac mass at `z`. -/
theorem abs_pointwise_residual_le_fderiv {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {P : V → ℝ} [IsBoundedPositivePotential P] {f : V → ℝ → ℝ} [IsNehariNonlinearity f]
    {d : ℕ} (hd : G.HasBoundedDegree d) {c₂ : ℝ} (hc₂ : 0 < c₂) (hhigh : ∀ x : V, P x ≤ c₂)
    (u : WeightedSobolevH1 G P) (z : V) :
    |-combLaplacian G u z + P z * u z - f z (u z)| ≤
      Real.sqrt (2 * (d : ℝ) + c₂) * ‖fderiv ℝ (schrodingerFunctional G P f) u‖ := by
  classical
  let δz : V →₀ ℝ := Finsupp.single z 1
  let φ : WeightedSobolevH1 G P := weightedOfFinsupp G P δz
  have hsupp : δz.support = {z} := Finsupp.support_single z one_ne_zero
  have hcoe : (φ.toSobolev : V → ℝ) = (δz : V → ℝ) := funext (ofFinsupp_apply δz)
  have hdir : (∑' x : V, dirichletForm G u.toSobolev φ.toSobolev x) = -combLaplacian G u z := by
    change (∑' x : V, dirichletForm G u φ.toSobolev x) = -combLaplacian G u z
    rw [hcoe, tsum_dirichletForm_finsupp, hsupp, Finset.sum_singleton, Finsupp.single_eq_same,
      mul_one]
  have hpot : (∑' x : V, P x * (u x * φ x)) = P z * u z := by
    rw [tsum_eq_single z fun x hx ↦ by
      rw [weightedOfFinsupp_apply, Finsupp.single_eq_of_ne hx, mul_zero, mul_zero]]
    rw [weightedOfFinsupp_apply, Finsupp.single_eq_same, mul_one]
  have hnem : (∑' x : V, f x (u x) * φ x) = f z (u z) := by
    rw [tsum_eq_single z fun x hx ↦ by
      rw [weightedOfFinsupp_apply, Finsupp.single_eq_of_ne hx, mul_zero]]
    rw [weightedOfFinsupp_apply, Finsupp.single_eq_same, mul_one]
  have hdf_eq : fderiv ℝ (schrodingerFunctional G P f) u φ =
      -combLaplacian G u z + P z * u z - f z (u z) := by
    rw [fderiv_schrodingerFunctional_apply, inner_weightedSobolevH1_eq_add_tsum, hdir, hpot, hnem]
  have hlp_sq : ‖weightedToLp2Equiv G P hd φ‖ ^ 2 = 1 := by
    have hsq : HasSum (fun x : V ↦ (weightedToLp2Equiv G P hd φ x) ^ 2)
        (‖weightedToLp2Equiv G P hd φ‖ ^ 2) := by
      simpa [Real.norm_eq_abs, sq_abs] using
        lp.hasSum_norm (p := 2) (by norm_num) (weightedToLp2Equiv G P hd φ)
    rw [← hsq.tsum_eq, tsum_eq_single z fun x hx ↦ by
      rw [weightedToLp2Equiv_apply, weightedOfFinsupp_apply, Finsupp.single_eq_of_ne hx, sq,
        mul_zero]]
    rw [weightedToLp2Equiv_apply, weightedOfFinsupp_apply, Finsupp.single_eq_same, one_pow]
  have hlp_norm : ‖weightedToLp2Equiv G P hd φ‖ = 1 := by
    nlinarith [norm_nonneg (weightedToLp2Equiv G P hd φ)]
  have hφ_norm : ‖φ‖ ≤ Real.sqrt (2 * (d : ℝ) + c₂) := by
    simpa only [hlp_norm, mul_one] using norm_le_sqrt_add_mul_weightedToLp2Equiv hd hc₂ hhigh φ
  have hop : |fderiv ℝ (schrodingerFunctional G P f) u φ| ≤
      ‖fderiv ℝ (schrodingerFunctional G P f) u‖ * ‖φ‖ := by
    simpa only [Real.norm_eq_abs] using (fderiv ℝ (schrodingerFunctional G P f) u).le_opNorm φ
  rw [← hdf_eq, mul_comm]
  exact hop.trans (mul_le_mul_of_nonneg_left hφ_norm (norm_nonneg _))

end PointMassResidual

/-! ### 3. Bounded Potential Well Ground States on Quasi-Transitive Graphs -/
section QuasiTransitivePotentialWell

private lemma nehariInfimum_const_le_of_tendsto_cofinite {V : Type*} [Nonempty V]
    (G : SimpleGraph V) [G.LocallyFinite] {Γ : Type*} [Group Γ] [MulAction Γ V]
    (hqt : G.IsQuasiTransitiveAction Γ) {P : V → ℝ} {P_inf : ℝ}
    (hP : IsBoundedPotentialWellAt P P_inf) (g : ℝ → ℝ) [IsAutonomousNehariNonlinearity g]
    {M δ c : ℝ} (hδ_pos : 0 < δ)
    (u₁ : ℕ →
      have : IsBoundedPositivePotential P := hP.isBoundedPositivePotential
      WeightedSobolevH1 G P)
    (hu₁_mem :
      have : IsBoundedPositivePotential P := hP.isBoundedPositivePotential
      ∀ n, u₁ n ∈ TauCeti.nehariManifold (schrodingerFunctional G P (fun _ ↦ g)))
    (hu₁_norm :
      have : IsBoundedPositivePotential P := hP.isBoundedPositivePotential
      ∀ n, ‖u₁ n‖ ≤ M)
    (hu₁_val :
      have : IsBoundedPositivePotential P := hP.isBoundedPositivePotential
      Tendsto (fun n ↦ schrodingerFunctional G P (fun _ ↦ g) (u₁ n)) atTop (𝓝 c))
    (hu₁_deriv :
      have : IsBoundedPositivePotential P := hP.isBoundedPositivePotential
      Tendsto (fun n ↦ ‖fderiv ℝ (schrodingerFunctional G P (fun _ ↦ g)) (u₁ n)‖) atTop (𝓝 0))
    {z : ℕ → V} (hz : ∀ n, δ ≤ |u₁ n (z n)|)
    (hz_cof : Tendsto z atTop Filter.cofinite) :
    have : IsBoundedPositivePotential (fun _ : V ↦ P_inf) :=
      IsBoundedPositivePotential.const hP.limit_pos
    TauCeti.nehariInfimum (schrodingerFunctional G (fun _ ↦ P_inf) (fun _ ↦ g)) ≤ c := by
  have : IsBoundedPositivePotential P := hP.isBoundedPositivePotential
  have hP_inf_pos : 0 < P_inf := hP.limit_pos
  let P_const : V → ℝ := fun _ ↦ P_inf
  have : IsBoundedPositivePotential P_const := IsBoundedPositivePotential.const hP_inf_pos
  let f : V → ℝ → ℝ := fun _ ↦ g
  let Φ := schrodingerFunctional G P f
  let Φ_inf := schrodingerFunctional G P_const f
  have : G.IsIsometricAction Γ := (SimpleGraph.isQuasiTransitiveAction_iff.mp hqt).2
  obtain ⟨x₀, γ, ρ, hρ, horb⟩ := exists_subseq_orbit_eq hqt z
  let α : ℕ → (G ≃g G) := fun m ↦ G.mulActionIso (γ m)
  have hsymm_x₀ (m : ℕ) : (α m).symm x₀ = z (ρ m) := (α m).injective
    (by rw [RelIso.apply_symm_apply, SimpleGraph.mulActionIso_apply]; exact (horb m).symm)
  have hx₀_cof : Tendsto (fun m ↦ (α m).symm x₀) atTop Filter.cofinite :=
    (hz_cof.comp hρ.tendsto_atTop).congr fun m ↦ (hsymm_x₀ m).symm
  let v : ℕ → WeightedSobolevH1 G P_const :=
    fun m ↦ ⟨sobolevPullback G (α m) (u₁ (ρ m)).toSobolev⟩
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_norm_equiv_weightedToSobolevEquiv (G := G) (P := P)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_norm_equiv_weightedToSobolevEquiv (G := G) (P := P_const)
  have hv_norm (m : ℕ) : ‖v m‖ ≤ C₂ * (C₁ * M) := by
    have h1 := (hC₁ (u₁ (ρ m))).1
    rw [weightedToSobolevEquiv_apply, inv_mul_le_iff₀ hC₁_pos] at h1
    have h2 := (hC₂ (v m)).2
    simp only [weightedToSobolevEquiv_apply, v, LinearIsometryEquiv.norm_map] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left
      (h1.trans (mul_le_mul_of_nonneg_left (hu₁_norm (ρ m)) hC₁_pos.le)) hC₂_pos.le)
  obtain ⟨v₀, τ, hτ, hv_weak⟩ := exists_subseq_tendsto_toWeakSpace ⟨C₂ * (C₁ * M), hv_norm⟩
  have hv_pt (y : V) : Tendsto (fun j ↦ v (τ j) y) atTop (𝓝 (v₀ y)) :=
    tendsto_apply_of_tendsto_toWeakSpace hv_weak y
  have hv₀_x₀ : δ ≤ |v₀ x₀| := ge_of_tendsto (hv_pt x₀).abs
    (Eventually.of_forall fun j ↦ by
      simpa only [v, mk_weightedSobolevH1_apply, sobolevPullback_apply, toSobolev_apply,
        hsymm_x₀] using hz (ρ (τ j)))
  have hv₀_x₀_ne : v₀.toSobolev x₀ ≠ 0 :=
    fun h0 ↦ (hδ_pos.trans_le hv₀_x₀).ne' (by rw [← toSobolev_apply, h0, abs_zero])
  obtain ⟨d, hd⟩ := exists_hasBoundedDegree_of_isQuasiTransitiveAction hqt
  have hsol_comp (y : V) (hy : G.Reachable y x₀) :
      -combLaplacian G v₀.toSobolev y + P_inf * v₀.toSobolev y = g (v₀.toSobolev y) := by
    let res : ℕ → ℝ := fun j ↦
      -combLaplacian G (u₁ (ρ (τ j))) ((α (τ j)).symm y) +
        P ((α (τ j)).symm y) * u₁ (ρ (τ j)) ((α (τ j)).symm y) -
        g (u₁ (ρ (τ j)) ((α (τ j)).symm y))
    have hres_bound : Tendsto
        (fun j ↦ Real.sqrt (2 * (d : ℝ) + P_inf) * ‖fderiv ℝ Φ (u₁ (ρ (τ j)))‖) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using
        (hu₁_deriv.comp (hρ.comp hτ).tendsto_atTop).const_mul (Real.sqrt (2 * (d : ℝ) + P_inf))
    have hres_zero : Tendsto res atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <|
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hres_bound
          (fun _ ↦ norm_nonneg _) fun j ↦ by
          rw [Real.norm_eq_abs]
          exact abs_pointwise_residual_le_fderiv (f := f) hd hP_inf_pos hP.2.1 (u₁ (ρ (τ j)))
            ((α (τ j)).symm y)
    have hres_eq (j : ℕ) : res j =
        -combLaplacian G (v (τ j)) y + P ((α (τ j)).symm y) * v (τ j) y - g (v (τ j) y) := by
      have hlap : combLaplacian G (v (τ j)) y =
          combLaplacian G (u₁ (ρ (τ j))) ((α (τ j)).symm y) :=
        combLaplacian_comp_symm G (α (τ j)) (u₁ (ρ (τ j))) y
      dsimp only [res]; rw [← hlap]; rfl
    have hlap_lim :
        Tendsto (fun j ↦ combLaplacian G (v (τ j)) y) atTop (𝓝 (combLaplacian G v₀ y)) := by
      rw [combLaplacian_def G v₀ y]
      exact (tendsto_finsetSum (G.neighborFinset y) fun w _ ↦
        (hv_pt w).sub (hv_pt y)).congr fun j ↦ (combLaplacian_def G (v (τ j)) y).symm
    have hy_cof : Tendsto (fun j ↦ (α (τ j)).symm y) atTop Filter.cofinite :=
      tendsto_cofinite_apply_of_reachable hy (g := fun j ↦ (α (τ j)).symm)
        (hx₀_cof.comp hτ.tendsto_atTop)
    have hP_lim : Tendsto (fun j ↦ P ((α (τ j)).symm y)) atTop (𝓝 P_inf) := hP.2.2.comp hy_cof
    have hg_lim : Tendsto (fun j ↦ g (v (τ j) y)) atTop (𝓝 (g (v₀ y))) :=
      (IsAutonomousNehariNonlinearity.continuous.tendsto (v₀ y)).comp (hv_pt y)
    have hres_lim : Tendsto res atTop
        (𝓝 (-combLaplacian G v₀ y + P_inf * v₀ y - g (v₀ y))) :=
      ((hlap_lim.neg.add (hP_lim.mul (hv_pt y))).sub hg_lim).congr fun j ↦ (hres_eq j).symm
    exact sub_eq_zero.mp (tendsto_nhds_unique hres_lim hres_zero)
  let w_cut : SobolevH1 G := sobolevRestrictComp G hd x₀ v₀.toSobolev
  have hw_cut_ne : w_cut ≠ 0 := sobolevRestrictComp_ne_zero_of_apply_ne_zero hd hv₀_x₀_ne
  have hw_cut_pt : IsPointwiseSolution G P_const f w_cut :=
    isPointwiseSolution_sobolevRestrictComp hd (nehari_apply_zero f x₀) hsol_comp
  let w_inf : WeightedSobolevH1 G P_const := ⟨w_cut⟩
  have hw_inf_ne : w_inf ≠ 0 := fun h0 ↦ hw_cut_ne (congrArg WeightedSobolevH1.toSobolev h0)
  have hw_inf_crit : fderiv ℝ Φ_inf w_inf = 0 :=
    fderiv_schrodingerFunctional_eq_zero_iff_isWeakSolution.mpr
      (isWeakSolution_iff_isPointwiseSolution.mpr hw_cut_pt)
  have hw_inf_mem : w_inf ∈ TauCeti.nehariManifold Φ_inf :=
    TauCeti.mem_nehariManifold_iff.mpr ⟨hw_inf_ne, by rw [hw_inf_crit]; simp⟩
  have hc_inf_le_w : TauCeti.nehariInfimum Φ_inf ≤ Φ_inf w_inf := TauCeti.nehariInfimum_le
    (bddBelow_image_nehariManifold_actionFunctional (I := schrodingerNemytskii G P_const f))
    hw_inf_mem
  have hw_le_v₀ :
      (∑' x : V, nehariDensity f x (w_inf x)) ≤ ∑' x : V, nehariDensity f x (v₀ x) := by
    refine (summable_nehariDensity f (weightedToLp2CLM G P_const w_inf)).tsum_le_tsum
      (fun x ↦ ?_) (summable_nehariDensity f (weightedToLp2CLM G P_const v₀))
    change nehariDensity f x (w_cut x) ≤ nehariDensity f x (v₀ x)
    by_cases hx : G.Reachable x x₀
    · rw [sobolevRestrictComp_apply_of_reachable hd x₀ v₀.toSobolev hx]; exact le_rfl
    · rw [sobolevRestrictComp_apply_of_not_reachable hd x₀ v₀.toSobolev hx, nehariDensity_zero]
      exact nehariDensity_nonneg f x (v₀ x)
  have hv_dens_lim :
      Tendsto (fun j ↦ ∑' x : V, nehariDensity f x (v (τ j) x)) atTop (𝓝 c) := by
    refine (hu₁_val.comp (hρ.comp hτ).tendsto_atTop).congr fun j ↦ ?_
    dsimp only [Function.comp_def, Φ]
    rw [schrodingerFunctional_eq_tsum_nehariDensity_of_mem_nehariManifold (hu₁_mem (ρ (τ j)))]
    exact (tsum_nehariDensity_comp_equiv (σ := (α (τ j)).symm.toEquiv) (fun _ _ ↦ rfl)
      (u₁ (ρ (τ j)))).symm
  have hv₀_le_c : (∑' x : V, nehariDensity f x (v₀ x)) ≤ c :=
    tsum_nehariDensity_le_of_tendsto
      (u := fun j ↦ weightedToLp2CLM G P_const (v (τ j)))
      (u₀ := weightedToLp2CLM G P_const v₀) hv_dens_lim hv_pt
  have hw_eq_dens : Φ_inf w_inf = ∑' x : V, nehariDensity f x (w_inf x) :=
    schrodingerFunctional_eq_tsum_nehariDensity_of_mem_nehariManifold hw_inf_mem
  linarith

/-- On any nonempty locally finite graph `G` admitting a quasi-transitive group action of `Γ`
(without assuming connectivity or vertex-transitivity), if `P` is a bounded potential well at level
`P_inf` and `g` is an autonomous superquadratic Nehari nonlinearity, then the Nehari infimum of
`schrodingerFunctional G P (fun _ ↦ g)` is attained at a critical point on
`TauCeti.nehariManifold`. -/
theorem exists_nehari_minimizer_of_isQuasiTransitiveAction_of_potentialWell {V : Type*} [Nonempty V]
    (G : SimpleGraph V) [G.LocallyFinite] {Γ : Type*} [Group Γ] [MulAction Γ V]
    (hqt : G.IsQuasiTransitiveAction Γ) {P : V → ℝ} {P_inf : ℝ}
    (hP : IsBoundedPotentialWellAt P P_inf) (g : ℝ → ℝ) [IsAutonomousNehariNonlinearity g] :
    have : IsBoundedPositivePotential P := hP.isBoundedPositivePotential
    ∃ u ∈ TauCeti.nehariManifold (schrodingerFunctional G P (fun _ ↦ g)),
      fderiv ℝ (schrodingerFunctional G P (fun _ ↦ g)) u = 0 ∧
        schrodingerFunctional G P (fun _ ↦ g) u =
          TauCeti.nehariInfimum (schrodingerFunctional G P (fun _ ↦ g)) := by
  have : IsBoundedPositivePotential P := hP.isBoundedPositivePotential
  have hP_inf_pos : 0 < P_inf := hP.limit_pos
  let P_const : V → ℝ := fun _ ↦ P_inf
  have : IsBoundedPositivePotential P_const := IsBoundedPositivePotential.const hP_inf_pos
  let f : V → ℝ → ℝ := fun _ ↦ g
  let Φ := schrodingerFunctional G P f
  let Φ_inf := schrodingerFunctional G P_const f
  let c := TauCeti.nehariInfimum Φ
  let c_inf := TauCeti.nehariInfimum Φ_inf
  obtain ⟨u_inf, hu_inf_mem, _, hu_inf_eq⟩ := exists_nehari_minimizer_of_isQuasiTransitiveAction G
    hqt P_const (fun _ _ ↦ rfl) f (fun _ _ _ ↦ rfl)
  change Φ_inf u_inf = c_inf at hu_inf_eq
  have hu_inf_ne : u_inf ≠ 0 := (TauCeti.mem_nehariManifold_iff.mp hu_inf_mem).1
  let uP : WeightedSobolevH1 G P := ⟨u_inf.toSobolev⟩
  have huP_ne : uP ≠ 0 := fun h0 ↦ hu_inf_ne (WeightedSobolevH1.ext fun x ↦ DFunLike.congr_fun h0 x)
  let s : ℝ := nehariScale (schrodingerNemytskii G P f) uP
  have hs_pos : 0 < s := nehariScale_pos huP_ne
  have hs_mem : s • uP ∈ TauCeti.nehariManifold Φ := by
    rw [show Φ = actionFunctional (schrodingerNemytskii G P f) from schrodingerFunctional_def G P f]
    exact nehariScale_smul_mem_nehariManifold huP_ne
  have hc_le_s : c ≤ Φ (s • uP) := TauCeti.nehariInfimum_le
    (bddBelow_image_nehariManifold_actionFunctional (I := schrodingerNemytskii G P f)) hs_mem
  have hnorm_le : ‖s • uP‖ ^ 2 ≤ ‖s • u_inf‖ ^ 2 := by
    rw [norm_sq_weightedSobolevH1_eq_dirichletEnergy_add,
      norm_sq_weightedSobolevH1_eq_dirichletEnergy_add]
    have hpot_le : (∑' x : V, P x * ((s • uP) x) ^ 2) ≤
        ∑' x : V, P_const x * ((s • u_inf) x) ^ 2 :=
      (summable_pot_sq_sobolevH1 P (s • uP).toSobolev).tsum_le_tsum
        (fun x ↦ mul_le_mul_of_nonneg_right (hP.2.1 x) (sq_nonneg _))
        (summable_pot_sq_sobolevH1 P_const (s • u_inf).toSobolev)
    change dirichletEnergy G (s • u_inf.toSobolev) + (∑' x, P x * ((s • uP) x) ^ 2) ≤
      dirichletEnergy G (s • u_inf.toSobolev) + ∑' x, P_const x * ((s • u_inf) x) ^ 2
    linarith
  have hnem_eq : schrodingerNemytskii G P f (s • uP) =
      schrodingerNemytskii G P_const f (s • u_inf) := by
    rw [schrodingerNemytskii_eq_tsum, schrodingerNemytskii_eq_tsum]; rfl
  have hΦ_s_le : Φ (s • uP) ≤ Φ_inf (s • u_inf) := by
    dsimp only [Φ, Φ_inf]; rw [schrodingerFunctional_apply, schrodingerFunctional_apply, hnem_eq]
    linarith
  have hu_inf_mem' :
      u_inf ∈ TauCeti.nehariManifold (actionFunctional (schrodingerNemytskii G P_const f)) := by
    rw [← schrodingerFunctional_def]; exact hu_inf_mem
  have hΦ_inf_ray : Φ_inf (s • u_inf) ≤ Φ_inf u_inf := by
    dsimp only [Φ_inf]; rw [schrodingerFunctional_def]
    exact actionFunctional_smul_le_of_mem_nehariManifold hu_inf_mem' hs_pos.le
  have hc_le : c ≤ c_inf := hc_le_s.trans (hΦ_s_le.trans (hΦ_inf_ray.trans_eq hu_inf_eq))
  rcases lt_or_eq_of_le hc_le with hc_lt | hc_eq
  · obtain ⟨w, _, hps⟩ :=
      exists_sphere_and_nehari_palaisSmaleSeq_nehariInfimum (I := schrodingerNemytskii G P f)
    let u₀_seq : ℕ → WeightedSobolevH1 G P :=
      fun n ↦ (nehariHomeo (schrodingerNemytskii G P f) (w n) : WeightedSobolevH1 G P)
    have hu₀_mem (n : ℕ) : u₀_seq n ∈ TauCeti.nehariManifold Φ := by
      change (nehariHomeo (schrodingerNemytskii G P f) (w n) : WeightedSobolevH1 G P) ∈
        TauCeti.nehariManifold (schrodingerFunctional G P f)
      rw [schrodingerFunctional_def]; exact (nehariHomeo (schrodingerNemytskii G P f) (w n)).2
    obtain ⟨hu₀_val_raw, hu₀_deriv_raw⟩ := TauCeti.isPalaisSmaleSeqAt_iff.mp hps
    have hu₀_val : Tendsto (fun n ↦ Φ (u₀_seq n)) atTop (𝓝 c) := by
      simpa only [Function.comp_def, Φ, c, u₀_seq, schrodingerFunctional_def] using hu₀_val_raw
    have hu₀_deriv : Tendsto (fun n ↦ ‖fderiv ℝ Φ (u₀_seq n)‖) atTop (𝓝 0) := by
      simpa only [Φ, u₀_seq, schrodingerFunctional_def] using hu₀_deriv_raw
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hu₀_val.eventually (Iio_mem_nhds (lt_add_one c)))
    let u₁ : ℕ → WeightedSobolevH1 G P := fun n ↦ u₀_seq (n + N₀)
    have hu₁_mem (n : ℕ) : u₁ n ∈ TauCeti.nehariManifold Φ := hu₀_mem (n + N₀)
    have hu₁_le (n : ℕ) : Φ (u₁ n) ≤ c + 1 := (hN₀ (n + N₀) (Nat.le_add_left N₀ n)).le
    have hu₁_val : Tendsto (fun n ↦ Φ (u₁ n)) atTop (𝓝 c) :=
      hu₀_val.comp (tendsto_add_atTop_nat N₀)
    have hu₁_deriv : Tendsto (fun n ↦ ‖fderiv ℝ Φ (u₁ n)‖) atTop (𝓝 0) :=
      hu₀_deriv.comp (tendsto_add_atTop_nat N₀)
    obtain ⟨M, hM_pos, hM⟩ := exists_norm_le_of_mem_nehariManifold_of_functional_le G P f (c + 1)
    have hu₁_norm (n : ℕ) : ‖u₁ n‖ ≤ M := hM (u₁ n) (hu₁_mem n) (hu₁_le n)
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      exists_pos_le_abs_of_mem_nehariManifold_of_norm_le (G := G) (P := P) (f := f) hM_pos
    choose z hz using fun n : ℕ ↦ hδ (u₁ n) (hu₁_mem n) (hu₁_norm n)
    rcases exists_const_subseq_or_tendsto_cofinite z with ⟨z₀, σ, hσ, hz_eq⟩ | hz_cof
    · obtain ⟨u₀, τ, hτ, hw_lim⟩ :=
        exists_subseq_tendsto_toWeakSpace ⟨M, fun k ↦ hu₁_norm (σ k)⟩
      have hpt (x : V) : Tendsto (fun j ↦ u₁ (σ (τ j)) x) atTop (𝓝 (u₀ x)) :=
        tendsto_apply_of_tendsto_toWeakSpace hw_lim x
      have hu₀_z₀ : δ ≤ |u₀ z₀| := ge_of_tendsto (hpt z₀).abs
        (Eventually.of_forall fun j ↦ by simpa only [hz_eq (τ j)] using hz (σ (τ j)))
      have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ (hδ_pos.trans_le hu₀_z₀).ne' (by simp [h0])
      have hu₀_crit : fderiv ℝ Φ u₀ = 0 :=
        fderiv_schrodingerFunctional_eq_zero_of_tendsto_toWeakSpace hw_lim
          (hu₁_deriv.comp (hσ.comp hτ).tendsto_atTop)
      have hu₀_mem_N : u₀ ∈ TauCeti.nehariManifold Φ :=
        TauCeti.mem_nehariManifold_iff.mpr ⟨hu₀_ne, by rw [hu₀_crit]; simp⟩
      have hdens_lim :
          Tendsto (fun j ↦ ∑' x : V, nehariDensity f x (u₁ (σ (τ j)) x)) atTop (𝓝 c) :=
        (hu₁_val.comp (hσ.comp hτ).tendsto_atTop).congr fun j ↦
          schrodingerFunctional_eq_tsum_nehariDensity_of_mem_nehariManifold (hu₁_mem (σ (τ j)))
      have hu₀_le_c : Φ u₀ ≤ c := by
        dsimp only [Φ]
        rw [schrodingerFunctional_eq_tsum_nehariDensity_of_mem_nehariManifold hu₀_mem_N]
        exact tsum_nehariDensity_le_of_tendsto
          (u := fun j ↦ weightedToLp2CLM G P (u₁ (σ (τ j))))
          (u₀ := weightedToLp2CLM G P u₀) hdens_lim hpt
      exact ⟨u₀, hu₀_mem_N, hu₀_crit,
        (fderiv_schrodingerFunctional_eq_zero_of_le_nehariInfimum hu₀_mem_N hu₀_le_c).2⟩
    · exact absurd (nehariInfimum_const_le_of_tendsto_cofinite G hqt hP g hδ_pos u₁ hu₁_mem
        hu₁_norm hu₁_val hu₁_deriv hz hz_cof) hc_lt.not_ge
  · have hΦ_inf_eq : Φ_inf (s • u_inf) = Φ_inf u_inf := by linarith
    have hs_one : s = 1 := by
      by_contra hne
      have hscale1 : nehariScale (schrodingerNemytskii G P_const f) u_inf = 1 :=
        nehariScale_eq_one_of_mem_nehariManifold hu_inf_mem'
      have hlt := actionFunctional_smul_lt_nehariScale (I := schrodingerNemytskii G P_const f)
        hu_inf_ne hs_pos.le (hscale1.symm ▸ hne)
      rw [hscale1, one_smul, ← schrodingerFunctional_def] at hlt
      exact hlt.ne hΦ_inf_eq
    have huP_mem : uP ∈ TauCeti.nehariManifold Φ := by simpa only [hs_one, one_smul] using hs_mem
    have huP_le : Φ uP ≤ c := by
      have hs_eq_c : Φ (s • uP) = c := by linarith
      simpa only [hs_one, one_smul] using hs_eq_c.le
    exact ⟨uP, huP_mem, fderiv_schrodingerFunctional_eq_zero_of_le_nehariInfimum huP_mem huP_le⟩

/-- On any nonempty locally finite graph `G` admitting a quasi-transitive group action of `Γ`,
every bounded potential well `P` (`IsBoundedPotentialWellAt P P_inf`) and autonomous superquadratic
Nehari nonlinearity `g` admit a ground-state solution in `SobolevH1 G`. -/
theorem exists_groundStateSolution_of_isQuasiTransitiveAction_of_potentialWell {V : Type*}
    [Nonempty V] (G : SimpleGraph V) [G.LocallyFinite] {Γ : Type*} [Group Γ] [MulAction Γ V]
    (hqt : G.IsQuasiTransitiveAction Γ) {P : V → ℝ} {P_inf : ℝ}
    (hP : IsBoundedPotentialWellAt P P_inf) (g : ℝ → ℝ) [IsAutonomousNehariNonlinearity g] :
    ∃ u : SobolevH1 G, IsGroundStateSolution G P (fun _ ↦ g) u := by
  have : IsBoundedPositivePotential P := hP.isBoundedPositivePotential
  obtain ⟨u, hu_mem, hu_crit, hu_eq⟩ :=
    exists_nehari_minimizer_of_isQuasiTransitiveAction_of_potentialWell G hqt hP g
  exact ⟨u.toSobolev, isGroundStateSolution_of_nehari_minimizer hu_mem hu_crit hu_eq.le⟩
/-- Subgroup formulation of bounded-potential-well ground-state existence on quasi-transitive
graphs: if `Γ : Subgroup (G ≃g G)` acts with finitely many vertex orbits on a nonempty locally
finite graph `G`, then every bounded potential well `P` and autonomous superquadratic Nehari
nonlinearity `g` admit a ground-state solution in `SobolevH1 G`. -/
theorem exists_groundStateSolution_of_subgroup_aut_of_potentialWell {V : Type*} [Nonempty V]
    (G : SimpleGraph V) [G.LocallyFinite] (Γ : Subgroup (G ≃g G))
    [Finite (MulAction.orbitRel.Quotient Γ V)] {P : V → ℝ} {P_inf : ℝ}
    (hP : IsBoundedPotentialWellAt P P_inf) (g : ℝ → ℝ) [IsAutonomousNehariNonlinearity g] :
    ∃ u : SobolevH1 G, IsGroundStateSolution G P (fun _ ↦ g) u :=
  exists_groundStateSolution_of_isQuasiTransitiveAction_of_potentialWell G
    ((isQuasiTransitiveAction_subgroup_iff G Γ).mpr ‹_›) hP g
/-- Full automorphism-group specialization: on any nonempty locally finite quasi-transitive graph
`G`, every bounded potential well `P` and autonomous superquadratic Nehari nonlinearity `g` admit a
ground-state solution in `SobolevH1 G`. -/
theorem exists_groundStateSolution_of_isQuasiTransitive_of_potentialWell {V : Type*} [Nonempty V]
    (G : SimpleGraph V) [G.LocallyFinite] (hqt : G.IsQuasiTransitive) {P : V → ℝ} {P_inf : ℝ}
    (hP : IsBoundedPotentialWellAt P P_inf) (g : ℝ → ℝ) [IsAutonomousNehariNonlinearity g] :
    ∃ u : SobolevH1 G, IsGroundStateSolution G P (fun _ ↦ g) u :=
  exists_groundStateSolution_of_isQuasiTransitiveAction_of_potentialWell G
    (SimpleGraph.isQuasiTransitiveAction_iff.mpr
      ⟨SimpleGraph.isQuasiTransitive_iff.mp hqt, inferInstance⟩) hP g
/-- `sInf`/`sSup` formulation on nonempty locally finite quasi-transitive graphs: if
`0 < P₀ ≤ sInf (Set.range P)`, `sSup (Set.range P) = P_inf`, and
`Tendsto P Filter.cofinite (𝓝 P_inf)`, then `-\Delta u + P(x) u = g(u)` admits a ground-state
solution in `SobolevH1 G`. -/
theorem exists_groundStateSolution_of_isQuasiTransitive_of_potentialWell_sSup {V : Type*}
    [Nonempty V] (G : SimpleGraph V) [G.LocallyFinite] (hqt : G.IsQuasiTransitive) {P : V → ℝ}
    {P₀ P_inf : ℝ} (hP₀ : 0 < P₀) (hlow : P₀ ≤ sInf (Set.range P))
    (hsup : sSup (Set.range P) = P_inf) (hlim : Tendsto P Filter.cofinite (𝓝 P_inf))
    (g : ℝ → ℝ) [IsAutonomousNehariNonlinearity g] :
    ∃ u : SobolevH1 G, IsGroundStateSolution G P (fun _ ↦ g) u :=
  exists_groundStateSolution_of_isQuasiTransitive_of_potentialWell G hqt
    (isBoundedPotentialWellAt_of_sInf_sSup hP₀ hlow hsup hlim) g
/-- Connected-graph metric specialization: on any connected locally finite quasi-transitive graph
`G` with basepoint `x₀ : V`, if `0 < P₀ ≤ P x ≤ P_inf` and `P x → P_inf` as `G.dist x x₀ → ∞`, then
`-\Delta u + P(x) u = g(u)` admits a ground-state solution in `SobolevH1 G`. -/
theorem exists_groundStateSolution_of_connected_tendsto_dist {V : Type*}
    (G : SimpleGraph V) [G.LocallyFinite] (hqt : G.IsQuasiTransitive) (hconn : G.Connected)
    (x₀ : V) {P : V → ℝ} {P₀ P_inf : ℝ} (hP₀ : 0 < P₀) (hlow : ∀ x : V, P₀ ≤ P x)
    (hhigh : ∀ x : V, P x ≤ P_inf)
    (hlim : Tendsto P (atTop.comap (fun x ↦ G.dist x x₀)) (𝓝 P_inf))
    (g : ℝ → ℝ) [IsAutonomousNehariNonlinearity g] :
    ∃ u : SobolevH1 G, IsGroundStateSolution G P (fun _ ↦ g) u := by
  have : Nonempty V := ⟨x₀⟩
  rw [← cofinite_eq_comap_dist_of_connected hconn x₀] at hlim
  exact exists_groundStateSolution_of_isQuasiTransitive_of_potentialWell G hqt
    ⟨⟨P₀, hP₀, hlow⟩, hhigh, hlim⟩ g
end QuasiTransitivePotentialWell

/-! ### 4. Bounded Potential Well Ground States on Integer Lattices $\mathbb{Z}^d$ -/
section IntLatticePotentialWell
/-- On the $d$-dimensional integer lattice graph `SimpleGraph.intLatticeGraph d` (for any
$d \in \mathbb{N}$), every bounded potential well `P` (`IsBoundedPotentialWell P`) and autonomous
superquadratic Nehari nonlinearity `g` admit a ground-state solution in `SobolevH1`. -/
theorem exists_groundStateSolution_intLattice_of_isBoundedPotentialWell {d : ℕ}
    {P : (Fin d → ℤ) → ℝ} (hP : IsBoundedPotentialWell P)
    (g : ℝ → ℝ) [IsAutonomousNehariNonlinearity g] :
    ∃ u : SobolevH1 (SimpleGraph.intLatticeGraph d),
      IsGroundStateSolution (SimpleGraph.intLatticeGraph d) P (fun _ ↦ g) u := by
  obtain ⟨_, hP_inf⟩ := hP
  exact exists_groundStateSolution_of_isQuasiTransitive_of_potentialWell
    (SimpleGraph.intLatticeGraph d) (isQuasiTransitive_intLatticeGraph d) hP_inf g
/-- Explicit `intL1Norm` formulation of bounded-potential-well ground-state existence on
`SimpleGraph.intLatticeGraph d` (for all $d \in \mathbb{N}$): if `0 < P₀ ≤ P x ≤ P_inf` and
`P x → P_inf` as `Combinatorics.Grid.intL1Norm x → ∞`, then `-\Delta u + P(x) u = g(u)` has a
ground-state solution. -/
theorem exists_groundStateSolution_intLattice_potentialWell {d : ℕ} {P : (Fin d → ℤ) → ℝ}
    {P₀ P_inf : ℝ} (hP₀ : 0 < P₀) (hlow : ∀ x : Fin d → ℤ, P₀ ≤ P x)
    (hhigh : ∀ x : Fin d → ℤ, P x ≤ P_inf)
    (hlim : Tendsto P (atTop.comap Combinatorics.Grid.intL1Norm) (𝓝 P_inf))
    (g : ℝ → ℝ) [IsAutonomousNehariNonlinearity g] :
    ∃ u : SobolevH1 (SimpleGraph.intLatticeGraph d),
      IsGroundStateSolution (SimpleGraph.intLatticeGraph d) P (fun _ ↦ g) u := by
  rw [← Combinatorics.Grid.cofinite_eq_comap_intL1Norm d] at hlim
  exact exists_groundStateSolution_intLattice_of_isBoundedPotentialWell
    ⟨P_inf, ⟨P₀, hP₀, hlow⟩, hhigh, hlim⟩ g
/-- `sInf`/`sSup` formulation of bounded-potential-well ground-state existence on
`SimpleGraph.intLatticeGraph d` (for all $d \in \mathbb{N}$, including $d = 0$), matching
`0 < P₀ ≤ inf P ≤ sup P = P_inf` with `lim_{\|x\|_1 → ∞} P(x) = P_inf`. -/
theorem exists_groundStateSolution_intLattice_potentialWell_sSup {d : ℕ}
    {P : (Fin d → ℤ) → ℝ} {P₀ P_inf : ℝ} (hP₀ : 0 < P₀) (hlow : P₀ ≤ sInf (Set.range P))
    (hsup : sSup (Set.range P) = P_inf)
    (hlim : Tendsto P (atTop.comap Combinatorics.Grid.intL1Norm) (𝓝 P_inf))
    (g : ℝ → ℝ) [IsAutonomousNehariNonlinearity g] :
    ∃ u : SobolevH1 (SimpleGraph.intLatticeGraph d),
      IsGroundStateSolution (SimpleGraph.intLatticeGraph d) P (fun _ ↦ g) u := by
  rw [← Combinatorics.Grid.cofinite_eq_comap_intL1Norm d] at hlim
  exact exists_groundStateSolution_intLattice_of_isBoundedPotentialWell
    ⟨P_inf, isBoundedPotentialWellAt_of_sInf_sSup hP₀ hlow hsup hlim⟩ g
end IntLatticePotentialWell

/-! ### 5. Witnesses, Sharpness, and the $K_2$ Palais–Smale Counterexample -/
section IntLatticeWellWitness

/-- Canonical radially increasing bounded potential well
$P(x) = 2 - (\|x\|_1 + 1)^{-1}$ on $\mathbb{Z}^d$ (`Fin d → ℤ`), bounded in $[1, 2)$ and tending to
$2$ at infinity. -/
def intLatticeWellPotential (d : ℕ) (x : Fin d → ℤ) : ℝ :=
  2 - ((Combinatorics.Grid.intL1Norm x : ℝ) + 1)⁻¹
/-- Definitional equality for `GraphSchrodinger.intLatticeWellPotential`. -/
theorem intLatticeWellPotential_def (d : ℕ) :
    intLatticeWellPotential d =
      fun x : Fin d → ℤ ↦ 2 - ((Combinatorics.Grid.intL1Norm x : ℝ) + 1)⁻¹ := rfl
/-- Pointwise evaluation of `GraphSchrodinger.intLatticeWellPotential`. -/
@[simp, grind =] theorem intLatticeWellPotential_apply (d : ℕ) (x : Fin d → ℤ) :
    intLatticeWellPotential d x = 2 - ((Combinatorics.Grid.intL1Norm x : ℝ) + 1)⁻¹ := rfl
/-- Uniform lower bound `1 ≤ intLatticeWellPotential d x` on $\mathbb{Z}^d$. -/
theorem one_le_intLatticeWellPotential (d : ℕ) (x : Fin d → ℤ) :
    1 ≤ intLatticeWellPotential d x := by
  rw [intLatticeWellPotential_apply]
  have h1 : (1 : ℝ) ≤ (Combinatorics.Grid.intL1Norm x : ℝ) + 1 := by
    linarith [Nat.cast_nonneg (α := ℝ) (Combinatorics.Grid.intL1Norm x)]
  linarith [inv_le_one_of_one_le₀ h1]
/-- Strict upper bound `intLatticeWellPotential d x < 2` at every vertex $x \in \mathbb{Z}^d$. -/
theorem intLatticeWellPotential_lt_two (d : ℕ) (x : Fin d → ℤ) :
    intLatticeWellPotential d x < 2 := by
  rw [intLatticeWellPotential_apply]
  linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (Combinatorics.Grid.intL1Norm x : ℝ) + 1)]
/-- At the origin $0 \in \mathbb{Z}^d$, `intLatticeWellPotential d 0 = 1`. -/
theorem intLatticeWellPotential_zero (d : ℕ) :
    intLatticeWellPotential d 0 = 1 := by
  simp [intLatticeWellPotential_apply]; norm_num
/-- `intLatticeWellPotential d` is a bounded potential well at asymptotic level `2`. -/
theorem isBoundedPotentialWellAt_intLatticeWellPotential (d : ℕ) :
    IsBoundedPotentialWellAt (intLatticeWellPotential d) 2 := by
  refine ⟨⟨1, zero_lt_one, one_le_intLatticeWellPotential d⟩,
    fun x ↦ (intLatticeWellPotential_lt_two d x).le, ?_⟩
  rw [Combinatorics.Grid.cofinite_eq_comap_intL1Norm d, intLatticeWellPotential_def]
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun _ ↦ one_div _
  simpa only [sub_zero, Function.comp_def] using
    (tendsto_const_nhds (x := (2 : ℝ))).sub (hinv.comp tendsto_comap)
/-- `intLatticeWellPotential d` satisfies `IsBoundedPotentialWell`. -/
theorem isBoundedPotentialWell_intLatticeWellPotential (d : ℕ) :
    IsBoundedPotentialWell (intLatticeWellPotential d) :=
  ⟨2, isBoundedPotentialWellAt_intLatticeWellPotential d⟩
/-- `intLatticeWellPotential d` satisfies `IsBoundedPositivePotential`. -/
instance instIsBoundedPositivePotentialIntLatticeWellPotential (d : ℕ) :
    IsBoundedPositivePotential (intLatticeWellPotential d) :=
  (isBoundedPotentialWellAt_intLatticeWellPotential d).isBoundedPositivePotential

/-- For positive dimension `0 < d` and positive period `0 < T`, `intLatticeWellPotential d` is not
$T$-periodic on $\mathbb{Z}^d$. -/
theorem not_isLatticePeriodic_intLatticeWellPotential {d T : ℕ} (hd : 0 < d) (hT : 0 < T) :
    ¬ Combinatorics.Grid.IsLatticePeriodic T (intLatticeWellPotential d) := by
  intro hper
  have h0 := hper 0 ⟨0, hd⟩
  rw [zero_add, intLatticeWellPotential_zero, intLatticeWellPotential_apply,
    Combinatorics.Grid.intL1Norm_intAxisPoint, Int.natAbs_natCast] at h0
  linarith [inv_eq_one.mp (by linarith : ((T : ℝ) + 1)⁻¹ = 1), Nat.cast_pos (α := ℝ).mpr hT]

/-- Non-periodic bounded-potential-well witness on $\mathbb{Z}^2$: the cubic NLS with potential
`intLatticeWellPotential 2` admits a ground-state solution whose energy lies strictly below the
asymptotic constant-potential Nehari threshold $c_2$. -/
theorem exists_groundStateSolution_intLatticeWellPotential :
    have : IsBoundedPositivePotential (fun _ : Fin 2 → ℤ ↦ (2 : ℝ)) :=
      IsBoundedPositivePotential.const zero_lt_two
    ∃ u : SobolevH1 (SimpleGraph.intLatticeGraph 2),
      IsGroundStateSolution (SimpleGraph.intLatticeGraph 2) (intLatticeWellPotential 2)
        (fun _ s ↦ s ^ 3) u ∧
      schrodingerEnergy (SimpleGraph.intLatticeGraph 2) (intLatticeWellPotential 2)
        (fun _ s ↦ s ^ 3) u <
        TauCeti.nehariInfimum (schrodingerFunctional (SimpleGraph.intLatticeGraph 2)
          (fun _ ↦ (2 : ℝ)) (fun _ s ↦ s ^ 3)) := by
  let G₂ := SimpleGraph.intLatticeGraph 2
  let P := intLatticeWellPotential 2
  let P₂ : (Fin 2 → ℤ) → ℝ := fun _ ↦ 2
  let fcube : (Fin 2 → ℤ) → ℝ → ℝ := fun _ s ↦ s ^ 3
  have : IsBoundedPositivePotential P₂ := IsBoundedPositivePotential.const zero_lt_two
  obtain ⟨u, hu_gs⟩ := exists_groundStateSolution_intLattice_of_isBoundedPotentialWell
    (isBoundedPotentialWell_intLatticeWellPotential 2) (fun s : ℝ ↦ s ^ 3)
  have hqt₂ : G₂.IsQuasiTransitiveAction (G₂ ≃g G₂) :=
    SimpleGraph.isQuasiTransitiveAction_iff.mpr
      ⟨SimpleGraph.isQuasiTransitive_iff.mp (isQuasiTransitive_intLatticeGraph 2), inferInstance⟩
  obtain ⟨w₂, hw₂_mem, _, hw₂_eq⟩ := exists_nehari_minimizer_of_isQuasiTransitiveAction G₂ hqt₂ P₂
    (fun _ _ ↦ rfl) fcube (fun _ _ _ ↦ rfl)
  have hw₂_ne : w₂ ≠ 0 := (TauCeti.mem_nehariManifold_iff.mp hw₂_mem).1
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin 2 → ℤ, w₂ x₀ ≠ 0 := by
    by_contra! hall; exact hw₂_ne (WeightedSobolevH1.ext hall)
  let wP : WeightedSobolevH1 G₂ P := ⟨w₂.toSobolev⟩
  have hwP_ne : wP ≠ 0 := fun h0 ↦ hw₂_ne (WeightedSobolevH1.ext fun x ↦ DFunLike.congr_fun h0 x)
  let s : ℝ := nehariScale (schrodingerNemytskii G₂ P fcube) wP
  have hs_pos : 0 < s := nehariScale_pos hwP_ne
  have hs_mem : (s • wP).toSobolev ∈ schrodingerNehariSet G₂ P fcube :=
    mem_nehariManifold_schrodingerFunctional_iff.mp (by
      rw [schrodingerFunctional_def]; exact nehariScale_smul_mem_nehariManifold hwP_ne)
  have hu_le : schrodingerEnergy G₂ P fcube u ≤ schrodingerFunctional G₂ P fcube (s • wP) := by
    rw [schrodingerFunctional_eq_schrodingerEnergy]
    exact hu_gs.2.2.2 (s • wP).toSobolev hs_mem
  have hsumP := summable_pot_sq_sobolevH1 P (s • w₂.toSobolev)
  have hsum₂ := summable_pot_sq_sobolevH1 P₂ (s • w₂.toSobolev)
  have hdiff_pos : 0 < (∑' x : Fin 2 → ℤ, P₂ x * ((s • w₂.toSobolev) x) ^ 2) -
      ∑' x : Fin 2 → ℤ, P x * ((s • w₂.toSobolev) x) ^ 2 := by
    rw [← hsum₂.tsum_sub hsumP]
    have hnn (x : Fin 2 → ℤ) :
        0 ≤ P₂ x * ((s • w₂.toSobolev) x) ^ 2 - P x * ((s • w₂.toSobolev) x) ^ 2 := by
      nlinarith [(intLatticeWellPotential_lt_two 2 x).le, sq_nonneg ((s • w₂.toSobolev) x)]
    have hx₀_pos :
        0 < P₂ x₀ * ((s • w₂.toSobolev) x₀) ^ 2 - P x₀ * ((s • w₂.toSobolev) x₀) ^ 2 := by
      have hlt : P x₀ < P₂ x₀ := intLatticeWellPotential_lt_two 2 x₀
      have hsq : 0 < ((s • w₂.toSobolev) x₀) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hs_pos.ne' hx₀)
      nlinarith
    exact hx₀_pos.trans_le ((hsum₂.sub hsumP).le_tsum x₀ fun x _ ↦ hnn x)
  have hnorm_lt : ‖s • wP‖ ^ 2 < ‖s • w₂‖ ^ 2 := by
    rw [norm_sq_weightedSobolevH1_eq_dirichletEnergy_add,
      norm_sq_weightedSobolevH1_eq_dirichletEnergy_add]
    change dirichletEnergy G₂ (s • w₂.toSobolev) + (∑' x, P x * ((s • w₂.toSobolev) x) ^ 2) <
      dirichletEnergy G₂ (s • w₂.toSobolev) + ∑' x, P₂ x * ((s • w₂.toSobolev) x) ^ 2
    linarith
  have hnem_eq : schrodingerNemytskii G₂ P fcube (s • wP) =
      schrodingerNemytskii G₂ P₂ fcube (s • w₂) := by
    rw [schrodingerNemytskii_eq_tsum, schrodingerNemytskii_eq_tsum]; rfl
  have hΦ_lt : schrodingerFunctional G₂ P fcube (s • wP) <
      schrodingerFunctional G₂ P₂ fcube (s • w₂) := by
    rw [schrodingerFunctional_apply, schrodingerFunctional_apply, hnem_eq]; linarith
  have hray_le : schrodingerFunctional G₂ P₂ fcube (s • w₂) ≤
      schrodingerFunctional G₂ P₂ fcube w₂ := by
    rw [schrodingerFunctional_def]
    exact actionFunctional_smul_le_of_mem_nehariManifold
      (by rwa [← schrodingerFunctional_def]) hs_pos.le
  exact ⟨u, hu_gs, ((hu_le.trans_lt hΦ_lt).trans_le hray_le).trans_eq hw₂_eq⟩

/-- Negative `[Nontrivial]` witness and hypothesis-sharpness bridge: the potential hill
`intLatticeHillPotential` ($1 + (\|x\|_1 + 1)^{-1}$ on $\mathbb{Z}^1$, for which no ground-state
solution exists by `not_exists_groundStateSolution_intLatticeHillPotential`) fails
`IsBoundedPotentialWellAt` for every candidate limit `P_inf`. -/
theorem not_isBoundedPotentialWellAt_intLatticeHillPotential (P_inf : ℝ) :
    ¬ IsBoundedPotentialWellAt intLatticeHillPotential P_inf := by
  rintro ⟨-, hhigh, hlim⟩
  have hlim₁ : Tendsto intLatticeHillPotential Filter.cofinite (𝓝 1) := by
    rw [Combinatorics.Grid.cofinite_eq_comap_intL1Norm 1]; exact tendsto_intLatticeHillPotential
  have hP_inf_eq : P_inf = 1 := tendsto_nhds_unique hlim hlim₁
  have h0 : intLatticeHillPotential 0 = 2 := by simp [intLatticeHillPotential_apply]; norm_num
  linarith [hhigh 0]

/-- `intLatticeHillPotential` fails `IsBoundedPotentialWell` on $\mathbb{Z}^1$. -/
theorem not_isBoundedPotentialWell_intLatticeHillPotential :
    ¬ IsBoundedPotentialWell intLatticeHillPotential :=
  fun ⟨P_inf, h⟩ ↦ not_isBoundedPotentialWellAt_intLatticeHillPotential P_inf h

/-- Sharpness of `sSup (Set.range P) = P_inf` in
`exists_groundStateSolution_intLattice_potentialWell_sSup`: `intLatticeHillPotential` on
$\mathbb{Z}^1$ satisfies `0 < 1 ≤ sInf (Set.range P)`, `BddAbove (Set.range P)`, and
`Tendsto P (atTop.comap intL1Norm) (𝓝 1)`, yet admits no ground-state solution for
`g(s) = s ^ 3`. -/
theorem exists_bounded_limit_potential_without_groundStateSolution :
    ∃ (P : (Fin 1 → ℤ) → ℝ) (P₀ P_inf : ℝ) (g : ℝ → ℝ),
      0 < P₀ ∧ P₀ ≤ sInf (Set.range P) ∧ BddAbove (Set.range P) ∧
        Tendsto P (atTop.comap Combinatorics.Grid.intL1Norm) (𝓝 P_inf) ∧
        IsAutonomousNehariNonlinearity g ∧
        ¬ ∃ u : SobolevH1 (SimpleGraph.intLatticeGraph 1),
          IsGroundStateSolution (SimpleGraph.intLatticeGraph 1) P (fun _ ↦ g) u :=
  ⟨intLatticeHillPotential, 1, 1, (· ^ 3), zero_lt_one,
    le_csInf (Set.range_nonempty _)
      (by rintro _ ⟨x, rfl⟩; exact (one_lt_intLatticeHillPotential x).le),
    ⟨2, by rintro _ ⟨x, rfl⟩; exact intLatticeHillPotential_le_two x⟩,
    tendsto_intLatticeHillPotential, isAutonomousNehariNonlinearity_cube,
    not_exists_groundStateSolution_intLatticeHillPotential⟩

end IntLatticeWellWitness

section CombWellWitness

/-- Radially increasing bounded potential well $p \mapsto 2 - (|p_1| + 1)^{-1}$ on the bi-infinite
comb graph `biInfiniteCombGraph` ($\mathbb{Z} \times \mathrm{Bool}$). -/
def combWellPotential (p : ℤ × Bool) : ℝ := 2 - ((p.1.natAbs : ℝ) + 1)⁻¹
/-- Definitional equality for `GraphSchrodinger.combWellPotential`. -/
theorem combWellPotential_def :
    combWellPotential = fun p : ℤ × Bool ↦ 2 - ((p.1.natAbs : ℝ) + 1)⁻¹ := rfl
/-- Pointwise evaluation of `GraphSchrodinger.combWellPotential`. -/
@[simp, grind =] theorem combWellPotential_apply (p : ℤ × Bool) :
    combWellPotential p = 2 - ((p.1.natAbs : ℝ) + 1)⁻¹ := rfl
/-- `combWellPotential` is a bounded potential well at asymptotic level `2` on `ℤ × Bool`. -/
theorem isBoundedPotentialWellAt_combWellPotential :
    IsBoundedPotentialWellAt combWellPotential 2 := by
  refine ⟨⟨1, zero_lt_one, fun p ↦ ?_⟩, fun p ↦ ?_, ?_⟩
  · rw [combWellPotential_apply]
    have h1 : (1 : ℝ) ≤ (p.1.natAbs : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p.1.natAbs]
    linarith [inv_le_one_of_one_le₀ h1]
  · rw [combWellPotential_apply]
    linarith [inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ (p.1.natAbs : ℝ) + 1)]
  · have hnat : Tendsto (fun p : ℤ × Bool ↦ p.1.natAbs) Filter.cofinite atTop := by
      refine tendsto_atTop.mpr fun R ↦ Filter.mem_cofinite.mpr ?_
      let B : Finset (ℤ × Bool) := Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.univ
      refine B.finite_toSet.subset fun p hp ↦ ?_
      have hlt : p.1.natAbs < R := Nat.lt_of_not_le hp
      have habs : |p.1| ≤ (R : ℤ) := (Int.natCast_natAbs p.1).symm ▸ Nat.cast_le.mpr hlt.le
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp habs), Finset.mem_univ p.2⟩
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun _ ↦ one_div _
    rw [combWellPotential_def]
    simpa only [sub_zero, Function.comp_def] using
      (tendsto_const_nhds (x := (2 : ℝ))).sub (hinv.comp hnat)

/-- `combWellPotential` is not invariant under any nonzero horizontal shift `biInfiniteCombShift k`
(`k ≠ 0`). -/
theorem not_combWellPotential_biInfiniteCombShift_invariant {k : ℤ} (hk : k ≠ 0) :
    ¬ ∀ p : ℤ × Bool, combWellPotential (biInfiniteCombShift k p) = combWellPotential p := by
  intro hinv
  have h0 := hinv (0, false)
  simp only [biInfiniteCombShift_apply, zero_add, combWellPotential_apply, Int.natAbs_zero,
    Nat.cast_zero, inv_one] at h0
  have hk0 : (k.natAbs : ℝ) = 0 := by
    linarith [inv_eq_one.mp (by linarith : ((k.natAbs : ℝ) + 1)⁻¹ = 1)]
  exact hk (Int.natAbs_eq_zero.mp (Nat.cast_eq_zero.mp hk0))

/-- Intended-domain witness on `biInfiniteCombGraph`: a non-shift-invariant bounded potential well
on an infinite, connected, quasi-transitive, non-vertex-transitive graph admitting a cubic NLS
ground-state solution. -/
theorem exists_groundStateSolution_combWellPotential :
    Infinite (ℤ × Bool) ∧ biInfiniteCombGraph.Connected ∧
      biInfiniteCombGraph.IsQuasiTransitive ∧ ¬ biInfiniteCombGraph.IsVertexTransitive ∧
      (∀ k : ℤ, k ≠ 0 →
        ¬ ∀ p : ℤ × Bool, combWellPotential (biInfiniteCombShift k p) = combWellPotential p) ∧
      ∃ u : SobolevH1 biInfiniteCombGraph,
        IsGroundStateSolution biInfiniteCombGraph combWellPotential (fun _ s ↦ s ^ 3) u :=
  ⟨inferInstance, connected_biInfiniteCombGraph, isQuasiTransitive_biInfiniteCombGraph,
    not_isVertexTransitive_biInfiniteCombGraph,
    fun _ hk ↦ not_combWellPotential_biInfiniteCombShift_invariant hk,
    exists_groundStateSolution_of_isQuasiTransitive_of_potentialWell biInfiniteCombGraph
      isQuasiTransitive_biInfiniteCombGraph isBoundedPotentialWellAt_combWellPotential (· ^ 3)⟩
end CombWellWitness

section GraphPalaisSmaleCounterexample
/-- Anisotropic cubic nonlinearity `(i, s) ↦ (if i = 0 then 1 else 2) * s ^ 3` on `Fin 2`. -/
def anisotropicK2Cubic (i : Fin 2) (s : ℝ) : ℝ := (if i = 0 then 1 else 2) * s ^ 3
/-- Definitional equality for `GraphSchrodinger.anisotropicK2Cubic`. -/
theorem anisotropicK2Cubic_def :
    anisotropicK2Cubic = fun (i : Fin 2) (s : ℝ) ↦ (if i = 0 then 1 else 2) * s ^ 3 := rfl
/-- Pointwise evaluation of `GraphSchrodinger.anisotropicK2Cubic`. -/
@[simp, grind =] theorem anisotropicK2Cubic_apply (i : Fin 2) (s : ℝ) :
    anisotropicK2Cubic i s = (if i = 0 then 1 else 2) * s ^ 3 := rfl
/-- `anisotropicK2Cubic` satisfies `IsNehariNonlinearity` on `Fin 2`. -/
instance instIsNehariNonlinearityAnisotropicK2Cubic : IsNehariNonlinearity anisotropicK2Cubic :=
  isNehariNonlinearity_mul_cube (c₁ := 1) (c₂ := 2) zero_lt_one
    (fun i ↦ by fin_cases i <;> norm_num) (fun i ↦ by fin_cases i <;> norm_num)

/-- Concrete graph-Sobolev counterexample showing that the converse Palais–Smale transfer from
`schrodingerFunctional` to the unit sphere requires membership in `TauCeti.nehariManifold`: on
`K₂ := SimpleGraph.completeGraph (Fin 2)` (which has bounded degree `1`) with unit potential
`fun _ ↦ 1` and `anisotropicK2Cubic`, there exists a bounded nonzero Palais–Smale sequence `u` at
level `0` for `schrodingerFunctional` whose radial unit-sphere projections `w n = ‖u n‖⁻¹ • u n`
fail `‖sphereDeriv _ (w n)‖ → 0` and `IsSpherePalaisSmaleSeq`. -/
theorem exists_bounded_palaisSmale_not_spherePalaisSmale_completeGraph_fin2 :
    have : IsBoundedPositivePotential (fun _ : Fin 2 ↦ (1 : ℝ)) :=
      IsBoundedPositivePotential.const zero_lt_one
    (SimpleGraph.completeGraph (Fin 2)).HasBoundedDegree 1 ∧
      ∃ (u : ℕ → WeightedSobolevH1 (SimpleGraph.completeGraph (Fin 2)) (fun _ ↦ (1 : ℝ)))
        (w : ℕ → Metric.sphere
          (0 : WeightedSobolevH1 (SimpleGraph.completeGraph (Fin 2)) (fun _ ↦ (1 : ℝ))) 1),
        (∀ n, u n ≠ 0) ∧
        (∀ n, (w n : WeightedSobolevH1 (SimpleGraph.completeGraph (Fin 2)) (fun _ ↦ (1 : ℝ))) =
          ‖u n‖⁻¹ • u n) ∧ Bornology.IsBounded (Set.range u) ∧
        TauCeti.IsPalaisSmaleSeqAt (schrodingerFunctional (SimpleGraph.completeGraph (Fin 2))
          (fun _ ↦ (1 : ℝ)) anisotropicK2Cubic) 0 u ∧
        IsPalaisSmaleSeq (schrodingerFunctional (SimpleGraph.completeGraph (Fin 2))
          (fun _ ↦ (1 : ℝ)) anisotropicK2Cubic) u ∧
        ¬ Tendsto (fun n ↦ ‖sphereDeriv (schrodingerNemytskii (SimpleGraph.completeGraph (Fin 2))
          (fun _ ↦ (1 : ℝ)) anisotropicK2Cubic) (w n)‖) atTop (𝓝 0) ∧
        ¬ IsSpherePalaisSmaleSeq (schrodingerNemytskii (SimpleGraph.completeGraph (Fin 2))
          (fun _ ↦ (1 : ℝ)) anisotropicK2Cubic) w := by
  let K₂ := SimpleGraph.completeGraph (Fin 2); let P : Fin 2 → ℝ := fun _ ↦ 1
  have : IsBoundedPositivePotential P := IsBoundedPositivePotential.const zero_lt_one
  have hdeg : K₂.HasBoundedDegree 1 := by
    rw [SimpleGraph.hasBoundedDegree_iff]; intro i
    rw [K₂.encard_neighborSet, Nat.cast_le, ← K₂.card_neighborFinset_eq_degree]
    fin_cases i <;> decide
  let r : ℝ := (Real.sqrt 2)⁻¹; have hr_pos : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr zero_lt_two)
  have hr_sq : r ^ 2 = 1 / 2 := by dsimp [r]; rw [inv_pow, Real.sq_sqrt zero_le_two, one_div]
  let w₀_vec : WeightedSobolevH1 K₂ P :=
    weightedOfFinsupp K₂ P (Finsupp.single 0 r + Finsupp.single 1 r)
  let z₀_vec : WeightedSobolevH1 K₂ P :=
    weightedOfFinsupp K₂ P (Finsupp.single 0 1 - Finsupp.single 1 1)
  have hw₀_val (i : Fin 2) : w₀_vec i = r := by fin_cases i <;> simp [w₀_vec]
  have hz₀_0 : z₀_vec 0 = 1 := by simp [z₀_vec]
  have hz₀_1 : z₀_vec 1 = -1 := by simp [z₀_vec]
  have hw₀_form (v : WeightedSobolevH1 K₂ P) (i : Fin 2) :
      dirichletForm K₂ w₀_vec.toSobolev v.toSobolev i = 0 := by
    rw [dirichletForm_def, Finset.sum_eq_zero fun j _ ↦ by
      rw [toSobolev_apply, toSobolev_apply, hw₀_val j, hw₀_val i, sub_self, zero_mul], mul_zero]
  have hw₀_norm : ‖w₀_vec‖ = 1 := by
    have hsq : ‖w₀_vec‖ ^ 2 = 1 := by
      rw [norm_sq_weightedSobolevH1_eq, tsum_fintype, Fin.sum_univ_two, sq_gradNorm, sq_gradNorm,
        hw₀_form w₀_vec 0, hw₀_form w₀_vec 1, hw₀_val 0, hw₀_val 1, hr_sq]
      norm_num [P]
    nlinarith [norm_nonneg w₀_vec]
  have hw₀_ne : w₀_vec ≠ 0 := fun h0 ↦ by simp [h0] at hw₀_norm
  let w₀ : Metric.sphere (0 : WeightedSobolevH1 K₂ P) 1 :=
    ⟨w₀_vec, mem_sphere_zero_iff_norm.mpr hw₀_norm⟩
  have hz₀_orth : ⟪(w₀ : WeightedSobolevH1 K₂ P), z₀_vec⟫_ℝ = 0 := by
    change ⟪w₀_vec, z₀_vec⟫_ℝ = 0
    rw [inner_weightedSobolevH1_eq, tsum_fintype, Fin.sum_univ_two, hw₀_form z₀_vec 0,
      hw₀_form z₀_vec 1, hw₀_val 0, hw₀_val 1, hz₀_0, hz₀_1]
    dsimp [P]; ring
  let z₀ : sphereTangent w₀ := ⟨z₀_vec, mem_sphereTangent_iff.mpr hz₀_orth⟩
  let u : ℕ → WeightedSobolevH1 K₂ P := fun n ↦ ((n : ℝ) + 1)⁻¹ • w₀_vec
  have hu_ne (n : ℕ) : u n ≠ 0 := smul_ne_zero (inv_pos.mpr (by positivity)).ne' hw₀_ne
  let w : ℕ → Metric.sphere (0 : WeightedSobolevH1 K₂ P) 1 := fun n ↦ ⟨‖u n‖⁻¹ • u n, by
    have hpos : 0 < ‖u n‖ := norm_pos_iff.mpr (hu_ne n)
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos),
      inv_mul_cancel₀ hpos.ne']⟩
  have hu_bdd : Bornology.IsBounded (Set.range u) := by
    refine Metric.isBounded_iff_subset_closedBall (0 : WeightedSobolevH1 K₂ P) |>.mpr ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩; have hpos : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hpos,
      hw₀_norm, mul_one]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun _ ↦ one_div _
  have hu_lim : Tendsto u atTop (𝓝 0) := by simpa only [zero_smul] using hinv.smul_const w₀_vec
  let I := schrodingerNemytskii K₂ P anisotropicK2Cubic
  have hc1 := contDiff_actionFunctional (I := I)
  have hΦ_lim : Tendsto (schrodingerFunctional K₂ P anisotropicK2Cubic ∘ u) atTop (𝓝 0) := by
    rw [schrodingerFunctional_def]
    exact (by simp [I] : actionFunctional I 0 = 0) ▸ (hc1.continuous.tendsto 0).comp hu_lim
  have hdf_lim : Tendsto
      (fun n ↦ ‖fderiv ℝ (schrodingerFunctional K₂ P anisotropicK2Cubic) (u n)‖) atTop (𝓝 0) := by
    rw [schrodingerFunctional_def]
    have h0 : ‖fderiv ℝ (actionFunctional I) 0‖ = 0 := by rw [norm_eq_zero]; ext v; simp [I]
    exact h0 ▸ ((hc1.continuous_fderiv one_ne_zero).norm.tendsto 0).comp hu_lim
  have hu_ps0 : TauCeti.IsPalaisSmaleSeqAt (schrodingerFunctional K₂ P anisotropicK2Cubic) 0 u :=
    TauCeti.isPalaisSmaleSeqAt_iff.mpr ⟨hΦ_lim, hdf_lim⟩
  have hu_ps : IsPalaisSmaleSeq (schrodingerFunctional K₂ P anisotropicK2Cubic) u :=
    isPalaisSmaleSeq_iff.mpr
      ⟨hΦ_lim.isCompact_insert_range.isBounded.subset (Set.subset_insert _ _), hdf_lim⟩
  have hnot_sd : ¬ Tendsto (fun n ↦ ‖sphereDeriv I (w n)‖) atTop (𝓝 0) := by
    intro hlim
    have hw_eq (n : ℕ) : w n = w₀ := by
      ext; have hpos : 0 < ((n : ℝ) + 1)⁻¹ := inv_pos.mpr (by positivity)
      simp only [w, u, norm_smul, Real.norm_eq_abs, abs_of_pos hpos, hw₀_norm, mul_one, smul_smul,
        inv_mul_cancel₀ hpos.ne', one_smul, w₀]
    have hconst_zero : ‖sphereDeriv I w₀‖ = 0 :=
      tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ by rw [hw_eq n]) hlim
    have hsd_zero : sphereDeriv I w₀ z₀ = 0 := by rw [norm_eq_zero.mp hconst_zero]; simp
    let s : ℝ := nehariScale I w₀_vec; have hs_pos : 0 < s := nehariScale_pos hw₀_ne
    have hcoe : (nehariHomeo I w₀ : WeightedSobolevH1 K₂ P) = s • w₀_vec := rfl
    rw [sphereDeriv_apply, hcoe, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, hw₀_norm, mul_one,
      ← schrodingerFunctional_def, fderiv_schrodingerFunctional_apply, real_inner_smul_left,
      hz₀_orth, mul_zero, zero_sub, tsum_fintype, Fin.sum_univ_two] at hsd_zero
    have hval : s * -(anisotropicK2Cubic 0 ((s • w₀_vec) 0) * (z₀ : WeightedSobolevH1 K₂ P) 0 +
        anisotropicK2Cubic 1 ((s • w₀_vec) 1) * (z₀ : WeightedSobolevH1 K₂ P) 1) =
        s ^ 4 * r ^ 3 := by
      change s * -(anisotropicK2Cubic 0 (s * w₀_vec 0) * z₀_vec 0 +
        anisotropicK2Cubic 1 (s * w₀_vec 1) * z₀_vec 1) = s ^ 4 * r ^ 3
      rw [hw₀_val 0, hw₀_val 1, hz₀_0, hz₀_1, anisotropicK2Cubic_apply, anisotropicK2Cubic_apply]
      norm_num; ring
    rw [hval] at hsd_zero
    linarith [mul_pos (pow_pos hs_pos 4) (pow_pos hr_pos 3)]
  exact ⟨hdeg, u, w, hu_ne, fun _ ↦ rfl, hu_bdd, hu_ps0, hu_ps, hnot_sd,
    fun hsps ↦ hnot_sd (isSpherePalaisSmaleSeq_iff.mp hsps).2⟩
end GraphPalaisSmaleCounterexample

end
end Papers.arxiv_2108_00711
