module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Rodriguez Lucatero, "Analysis of
   some Epidemic Models in complex networks and some ideas about isolation strategies",
   arXiv:2101.00526 (v1), https://arxiv.org/abs/2101.00526. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Papers.arxiv_2101_00526.ChakrabartiSIS
public import Papers.arxiv_2101_00526.NetworkTopologies

import PaperLib.Combinatorics.SpectralGraph.CollatzSinogowitz
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Spectral Isolation Strategies and Lattice-4 Epidemic Control

This module formalizes under standard Lean axioms the spectral network-isolation theory and
topological epidemic-control results of Carlos Rodriguez Lucatero, *Analysis of some Epidemic
Models in complex networks and some ideas about isolation strategies* (`arXiv:2101.00526`, v1),
connecting edge-removal and link-attenuation monotonicity of the Chakrabarti discrete SIS model to
Hamiltonian-cycle, Hamiltonian-path, and Lattice-4 graph reconfigurations:

1. **Link-attenuation and edge-removal isolation monotonicity**:
   entrywise monotonicity of `ChakrabartiSIS.survivalMatrix` and Perron-root monotonicity of
   `ChakrabartiSIS.survivabilityScore` under broadcast/link attenuation and recovery/failure
   shifts, together with homogeneous subgraph monotonicity (`H ≤ G`), Markov-step preservation,
   and strict survivability-score reduction (`H < G`) on connected networks.
2. **Hamiltonian-cycle and Hamiltonian-path spectral isolation**:
   spanning Hamiltonian-cycle subgraphs (`IsHamiltonianCycleSubgraph`, bridged to
   `SimpleGraph.IsHamiltonian`) with exact spectral radius `2`, the average-degree Rayleigh lower
   bound `(∑ v, d(v)) / |V| ≤ λ_{1,B}`, exact spectral optimality of `2`-regular / Hamiltonian
   cycle subgraphs among graphs of minimum degree `≥ 2` (`λ_{1,B} = 2 ↔ IsRegularOfDegree 2`), and
   spanning Hamiltonian-path subgraphs (`IsHamiltonianPathSubgraph`) achieving the strict sub-`2`
   minimum `2 cos(π / (|V| + 1)) < 2` among all connected spanning subgraphs.
3. **Power-law second-moment and hub-degree lower bounds vs Lattice-4 isolation**:
   the empirical degree second-moment spectral bound `∑ k, k^2 P_G(k) ≤ λ_{1,B}^2`, unbounded
   growth of partial second moments for scale-free laws `IsPowerLawDegreeDist P γ` (`2 < γ < 3`),
   the single-hub lower bound `√d(u) ≤ λ_{1,B}`, strict eigenvalue and survivability-score
   reduction when reconfiguring high-second-moment or hub-dominated graphs into any finite
   `IsLattice4Graph` (`λ_{1,B} = 4`), and the supercritical-to-subcritical Lattice-4 fast
   extinction theorem (`lattice4_isolation_fast_extinction`).
4. **Concrete 9-node Lattice-4 counterexample and `K_9 → torusLattice4 3 3` isolation synthesis**:
   explicit verification on `ZMod 3 × ZMod 3` separating the exact homogeneous SIS threshold from
   the `r`-omitted expression on `torusLattice4 3 3`
   (`torusLattice4_homogeneous_omitted_r_counterexample`), proving supercritical-to-subcritical
   global exponential fast extinction under edge removal `torusLattice4 3 3 ≤ ⊤`
   (`k9_to_torusLattice4_sis_isolation_extinction`), and exhibiting explicit 9-node spanning
   Hamiltonian-cycle and Hamiltonian-path subgraphs inside `torusLattice4 3 3`.

## Main declarations

- **Attenuation and link-removal monotonicity**:
  `Papers.arxiv_2101_00526.ChakrabartiSIS.survivalMatrix_mono`,
  `Papers.arxiv_2101_00526.ChakrabartiSIS.survivabilityScore_mono`,
  `Papers.arxiv_2101_00526.ChakrabartiSIS.isMarkovStep_of_le`,
  `Papers.arxiv_2101_00526.isMarkovStep_homogeneous_of_le`,
  `Papers.arxiv_2101_00526.survivabilityScore_homogeneous_mono`,
  `Papers.arxiv_2101_00526.survivabilityScore_homogeneous_lt_of_lt`.
- **Hamiltonian-cycle and Hamiltonian-path spectral isolation**:
  `Papers.arxiv_2101_00526.IsHamiltonianCycleSubgraph`,
  `Papers.arxiv_2101_00526.exists_isHamiltonianCycleSubgraph_iff_isHamiltonian`,
  `Papers.arxiv_2101_00526.IsHamiltonianCycleSubgraph.adjSpectralRadius_eq_two`,
  `Papers.arxiv_2101_00526.avgDegree_le_adjSpectralRadius`,
  `Papers.arxiv_2101_00526.two_le_adjSpectralRadius_of_two_le_degree`,
  `Papers.arxiv_2101_00526.adjSpectralRadius_eq_two_iff_isRegularOfDegree_two`,
  `Papers.arxiv_2101_00526.IsHamiltonianPathSubgraph`,
  `Papers.arxiv_2101_00526.IsHamiltonianPathSubgraph.adjSpectralRadius_eq`,
  `Papers.arxiv_2101_00526.IsHamiltonianPathSubgraph.adjSpectralRadius_lt_two`,
  `Papers.arxiv_2101_00526.adjSpectralRadius_eq_two_mul_cos_iff_isHamiltonianPathSubgraph`.
- **Power-law second-moment, hub-degree, and Lattice-4 isolation theorems**:
  `Papers.arxiv_2101_00526.sum_sq_mul_degreeFraction_eq`,
  `Papers.arxiv_2101_00526.sum_sq_mul_degreeFraction_le_adjSpectralRadius_sq`,
  `Papers.arxiv_2101_00526.tendsto_partial_second_moment_atTop_of_isPowerLawDegreeDist`,
  `Papers.arxiv_2101_00526.exists_partial_second_moment_gt_of_isPowerLawDegreeDist`,
  `Papers.arxiv_2101_00526.sqrt_degree_le_adjSpectralRadius`,
  `Papers.arxiv_2101_00526.IsLattice4Graph.adjSpectralRadius_lt_of_second_moment`,
  `Papers.arxiv_2101_00526.IsLattice4Graph.survivabilityScore_homogeneous_lt_of_second_moment`,
  `Papers.arxiv_2101_00526.IsLattice4Graph.survivabilityScore_homogeneous_lt_of_hub_degree`,
  `Papers.arxiv_2101_00526.IsLattice4Graph.survivabilityScore_homogeneous_lt_of_avgDegree`,
  `Papers.arxiv_2101_00526.lattice4_isolation_fast_extinction`.
- **Concrete 9-node Lattice-4 witnesses on `ZMod 3 × ZMod 3`**:
  `Papers.arxiv_2101_00526.torus3HomogeneousCounterexample`,
  `Papers.arxiv_2101_00526.torusLattice4_homogeneous_omitted_r_counterexample`,
  `Papers.arxiv_2101_00526.k9IsolationModel`,
  `Papers.arxiv_2101_00526.torus3IsolationModel`,
  `Papers.arxiv_2101_00526.k9_to_torusLattice4_sis_isolation_extinction`,
  `Papers.arxiv_2101_00526.torus3HamiltonianCycle`,
  `Papers.arxiv_2101_00526.torus3HamiltonianPath`,
  `Papers.arxiv_2101_00526.torus3_hamiltonian_to_lattice4_hierarchy`.

## Source correspondence

Corresponds to `SpreadIsolCRL.tex`, Section 4 (,
lines 524–536) together with Definition 3.1, Definition 3.4, Theorem 3.6, and Corollary 3.7:
- Spectral link-removal isolation (`\cite{Van1, Van2}`, lines 525–529):
  `ChakrabartiSIS.survivalMatrix_mono`, `ChakrabartiSIS.survivabilityScore_mono`,
  `isMarkovStep_homogeneous_of_le`, `survivabilityScore_homogeneous_mono`,
  `survivabilityScore_homogeneous_lt_of_lt`, `IsHamiltonianCycleSubgraph`,
  `IsHamiltonianCycleSubgraph.adjSpectralRadius_eq_two`, `avgDegree_le_adjSpectralRadius`,
  `two_le_adjSpectralRadius_of_two_le_degree`,
  `adjSpectralRadius_eq_two_iff_isRegularOfDegree_two`, `IsHamiltonianPathSubgraph`,
  `IsHamiltonianPathSubgraph.adjSpectralRadius_eq`,
  `IsHamiltonianPathSubgraph.adjSpectralRadius_lt_two`,
  `adjSpectralRadius_eq_two_mul_cos_iff_isHamiltonianPathSubgraph`.
- Power-law to Lattice-4 topological transformation and rapid virus extinction (lines 530–535):
  `sum_sq_mul_degreeFraction_le_adjSpectralRadius_sq`,
  `tendsto_partial_second_moment_atTop_of_isPowerLawDegreeDist`,
  `sqrt_degree_le_adjSpectralRadius`,
  `IsLattice4Graph.survivabilityScore_homogeneous_lt_of_second_moment`,
  `IsLattice4Graph.survivabilityScore_homogeneous_lt_of_hub_degree`,
  `IsLattice4Graph.survivabilityScore_homogeneous_lt_of_avgDegree`,
  `lattice4_isolation_fast_extinction`, `k9_to_torusLattice4_sis_isolation_extinction`,
  `torus3_hamiltonian_to_lattice4_hierarchy`.
- Lattice-4 counterexample for Corollary 3.7 (, line 390):
  `torus3HomogeneousCounterexample`, `torusLattice4_homogeneous_omitted_r_counterexample`.

## Formalization Notes

- **Broadcast probability factor `r` in Corollary  on Lattice-4 networks**
  (`arXiv:2101.00526v1`, `SpreadIsolCRL.tex` line 390): Complementing the `K_3` witness in
  `Papers.arxiv_2101_00526.ChakrabartiSIS`, `torusLattice4_homogeneous_omitted_r_counterexample`
  instantiates the homogeneous Chakrabarti SIS model directly on the paper's intended 9-vertex
  connected 4-regular network `torusLattice4 3 3` (`IsLattice4Graph`, `λ_{1,B} = 4`) with
  `r = 1 / 10`, `δ = 1 / 2`, and `γ = 1 / 2`. All model and `IsMarkovStep` hypotheses hold and the
  exact survivability score is `7 / 10 < 1`, guaranteeing global exponential fast extinction from
  every initial probability state even though the `r`-omitted expression
  `(γ / (δ (γ + δ))) λ_{1,B}` evaluates to `4` and fails `< 1`.
-/

@[expose] public section

open scoped Matrix NNReal ENNReal Topology
open Filter

namespace Papers.arxiv_2101_00526

/-! ### 1. Link-Attenuation and Edge-Removal Isolation Monotonicity -/

section Monotonicity

private theorem perronRoot_mono_of_nonneg {V : Type*} [Fintype V] {A B : Matrix V V ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) :
    Matrix.perronRoot A ≤ Matrix.perronRoot B := by
  have hB : ∀ i j, 0 ≤ B i j := fun i j ↦ (hA i j).trans (hAB i j)
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [Matrix.perronRoot_def, Matrix.perronRoot_def,
      spectrum.SpectralRadius.of_subsingleton, spectrum.SpectralRadius.of_subsingleton]
  · obtain ⟨r, hr0, hρA, v, hv_nn, hv_ne, hAv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA
    have hr_eq : Matrix.perronRoot A = r := by
      rw [Matrix.perronRoot_def, hρA, ENNReal.toReal_ofReal hr0]
    have hABv : r • v ≤ B *ᵥ v := by
      rw [← hAv]
      intro i
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hAB i j) (hv_nn j)
    have hle : ENNReal.ofReal r ≤ ENNReal.ofReal (Matrix.perronRoot B) := by
      rw [Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot B]
      exact Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hB hv_nn hv_ne hABv
    rw [hr_eq]
    exact (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg B)).mp hle

/-- Heterogeneous parameter monotonicity of the linearized survival matrix: attenuating broadcast
probabilities (`M₁.r ≤ M₂.r`), link-up probabilities (`M₁.β ≤ M₂.β`), or recovery rates
(`M₁.γ ≤ M₂.γ`), and increasing node failure probabilities (`M₂.δ ≤ M₁.δ`), entrywise reduces
`ChakrabartiSIS.survivalMatrix`. -/
theorem ChakrabartiSIS.survivalMatrix_mono {V : Type*} [Fintype V]
    {M₁ M₂ : ChakrabartiSIS V} (hr : M₁.r ≤ M₂.r) (hβ : M₁.β ≤ M₂.β)
    (hδ : M₂.δ ≤ M₁.δ) (hγ : M₁.γ ≤ M₂.γ) (i j : V) :
    M₁.survivalMatrix i j ≤ M₂.survivalMatrix i j := by
  classical
  by_cases hij : i = j
  · subst hij
    rw [M₁.survivalMatrix_apply_same, M₂.survivalMatrix_apply_same]
    linarith [hδ i]
  · rw [M₁.survivalMatrix_apply_of_ne hij, M₂.survivalMatrix_apply_of_ne hij]
    have hrb : M₁.r j * M₁.β j i ≤ M₂.r j * M₂.β j i :=
      mul_le_mul (hr j) (hβ j i) (M₁.β_nonneg j i) ((M₁.r_nonneg j).trans (hr j))
    have hfrac : M₁.γ i / (M₁.γ i + M₁.δ i) ≤ M₂.γ i / (M₂.γ i + M₂.δ i) := by
      rw [div_le_div_iff₀ (M₁.gamma_add_delta_pos i) (M₂.gamma_add_delta_pos i)]
      have hcross : M₁.γ i * M₂.δ i ≤ M₂.γ i * M₁.δ i :=
        mul_le_mul (hγ i) (hδ i) (M₂.δ_pos i).le ((M₁.γ_nonneg i).trans (hγ i))
      linarith
    exact mul_le_mul hrb hfrac (M₁.div_gamma_add_delta_nonneg i)
      (mul_nonneg (M₂.r_nonneg j) (M₂.β_nonneg j i))

/-- Heterogeneous link-attenuation monotonicity of the spectral survivability score: if
`M₁.r ≤ M₂.r`, `M₁.β ≤ M₂.β`, `M₂.δ ≤ M₁.δ`, and `M₁.γ ≤ M₂.γ`, then
`M₁.survivabilityScore ≤ M₂.survivabilityScore`. -/
theorem ChakrabartiSIS.survivabilityScore_mono {V : Type*} [Fintype V]
    {M₁ M₂ : ChakrabartiSIS V} (hr : M₁.r ≤ M₂.r) (hβ : M₁.β ≤ M₂.β)
    (hδ : M₂.δ ≤ M₁.δ) (hγ : M₁.γ ≤ M₂.γ) :
    M₁.survivabilityScore ≤ M₂.survivabilityScore := by
  rw [M₁.survivabilityScore_def, M₂.survivabilityScore_def]
  exact perronRoot_mono_of_nonneg M₁.survivalMatrix_nonneg
    (ChakrabartiSIS.survivalMatrix_mono hr hβ hδ hγ)

/-- Heterogeneous Markov-step preservation under broadcast/link attenuation: if `M₁.r ≤ M₂.r`,
`M₁.β ≤ M₂.β`, `M₁.δ ≤ M₂.δ`, and `M₂.IsMarkovStep` holds, then `M₁.IsMarkovStep` holds. -/
theorem ChakrabartiSIS.isMarkovStep_of_le {V : Type*} [Fintype V]
    {M₁ M₂ : ChakrabartiSIS V} (hr : M₁.r ≤ M₂.r) (hβ : M₁.β ≤ M₂.β)
    (hδ : M₁.δ ≤ M₂.δ) (hM₂ : M₂.IsMarkovStep) :
    M₁.IsMarkovStep := by
  rw [ChakrabartiSIS.isMarkovStep_iff] at hM₂ ⊢
  intro i
  refine (hδ i).trans ((hM₂ i).trans (Finset.prod_le_prod₀ (fun j _ ↦ ?_) fun j _ ↦ ?_))
  · have hrb1 : M₂.r j * M₂.β j i ≤ 1 :=
      (mul_le_of_le_one_right (M₂.r_nonneg j) (M₂.β_le_one j i)).trans (M₂.r_le_one j)
    linarith
  · have hrb : M₁.r j * M₁.β j i ≤ M₂.r j * M₂.β j i :=
      mul_le_mul (hr j) (hβ j i) (M₁.β_nonneg j i) ((M₁.r_nonneg j).trans (hr j))
    linarith

/-- Eliminating edges (`H ≤ G`) preserves the Markov stay condition `ChakrabartiSIS.IsMarkovStep`
for the homogeneous network SIS model whenever `0 ≤ r ≤ 1`. -/
theorem isMarkovStep_homogeneous_of_le {V : Type*} [Fintype V] {H G : SimpleGraph V}
    (hHG : H ≤ G) (r δ γ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hG : (homogeneousChakrabartiSIS G r δ γ hr0 hr1 hδ0 hδ1 hγ0 hγ1).IsMarkovStep) :
    (homogeneousChakrabartiSIS H r δ γ hr0 hr1 hδ0 hδ1 hγ0 hγ1).IsMarkovStep := by
  rw [isMarkovStep_homogeneousChakrabartiSIS_iff] at hG ⊢
  intro i
  have hsub : H.neighborSet i ⊆ G.neighborSet i := SimpleGraph.neighborSet_mono hHG i
  have hncard : (H.neighborSet i).ncard ≤ (G.neighborSet i).ncard :=
    Set.ncard_le_ncard hsub (Set.toFinite _)
  exact (hG i).trans
    (pow_le_pow_of_le_one (sub_nonneg.mpr hr1) (sub_le_self 1 hr0) hncard)

/-- Eliminating edges (`H ≤ G`) monotonically reduces the homogeneous Chakrabarti SIS survivability
score. -/
theorem survivabilityScore_homogeneous_mono {V : Type*} [Fintype V] {H G : SimpleGraph V}
    (hHG : H ≤ G) (r δ γ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (homogeneousChakrabartiSIS H r δ γ hr0 hr1 hδ0 hδ1 hγ0 hγ1).survivabilityScore ≤
      (homogeneousChakrabartiSIS G r δ γ hr0 hr1 hδ0 hδ1 hγ0 hγ1).survivabilityScore := by
  classical
  refine ChakrabartiSIS.survivabilityScore_mono
    (fun i ↦ by simp) (fun i j ↦ ?_) (fun i ↦ by simp) (fun i ↦ by simp)
  rw [homogeneousChakrabartiSIS_β, homogeneousChakrabartiSIS_β]
  simp only [SimpleGraph.adjMatrix_apply]
  split_ifs with h1 h2 h2
  · exact le_rfl
  · exact absurd (hHG h1) h2
  · exact zero_le_one
  · exact le_rfl

/-- Strict edge-removal isolation theorem: removing at least one edge (`H < G`) from a connected
finite simple graph `G` strictly reduces the homogeneous Chakrabarti SIS survivability score
whenever `0 < r` and `0 < γ`. -/
theorem survivabilityScore_homogeneous_lt_of_lt {V : Type*} [Fintype V] {H G : SimpleGraph V}
    (hG : G.Connected) (hHG : H < G) (r δ γ : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (homogeneousChakrabartiSIS H r δ γ hr0.le hr1 hδ0 hδ1 hγ0.le hγ1).survivabilityScore <
      (homogeneousChakrabartiSIS G r δ γ hr0.le hr1 hδ0 hδ1 hγ0.le hγ1).survivabilityScore := by
  classical
  have : Nonempty V := hG.nonempty
  rw [survivabilityScore_homogeneousChakrabartiSIS, survivabilityScore_homogeneousChakrabartiSIS]
  have hcoef_pos : 0 < r * γ / (γ + δ) :=
    div_pos (mul_pos hr0 hγ0) (add_pos hγ0 hδ0)
  have hrad_lt : H.adjSpectralRadius < G.adjSpectralRadius :=
    hG.adjSpectralRadius_lt_of_lt_right hHG
  linarith [mul_lt_mul_of_pos_left hrad_lt hcoef_pos]

end Monotonicity

/-! ### 2. Hamiltonian-Cycle and Hamiltonian-Path Spectral Isolation -/

section HamiltonianIsolation

/-- A subgraph `H` of a finite simple graph `G` on `V` is a spanning Hamiltonian-cycle subgraph if
`H ≤ G` and `H` is isomorphic to `SimpleGraph.cycleGraph (Fintype.card V)`. -/
def IsHamiltonianCycleSubgraph {V : Type*} [Fintype V] (G H : SimpleGraph V) : Prop :=
  H ≤ G ∧ Nonempty (H ≃g SimpleGraph.cycleGraph (Fintype.card V))

/-- Definitional unfolding of `IsHamiltonianCycleSubgraph`. -/
theorem isHamiltonianCycleSubgraph_def {V : Type*} [Fintype V] (G H : SimpleGraph V) :
    IsHamiltonianCycleSubgraph G H =
      (H ≤ G ∧ Nonempty (H ≃g SimpleGraph.cycleGraph (Fintype.card V))) := rfl

/-- Characterization of `IsHamiltonianCycleSubgraph`. -/
@[simp, grind =]
theorem isHamiltonianCycleSubgraph_iff {V : Type*} [Fintype V] {G H : SimpleGraph V} :
    IsHamiltonianCycleSubgraph G H ↔
      H ≤ G ∧ Nonempty (H ≃g SimpleGraph.cycleGraph (Fintype.card V)) := Iff.rfl

/-- On any finite vertex set with `3 ≤ Fintype.card V`, `G` admits a spanning Hamiltonian-cycle
subgraph `IsHamiltonianCycleSubgraph G H` if and only if `G` is Hamiltonian in the sense of
`SimpleGraph.IsHamiltonian`. -/
theorem exists_isHamiltonianCycleSubgraph_iff_isHamiltonian {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hcard : 3 ≤ Fintype.card V) :
    (∃ H : SimpleGraph V, IsHamiltonianCycleSubgraph G H) ↔ G.IsHamiltonian := by
  rw [SimpleGraph.isHamiltonian_iff_cycleGraph_isContained hcard]
  constructor
  · rintro ⟨H, hHG, ⟨φ⟩⟩
    exact ⟨⟨(SimpleGraph.Hom.ofLE hHG).comp φ.symm.toHom, φ.symm.injective⟩⟩
  · rintro ⟨f, hf_inj⟩
    have hf_bij : Function.Bijective f :=
      (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, Fintype.card_fin _⟩
    let e : Fin (Fintype.card V) ≃ V := Equiv.ofBijective f hf_bij
    let H : SimpleGraph V := (SimpleGraph.cycleGraph (Fintype.card V)).comap e.symm
    have hHG : H ≤ G := fun u v huv ↦ by
      have hadj : G.Adj (f (e.symm u)) (f (e.symm v)) := f.map_adj huv
      have hu : f (e.symm u) = u := e.apply_symm_apply u
      have hv : f (e.symm v) = v := e.apply_symm_apply v
      rwa [hu, hv] at hadj
    have hiso : H ≃g SimpleGraph.cycleGraph (Fintype.card V) :=
      { toEquiv := e.symm, map_rel_iff' := Iff.rfl }
    exact ⟨H, hHG, ⟨hiso⟩⟩

/-- For `1 ≤ Fintype.card V`, every `IsHamiltonianCycleSubgraph G H` is connected. -/
theorem IsHamiltonianCycleSubgraph.connected {V : Type*} [Fintype V]
    {G H : SimpleGraph V} (hH : IsHamiltonianCycleSubgraph G H) (hcard : 1 ≤ Fintype.card V) :
    H.Connected := by
  obtain ⟨-, ⟨φ⟩⟩ := hH
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Fintype.card V = m + 1 :=
    ⟨Fintype.card V - 1, (Nat.sub_add_cancel hcard).symm⟩
  have hconn : (SimpleGraph.cycleGraph (Fintype.card V)).Connected :=
    hm ▸ SimpleGraph.connected_cycleGraph_add_one
  exact { preconnected := fun u v ↦ by simpa using (hconn (φ u) (φ v)).map φ.symm.toHom
          nonempty := hconn.nonempty.map φ.symm }

/-- For `3 ≤ Fintype.card V`, every `IsHamiltonianCycleSubgraph G H` is `2`-regular. -/
theorem IsHamiltonianCycleSubgraph.isRegularOfDegree_two {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel H.Adj] (hH : IsHamiltonianCycleSubgraph G H)
    (hcard : 3 ≤ Fintype.card V) :
    H.IsRegularOfDegree 2 := by
  obtain ⟨-, ⟨φ⟩⟩ := hH
  obtain ⟨m, hm⟩ : ∃ m : ℕ, Fintype.card V = m + 3 :=
    ⟨Fintype.card V - 3, (Nat.sub_add_cancel hcard).symm⟩
  intro v
  rw [← φ.degree_eq v]
  revert φ
  rw [hm]
  intro φ
  exact SimpleGraph.cycleGraph_degree_three_le

/-- For `3 ≤ Fintype.card V`, any spanning Hamiltonian-cycle subgraph `H` of `G` has adjacency
spectral radius `H.adjSpectralRadius = 2`. -/
theorem IsHamiltonianCycleSubgraph.adjSpectralRadius_eq_two {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel H.Adj] (hH : IsHamiltonianCycleSubgraph G H)
    (hcard : 3 ≤ Fintype.card V) :
    H.adjSpectralRadius = 2 := by
  obtain ⟨-, ⟨φ⟩⟩ := hH
  exact φ.adjSpectralRadius_eq.trans (adjSpectralRadius_cycleGraph hcard)

/-- For `3 ≤ Fintype.card V`, the homogeneous Chakrabarti SIS model on any spanning
Hamiltonian-cycle subgraph `H` of `G` has survivability score
`(1 - δ) + 2 * (r * γ / (γ + δ))`. -/
theorem IsHamiltonianCycleSubgraph.survivabilityScore_homogeneous_eq {V : Type*} [Fintype V]
    {G H : SimpleGraph V} (hH : IsHamiltonianCycleSubgraph G H) (hcard : 3 ≤ Fintype.card V)
    (r δ γ : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (homogeneousChakrabartiSIS H r δ γ hr0 hr1 hδ0 hδ1 hγ0 hγ1).survivabilityScore =
      (1 - δ) + 2 * (r * γ / (γ + δ)) := by
  classical
  have : Nonempty V := (hH.connected (by omega)).nonempty
  rw [survivabilityScore_homogeneousChakrabartiSIS, hH.adjSpectralRadius_eq_two hcard]
  ring

/-- Average-degree Rayleigh lower bound: on any nonempty finite simple graph `G`, the average vertex
degree `(∑ v, d(v)) / |V|` is bounded above by the adjacency spectral radius `G.adjSpectralRadius`.
-/
theorem avgDegree_le_adjSpectralRadius {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ) ≤ G.adjSpectralRadius := by
  let c : V → ℝ := Function.const V 1
  have hc_ne : c ≠ 0 := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    exact Function.ne_iff.mpr ⟨v₀, by simp [c]⟩
  have hcc : c ⬝ᵥ c = (Fintype.card V : ℝ) := by simp [c, dotProduct]
  have hAc : c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c) = ∑ v : V, (G.degree v : ℝ) := by
    simp [c, dotProduct]
  have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine G.le_adjSpectralRadius_of_dotProduct_mulVec hc_ne ?_
  rw [hcc, hAc, div_mul_cancel₀ _ hcard_ne]

/-- Every finite simple graph on a nonempty vertex set with minimum degree `≥ 2` has adjacency
spectral radius at least `2`. -/
theorem two_le_adjSpectralRadius_of_two_le_degree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, 2 ≤ G.degree v) :
    2 ≤ G.adjSpectralRadius := by
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : 2 * (Fintype.card V : ℝ) ≤ ∑ v : V, (G.degree v : ℝ) := by
    calc 2 * (Fintype.card V : ℝ)
        = ∑ _v : V, (2 : ℝ) := by simp [mul_comm]
      _ ≤ ∑ v : V, (G.degree v : ℝ) := Finset.sum_le_sum fun v _ ↦ by exact_mod_cast hdeg v
  exact ((le_div_iff₀ hcard_pos).mpr hsum).trans (avgDegree_le_adjSpectralRadius G)

/-- **Spectral optimality of `2`-regular subgraphs among graphs of minimum degree `≥ 2`**: on a
nonempty finite vertex set, if `∀ v, 2 ≤ G.degree v`, then `G.adjSpectralRadius = 2` if and only if
`G` is `2`-regular (`G.IsRegularOfDegree 2`). -/
theorem adjSpectralRadius_eq_two_iff_isRegularOfDegree_two {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v : V, 2 ≤ G.degree v) :
    G.adjSpectralRadius = 2 ↔ G.IsRegularOfDegree 2 := by
  refine ⟨fun hρ v ↦ ?_, fun hreg ↦ by simpa using adjSpectralRadius_of_isRegularOfDegree hreg⟩
  have hcard_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have havg_le : (∑ u : V, (G.degree u : ℝ)) / (Fintype.card V : ℝ) ≤ 2 :=
    hρ ▸ avgDegree_le_adjSpectralRadius G
  have hsum_le_real : ∑ u : V, (G.degree u : ℝ) ≤ 2 * (Fintype.card V : ℝ) :=
    (div_le_iff₀ hcard_pos).mp havg_le
  have hsum_le_nat : ∑ u : V, G.degree u ≤ ∑ _u : V, 2 := by
    have h2 : (∑ _u : V, (2 : ℝ)) = 2 * (Fintype.card V : ℝ) := by simp [mul_comm]
    exact_mod_cast hsum_le_real.trans_eq h2.symm
  have hsum_ge_nat : ∑ _u : V, 2 ≤ ∑ u : V, G.degree u :=
    Finset.sum_le_sum fun u _ ↦ hdeg u
  have hsum_eq : ∑ _u ∈ (Finset.univ : Finset V), 2 = ∑ u ∈ Finset.univ, G.degree u :=
    le_antisymm hsum_ge_nat hsum_le_nat
  exact ((Finset.sum_eq_sum_iff_of_le fun u _ ↦ hdeg u).mp hsum_eq v (Finset.mem_univ v)).symm

/-- Every spanning Hamiltonian-cycle subgraph `C` (`3 ≤ Fintype.card V`) achieves the minimum
possible adjacency spectral radius among all graphs `H` on `V` with minimum degree `≥ 2`. -/
theorem IsHamiltonianCycleSubgraph.adjSpectralRadius_le_of_two_le_degree
    {V : Type*} [Fintype V] {G C H : SimpleGraph V} [DecidableRel C.Adj] [DecidableRel H.Adj]
    (hC : IsHamiltonianCycleSubgraph G C) (hcard : 3 ≤ Fintype.card V)
    (hdeg : ∀ v : V, 2 ≤ H.degree v) :
    C.adjSpectralRadius ≤ H.adjSpectralRadius := by
  have : Nonempty V := (hC.connected (by omega)).nonempty
  rw [hC.adjSpectralRadius_eq_two hcard]
  exact two_le_adjSpectralRadius_of_two_le_degree hdeg

/-- A subgraph `H` of a finite simple graph `G` on `V` is a spanning Hamiltonian-path subgraph if
`H ≤ G` and `H` is isomorphic to `SimpleGraph.pathGraph (Fintype.card V)`. -/
def IsHamiltonianPathSubgraph {V : Type*} [Fintype V] (G H : SimpleGraph V) : Prop :=
  H ≤ G ∧ Nonempty (H ≃g SimpleGraph.pathGraph (Fintype.card V))

/-- Definitional unfolding of `IsHamiltonianPathSubgraph`. -/
theorem isHamiltonianPathSubgraph_def {V : Type*} [Fintype V] (G H : SimpleGraph V) :
    IsHamiltonianPathSubgraph G H =
      (H ≤ G ∧ Nonempty (H ≃g SimpleGraph.pathGraph (Fintype.card V))) := rfl

/-- Characterization of `IsHamiltonianPathSubgraph`. -/
@[simp, grind =]
theorem isHamiltonianPathSubgraph_iff {V : Type*} [Fintype V] {G H : SimpleGraph V} :
    IsHamiltonianPathSubgraph G H ↔
      H ≤ G ∧ Nonempty (H ≃g SimpleGraph.pathGraph (Fintype.card V)) := Iff.rfl

/-- For `1 ≤ Fintype.card V`, any spanning Hamiltonian-path subgraph `H` of `G` has adjacency
spectral radius `2 * Real.cos (Real.pi / (Fintype.card V + 1))`. -/
theorem IsHamiltonianPathSubgraph.adjSpectralRadius_eq {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel H.Adj] (hH : IsHamiltonianPathSubgraph G H)
    (hcard : 1 ≤ Fintype.card V) :
    H.adjSpectralRadius = 2 * Real.cos (Real.pi / ((Fintype.card V : ℝ) + 1)) := by
  obtain ⟨-, ⟨φ⟩⟩ := hH
  exact φ.adjSpectralRadius_eq.trans (SimpleGraph.adjSpectralRadius_pathGraph (by omega))

/-- For `1 ≤ Fintype.card V`, any spanning Hamiltonian-path subgraph `H` of `G` has adjacency
spectral radius strictly less than `2`. -/
theorem IsHamiltonianPathSubgraph.adjSpectralRadius_lt_two {V : Type*} [Fintype V]
    {G H : SimpleGraph V} [DecidableRel H.Adj] (hH : IsHamiltonianPathSubgraph G H)
    (hcard : 1 ≤ Fintype.card V) :
    H.adjSpectralRadius < 2 := by
  rw [hH.adjSpectralRadius_eq hcard]
  set θ : ℝ := Real.pi / ((Fintype.card V : ℝ) + 1)
  have hden_ge : (2 : ℝ) ≤ (Fintype.card V : ℝ) + 1 := by
    have h1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hcard
    linarith
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by linarith)
  have hθ_le_pi : θ ≤ Real.pi := div_le_self Real.pi_pos.le (by linarith)
  have hcos_lt : Real.cos θ < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hθ_pos.le, hθ_le_pi⟩ hθ_pos
  rw [Real.cos_zero] at hcos_lt
  linarith

/-- **Collatz–Sinogowitz spectral optimality of Hamiltonian-path isolation**: among all connected
spanning subgraphs `K ≤ G` on `V`, any `IsHamiltonianPathSubgraph G H` achieves the global minimum
adjacency spectral radius, and a connected subgraph `H ≤ G` attains
`2 * Real.cos (Real.pi / (Fintype.card V + 1))` if and only if `IsHamiltonianPathSubgraph G H`. -/
theorem adjSpectralRadius_eq_two_mul_cos_iff_isHamiltonianPathSubgraph
    {V : Type*} [Fintype V] {G H : SimpleGraph V} [DecidableRel H.Adj]
    (hHG : H ≤ G) (hconn : H.Connected) :
    H.adjSpectralRadius = 2 * Real.cos (Real.pi / ((Fintype.card V : ℝ) + 1)) ↔
      IsHamiltonianPathSubgraph G H := by
  rw [isHamiltonianPathSubgraph_iff, and_iff_right hHG]
  exact hconn.adjSpectralRadius_eq_two_mul_cos_pi_div_iff_nonempty_iso

/-- Every spanning Hamiltonian-path subgraph `H` of `G` has adjacency spectral radius at most that
of every connected graph `K` on `V`. -/
theorem IsHamiltonianPathSubgraph.adjSpectralRadius_le_of_connected
    {V : Type*} [Fintype V] {G H K : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel K.Adj]
    (hH : IsHamiltonianPathSubgraph G H) (hK : K.Connected) :
    H.adjSpectralRadius ≤ K.adjSpectralRadius := by
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hK.nonempty
  rw [hH.adjSpectralRadius_eq hcard]
  exact hK.two_mul_cos_pi_div_le_adjSpectralRadius

end HamiltonianIsolation

/-! ### 3. Power-Law Second-Moment and Hub-Degree Bounds vs Lattice-4 Transformation -/

section PowerLawAndLattice4

/-- Exact fiberwise identity equating the second moment of the empirical degree distribution
`degreeFraction G` on a nonempty finite simple graph `G` to `(∑ v, d(v)^2) / |V|`. -/
theorem sum_sq_mul_degreeFraction_eq {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ k ∈ Finset.range (Fintype.card V), (k : ℝ) ^ 2 * degreeFraction G k =
      (∑ v : V, (G.degree v : ℝ) ^ 2) / (Fintype.card V : ℝ) := by
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp_rw [degreeFraction_eq_card_filter_degree, ← mul_div_assoc, ← Finset.sum_div]
  rw [div_eq_div_iff hne hne]
  congr 1
  have h := Finset.sum_fiberwise_of_maps_to
    (g := fun v : V ↦ G.degree v) (f := fun v : V ↦ (G.degree v : ℝ) ^ 2)
    (s := Finset.univ) (t := Finset.range (Fintype.card V))
    (fun v _ ↦ Finset.mem_range.mpr (G.degree_lt_card_verts v))
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans h
  have hconst :
      ∑ v ∈ Finset.univ.filter (fun v : V ↦ G.degree v = k), (G.degree v : ℝ) ^ 2 =
        (k : ℝ) ^ 2 * ((Finset.univ.filter fun v : V ↦ G.degree v = k).card : ℝ) := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ (k : ℝ) ^ 2)
      (fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]),
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  exact hconst.symm

private theorem sum_sq_degree_le_card_mul_adjSpectralRadius_sq
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v : V, (G.degree v : ℝ) ^ 2 ≤ G.adjSpectralRadius ^ 2 * (Fintype.card V : ℝ) := by
  let A : Matrix V V ℝ := G.adjMatrix ℝ
  have hA : A.IsSymm := G.isSymm_adjMatrix (α := ℝ)
  have hB : (A * A).IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_mul, hA.eq]
  obtain ⟨v, hv1, heig⟩ := hB.exists_unit_eigenvector_maxEigenvalue
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  have hsym_sq : ∀ x : V → ℝ, (A *ᵥ x) ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ ((A * A) *ᵥ x) := fun x ↦ by
    rw [← Matrix.mulVec_mulVec, dotProduct_comm, hA.dotProduct_mulVec_comm]
  have hμ_nn : 0 ≤ hB.maxEigenvalue := by
    have h1 : 0 ≤ (A *ᵥ v) ⬝ᵥ (A *ᵥ v) := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
    rw [hsym_sq v, heig, dotProduct_smul, smul_eq_mul, hv1, mul_one] at h1
    exact h1
  have hμ_le : hB.maxEigenvalue ≤ G.adjSpectralRadius ^ 2 := by
    by_cases hμ0 : hB.maxEigenvalue = 0
    · rw [hμ0]
      exact sq_nonneg _
    · have hμ_pos : 0 < hB.maxEigenvalue := hμ_nn.lt_of_ne' hμ0
      set s : ℝ := Real.sqrt hB.maxEigenvalue
      have hs_pos : 0 < s := Real.sqrt_pos.mpr hμ_pos
      have hs_sq : s ^ 2 = hB.maxEigenvalue := Real.sq_sqrt hμ_nn
      have hAAv : A *ᵥ (A *ᵥ v) = (s ^ 2) • v := by
        rw [Matrix.mulVec_mulVec, heig, hs_sq]
      let u : V → ℝ := s • v + A *ᵥ v
      have hs_le : s ≤ G.adjSpectralRadius := by
        rw [SimpleGraph.adjSpectralRadius_def]
        by_cases hu0 : u = 0
        · have hAv : A *ᵥ v = (-s) • v := by
            ext i
            have hi : s * v i + (A *ᵥ v) i = 0 := by simpa [u] using congrFun hu0 i
            simp only [Pi.smul_apply, smul_eq_mul]
            linarith
          have habs := Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul hv_ne hAv
          rwa [abs_neg, abs_of_pos hs_pos] at habs
        · have hAu : A *ᵥ u = s • u := by
            dsimp only [u]
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAAv, smul_add, smul_smul, ← sq, add_comm]
          have habs := Matrix.abs_le_realSpectralRadius_of_mulVec_eq_smul hu0 hAu
          rwa [abs_of_pos hs_pos] at habs
      rw [← hs_sq]
      exact pow_le_pow_left₀ hs_pos.le hs_le 2
  let c : V → ℝ := Function.const V 1
  have hc_deg : (A *ᵥ c) ⬝ᵥ (A *ᵥ c) = ∑ w : V, (G.degree w : ℝ) ^ 2 := by
    simp [A, c, dotProduct, sq]
  have hcc : c ⬝ᵥ c = (Fintype.card V : ℝ) := by simp [c, dotProduct]
  calc ∑ w : V, (G.degree w : ℝ) ^ 2
      = c ⬝ᵥ ((A * A) *ᵥ c) := by rw [← hsym_sq c, hc_deg]
    _ ≤ hB.maxEigenvalue * (c ⬝ᵥ c) := hB.dotProduct_mulVec_le_maxEigenvalue_mul c
    _ ≤ G.adjSpectralRadius ^ 2 * (Fintype.card V : ℝ) := by
        rw [hcc]
        exact mul_le_mul_of_nonneg_right hμ_le (Nat.cast_nonneg _)

/-- **Empirical degree second-moment spectral bound**: for any nonempty finite simple graph `G`,
the second moment `∑ k, k^2 P_G(k)` of the empirical degree distribution is bounded above by
`G.adjSpectralRadius ^ 2`. -/
theorem sum_sq_mul_degreeFraction_le_adjSpectralRadius_sq {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ k ∈ Finset.range (Fintype.card V), (k : ℝ) ^ 2 * degreeFraction G k ≤
      G.adjSpectralRadius ^ 2 := by
  rw [sum_sq_mul_degreeFraction_eq]
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [div_le_iff₀ hcard]
  exact sum_sq_degree_le_card_mul_adjSpectralRadius_sq G

/-- **Scale-free second-moment divergence bridge**: for any power-law degree distribution
`IsPowerLawDegreeDist P γ` (`2 < γ < 3`), the partial second moments
`N ↦ ∑ k ∈ Finset.range N, k^2 * P(k)` diverge to `+∞` as `N → ∞`. -/
theorem tendsto_partial_second_moment_atTop_of_isPowerLawDegreeDist {P : ℕ → ℝ} {γ : ℝ}
    (hP : IsPowerLawDegreeDist P γ) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, (k : ℝ) ^ 2 * P k) atTop atTop := by
  have hnn : ∀ k : ℕ, 0 ≤ P k := (isPowerLawDegreeDist_iff.mp hP).1
  exact (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun k ↦ mul_nonneg (sq_nonneg _) (hnn k))).mp hP.not_summable_second_moment

/-- For every power-law degree distribution `IsPowerLawDegreeDist P γ` (`2 < γ < 3`) and every real
threshold `M` (such as `M = 16 = 4^2` for Lattice-4 networks), all sufficiently large truncations
`n ≥ N` satisfy `M < ∑ k ∈ Finset.range n, k^2 * P(k)`. -/
theorem exists_partial_second_moment_gt_of_isPowerLawDegreeDist {P : ℕ → ℝ} {γ : ℝ}
    (hP : IsPowerLawDegreeDist P γ) (M : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → M < ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 * P k :=
  eventually_atTop.mp
    ((tendsto_partial_second_moment_atTop_of_isPowerLawDegreeDist hP).eventually_gt_atTop M)

/-- **Hub-degree spectral lower bound**: in any finite simple graph `G`, every vertex `u : V`
satisfies `√(G.degree u) ≤ G.adjSpectralRadius`. -/
theorem sqrt_degree_le_adjSpectralRadius {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    Real.sqrt (G.degree u : ℝ) ≤ G.adjSpectralRadius := by
  by_cases hd0 : G.degree u = 0
  · rw [hd0, Nat.cast_zero, Real.sqrt_zero]
    exact G.adjSpectralRadius_nonneg
  · classical
    set d : ℝ := (G.degree u : ℝ)
    have hd_pos : 0 < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
    let c : V → ℝ := fun v ↦ if v = u then Real.sqrt d else if G.Adj u v then 1 else 0
    have hc_nn : ∀ v : V, 0 ≤ c v := fun v ↦ by
      dsimp only [c]
      split_ifs <;> positivity
    have hc_ne : c ≠ 0 := Function.ne_iff.mpr ⟨u, by
      simp only [c, ↓reduceIte, Pi.zero_apply]
      exact (Real.sqrt_pos.mpr hd_pos).ne'⟩
    have hfilt : (Finset.univ.erase u).filter (fun v : V ↦ G.Adj u v) = G.neighborFinset u := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        SimpleGraph.mem_neighborFinset]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨(G.ne_of_adj h).symm, h⟩⟩
    have hcc : c ⬝ᵥ c = 2 * d := by
      change ∑ v : V, c v * c v = 2 * d
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      have hu_sq : c u * c u = d := by
        simp only [c, ↓reduceIte]
        exact Real.mul_self_sqrt hd_pos.le
      have herase : ∑ v ∈ Finset.univ.erase u, c v * c v = d := by
        have hcongr : ∀ v ∈ Finset.univ.erase u,
            c v * c v = if G.Adj u v then (1 : ℝ) else 0 := fun v hv ↦ by
          have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
          simp only [c, hvu, ↓reduceIte]
          split_ifs <;> ring
        rw [Finset.sum_congr rfl hcongr, Finset.sum_ite, Finset.sum_const_zero, add_zero,
          hfilt, Finset.sum_const, nsmul_eq_mul, mul_one, G.card_neighborFinset_eq_degree]
      rw [hu_sq, herase]
      ring
    have hAc_u : (G.adjMatrix ℝ *ᵥ c) u = d := by
      rw [SimpleGraph.adjMatrix_mulVec_apply]
      have hcongr : ∀ v ∈ G.neighborFinset u, c v = 1 := fun v hv ↦ by
        have hadj : G.Adj u v := (G.mem_neighborFinset u v).mp hv
        have hvu : v ≠ u := (G.ne_of_adj hadj).symm
        simp [c, hvu, hadj]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one,
        G.card_neighborFinset_eq_degree]
    have hAc_nbr : ∀ w : V, G.Adj u w → Real.sqrt d ≤ (G.adjMatrix ℝ *ᵥ c) w := fun w huw ↦ by
      rw [SimpleGraph.adjMatrix_mulVec_apply]
      have hmem : u ∈ G.neighborFinset w := (G.mem_neighborFinset w u).mpr huw.symm
      have hcu : c u = Real.sqrt d := by simp [c]
      exact hcu ▸ Finset.single_le_sum (fun z _ ↦ hc_nn z) hmem
    have hquad : Real.sqrt d * (c ⬝ᵥ c) ≤ c ⬝ᵥ (G.adjMatrix ℝ *ᵥ c) := by
      change Real.sqrt d * (c ⬝ᵥ c) ≤ ∑ v : V, c v * (G.adjMatrix ℝ *ᵥ c) v
      rw [hcc, ← Finset.add_sum_erase _ _ (Finset.mem_univ u)]
      have hu_term : c u * (G.adjMatrix ℝ *ᵥ c) u = Real.sqrt d * d := by
        simp [c, hAc_u]
      have herase_ge :
          d * Real.sqrt d ≤ ∑ v ∈ Finset.univ.erase u, c v * (G.adjMatrix ℝ *ᵥ c) v := by
        have hterm_ge : ∀ v ∈ Finset.univ.erase u,
            (if G.Adj u v then Real.sqrt d else 0) ≤ c v * (G.adjMatrix ℝ *ᵥ c) v :=
          fun v hv ↦ by
            have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
            simp only [c, hvu, ↓reduceIte]
            split_ifs with hadj
            · rw [one_mul]
              exact hAc_nbr v hadj
            · simp
        calc d * Real.sqrt d
            = ∑ v ∈ Finset.univ.erase u, if G.Adj u v then Real.sqrt d else 0 := by
              rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, hfilt, Finset.sum_const,
                nsmul_eq_mul, G.card_neighborFinset_eq_degree]
          _ ≤ ∑ v ∈ Finset.univ.erase u, c v * (G.adjMatrix ℝ *ᵥ c) v :=
              Finset.sum_le_sum hterm_ge
      linarith
    exact G.le_adjSpectralRadius_of_dotProduct_mulVec hc_ne hquad

/-- Any nonempty finite simple graph whose empirical degree second moment exceeds `16` has
adjacency spectral radius strictly greater than `4`. -/
theorem four_lt_adjSpectralRadius_of_second_moment {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hmom : 16 < ∑ k ∈ Finset.range (Fintype.card V), (k : ℝ) ^ 2 * degreeFraction G k) :
    4 < G.adjSpectralRadius := by
  have hsq : 16 < G.adjSpectralRadius ^ 2 :=
    hmom.trans_le (sum_sq_mul_degreeFraction_le_adjSpectralRadius_sq G)
  have hnn : 0 ≤ G.adjSpectralRadius := G.adjSpectralRadius_nonneg
  nlinarith

/-- Any finite simple graph containing a hub vertex of degree `> 16` has adjacency spectral radius
strictly greater than `4`. -/
theorem four_lt_adjSpectralRadius_of_hub_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hhub : ∃ u : V, 16 < G.degree u) :
    4 < G.adjSpectralRadius := by
  obtain ⟨u, hu⟩ := hhub
  have huR : (16 : ℝ) < (G.degree u : ℝ) := by exact_mod_cast hu
  have h4 : (4 : ℝ) < Real.sqrt (G.degree u : ℝ) := by
    have hsqrt16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    exact hsqrt16 ▸ Real.sqrt_lt_sqrt (by norm_num) huR
  exact h4.trans_le (sqrt_degree_le_adjSpectralRadius G u)

/-- Any nonempty finite simple graph whose average degree exceeds `4` has adjacency spectral radius
strictly greater than `4`. -/
theorem four_lt_adjSpectralRadius_of_avgDegree {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (havg : 4 < (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ)) :
    4 < G.adjSpectralRadius :=
  havg.trans_le (avgDegree_le_adjSpectralRadius G)

/-- For any finite `IsLattice4Graph H` and any nonempty finite graph `G` with empirical second
moment `> 16`, `H.adjSpectralRadius = 4 < G.adjSpectralRadius`. -/
theorem IsLattice4Graph.adjSpectralRadius_lt_of_second_moment
    {V W : Type*} [Fintype V] [Nonempty V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hH : IsLattice4Graph H)
    (hmom : 16 < ∑ k ∈ Finset.range (Fintype.card V), (k : ℝ) ^ 2 * degreeFraction G k) :
    H.adjSpectralRadius = 4 ∧ H.adjSpectralRadius < G.adjSpectralRadius :=
  ⟨hH.adjSpectralRadius_eq_four,
    hH.adjSpectralRadius_eq_four ▸ four_lt_adjSpectralRadius_of_second_moment hmom⟩

/-- Strict homogeneous survivability-score reduction when replacing any graph `G` with
`4 < G.adjSpectralRadius` by any finite `IsLattice4Graph H` (`0 < r`, `0 < γ`). -/
theorem IsLattice4Graph.survivabilityScore_homogeneous_lt_of_four_lt
    {V W : Type*} [Fintype V] [Nonempty V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    (hH : IsLattice4Graph H) (hG4 : 4 < G.adjSpectralRadius)
    (r δ γ : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (homogeneousChakrabartiSIS H r δ γ hr0.le hr1 hδ0 hδ1 hγ0.le hγ1).survivabilityScore <
      (homogeneousChakrabartiSIS G r δ γ hr0.le hr1 hδ0 hδ1 hγ0.le hγ1).survivabilityScore := by
  classical
  have : Nonempty W := (isLattice4Graph_def H ▸ hH).1.nonempty
  rw [survivabilityScore_homogeneousChakrabartiSIS, survivabilityScore_homogeneousChakrabartiSIS,
    hH.adjSpectralRadius_eq_four]
  have hcoef : 0 < r * γ / (γ + δ) := div_pos (mul_pos hr0 hγ0) (add_pos hγ0 hδ0)
  linarith [mul_lt_mul_of_pos_left hG4 hcoef]

/-- Transforming any nonempty finite graph `G` with empirical degree second moment `> 16` into any
finite `IsLattice4Graph H` strictly reduces the homogeneous SIS survivability score (`0 < r`,
`0 < γ`). -/
theorem IsLattice4Graph.survivabilityScore_homogeneous_lt_of_second_moment
    {V W : Type*} [Fintype V] [Nonempty V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : IsLattice4Graph H)
    (hmom : 16 < ∑ k ∈ Finset.range (Fintype.card V), (k : ℝ) ^ 2 * degreeFraction G k)
    (r δ γ : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (homogeneousChakrabartiSIS H r δ γ hr0.le hr1 hδ0 hδ1 hγ0.le hγ1).survivabilityScore <
      (homogeneousChakrabartiSIS G r δ γ hr0.le hr1 hδ0 hδ1 hγ0.le hγ1).survivabilityScore := by
  classical
  exact hH.survivabilityScore_homogeneous_lt_of_four_lt
    (four_lt_adjSpectralRadius_of_second_moment hmom) r δ γ hr0 hr1 hδ0 hδ1 hγ0 hγ1

/-- Transforming any finite graph `G` containing a hub vertex of degree `> 16` into any finite
`IsLattice4Graph H` strictly reduces the homogeneous SIS survivability score (`0 < r`, `0 < γ`). -/
theorem IsLattice4Graph.survivabilityScore_homogeneous_lt_of_hub_degree
    {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    (hH : IsLattice4Graph H) (hhub : ∃ u : V, 16 < G.degree u)
    (r δ γ : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (homogeneousChakrabartiSIS H r δ γ hr0.le hr1 hδ0 hδ1 hγ0.le hγ1).survivabilityScore <
      (homogeneousChakrabartiSIS G r δ γ hr0.le hr1 hδ0 hδ1 hγ0.le hγ1).survivabilityScore := by
  have : Nonempty V := let ⟨u, _⟩ := hhub; ⟨u⟩
  exact hH.survivabilityScore_homogeneous_lt_of_four_lt
    (four_lt_adjSpectralRadius_of_hub_degree hhub) r δ γ hr0 hr1 hδ0 hδ1 hγ0 hγ1

/-- Transforming any nonempty finite graph `G` with average degree `> 4` into any finite
`IsLattice4Graph H` strictly reduces the homogeneous SIS survivability score (`0 < r`, `0 < γ`). -/
theorem IsLattice4Graph.survivabilityScore_homogeneous_lt_of_avgDegree
    {V W : Type*} [Fintype V] [Nonempty V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    (hH : IsLattice4Graph H)
    (havg : 4 < (∑ v : V, (G.degree v : ℝ)) / (Fintype.card V : ℝ))
    (r δ γ : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    (homogeneousChakrabartiSIS H r δ γ hr0.le hr1 hδ0 hδ1 hγ0.le hγ1).survivabilityScore <
      (homogeneousChakrabartiSIS G r δ γ hr0.le hr1 hδ0 hδ1 hγ0.le hγ1).survivabilityScore :=
  hH.survivabilityScore_homogeneous_lt_of_four_lt
    (four_lt_adjSpectralRadius_of_avgDegree havg) r δ γ hr0 hr1 hδ0 hδ1 hγ0 hγ1

/-- **Supercritical-to-subcritical Lattice-4 isolation fast extinction**: when the epidemic
parameters satisfy `4 < δ * (γ + δ) / (r * γ) ≤ G.adjSpectralRadius` and `δ ≤ (1 - r) ^ 4`, the
homogeneous Chakrabarti SIS model on `G` has `1 ≤ survivabilityScore` (failing the fast-extinction
threshold), whereas on every finite `IsLattice4Graph H` it satisfies `IsMarkovStep`, has
`survivabilityScore < 1`, and achieves global exponential fast extinction from every initial
probability state. -/
theorem lattice4_isolation_fast_extinction
    {V W : Type*} [Fintype V] [Nonempty V] [Fintype W]
    (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W)
    (hH : IsLattice4Graph H)
    (r δ γ : ℝ) (hr0 : 0 < r) (hr1 : r ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (hstay4 : δ ≤ (1 - r) ^ 4)
    (hthr4 : 4 < δ * (γ + δ) / (r * γ))
    (hG_sup : δ * (γ + δ) / (r * γ) ≤ G.adjSpectralRadius) :
    let MG := homogeneousChakrabartiSIS G r δ γ hr0.le hr1 hδ0 hδ1 hγ0.le hγ1
    let MH := homogeneousChakrabartiSIS H r δ γ hr0.le hr1 hδ0 hδ1 hγ0.le hγ1
    1 ≤ MG.survivabilityScore ∧
      MH.IsMarkovStep ∧
      MH.survivabilityScore < 1 ∧
      ∀ x₀ : SISNodeState W, x₀.IsProb →
        ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℕ,
          0 ≤ MH.expectedCarriers x₀ t ∧ MH.expectedCarriers x₀ t ≤ C * ρ ^ t := by
  classical
  dsimp only
  set MG := homogeneousChakrabartiSIS G r δ γ hr0.le hr1 hδ0 hδ1 hγ0.le hγ1
  set MH := homogeneousChakrabartiSIS H r δ γ hr0.le hr1 hδ0 hδ1 hγ0.le hγ1
  have hH_pair : H.Connected ∧ ∀ w : W, (H.neighborSet w).ncard = 4 :=
    isLattice4Graph_def H ▸ hH
  have : Nonempty W := hH_pair.1.nonempty
  have hrγ_pos : 0 < r * γ := mul_pos hr0 hγ0
  have hδγ_pos : 0 < δ * (γ + δ) := mul_pos hδ0 (add_pos hγ0 hδ0)
  have hMG_ge : 1 ≤ MG.survivabilityScore := by
    by_contra hlt
    push Not at hlt
    have hlt_thr :=
      (survivabilityScore_homogeneous_lt_one_iff G r δ γ hr0.le hr1 hδ0 hδ1 hγ0.le hγ1).mp hlt
    have hmul : δ * (γ + δ) ≤ G.adjSpectralRadius * (r * γ) :=
      (div_le_iff₀ hrγ_pos).mp hG_sup
    have hge_one : 1 ≤ (r * γ / (δ * (γ + δ))) * G.adjSpectralRadius := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδγ_pos]
      linarith
    linarith
  have hMH_markov : MH.IsMarkovStep := by
    rw [isMarkovStep_homogeneousChakrabartiSIS_iff]
    intro w
    rw [hH_pair.2 w]
    exact hstay4
  have hMH_lt : MH.survivabilityScore < 1 := by
    rw [survivabilityScore_homogeneous_lt_one_iff, hH.adjSpectralRadius_eq_four]
    have hmul : 4 * (r * γ) < δ * (γ + δ) := (lt_div_iff₀ hrγ_pos).mp hthr4
    rw [div_mul_eq_mul_div, div_lt_one hδγ_pos]
    linarith
  exact ⟨hMG_ge, hMH_markov, hMH_lt,
    fun x₀ hx₀ ↦ MH.fast_extinction_of_survivabilityScore_lt_one hMH_markov hMH_lt hx₀⟩

end PowerLawAndLattice4

/-! ### 4. Concrete 9-Node Intended-Domain Theorems on `ZMod 3 × ZMod 3` -/

section Torus9Synthesis

/-- Homogeneous Chakrabarti SIS model on the 9-vertex Lattice-4 network `torusLattice4 3 3` with
`r = 1 / 10`, `δ = 1 / 2`, and `γ = 1 / 2`. -/
noncomputable def torus3HomogeneousCounterexample : ChakrabartiSIS (ZMod 3 × ZMod 3) :=
  homogeneousChakrabartiSIS (torusLattice4 3 3) (1 / 10) (1 / 2) (1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Definitional unfolding of `torus3HomogeneousCounterexample`. -/
theorem torus3HomogeneousCounterexample_def :
    torus3HomogeneousCounterexample =
      homogeneousChakrabartiSIS (torusLattice4 3 3) (1 / 10) (1 / 2) (1 / 2)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) := rfl

/-- `torus3HomogeneousCounterexample` satisfies `ChakrabartiSIS.IsMarkovStep`
(`1 / 2 ≤ (9 / 10) ^ 4 = 6561 / 10000`). -/
theorem isMarkovStep_torus3HomogeneousCounterexample :
    torus3HomogeneousCounterexample.IsMarkovStep := by
  rw [torus3HomogeneousCounterexample_def, isMarkovStep_homogeneousChakrabartiSIS_iff]
  intro v
  rw [(torusLattice4 3 3).ncard_neighborSet v,
    isRegularOfDegree_torusLattice4 (by decide) (by decide) v]
  norm_num

/-- On `torusLattice4 3 3` with `r = 1 / 10`, `δ = 1 / 2`, and `γ = 1 / 2`, the exact spectral
survivability score is `7 / 10`. -/
theorem survivabilityScore_torus3HomogeneousCounterexample :
    torus3HomogeneousCounterexample.survivabilityScore = 7 / 10 := by
  rw [torus3HomogeneousCounterexample_def, survivabilityScore_homogeneousChakrabartiSIS,
    adjSpectralRadius_torusLattice4 (by decide) (by decide)]
  norm_num

/-- **Intended-domain Lattice-4 counterexample on `torusLattice4 3 3`**: on the 9-node connected
4-regular torus (`IsLattice4Graph`, `adjSpectralRadius = 4`) with `r = 1 / 10`, `δ = 1 / 2`, and
`γ = 1 / 2`, `IsMarkovStep` holds, `survivabilityScore = 7 / 10 < 1`, and global exponential fast
extinction holds for every initial probability state, whereas the `r`-omitted expression
`(γ / (δ * (γ + δ))) * (torusLattice4 3 3).adjSpectralRadius` evaluates to `4` and fails `< 1`. -/
theorem torusLattice4_homogeneous_omitted_r_counterexample :
    IsLattice4Graph (torusLattice4 3 3) ∧
      torus3HomogeneousCounterexample.IsMarkovStep ∧
      torus3HomogeneousCounterexample.survivabilityScore = 7 / 10 ∧
      torus3HomogeneousCounterexample.survivabilityScore < 1 ∧
      (∀ x₀ : SISNodeState (ZMod 3 × ZMod 3), x₀.IsProb →
        ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℕ,
          0 ≤ torus3HomogeneousCounterexample.expectedCarriers x₀ t ∧
            torus3HomogeneousCounterexample.expectedCarriers x₀ t ≤ C * ρ ^ t) ∧
      ((1 / 2 : ℝ) / ((1 / 2) * (1 / 2 + 1 / 2))) *
          (torusLattice4 3 3).adjSpectralRadius = 4 ∧
      ¬ (((1 / 2 : ℝ) / ((1 / 2) * (1 / 2 + 1 / 2))) *
          (torusLattice4 3 3).adjSpectralRadius < 1) := by
  have hlat : IsLattice4Graph (torusLattice4 3 3) :=
    isLattice4Graph_torusLattice4 (by decide) (by decide)
  have hM := isMarkovStep_torus3HomogeneousCounterexample
  have hs := survivabilityScore_torus3HomogeneousCounterexample
  have hs_lt : torus3HomogeneousCounterexample.survivabilityScore < 1 := by rw [hs]; norm_num
  have homit : ((1 / 2 : ℝ) / ((1 / 2) * (1 / 2 + 1 / 2))) *
      (torusLattice4 3 3).adjSpectralRadius = 4 := by
    rw [adjSpectralRadius_torusLattice4 (by decide) (by decide)]
    norm_num
  refine ⟨hlat, hM, hs, hs_lt, fun x₀ hx₀ ↦
      torus3HomogeneousCounterexample.fast_extinction_of_survivabilityScore_lt_one hM hs_lt hx₀,
    homit, by rw [homit]; norm_num⟩

/-- Supercritical homogeneous Chakrabarti SIS model on the 9-vertex complete graph
`⊤ : SimpleGraph (ZMod 3 × ZMod 3)` (`K_9`, degree `8`) with `r = 1 / 10`, `δ = 2 / 5`, and
`γ = 3 / 5`. -/
noncomputable def k9IsolationModel : ChakrabartiSIS (ZMod 3 × ZMod 3) :=
  homogeneousChakrabartiSIS (⊤ : SimpleGraph (ZMod 3 × ZMod 3)) (1 / 10) (2 / 5) (3 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Definitional unfolding of `k9IsolationModel`. -/
theorem k9IsolationModel_def :
    k9IsolationModel =
      homogeneousChakrabartiSIS (⊤ : SimpleGraph (ZMod 3 × ZMod 3)) (1 / 10) (2 / 5) (3 / 5)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) := rfl

/-- Subcritical Lattice-4 isolated homogeneous Chakrabarti SIS model on `torusLattice4 3 3` with
identical node parameters `r = 1 / 10`, `δ = 2 / 5`, and `γ = 3 / 5`. -/
noncomputable def torus3IsolationModel : ChakrabartiSIS (ZMod 3 × ZMod 3) :=
  homogeneousChakrabartiSIS (torusLattice4 3 3) (1 / 10) (2 / 5) (3 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Definitional unfolding of `torus3IsolationModel`. -/
theorem torus3IsolationModel_def :
    torus3IsolationModel =
      homogeneousChakrabartiSIS (torusLattice4 3 3) (1 / 10) (2 / 5) (3 / 5)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) := rfl

/-- Strict spanning-subgraph relation `torusLattice4 3 3 < ⊤` on `ZMod 3 × ZMod 3`, removing the
diagonal non-grid links such as `(0, 0) ~ (1, 1)`. -/
theorem torusLattice4_three_lt_top :
    torusLattice4 3 3 < (⊤ : SimpleGraph (ZMod 3 × ZMod 3)) := by
  refine lt_of_le_of_ne le_top fun heq ↦ ?_
  have htop : (⊤ : SimpleGraph (ZMod 3 × ZMod 3)).Adj (0, 0) (1, 1) := by decide
  rw [← heq] at htop
  exact absurd htop (by decide)

/-- `k9IsolationModel` satisfies `ChakrabartiSIS.IsMarkovStep` on `K_9` since every vertex has
degree `8` and `2 / 5 ≤ (9 / 10) ^ 8`. -/
theorem isMarkovStep_k9IsolationModel : k9IsolationModel.IsMarkovStep := by
  rw [k9IsolationModel_def, isMarkovStep_homogeneousChakrabartiSIS_iff]
  intro v
  rw [(⊤ : SimpleGraph (ZMod 3 × ZMod 3)).ncard_neighborSet v]
  have hdeg : (⊤ : SimpleGraph (ZMod 3 × ZMod 3)).degree v = 8 := by
    rw [((⊤ : SimpleGraph (ZMod 3 × ZMod 3)).degree_eq_card_sub_one v).mpr
      fun _ h ↦ (SimpleGraph.top_adj v _).mpr h]
    decide
  rw [hdeg]
  norm_num

/-- `torus3IsolationModel` inherits `ChakrabartiSIS.IsMarkovStep` from `k9IsolationModel` by
edge-removal monotonicity (`torusLattice4 3 3 ≤ ⊤`). -/
theorem isMarkovStep_torus3IsolationModel : torus3IsolationModel.IsMarkovStep := by
  rw [torus3IsolationModel_def]
  exact isMarkovStep_homogeneous_of_le le_top (1 / 10) (2 / 5) (3 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    isMarkovStep_k9IsolationModel

/-- On `K_9` (`ZMod 3 × ZMod 3`) with `r = 1 / 10`, `δ = 2 / 5`, and `γ = 3 / 5`, the survivability
score is strictly supercritical: `k9IsolationModel.survivabilityScore = 27 / 25 > 1`. -/
theorem survivabilityScore_k9IsolationModel :
    k9IsolationModel.survivabilityScore = 27 / 25 := by
  rw [k9IsolationModel_def, survivabilityScore_homogeneousChakrabartiSIS,
    SimpleGraph.adjSpectralRadius_top]
  have hcard : Fintype.card (ZMod 3 × ZMod 3) = 9 := by decide
  rw [hcard]
  norm_num

/-- Isolating `K_9` down to `torusLattice4 3 3` reduces the survivability score to
`torus3IsolationModel.survivabilityScore = 21 / 25 < 1`. -/
theorem survivabilityScore_torus3IsolationModel :
    torus3IsolationModel.survivabilityScore = 21 / 25 := by
  rw [torus3IsolationModel_def, survivabilityScore_homogeneousChakrabartiSIS,
    adjSpectralRadius_torusLattice4 (by decide) (by decide)]
  norm_num

/-- **Concrete 9-node `K_9 → torusLattice4 3 3` link-removal fast-extinction synthesis**: on
`ZMod 3 × ZMod 3` with `r = 1 / 10`, `δ = 2 / 5`, and `γ = 3 / 5`, both the dense network `⊤`
(`K_9`) and its Lattice-4 spanning subgraph `torusLattice4 3 3` satisfy `IsMarkovStep`; on `⊤` the
epidemic threshold is strictly supercritical (`survivabilityScore = 27 / 25 > 1`), whereas removing
non-lattice edges to form `torusLattice4 3 3` drives `survivabilityScore` down to `21 / 25 < 1` and
achieves global exponential fast extinction from every initial probability state. -/
theorem k9_to_torusLattice4_sis_isolation_extinction :
    torusLattice4 3 3 ≤ (⊤ : SimpleGraph (ZMod 3 × ZMod 3)) ∧
      IsLattice4Graph (torusLattice4 3 3) ∧
      k9IsolationModel.IsMarkovStep ∧
      torus3IsolationModel.IsMarkovStep ∧
      k9IsolationModel.survivabilityScore = 27 / 25 ∧
      1 < k9IsolationModel.survivabilityScore ∧
      torus3IsolationModel.survivabilityScore = 21 / 25 ∧
      torus3IsolationModel.survivabilityScore < 1 ∧
      ∀ x₀ : SISNodeState (ZMod 3 × ZMod 3), x₀.IsProb →
        ∃ C > 0, ∃ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ t : ℕ,
          0 ≤ torus3IsolationModel.expectedCarriers x₀ t ∧
            torus3IsolationModel.expectedCarriers x₀ t ≤ C * ρ ^ t := by
  have hM_k9 := isMarkovStep_k9IsolationModel
  have hM_t3 := isMarkovStep_torus3IsolationModel
  have hs_k9 := survivabilityScore_k9IsolationModel
  have hs_t3 := survivabilityScore_torus3IsolationModel
  have hs_t3_lt : torus3IsolationModel.survivabilityScore < 1 := by rw [hs_t3]; norm_num
  exact ⟨le_top, isLattice4Graph_torusLattice4 (by decide) (by decide), hM_k9, hM_t3,
    hs_k9, by rw [hs_k9]; norm_num, hs_t3, hs_t3_lt,
    fun x₀ hx₀ ↦ torus3IsolationModel.fast_extinction_of_survivabilityScore_lt_one hM_t3 hs_t3_lt
      hx₀⟩

/-- Explicit snake ordering of the 9 vertices of `ZMod 3 × ZMod 3` tracing a closed lattice cycle
inside `torusLattice4 3 3`. -/
def torus3SnakeFun : Fin 9 → ZMod 3 × ZMod 3 :=
  ![(0, 0), (0, 1), (0, 2), (1, 2), (1, 1), (2, 1), (2, 2), (2, 0), (1, 0)]

/-- Definitional unfolding of `torus3SnakeFun`. -/
theorem torus3SnakeFun_def :
    torus3SnakeFun =
      ![(0, 0), (0, 1), (0, 2), (1, 2), (1, 1), (2, 1), (2, 2), (2, 0), (1, 0)] := rfl

/-- Bijection `Fin 9 ≃ ZMod 3 × ZMod 3` induced by `torus3SnakeFun`. -/
noncomputable def torus3SnakeEquiv : Fin 9 ≃ ZMod 3 × ZMod 3 :=
  Equiv.ofBijective torus3SnakeFun
    ((Fintype.bijective_iff_injective_and_card torus3SnakeFun).mpr ⟨by decide, by decide⟩)

/-- Definitional unfolding of `torus3SnakeEquiv`. -/
theorem torus3SnakeEquiv_def :
    torus3SnakeEquiv =
      Equiv.ofBijective torus3SnakeFun
        ((Fintype.bijective_iff_injective_and_card torus3SnakeFun).mpr
          ⟨by decide, by decide⟩) := rfl

private lemma torus3SnakeFun_cycle_adj {i j : Fin 9}
    (hadj : (SimpleGraph.cycleGraph 9).Adj i j) :
    (torusLattice4 3 3).Adj (torus3SnakeFun i) (torus3SnakeFun j) := by
  revert i j
  decide

private lemma torus3SnakeFun_path_adj {i j : Fin 9}
    (hadj : (SimpleGraph.pathGraph 9).Adj i j) :
    (SimpleGraph.cycleGraph 9).Adj i j := by
  revert i j
  decide

/-- Explicit 9-vertex Hamiltonian-cycle spanning subgraph inside `torusLattice4 3 3` on
`ZMod 3 × ZMod 3`. -/
noncomputable def torus3HamiltonianCycle : SimpleGraph (ZMod 3 × ZMod 3) :=
  (SimpleGraph.cycleGraph 9).comap torus3SnakeEquiv.symm

/-- Definitional unfolding of `torus3HamiltonianCycle`. -/
theorem torus3HamiltonianCycle_def :
    torus3HamiltonianCycle = (SimpleGraph.cycleGraph 9).comap torus3SnakeEquiv.symm := rfl

/-- Explicit 9-vertex Hamiltonian-path spanning subgraph inside `torus3HamiltonianCycle` (and
`torusLattice4 3 3`) on `ZMod 3 × ZMod 3`. -/
noncomputable def torus3HamiltonianPath : SimpleGraph (ZMod 3 × ZMod 3) :=
  (SimpleGraph.pathGraph 9).comap torus3SnakeEquiv.symm

/-- Definitional unfolding of `torus3HamiltonianPath`. -/
theorem torus3HamiltonianPath_def :
    torus3HamiltonianPath = (SimpleGraph.pathGraph 9).comap torus3SnakeEquiv.symm := rfl

/-- `torus3HamiltonianCycle` is a genuine spanning Hamiltonian-cycle subgraph of
`torusLattice4 3 3` (and hence also of `⊤`). -/
theorem isHamiltonianCycleSubgraph_torus3HamiltonianCycle :
    IsHamiltonianCycleSubgraph (torusLattice4 3 3) torus3HamiltonianCycle := by
  have hcard : Fintype.card (ZMod 3 × ZMod 3) = 9 := by decide
  refine ⟨fun u v huv ↦ ?_, ?_⟩
  · have h := torus3SnakeFun_cycle_adj huv
    have hu : torus3SnakeFun (torus3SnakeEquiv.symm u) = u := torus3SnakeEquiv.apply_symm_apply u
    have hv : torus3SnakeFun (torus3SnakeEquiv.symm v) = v := torus3SnakeEquiv.apply_symm_apply v
    rwa [hu, hv] at h
  · have hiso9 : torus3HamiltonianCycle ≃g SimpleGraph.cycleGraph 9 :=
      { toEquiv := torus3SnakeEquiv.symm, map_rel_iff' := Iff.rfl }
    refine ⟨hiso9.trans ?_⟩
    rw [hcard]

/-- `torus3HamiltonianPath` is a genuine spanning Hamiltonian-path subgraph of
`torus3HamiltonianCycle` (and hence also of `torusLattice4 3 3` and `⊤`). -/
theorem isHamiltonianPathSubgraph_torus3HamiltonianPath :
    IsHamiltonianPathSubgraph (torusLattice4 3 3) torus3HamiltonianPath := by
  have hcard : Fintype.card (ZMod 3 × ZMod 3) = 9 := by decide
  have hle_cyc : torus3HamiltonianPath ≤ torus3HamiltonianCycle :=
    fun _ _ huv ↦ torus3SnakeFun_path_adj huv
  refine ⟨hle_cyc.trans isHamiltonianCycleSubgraph_torus3HamiltonianCycle.1, ?_⟩
  have hiso9 : torus3HamiltonianPath ≃g SimpleGraph.pathGraph 9 :=
    { toEquiv := torus3SnakeEquiv.symm, map_rel_iff' := Iff.rfl }
  refine ⟨hiso9.trans ?_⟩
  rw [hcard]

/-- Complete 9-node topological isolation hierarchy on `ZMod 3 × ZMod 3` comparing Hamiltonian-path
isolation, Hamiltonian-cycle isolation (`s = 18 / 25`), Lattice-4 isolation (`s = 21 / 25 < 1`), and
the unisolated complete network `K_9` (`s = 27 / 25 > 1`): Lattice-4 isolation is strictly above
the Hamiltonian spectral minimum yet already suffices to cross the epidemic threshold `< 1`. -/
theorem torus3_hamiltonian_to_lattice4_hierarchy :
    IsHamiltonianPathSubgraph (torusLattice4 3 3) torus3HamiltonianPath ∧
      IsHamiltonianCycleSubgraph (torusLattice4 3 3) torus3HamiltonianCycle ∧
      (homogeneousChakrabartiSIS torus3HamiltonianPath (1 / 10) (2 / 5) (3 / 5)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)).survivabilityScore <
        (homogeneousChakrabartiSIS torus3HamiltonianCycle (1 / 10) (2 / 5) (3 / 5)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)).survivabilityScore ∧
      (homogeneousChakrabartiSIS torus3HamiltonianCycle (1 / 10) (2 / 5) (3 / 5)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)).survivabilityScore = 18 / 25 ∧
      (homogeneousChakrabartiSIS torus3HamiltonianCycle (1 / 10) (2 / 5) (3 / 5)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)).survivabilityScore < torus3IsolationModel.survivabilityScore ∧
      torus3IsolationModel.survivabilityScore = 21 / 25 ∧
      k9IsolationModel.survivabilityScore = 27 / 25 := by
  classical
  have hcard3 : 3 ≤ Fintype.card (ZMod 3 × ZMod 3) := by decide
  have hcard1 : 1 ≤ Fintype.card (ZMod 3 × ZMod 3) := by decide
  have hpath := isHamiltonianPathSubgraph_torus3HamiltonianPath
  have hcyc := isHamiltonianCycleSubgraph_torus3HamiltonianCycle
  have hs_cyc :
      (homogeneousChakrabartiSIS torus3HamiltonianCycle (1 / 10) (2 / 5) (3 / 5)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)).survivabilityScore = 18 / 25 := by
    rw [hcyc.survivabilityScore_homogeneous_eq hcard3]
    norm_num
  have hs_path_lt_cyc :
      (homogeneousChakrabartiSIS torus3HamiltonianPath (1 / 10) (2 / 5) (3 / 5)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)).survivabilityScore <
        (homogeneousChakrabartiSIS torus3HamiltonianCycle (1 / 10) (2 / 5) (3 / 5)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)).survivabilityScore := by
    rw [survivabilityScore_homogeneousChakrabartiSIS, hs_cyc]
    have hlt2 : torus3HamiltonianPath.adjSpectralRadius < 2 := hpath.adjSpectralRadius_lt_two hcard1
    linarith
  have hs_t3 := survivabilityScore_torus3IsolationModel
  have hs_k9 := survivabilityScore_k9IsolationModel
  exact ⟨hpath, hcyc, hs_path_lt_cyc, hs_cyc, by rw [hs_cyc, hs_t3]; norm_num, hs_t3, hs_k9⟩

end Torus9Synthesis

end Papers.arxiv_2101_00526
