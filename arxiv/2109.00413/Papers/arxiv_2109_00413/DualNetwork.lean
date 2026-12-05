module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gemma Rosell-Tarragó, Albert Díaz-Guilera,
   "Quasi-symmetries in complex networks: a dynamical model approach", arXiv:2109.00413 (v1),
   https://arxiv.org/abs/2109.00413, DOI: https://doi.org/10.1093/comnet/cnab025. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_00413.KuramotoPhases
public import PaperLib.InformationTheory.Entropy.HeatFlow
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.InnerProductSpace.Laplacian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Dual Network, Centrality Measures, and Gaussian KDE Heat Equation

Formalizes Sections 3.2, 4, 4.1, and Appendix D (`ap:KDE`) of Rosell-Tarragó & Díaz-Guilera
(arXiv:2109.00413v1):
- Min-max `[0, π]` phase rescaling (`scaledPhase`, `canonicalScaledPhase`), affine and
  reference-node invariance (`canonicalScaledPhase_eq_scaledPhase_reducedPhase`), orbit invariance.
- Pairwise phase differences `phaseDiff` (Eq. `eq:phaseDifference`), metric-like bounds, and
  reference-node / orbit invariance.
- Weighted dual network `dualWeight` / `canonicalDualWeight` (Eq. `eq:weightsDual`) and binarized
  dual network `binarizedDualGraph` (Eq. `eq:binnaryDual`), threshold monotonicity, extremal
  thresholds (`⊤` / `⊥`), exact `1`-threshold equivalence, and same-orbit adjacency.
- Dual degree and eigenvector centrality (`dualDegreeCentrality`, `dualAdjMatrix`,
  `IsDualEigenvectorCentrality`, Section 4.1 / Table 1).
- Kernel density estimator `kde`, Gaussian KDE `gaussianKDE` (Appendix D, Eq. `KDE`), empirical
  heat-flow density `gaussianKDEFlow`, exact equivalence at `t = h ^ 2`, 1D heat equation
  `∂ₜ f̂ = (1 / 2) ∂ₓₓ f̂` (Eq. `eq:diffusionPDE`), `InformationTheory.IsHeatEquationSolution`
  bridge, and explicit counterexample to the printed `t = √h` relation.

## Source correspondence

- `subsec:characterization` (`eq:phaseDifference`): `scaledPhase`, `canonicalScaledPhase`,
  `phaseDiff`, and bounds/invariance theorems.
- `sec:dualNetwork` (`eq:weightsDual`, `eq:binnaryDual`): `dualWeight`, `canonicalDualWeight`,
  `binarizedDualGraph`, and structural theorems.
- `subsec:centrality` (Table 1): `dualDegreeCentrality`, `dualAdjMatrix`,
  `IsDualEigenvectorCentrality`.
- `ap:KDE` (`KDE`, `eq:diffusionPDE` / Eq. 27): `kde`, `gaussianKDE`, `gaussianKDEFlow`,
  `hasDerivAt_gaussianKDEFlow`, `isHeatEquationSolution_gaussianKDEFlow_two_mul`, and
  `gaussianKDE_ne_gaussianKDEFlow_sqrt_counterexample`.

## Formalization Notes

- In Appendix D (`ap:KDE`, Eq. `eq:diffusionPDE` / Eq. 27), the diffusion time parameter in
  `∂ₜ f̂ = (1 / 2) ∂ₓₓ f̂` is stated as `t = √h`, whereas a Gaussian kernel of bandwidth `h > 0`
  has variance `h ^ 2` and corresponds to diffusion time `t = h ^ 2` (`h = √t`). The theorem
  `gaussianKDE_eq_gaussianKDEFlow_sq` proves the exact identity at `t = h ^ 2`, and
  `gaussianKDE_ne_gaussianKDEFlow_sqrt_counterexample` refutes `t = √h` at `h = 4`, `n = 1`,
  `X = ![0]`, `x = 0`.
-/

public section

namespace Papers.arxiv_2109_00413

open Finset Matrix MeasureTheory Real

section ScaledPhases

private lemma inf'_add_const {V : Type*} [Fintype V] [Nonempty V] (φ : V → ℝ) (c : ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (fun v ↦ φ v + c) =
      Finset.univ.inf' Finset.univ_nonempty φ + c := by
  apply le_antisymm
  · obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty φ
    exact (Finset.inf'_le (fun v ↦ φ v + c) (Finset.mem_univ u)).trans_eq (by rw [hu])
  · exact Finset.le_inf' _ _ fun v _ ↦ add_le_add_left (Finset.inf'_le _ (Finset.mem_univ v)) c

private lemma sup'_add_const {V : Type*} [Fintype V] [Nonempty V] (φ : V → ℝ) (c : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun v ↦ φ v + c) =
      Finset.univ.sup' Finset.univ_nonempty φ + c := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun v _ ↦ add_le_add_left (Finset.le_sup' _ (Finset.mem_univ v)) c
  · obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty φ
    exact (le_of_eq (by rw [hu])).trans (Finset.le_sup' (fun v ↦ φ v + c) (Finset.mem_univ u))

private lemma inf'_const_mul {V : Type*} [Fintype V] [Nonempty V] {α : ℝ} (hα : 0 ≤ α)
    (φ : V → ℝ) :
    Finset.univ.inf' Finset.univ_nonempty (fun v ↦ α * φ v) =
      α * Finset.univ.inf' Finset.univ_nonempty φ := by
  apply le_antisymm
  · obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty φ
    exact (Finset.inf'_le (fun v ↦ α * φ v) (Finset.mem_univ u)).trans_eq (by rw [hu])
  · exact Finset.le_inf' _ _ fun v _ ↦
      mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ v)) hα

private lemma sup'_const_mul {V : Type*} [Fintype V] [Nonempty V] {α : ℝ} (hα : 0 ≤ α)
    (φ : V → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun v ↦ α * φ v) =
      α * Finset.univ.sup' Finset.univ_nonempty φ := by
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun v _ ↦
      mul_le_mul_of_nonneg_left (Finset.le_sup' _ (Finset.mem_univ v)) hα
  · obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty φ
    exact (le_of_eq (by rw [hu])).trans (Finset.le_sup' (fun v ↦ α * φ v) (Finset.mem_univ u))

/-- Min-max rescaling of a phase vector `φ : V → ℝ` into `[0, π]` (evaluates to `0` if `φ` is
constant). -/
noncomputable def scaledPhase {V : Type*} [Fintype V] [Nonempty V] (φ : V → ℝ) (i : V) : ℝ :=
  Real.pi * (φ i - Finset.univ.inf' Finset.univ_nonempty φ) /
    (Finset.univ.sup' Finset.univ_nonempty φ - Finset.univ.inf' Finset.univ_nonempty φ)

theorem scaledPhase_def {V : Type*} [Fintype V] [Nonempty V] (φ : V → ℝ) :
    scaledPhase φ = fun i ↦
      Real.pi * (φ i - Finset.univ.inf' Finset.univ_nonempty φ) /
        (Finset.univ.sup' Finset.univ_nonempty φ - Finset.univ.inf' Finset.univ_nonempty φ) := by
  rfl

@[simp]
theorem scaledPhase_apply {V : Type*} [Fintype V] [Nonempty V] (φ : V → ℝ) (i : V) :
    scaledPhase φ i =
      Real.pi * (φ i - Finset.univ.inf' Finset.univ_nonempty φ) /
        (Finset.univ.sup' Finset.univ_nonempty φ - Finset.univ.inf' Finset.univ_nonempty φ) := by
  rfl

/-- Canonical `[0, π]`-scaled steady-state phases of `G` at `α = 1` relative to reference node `r`.
-/
noncomputable def canonicalScaledPhase {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) : V → ℝ :=
  scaledPhase (reducedPhase G 1 r)

theorem canonicalScaledPhase_def {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r : V) :
    canonicalScaledPhase G r = scaledPhase (reducedPhase G 1 r) := by rfl

theorem canonicalScaledPhase_apply {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r i : V) :
    canonicalScaledPhase G r i = scaledPhase (reducedPhase G 1 r) i := by rfl

/-- Every rescaled phase `scaledPhase φ i` lies in `[0, π]`. -/
theorem scaledPhase_mem_Icc {V : Type*} [Fintype V] [Nonempty V] (φ : V → ℝ) (i : V) :
    scaledPhase φ i ∈ Set.Icc 0 Real.pi := by
  rw [scaledPhase_apply]
  set m := Finset.univ.inf' Finset.univ_nonempty φ
  set M := Finset.univ.sup' Finset.univ_nonempty φ
  have hmi : m ≤ φ i := Finset.inf'_le φ (Finset.mem_univ i)
  have hiM : φ i ≤ M := Finset.le_sup' φ (Finset.mem_univ i)
  rcases (sub_nonneg.mpr (hmi.trans hiM)).eq_or_lt with h0 | hpos
  · rw [← h0, div_zero]
    exact ⟨le_rfl, Real.pi_pos.le⟩
  · refine ⟨div_nonneg (mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hmi)) hpos.le, ?_⟩
    rw [div_le_iff₀ hpos]
    nlinarith [Real.pi_pos]

/-- Every canonical scaled phase lies in `[0, π]`. -/
theorem canonicalScaledPhase_mem_Icc {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r i : V) :
    canonicalScaledPhase G r i ∈ Set.Icc 0 Real.pi :=
  scaledPhase_mem_Icc (reducedPhase G 1 r) i

/-- If `φ` is constant across all vertices, then `scaledPhase φ i = 0`. -/
theorem scaledPhase_eq_zero_of_const {V : Type*} [Fintype V] [Nonempty V] {φ : V → ℝ}
    (hconst : ∀ i j : V, φ i = φ j) (i : V) :
    scaledPhase φ i = 0 := by
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty φ
  rw [scaledPhase_apply, hu, hconst i u, sub_self, mul_zero, zero_div]

/-- If `φ` takes at least two distinct values, `scaledPhase φ` attains both `0` and `π`. -/
theorem scaledPhase_exists_zero_and_pi {V : Type*} [Fintype V] [Nonempty V] {φ : V → ℝ}
    (hnc : ∃ u v : V, φ u ≠ φ v) :
    (∃ u : V, scaledPhase φ u = 0) ∧ (∃ v : V, scaledPhase φ v = Real.pi) := by
  set m := Finset.univ.inf' Finset.univ_nonempty φ
  set M := Finset.univ.sup' Finset.univ_nonempty φ
  obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty φ
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty φ
  have hu' : m = φ u := hu
  have hv' : M = φ v := hv
  have hmM_le : m ≤ M :=
    (Finset.inf'_le φ (Finset.mem_univ u)).trans (Finset.le_sup' φ (Finset.mem_univ u))
  have hmM_lt : m < M := by
    refine lt_of_le_of_ne hmM_le fun heq ↦ ?_
    obtain ⟨a, b, hab⟩ := hnc
    have ha := le_antisymm ((Finset.le_sup' φ (Finset.mem_univ a)).trans_eq heq.symm)
      (Finset.inf'_le φ (Finset.mem_univ a))
    have hb := le_antisymm ((Finset.le_sup' φ (Finset.mem_univ b)).trans_eq heq.symm)
      (Finset.inf'_le φ (Finset.mem_univ b))
    exact hab (ha.trans hb.symm)
  refine ⟨⟨u, by rw [scaledPhase_apply, hu, sub_self, mul_zero, zero_div]⟩, ⟨v, ?_⟩⟩
  rw [scaledPhase_apply, hv, ← hv]
  exact mul_div_cancel_right₀ Real.pi (sub_pos.mpr hmM_lt).ne'

/-- Min-max rescaling is invariant under adding a uniform constant shift `c`. -/
theorem scaledPhase_add_const {V : Type*} [Fintype V] [Nonempty V] (φ : V → ℝ) (c : ℝ) (i : V) :
    scaledPhase (fun v ↦ φ v + c) i = scaledPhase φ i := by
  rw [scaledPhase_apply, scaledPhase_apply, inf'_add_const, sup'_add_const]
  ring_nf

/-- Min-max rescaling is invariant under positive scaling `α > 0`. -/
theorem scaledPhase_const_mul {V : Type*} [Fintype V] [Nonempty V] {α : ℝ} (hα : 0 < α)
    (φ : V → ℝ) (i : V) :
    scaledPhase (fun v ↦ α * φ v) i = scaledPhase φ i := by
  rw [scaledPhase_apply, scaledPhase_apply, inf'_const_mul hα.le, sup'_const_mul hα.le,
    ← mul_sub, ← mul_sub, mul_left_comm Real.pi α, mul_div_mul_left _ _ hα.ne']

/-- **Sections 2.2 & 3.2**: on a connected graph, `scaledPhase (reducedPhase G α r₁)` for any
`α > 0` and any reference node `r₁` equals `canonicalScaledPhase G r₂` for any `r₂`. -/
theorem canonicalScaledPhase_eq_scaledPhase_reducedPhase {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {α : ℝ}
    (hα : 0 < α) (r₁ r₂ : V) :
    scaledPhase (reducedPhase G α r₁) = canonicalScaledPhase G r₂ := by
  have hshift : reducedPhase G α r₁ =
      fun w ↦ α * (reducedPhase G 1 r₂ w + reducedPhase G 1 r₁ r₂) := by
    ext v
    have hsmul : reducedPhase G α r₁ v = α * reducedPhase G 1 r₁ v := by
      simpa only [mul_one] using reducedPhase_smul G α 1 r₁ v
    have hsub := reducedPhase_sub_invariant hG 1 r₁ r₂ v r₂
    rw [reducedPhase_ref, sub_zero] at hsub
    rw [hsmul, ← hsub]
    ring
  ext v
  rw [hshift, scaledPhase_const_mul hα, scaledPhase_add_const, canonicalScaledPhase_apply]

/-- Canonical scaled phases are constant on `Aut(G)`-orbits. -/
theorem canonicalScaledPhase_eq_of_sameOrbit {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (r : V) {u v : V}
    (horb : SameOrbit G u v) :
    canonicalScaledPhase G r u = canonicalScaledPhase G r v := by
  simp only [canonicalScaledPhase_apply, scaledPhase_apply,
    reducedPhase_eq_of_sameOrbit hG 1 r horb]

end ScaledPhases

section PhaseDifferences

/-- **Equation (`eq:phaseDifference`)**: pairwise phase difference `Δφ_{ij} = |φ_i - φ_j|`. -/
def phaseDiff {V : Type*} (φ : V → ℝ) (i j : V) : ℝ := |φ i - φ j|

theorem phaseDiff_def {V : Type*} (φ : V → ℝ) (i j : V) : phaseDiff φ i j = |φ i - φ j| := by rfl

@[simp]
theorem phaseDiff_apply {V : Type*} (φ : V → ℝ) (i j : V) :
    phaseDiff φ i j = |φ i - φ j| := by rfl

theorem phaseDiff_symm {V : Type*} (φ : V → ℝ) (i j : V) : phaseDiff φ i j = phaseDiff φ j i :=
  abs_sub_comm (φ i) (φ j)

theorem phaseDiff_self {V : Type*} (φ : V → ℝ) (i : V) : phaseDiff φ i i = 0 := by
  simp [phaseDiff_apply]

theorem phaseDiff_nonneg {V : Type*} (φ : V → ℝ) (i j : V) : 0 ≤ phaseDiff φ i j :=
  abs_nonneg _

theorem phaseDiff_triangle {V : Type*} (φ : V → ℝ) (i j k : V) :
    phaseDiff φ i k ≤ phaseDiff φ i j + phaseDiff φ j k :=
  abs_sub_le (φ i) (φ j) (φ k)

/-- If all phases lie in `[0, π]`, every pairwise phase difference is at most `π`. -/
theorem phaseDiff_le_pi {V : Type*} {φ : V → ℝ} (hφ : ∀ v : V, φ v ∈ Set.Icc 0 Real.pi)
    (i j : V) :
    phaseDiff φ i j ≤ Real.pi := by
  rw [phaseDiff_apply, abs_sub_le_iff]
  constructor <;> linarith [(hφ i).1, (hφ i).2, (hφ j).1, (hφ j).2]

/-- Reference-node invariance of `phaseDiff` on `reducedPhase G α r`. -/
theorem phaseDiff_reducedPhase_invariant {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (α : ℝ) (r₁ r₂ i j : V) :
    phaseDiff (reducedPhase G α r₁) i j = phaseDiff (reducedPhase G α r₂) i j := by
  rw [phaseDiff_apply, phaseDiff_apply, reducedPhase_sub_invariant hG α r₁ r₂ i j]

/-- Reference-node invariance of `phaseDiff` on `canonicalScaledPhase G r`. -/
theorem phaseDiff_canonical_ref_invariant {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (r₁ r₂ i j : V) :
    phaseDiff (canonicalScaledPhase G r₁) i j = phaseDiff (canonicalScaledPhase G r₂) i j := by
  rw [canonicalScaledPhase_def, canonicalScaledPhase_eq_scaledPhase_reducedPhase hG one_pos r₁ r₂]

/-- Pairs of nodes in the same `Aut(G)`-orbit have zero canonical phase difference. -/
theorem phaseDiff_canonical_eq_zero_of_sameOrbit {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (r : V) {u v : V}
    (horb : SameOrbit G u v) :
    phaseDiff (canonicalScaledPhase G r) u v = 0 := by
  rw [phaseDiff_apply, canonicalScaledPhase_eq_of_sameOrbit hG r horb, sub_self, abs_zero]

end PhaseDifferences

section WeightedDualNetwork

/-- **Section 4 (`eq:weightsDual`)**: edge weight `w_{ij} = (π - Δφ_{ij}) / π` of the weighted
dual network `ℋ`. -/
noncomputable def dualWeight {V : Type*} (φ : V → ℝ) (i j : V) : ℝ :=
  (Real.pi - phaseDiff φ i j) / Real.pi

theorem dualWeight_def {V : Type*} (φ : V → ℝ) (i j : V) :
    dualWeight φ i j = (Real.pi - phaseDiff φ i j) / Real.pi := by rfl

@[simp]
theorem dualWeight_apply {V : Type*} (φ : V → ℝ) (i j : V) :
    dualWeight φ i j = (Real.pi - phaseDiff φ i j) / Real.pi := by rfl

/-- Canonical dual-network edge weight derived from `canonicalScaledPhase G r`. -/
noncomputable def canonicalDualWeight {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r i j : V) : ℝ :=
  dualWeight (canonicalScaledPhase G r) i j

theorem canonicalDualWeight_def {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r i j : V) :
    canonicalDualWeight G r i j = dualWeight (canonicalScaledPhase G r) i j := by rfl

theorem canonicalDualWeight_apply {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (r i j : V) :
    canonicalDualWeight G r i j = dualWeight (canonicalScaledPhase G r) i j := by rfl

theorem dualWeight_symm {V : Type*} (φ : V → ℝ) (i j : V) :
    dualWeight φ i j = dualWeight φ j i := by
  rw [dualWeight_apply, dualWeight_apply, phaseDiff_symm]

theorem dualWeight_self {V : Type*} (φ : V → ℝ) (i : V) : dualWeight φ i i = 1 := by
  rw [dualWeight_apply, phaseDiff_self, sub_zero, div_self Real.pi_pos.ne']

/-- When all phases lie in `[0, π]`, every dual-network edge weight lies in `[0, 1]`. -/
theorem dualWeight_mem_Icc {V : Type*} {φ : V → ℝ} (hφ : ∀ v : V, φ v ∈ Set.Icc 0 Real.pi)
    (i j : V) :
    dualWeight φ i j ∈ Set.Icc 0 1 := by
  rw [dualWeight_apply]
  have hle := phaseDiff_le_pi hφ i j
  have hnn := phaseDiff_nonneg φ i j
  refine ⟨div_nonneg (sub_nonneg.mpr hle) Real.pi_pos.le, ?_⟩
  rw [div_le_one Real.pi_pos]
  linarith

/-- Dual edge weight `w_{ij}` equals `1` if and only if `φ i = φ j`. -/
theorem dualWeight_eq_one_iff {V : Type*} (φ : V → ℝ) (i j : V) :
    dualWeight φ i j = 1 ↔ φ i = φ j := by
  rw [dualWeight_apply, div_eq_one_iff_eq Real.pi_pos.ne', sub_eq_self, phaseDiff_apply,
    abs_eq_zero, sub_eq_zero]

/-- Dual edge weight `w_{ij}` equals `0` if and only if `phaseDiff φ i j = π`. -/
theorem dualWeight_eq_zero_iff {V : Type*} (φ : V → ℝ) (i j : V) :
    dualWeight φ i j = 0 ↔ phaseDiff φ i j = Real.pi := by
  rw [dualWeight_apply, div_eq_zero_iff, or_iff_left Real.pi_pos.ne', sub_eq_zero, eq_comm]

/-- Reference-node independence of `canonicalDualWeight` on connected graphs. -/
theorem canonicalDualWeight_ref_indep {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (r₁ r₂ i j : V) :
    canonicalDualWeight G r₁ i j = canonicalDualWeight G r₂ i j := by
  rw [canonicalDualWeight_apply, canonicalDualWeight_apply, dualWeight_apply, dualWeight_apply,
    phaseDiff_canonical_ref_invariant hG r₁ r₂ i j]

/-- Nodes in the same `Aut(G)`-orbit have canonical dual weight `1`. -/
theorem canonicalDualWeight_eq_one_of_sameOrbit {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (r : V) {u v : V}
    (horb : SameOrbit G u v) :
    canonicalDualWeight G r u v = 1 := by
  rw [canonicalDualWeight_apply, dualWeight_eq_one_iff]
  exact canonicalScaledPhase_eq_of_sameOrbit hG r horb

end WeightedDualNetwork

section BinarizedDualNetwork

/-- **Section 4 (`eq:binnaryDual`)**: binarized dual network `ℋ_ℬ` at threshold `thresh`. -/
def binarizedDualGraph {V : Type*} (φ : V → ℝ) (thresh : ℝ) : SimpleGraph V where
  Adj i j := i ≠ j ∧ thresh ≤ dualWeight φ i j
  symm := ⟨fun i j h ↦ ⟨h.1.symm, (dualWeight_symm φ i j).symm ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp]
theorem binarizedDualGraph_adj_iff {V : Type*} (φ : V → ℝ) (thresh : ℝ) (i j : V) :
    (binarizedDualGraph φ thresh).Adj i j ↔ i ≠ j ∧ thresh ≤ dualWeight φ i j :=
  Iff.rfl

/-- Increasing the weight threshold makes `binarizedDualGraph` sparser. -/
theorem binarizedDualGraph_antitone {V : Type*} (φ : V → ℝ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    binarizedDualGraph φ t₂ ≤ binarizedDualGraph φ t₁ := fun _ _ h ↦
  ⟨h.1, ht.trans h.2⟩

/-- For `thresh ≤ 0` and phases in `[0, π]`, `binarizedDualGraph` is the complete graph `⊤`. -/
theorem binarizedDualGraph_eq_top_of_nonpos {V : Type*} {φ : V → ℝ}
    (hφ : ∀ v : V, φ v ∈ Set.Icc 0 Real.pi) {thresh : ℝ} (ht : thresh ≤ 0) :
    binarizedDualGraph φ thresh = ⊤ := by
  ext i j
  rw [binarizedDualGraph_adj_iff, SimpleGraph.top_adj]
  exact ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, ht.trans (dualWeight_mem_Icc hφ i j).1⟩⟩

/-- For `1 < thresh` and phases in `[0, π]`, `binarizedDualGraph` is the empty graph `⊥`. -/
theorem binarizedDualGraph_eq_bot_of_one_lt {V : Type*} {φ : V → ℝ}
    (hφ : ∀ v : V, φ v ∈ Set.Icc 0 Real.pi) {thresh : ℝ} (ht : 1 < thresh) :
    binarizedDualGraph φ thresh = ⊥ := by
  ext i j
  rw [binarizedDualGraph_adj_iff, SimpleGraph.bot_adj, iff_false]
  rintro ⟨_, hle⟩
  linarith [(dualWeight_mem_Icc hφ i j).2]

/-- At threshold `1`, `binarizedDualGraph φ 1` connects distinct vertices iff `φ i = φ j`. -/
theorem binarizedDualGraph_one_adj_iff {V : Type*} (φ : V → ℝ) (i j : V) :
    (binarizedDualGraph φ 1).Adj i j ↔ i ≠ j ∧ φ i = φ j := by
  rw [binarizedDualGraph_adj_iff]
  refine and_congr_right fun _ ↦ ?_
  rw [dualWeight_apply, one_le_div Real.pi_pos, le_sub_iff_add_le, add_le_iff_nonpos_right,
    phaseDiff_apply]
  exact ⟨fun h ↦ sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm h (abs_nonneg _))),
    fun h ↦ by rw [h, sub_self, abs_zero]⟩

/-- Distinct vertices in the same `Aut(G)`-orbit are adjacent in `binarizedDualGraph` of
`canonicalScaledPhase G r` for every `thresh ≤ 1`. -/
theorem binarizedDualGraph_canonical_adj_of_sameOrbit {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (r : V) {i j : V}
    (horb : SameOrbit G i j) (hne : i ≠ j) {thresh : ℝ} (ht : thresh ≤ 1) :
    (binarizedDualGraph (canonicalScaledPhase G r) thresh).Adj i j :=
  ⟨hne, ht.trans_eq (canonicalDualWeight_eq_one_of_sameOrbit hG r horb).symm⟩

end BinarizedDualNetwork

section DualCentrality

/-- **Section 4.1 (`subsec:centrality`, Table 1)**: normalized weighted degree centrality of node
`i` in the dual network `ℋ`, `(∑ j ≠ i, w_{ij}) / (|V| - 1)`. -/
noncomputable def dualDegreeCentrality {V : Type*} [Fintype V] [DecidableEq V] (φ : V → ℝ)
    (i : V) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, dualWeight φ i j) / ((Fintype.card V - 1 : ℕ) : ℝ)

theorem dualDegreeCentrality_def {V : Type*} [Fintype V] [DecidableEq V] (φ : V → ℝ) :
    dualDegreeCentrality φ = fun i ↦
      (∑ j ∈ Finset.univ.erase i, dualWeight φ i j) / ((Fintype.card V - 1 : ℕ) : ℝ) := by rfl

@[simp]
theorem dualDegreeCentrality_apply {V : Type*} [Fintype V] [DecidableEq V] (φ : V → ℝ) (i : V) :
    dualDegreeCentrality φ i =
      (∑ j ∈ Finset.univ.erase i, dualWeight φ i j) / ((Fintype.card V - 1 : ℕ) : ℝ) := by rfl

/-- Loopless weighted adjacency matrix of `ℋ` (`0` on the diagonal, `w_{ij}` off-diagonal). -/
noncomputable def dualAdjMatrix {V : Type*} [DecidableEq V] (φ : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else dualWeight φ i j

theorem dualAdjMatrix_def {V : Type*} [DecidableEq V] (φ : V → ℝ) :
    dualAdjMatrix φ = Matrix.of fun i j ↦ if i = j then 0 else dualWeight φ i j := by rfl

@[simp]
theorem dualAdjMatrix_apply {V : Type*} [DecidableEq V] (φ : V → ℝ) (i j : V) :
    dualAdjMatrix φ i j = if i = j then 0 else dualWeight φ i j := by rfl

/-- **Section 4.1 (`subsec:centrality`)**: eigenvector centrality on `ℋ`, requiring `c ≥ 0`,
`c ≠ 0`, and `dualAdjMatrix φ *ᵥ c = lam • c`. -/
def IsDualEigenvectorCentrality {V : Type*} [Fintype V] [DecidableEq V] (φ : V → ℝ)
    (lam : ℝ) (c : V → ℝ) : Prop :=
  (∀ i : V, 0 ≤ c i) ∧ c ≠ 0 ∧ dualAdjMatrix φ *ᵥ c = lam • c

theorem isDualEigenvectorCentrality_def {V : Type*} [Fintype V] [DecidableEq V] (φ : V → ℝ)
    (lam : ℝ) (c : V → ℝ) :
    IsDualEigenvectorCentrality φ lam c =
      ((∀ i : V, 0 ≤ c i) ∧ c ≠ 0 ∧ dualAdjMatrix φ *ᵥ c = lam • c) := by rfl

@[simp]
theorem isDualEigenvectorCentrality_iff {V : Type*} [Fintype V] [DecidableEq V] (φ : V → ℝ)
    (lam : ℝ) (c : V → ℝ) :
    IsDualEigenvectorCentrality φ lam c ↔
      (∀ i : V, 0 ≤ c i) ∧ c ≠ 0 ∧ dualAdjMatrix φ *ᵥ c = lam • c := Iff.rfl

/-- Expressing `dualDegreeCentrality` via the full row sum of `dualWeight` minus `w_{ii} = 1`. -/
theorem dualDegreeCentrality_eq_sum_sub_one {V : Type*} [Fintype V] [DecidableEq V] (φ : V → ℝ)
    (i : V) :
    dualDegreeCentrality φ i =
      ((∑ j : V, dualWeight φ i j) - 1) / ((Fintype.card V - 1 : ℕ) : ℝ) := by
  rw [dualDegreeCentrality_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    dualWeight_self, add_sub_cancel_left]

/-- Expressing `dualDegreeCentrality` as the normalized row sum of `dualAdjMatrix`. -/
theorem dualDegreeCentrality_eq_sum_adjMatrix {V : Type*} [Fintype V] [DecidableEq V] (φ : V → ℝ)
    (i : V) :
    dualDegreeCentrality φ i =
      (∑ j : V, dualAdjMatrix φ i j) / ((Fintype.card V - 1 : ℕ) : ℝ) := by
  rw [dualDegreeCentrality_apply]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ dualAdjMatrix φ i j) (Finset.mem_univ i)]
  simp only [dualAdjMatrix_apply, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h.symm (Finset.ne_of_mem_erase hj)]

/-- When all phases lie in `[0, π]`, normalized dual degree centrality lies in `[0, 1]`. -/
theorem dualDegreeCentrality_mem_Icc {V : Type*} [Fintype V] [DecidableEq V] {φ : V → ℝ}
    (hφ : ∀ v : V, φ v ∈ Set.Icc 0 Real.pi) (i : V) :
    dualDegreeCentrality φ i ∈ Set.Icc 0 1 := by
  rw [dualDegreeCentrality_apply]
  rcases Nat.eq_zero_or_pos (Fintype.card V - 1) with h0 | hpos
  · rw [h0, Nat.cast_zero, div_zero]
    exact ⟨le_rfl, zero_le_one⟩
  · have hden : (0 : ℝ) < ((Fintype.card V - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr hpos
    have hcard : (Finset.univ.erase i).card = Fintype.card V - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    have hnn := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ.erase i) ↦
      (dualWeight_mem_Icc hφ i j).1
    have hle : ∑ j ∈ Finset.univ.erase i, dualWeight φ i j ≤ ((Fintype.card V - 1 : ℕ) : ℝ) :=
      (Finset.sum_le_sum fun j _ ↦ (dualWeight_mem_Icc hφ i j).2).trans_eq (by
        rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one])
    exact ⟨div_nonneg hnn hden.le, (div_le_one hden).mpr hle⟩

/-- Vertices in the same `Aut(G)`-orbit have equal canonical dual degree centrality. -/
theorem dualDegreeCentrality_canonical_eq_of_sameOrbit {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (r : V) {u v : V}
    (horb : SameOrbit G u v) :
    dualDegreeCentrality (canonicalScaledPhase G r) u =
      dualDegreeCentrality (canonicalScaledPhase G r) v := by
  have huv := canonicalScaledPhase_eq_of_sameOrbit hG r horb
  rw [dualDegreeCentrality_eq_sum_sub_one, dualDegreeCentrality_eq_sum_sub_one]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [dualWeight_apply, dualWeight_apply, phaseDiff_apply, phaseDiff_apply, huv]

/-- The dual adjacency matrix `dualAdjMatrix φ` is symmetric. -/
theorem dualAdjMatrix_isSymm {V : Type*} [DecidableEq V] (φ : V → ℝ) :
    (dualAdjMatrix φ).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  rw [dualAdjMatrix_apply, dualAdjMatrix_apply]
  by_cases hij : j = i
  · subst hij; simp
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hij,
      ite_eq_right_iff.mpr fun h ↦ absurd h.symm hij, dualWeight_symm]

/-- When all phases lie in `[0, π]`, every entry of `dualAdjMatrix φ` is nonnegative. -/
theorem dualAdjMatrix_nonneg {V : Type*} [DecidableEq V] {φ : V → ℝ}
    (hφ : ∀ v : V, φ v ∈ Set.Icc 0 Real.pi) (i j : V) :
    0 ≤ dualAdjMatrix φ i j := by
  rw [dualAdjMatrix_apply]
  split_ifs
  · exact le_rfl
  · exact (dualWeight_mem_Icc hφ i j).1

/-- For `lam ≠ -1`, any dual eigenvector centrality assigns equal values to same-orbit nodes. -/
theorem isDualEigenvectorCentrality_canonical_eq_of_sameOrbit {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (r : V) {lam : ℝ} (hlam : lam ≠ -1) {c : V → ℝ}
    (hc : IsDualEigenvectorCentrality (canonicalScaledPhase G r) lam c) {u v : V}
    (horb : SameOrbit G u v) :
    c u = c v := by
  by_cases huv_eq : u = v
  · rw [huv_eq]
  have hφ := canonicalScaledPhase_eq_of_sameOrbit hG r horb
  have hMu := congrFun hc.2.2 u
  have hMv := congrFun hc.2.2 v
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, dualAdjMatrix_apply] at hMu hMv
  have hsum_eq :
      (∑ j : V, (if u = j then 0 else dualWeight (canonicalScaledPhase G r) u j) * c j) -
        (∑ j : V, (if v = j then 0 else dualWeight (canonicalScaledPhase G r) v j) * c j) =
        c v - c u := by
    rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
      ← Finset.add_sum_erase (Finset.univ.erase u) _
        (Finset.mem_erase.mpr ⟨Ne.symm huv_eq, Finset.mem_univ v⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase u).erase v,
        ((if u = j then 0 else dualWeight (canonicalScaledPhase G r) u j) * c j -
          (if v = j then 0 else dualWeight (canonicalScaledPhase G r) v j) * c j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjv : v ≠ j := (Finset.ne_of_mem_erase hj).symm
      have hju : u ≠ j := (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)).symm
      simp [hju, hjv, dualWeight_apply, phaseDiff_apply, hφ]
    have hwuv : dualWeight (canonicalScaledPhase G r) u v = 1 :=
      (dualWeight_eq_one_iff _ _ _).mpr hφ
    have hwvu : dualWeight (canonicalScaledPhase G r) v u = 1 :=
      (dualWeight_eq_one_iff _ _ _).mpr hφ.symm
    simp only [↓reduceIte, zero_mul, zero_sub, hrest, add_zero]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Ne.symm huv_eq), hwvu, one_mul,
      ite_eq_right_iff.mpr fun h ↦ absurd h huv_eq, hwuv, one_mul]
    ring
  have hmul : (lam + 1) * (c u - c v) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left fun h ↦ hlam (by linarith))

/-- Non-vacuity witness: on two equal-phase vertices, `fun _ ↦ 1` is an eigenvector centrality
with eigenvalue `1`. -/
theorem isDualEigenvectorCentrality_fin_two_const :
    IsDualEigenvectorCentrality (fun _ : Fin 2 ↦ (0 : ℝ)) 1 (fun _ : Fin 2 ↦ (1 : ℝ)) := by
  refine ⟨fun _ ↦ zero_le_one, fun h ↦ one_ne_zero (congrFun h 0), ?_⟩
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end DualCentrality

section GaussianKDEHeatEquation

/-- **Appendix D (`ap:KDE`, Eq. `KDE`)**: kernel density estimator
`f̂_h(x) = (1 / n) ∑ i, K ((x - X i) / h) / h`. -/
noncomputable def kde {n : ℕ} (K : ℝ → ℝ) (h : ℝ) (X : Fin n → ℝ) (x : ℝ) : ℝ :=
  ((1 : ℝ) / n) * ∑ i : Fin n, K ((x - X i) / h) / h

theorem kde_def {n : ℕ} (K : ℝ → ℝ) (h : ℝ) (X : Fin n → ℝ) :
    kde K h X = fun x ↦ ((1 : ℝ) / n) * ∑ i : Fin n, K ((x - X i) / h) / h := by rfl

@[simp]
theorem kde_apply {n : ℕ} (K : ℝ → ℝ) (h : ℝ) (X : Fin n → ℝ) (x : ℝ) :
    kde K h X x = ((1 : ℝ) / n) * ∑ i : Fin n, K ((x - X i) / h) / h := by rfl

/-- Gaussian kernel density estimator with standard normal kernel `𝓝(0, 1)`. -/
noncomputable def gaussianKDE {n : ℕ} (h : ℝ) (X : Fin n → ℝ) (x : ℝ) : ℝ :=
  kde (ProbabilityTheory.gaussianPDFReal 0 1) h X x

theorem gaussianKDE_def {n : ℕ} (h : ℝ) (X : Fin n → ℝ) :
    gaussianKDE h X = kde (ProbabilityTheory.gaussianPDFReal 0 1) h X := by rfl

theorem gaussianKDE_apply {n : ℕ} (h : ℝ) (X : Fin n → ℝ) (x : ℝ) :
    gaussianKDE h X x = kde (ProbabilityTheory.gaussianPDFReal 0 1) h X x := by rfl

/-- Empirical heat-flow density `(1 / n) ∑ i, isotropicGaussianPDF t (x - X i)` on `ℝ`. -/
noncomputable def gaussianKDEFlow {n : ℕ} (X : Fin n → ℝ) (t x : ℝ) : ℝ :=
  ((1 : ℝ) / n) * ∑ i : Fin n, InformationTheory.isotropicGaussianPDF t (x - X i)

theorem gaussianKDEFlow_def {n : ℕ} (X : Fin n → ℝ) (t : ℝ) :
    gaussianKDEFlow X t =
      fun x ↦ ((1 : ℝ) / n) * ∑ i : Fin n, InformationTheory.isotropicGaussianPDF t (x - X i) := by
  rfl

@[simp]
theorem gaussianKDEFlow_apply {n : ℕ} (X : Fin n → ℝ) (t x : ℝ) :
    gaussianKDEFlow X t x =
      ((1 : ℝ) / n) * ∑ i : Fin n, InformationTheory.isotropicGaussianPDF t (x - X i) := by rfl

/-- Pointwise nonnegativity of `kde K h X` for nonnegative `K` and `0 ≤ h`. -/
theorem kde_nonneg {n : ℕ} {K : ℝ → ℝ} (hK : ∀ u : ℝ, 0 ≤ K u) {h : ℝ} (hh : 0 ≤ h)
    (X : Fin n → ℝ) (x : ℝ) :
    0 ≤ kde K h X x :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ div_nonneg (hK _) hh)

/-- Integrability of `kde K h X` for any integrable kernel `K` and bandwidth `h`. -/
theorem integrable_kde {n : ℕ} {K : ℝ → ℝ} (hK : Integrable K volume) (h : ℝ) (X : Fin n → ℝ) :
    Integrable (kde K h X) volume := by
  have hfun : kde K h X = fun x ↦ ((1 : ℝ) / n) * ∑ i : Fin n, K ((x - X i) / h) / h := rfl
  rw [hfun]
  refine (integrable_finsetSum Finset.univ fun i _ ↦ ?_).const_mul ((1 : ℝ) / n)
  by_cases hh : h = 0
  · subst hh; simp only [div_zero]; exact integrable_zero _ _ _
  · have hrew : (fun x : ℝ ↦ K ((x - X i) / h) / h) = fun x ↦ K (h⁻¹ • (x - X i)) / h :=
      funext fun x ↦ by rw [smul_eq_mul, inv_mul_eq_div]
    rw [hrew]
    exact ((hK.comp_smul (inv_ne_zero hh)).comp_sub_right (X i)).div_const h

/-- Unit integral of `kde K h X` for `n ≠ 0`, `h > 0`, and probability density kernel `K`. -/
theorem integral_kde_eq_one {n : ℕ} (hn : n ≠ 0) {K : ℝ → ℝ}
    (hK : InformationTheory.IsProbabilityDensity K) {h : ℝ} (hh : 0 < h) (X : Fin n → ℝ) :
    ∫ x : ℝ, kde K h X x = 1 := by
  have hterm_int (i : Fin n) : Integrable (fun x : ℝ ↦ K ((x - X i) / h) / h) volume := by
    have hrew : (fun x : ℝ ↦ K ((x - X i) / h) / h) = fun x ↦ K (h⁻¹ • (x - X i)) / h :=
      funext fun x ↦ by rw [smul_eq_mul, inv_mul_eq_div]
    rw [hrew]
    exact ((hK.integrable.comp_smul (inv_ne_zero hh.ne')).comp_sub_right (X i)).div_const h
  have hterm_val (i : Fin n) : ∫ x : ℝ, K ((x - X i) / h) / h = 1 := by
    rw [integral_div]
    have hrew : (fun x : ℝ ↦ K ((x - X i) / h)) = fun x ↦ K (h⁻¹ • (x - X i)) :=
      funext fun x ↦ by rw [smul_eq_mul, inv_mul_eq_div]
    rw [hrew, integral_sub_right_eq_self (fun y : ℝ ↦ K (h⁻¹ • y)) (X i),
      Measure.integral_comp_smul_of_nonneg volume K h⁻¹ (hR := inv_nonneg.mpr hh.le)]
    simp only [Module.finrank_self, pow_one, inv_inv, smul_eq_mul, hK.integral_eq_one, mul_one]
    exact div_self hh.ne'
  simp_rw [kde_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
  simp_rw [hterm_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact one_div_mul_cancel (Nat.cast_ne_zero.mpr hn)

/-- Pointwise nonnegativity of `gaussianKDE h X` for `0 ≤ h`. -/
theorem gaussianKDE_nonneg {n : ℕ} {h : ℝ} (hh : 0 ≤ h) (X : Fin n → ℝ) (x : ℝ) :
    0 ≤ gaussianKDE h X x :=
  kde_nonneg (ProbabilityTheory.gaussianPDFReal_nonneg 0 1) hh X x

/-- Integrability of `gaussianKDE h X` for every bandwidth `h : ℝ`. -/
theorem integrable_gaussianKDE {n : ℕ} (h : ℝ) (X : Fin n → ℝ) :
    Integrable (gaussianKDE h X) volume :=
  integrable_kde (ProbabilityTheory.integrable_gaussianPDFReal 0 1) h X

/-- Unit integral of `gaussianKDE h X` when `n ≠ 0` and `0 < h`. -/
theorem integral_gaussianKDE_eq_one {n : ℕ} (hn : n ≠ 0) {h : ℝ} (hh : 0 < h) (X : Fin n → ℝ) :
    ∫ x : ℝ, gaussianKDE h X x = 1 :=
  integral_kde_eq_one hn ⟨ProbabilityTheory.gaussianPDFReal_nonneg 0 1,
    ProbabilityTheory.integrable_gaussianPDFReal 0 1,
    ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 one_ne_zero⟩ hh X

/-- Exact representation of `gaussianKDE h X` as an empirical mixture of `𝓝(X i, h ^ 2)`. -/
theorem gaussianKDE_eq_sum_gaussianPDFReal {n : ℕ} {h : ℝ} (hh : 0 < h) (X : Fin n → ℝ)
    (x : ℝ) :
    gaussianKDE h X x =
      ((1 : ℝ) / n) *
        ∑ i : Fin n, ProbabilityTheory.gaussianPDFReal (X i) ⟨h ^ 2, sq_nonneg h⟩ x := by
  rw [gaussianKDE_apply, kde_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let v : NNReal := ⟨h ^ 2, sq_nonneg h⟩
  change ProbabilityTheory.gaussianPDFReal 0 1 ((x - X i) / h) / h =
    ProbabilityTheory.gaussianPDFReal (X i) v x
  rw [ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def]
  dsimp only
  have hv : (v : ℝ) = h ^ 2 := rfl
  rw [hv]
  have hsqrt : √(2 * π * h ^ 2) = √(2 * π) * h := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hh.le]
  have hexp : -((x - X i) / h - 0) ^ 2 / (2 * ((1 : NNReal) : ℝ)) =
      -((x - X i) ^ 2) / (2 * h ^ 2) := by
    rw [sub_zero, NNReal.coe_one, mul_one]
    field_simp [hh.ne']
  rw [hsqrt, hexp, NNReal.coe_one, mul_one, mul_inv]
  ring

private lemma isotropicGaussianPDF_real_eq_gaussianPDFReal {t : ℝ} (ht : 0 < t) (μ x : ℝ) :
    InformationTheory.isotropicGaussianPDF t (x - μ) =
      ProbabilityTheory.gaussianPDFReal μ ⟨t, ht.le⟩ x := by
  let v : NNReal := ⟨t, ht.le⟩
  change InformationTheory.isotropicGaussianPDF t (x - μ) =
    ProbabilityTheory.gaussianPDFReal μ v x
  rw [InformationTheory.isotropicGaussianPDF_apply ht, ProbabilityTheory.gaussianPDFReal_def,
    Module.finrank_self, Nat.cast_one, Real.norm_eq_abs, sq_abs]
  have hv : (v : ℝ) = t := rfl
  rw [hv]
  have hpow : (2 * π * t) ^ (-(1 : ℝ) / 2) = (√(2 * π * t))⁻¹ := by
    rw [neg_div, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  rw [hpow]

/-- Exact equivalence between `gaussianKDE h X` and `gaussianKDEFlow X (h ^ 2)` for `h > 0`. -/
theorem gaussianKDE_eq_gaussianKDEFlow_sq {n : ℕ} {h : ℝ} (hh : 0 < h) (X : Fin n → ℝ) (x : ℝ) :
    gaussianKDE h X x = gaussianKDEFlow X (h ^ 2) x := by
  rw [gaussianKDE_eq_sum_gaussianPDFReal hh, gaussianKDEFlow_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact (isotropicGaussianPDF_real_eq_gaussianPDFReal (sq_pos_of_pos hh) (X i) x).symm

theorem gaussianKDEFlow_nonneg {n : ℕ} (X : Fin n → ℝ) (t x : ℝ) : 0 ≤ gaussianKDEFlow X t x :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
    InformationTheory.isotropicGaussianPDF_nonneg t (x - X i))

theorem integrable_gaussianKDEFlow {n : ℕ} (X : Fin n → ℝ) (t : ℝ) :
    Integrable (gaussianKDEFlow X t) volume := by
  have hfun : gaussianKDEFlow X t = fun x ↦
      ((1 : ℝ) / n) * ∑ i : Fin n, InformationTheory.isotropicGaussianPDF t (x - X i) := rfl
  rw [hfun]
  exact (integrable_finsetSum Finset.univ fun i _ ↦
    (InformationTheory.integrable_isotropicGaussianPDF t (E := ℝ)).comp_sub_right (X i)).const_mul
      ((1 : ℝ) / n)

theorem integral_gaussianKDEFlow_eq_one {n : ℕ} (hn : n ≠ 0) (X : Fin n → ℝ) {t : ℝ}
    (ht : 0 < t) :
    ∫ x : ℝ, gaussianKDEFlow X t x = 1 := by
  have hterm_int (i : Fin n) :
      Integrable (fun x : ℝ ↦ InformationTheory.isotropicGaussianPDF t (x - X i)) volume :=
    (InformationTheory.integrable_isotropicGaussianPDF t (E := ℝ)).comp_sub_right (X i)
  have hterm_val (i : Fin n) :
      ∫ x : ℝ, InformationTheory.isotropicGaussianPDF t (x - X i) = 1 := by
    rw [integral_sub_right_eq_self (InformationTheory.isotropicGaussianPDF t : ℝ → ℝ) (X i)]
    exact InformationTheory.integral_isotropicGaussianPDF ht
  simp_rw [gaussianKDEFlow_apply]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hterm_int i]
  simp_rw [hterm_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact one_div_mul_cancel (Nat.cast_ne_zero.mpr hn)

private lemma hasDerivAt_isotropicGaussianPDF {t : ℝ} (ht : 0 < t) (y : ℝ) :
    HasDerivAt (fun s : ℝ ↦ InformationTheory.isotropicGaussianPDF s y)
      ((1 / 2 : ℝ) * Laplacian.laplacian
        (InformationTheory.isotropicGaussianPDF t : ℝ → ℝ) y) t := by
  have hheat := (InformationTheory.isHeatEquationSolution_iff.mp
    (InformationTheory.isHeatEquationSolution_isotropicGaussianPDF_two_mul (E := ℝ)))
    (t / 2) (half_pos ht) y
  have hhalf : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2 : ℝ) t :=
    (hasDerivAt_id' t).div_const 2
  have hcomp := hheat.comp t hhalf
  change HasDerivAt (fun s : ℝ ↦ InformationTheory.isotropicGaussianPDF (2 * (s / 2)) y)
    (Laplacian.laplacian (fun x : ℝ ↦ InformationTheory.isotropicGaussianPDF (2 * (t / 2)) x) y *
      (1 / 2)) t at hcomp
  have heq : (fun s : ℝ ↦ InformationTheory.isotropicGaussianPDF (2 * (s / 2)) y) =
      fun s ↦ InformationTheory.isotropicGaussianPDF s y :=
    funext fun s ↦ by rw [mul_div_cancel₀ s two_ne_zero]
  have heq_t : (fun x : ℝ ↦ InformationTheory.isotropicGaussianPDF (2 * (t / 2)) x) =
      (InformationTheory.isotropicGaussianPDF t : ℝ → ℝ) :=
    funext fun x ↦ by rw [mul_div_cancel₀ t two_ne_zero]
  rw [heq, heq_t, mul_comm] at hcomp
  exact hcomp

private lemma laplacian_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, ContDiff ℝ 2 (f i)) (x : ℝ) :
    Laplacian.laplacian (fun y ↦ ∑ i ∈ s, f i y) x =
      ∑ i ∈ s, Laplacian.laplacian (f i) x := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    change Laplacian.laplacian (fun _ : ℝ ↦ (0 : ℝ)) x = 0
    rw [InnerProductSpace.laplacian_const, Pi.zero_apply]
  | @insert a s ha ih =>
    have hfa : ContDiff ℝ 2 (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ContDiff ℝ 2 (fun y ↦ ∑ i ∈ s, f i y) :=
      ContDiff.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfun : (fun y ↦ ∑ i ∈ insert a s, f i y) = f a + fun y ↦ ∑ i ∈ s, f i y :=
      funext fun y ↦ Finset.sum_insert ha
    rw [hfun, hfa.contDiffAt.laplacian_add hfs.contDiffAt, Finset.sum_insert ha,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma hasDerivAt_gaussianKDEFlow_laplacian {n : ℕ} (X : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (x : ℝ) :
    HasDerivAt (fun s ↦ gaussianKDEFlow X s x)
      ((1 / 2 : ℝ) * Laplacian.laplacian (gaussianKDEFlow X t) x) t := by
  have hterm (i : Fin n) :
      HasDerivAt (fun s ↦ InformationTheory.isotropicGaussianPDF s (x - X i))
        ((1 / 2 : ℝ) * Laplacian.laplacian
          (fun y ↦ InformationTheory.isotropicGaussianPDF t (y - X i)) x) t := by
    have hd := hasDerivAt_isotropicGaussianPDF ht (x - X i)
    have htrans : Laplacian.laplacian
        (fun y : ℝ ↦ InformationTheory.isotropicGaussianPDF t (y - X i)) x =
        Laplacian.laplacian
          (InformationTheory.isotropicGaussianPDF t : ℝ → ℝ) (x - X i) := by
      have h1 := congrFun (TauCeti.laplacian_comp_add_right
        (InformationTheory.isotropicGaussianPDF t : ℝ → ℝ) (-X i)) x
      simpa only [sub_eq_add_neg] using h1
    rw [htrans]
    exact hd
  have hscaled := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hterm i).const_mul ((1 : ℝ) / n)
  have hcd (i : Fin n) :
      ContDiff ℝ 2 (fun y : ℝ ↦ InformationTheory.isotropicGaussianPDF t (y - X i)) :=
    (InformationTheory.contDiff_isotropicGaussianPDF t (E := ℝ)).comp
      (contDiff_id.sub contDiff_const)
  have hsum_cd := ContDiff.sum fun i (_ : i ∈ Finset.univ) ↦ hcd i
  have hflow_eq : gaussianKDEFlow X t = ((1 : ℝ) / n) •
      (fun y : ℝ ↦ ∑ i : Fin n, InformationTheory.isotropicGaussianPDF t (y - X i)) := by
    ext y; rw [gaussianKDEFlow_apply, Pi.smul_apply, smul_eq_mul]
  rw [hflow_eq, InnerProductSpace.laplacian_smul _ hsum_cd.contDiffAt,
    laplacian_sum Finset.univ _ (fun i _ ↦ hcd i), smul_eq_mul]
  refine hscaled.congr_deriv ?_
  rw [← Finset.mul_sum]
  ring

/-- **Appendix D (`ap:KDE`, Eq. `eq:diffusionPDE`)**: `gaussianKDEFlow X t x` satisfies
`∂ₜ f̂(x, t) = (1 / 2) ∂ₓₓ f̂(x, t)` for `t > 0` (`iteratedDeriv 2` form). -/
theorem hasDerivAt_gaussianKDEFlow_iteratedDeriv {n : ℕ} (X : Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (x : ℝ) :
    HasDerivAt (fun s ↦ gaussianKDEFlow X s x)
      ((1 / 2 : ℝ) * iteratedDeriv 2 (gaussianKDEFlow X t) x) t := by
  have h := hasDerivAt_gaussianKDEFlow_laplacian X ht x
  rwa [InnerProductSpace.laplacian_eq_iteratedDeriv_real] at h

/-- **Appendix D (`ap:KDE`, Eq. `eq:diffusionPDE`)**: `gaussianKDEFlow X t x` satisfies
`∂ₜ f̂(x, t) = (1 / 2) ∂ₓₓ f̂(x, t)` for `t > 0` (`deriv (deriv _)` form). -/
theorem hasDerivAt_gaussianKDEFlow {n : ℕ} (X : Fin n → ℝ) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun s ↦ gaussianKDEFlow X s x)
      ((1 / 2 : ℝ) * deriv (deriv (gaussianKDEFlow X t)) x) t := by
  have h := hasDerivAt_gaussianKDEFlow_iteratedDeriv X ht x
  rwa [iteratedDeriv_succ, iteratedDeriv_one] at h

/-- Time-rescaled equivalence with `InformationTheory.IsHeatEquationSolution`:
`(t, x) ↦ gaussianKDEFlow X (2 * t) x` solves `∂ₜ u = Δ u` on `ℝ`. -/
theorem isHeatEquationSolution_gaussianKDEFlow_two_mul {n : ℕ} (X : Fin n → ℝ) :
    InformationTheory.IsHeatEquationSolution (fun t (x : ℝ) ↦ gaussianKDEFlow X (2 * t) x) := by
  rw [InformationTheory.isHeatEquationSolution_iff]
  intro t ht x
  have h1 := hasDerivAt_gaussianKDEFlow_laplacian X (by positivity : 0 < 2 * t) x
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) (2 * 1) t :=
    (hasDerivAt_id' t).const_mul 2
  have hcomp := h1.comp t h2
  refine hcomp.congr_deriv ?_
  have h2t : 2 * t = t * 2 := mul_comm 2 t
  rw [h2t]
  ring

/-- **Source erratum counterexample (Appendix D `ap:KDE`, Eq. `eq:diffusionPDE` / Eq. 27)**:
the printed `t = √h` identification fails at `h = 4`, `n = 1`, `X = ![0]`, `x = 0` (the exact
diffusion time is `t = h ^ 2`). -/
theorem gaussianKDE_ne_gaussianKDEFlow_sqrt_counterexample :
    let X : Fin 1 → ℝ := ![0]
    gaussianKDE 4 X 0 ≠ gaussianKDEFlow X (√4) 0 := by
  intro X
  have hsqrt4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  have hX0 : X 0 = 0 := rfl
  have hlhs : gaussianKDE 4 X 0 = (4 * √(2 * π))⁻¹ := by
    rw [gaussianKDE_eq_sum_gaussianPDFReal (by positivity : (0 : ℝ) < 4), Fin.sum_univ_one,
      Nat.cast_one, div_one, one_mul, hX0]
    let v : NNReal := ⟨4 ^ 2, sq_nonneg 4⟩
    change ProbabilityTheory.gaussianPDFReal 0 v 0 = (4 * √(2 * π))⁻¹
    rw [ProbabilityTheory.gaussianPDFReal_def]
    dsimp only
    have hv : (v : ℝ) = 4 ^ 2 := rfl
    rw [hv]
    simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero,
      zero_div, Real.exp_zero, mul_one]
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), mul_comm (√(2 * π)) 4]
  have hrhs : gaussianKDEFlow X (√4) 0 = (2 * √π)⁻¹ := by
    rw [hsqrt4, gaussianKDEFlow_apply, Fin.sum_univ_one, Nat.cast_one, div_one, one_mul,
      hX0, sub_zero,
      InformationTheory.isotropicGaussianPDF_apply (by positivity : (0 : ℝ) < 2),
      Module.finrank_self, Nat.cast_one, norm_zero, zero_pow (by norm_num : 2 ≠ 0), neg_zero,
      zero_div, Real.exp_zero, mul_one, neg_div, Real.rpow_neg (by positivity),
      ← Real.sqrt_eq_rpow, show 2 * π * 2 = 2 ^ 2 * π by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by positivity)]
  rw [hlhs, hrhs]
  intro heq
  have hsq : (4 * √(2 * π)) ^ 2 = (2 * √π) ^ 2 := by rw [inv_injective heq]
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt Real.pi_pos.le] at hsq
  nlinarith [Real.pi_pos]

end GaussianKDEHeatEquation

end Papers.arxiv_2109_00413
