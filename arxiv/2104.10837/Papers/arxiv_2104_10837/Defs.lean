module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Thorpe, Bao Wang, "Robust
   Certification for Laplace Learning on Geometric Graphs", arXiv:2104.10837 (v1),
   https://arxiv.org/abs/2104.10837. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.EllipticBoundaryContinuity.InteriorDensity
public import PaperLib.Combinatorics.WeightedGraph.DirichletProblem
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Foundations, Graph Energies, Robustness Radius, and Laplace Stability

Core definitions, standing assumptions, variational characterizations, adversarial robustness
radii, McShane Lipschitz extensions, and discrete Laplace stability for geometric random-graph
semi-supervised learning (`arXiv:2104.10837v1`).

## Main declarations

- **Standing assumptions**:
  - `Papers.arxiv_2104_10837.IsAdmissibleDomain`: open, connected, bounded Lipschitz domain
    $\Omega \subseteq \mathbb{R}^d$, with dimension positivity, nonemptiness of $\Omega$,
    $\Omega^{\mathrm{c}}$, and $\partial\Omega$, measurability, finite volume, and
    `infDist_frontier_eq_compl`.
  - `Papers.arxiv_2104_10837.IsAdmissibleDensity`, `Papers.arxiv_2104_10837.densityMeasure`:
    $C^2$ density $\rho$ bounded strictly below by $\rho_{\min} > 0$ with bounded derivatives up
    to second order and Lipschitz bound on $\Omega$, inducing the measure $\mu$ with density
    $\mathbf{1}_\Omega \rho$.
  - `Papers.arxiv_2104_10837.IsAdmissibleKernel`: nonnegative antitone kernel
    $\eta : [0, \infty) \to [0, \infty)$ with $\eta \ge 1$ on $[0, 1]$, $\eta = 0$ on $[2, \infty)$,
    and either Lipschitz continuity on $[0, \infty)$ or the hard-threshold indicator
    $\mathbf{1}_{[0,1]}$, witnessed by `isAdmissibleKernel_indicator` and `isAdmissibleKernel_tent`.
- **Geometric graph weights, energies, Laplacian, regression, and classifier**:
  `etaEps`, `rawWeight`, `adjWeight`, `isGraphWeight_adjWeight`, `nodeDegree`, `labeledDegree`,
  `graphDirichletEnergy`, `constrainedDirichletEnergy`, `graphLaplacian`, `IsLaplaceRegression`,
  `exists_isLaplaceRegression`, `laplaceRegression`, and `glClassifier`.
- **Thickened boundary, robustness radius, McShane extension, and stability**:
  `thickenedBoundary`, `interiorRegion`, `robustnessRadius`, `paperLiteralRobustnessRadius`,
  `mcShaneExtend`, `laplaceRegression_sub_le_of_reachable`, and
  `laplaceRegression_sub_le_of_connected`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2104.10837v1`):
- Section 2.1 (`\label{subsec:Setting:Variational}`, Assumptions (A1), (A2), (A4),
  `\eqref{eq:Setting:Variational:Var}`): `IsAdmissibleDomain`, `IsAdmissibleDensity`,
  `densityMeasure`, `IsAdmissibleKernel`, `rawWeight`, `adjWeight`, `graphDirichletEnergy`,
  `constrainedDirichletEnergy`, `graphLaplacian`, `IsLaplaceRegression`, `laplaceRegression`.
- Section 2.2 (`\label{subsec:Setting:Robust}`, `\label{def:Setting:Robust:RobRadCorDat}`, binary
  GL classifier): `glClassifier`, `robustnessRadius`, `paperLiteralRobustnessRadius`.
- Appendix A (`\label{Appendix:proof}`, degrees $d_{N,\varepsilon}$, $p_{N,\varepsilon}$,
  thickened boundary $\partial_\varepsilon \Omega$, `\label{lem:app:LapStab}`): `nodeDegree`,
  `labeledDegree`, `thickenedBoundary`, `interiorRegion`, `laplaceRegression_sub_le_of_reachable`,
  `laplaceRegression_sub_le_of_connected`.

## Formalization notes

In Definition `\label{def:Setting:Robust:RobRadCorDat}` (`paperLiteralRobustnessRadius`), the
supremum $\sup_{x \in \Omega_N} |u(x; D_N) - u(\hat{x}; \hat{D}_N)|$ ranges over all $x \in
\Omega_N$ rather than $\Omega_N \cap \Omega'$ (and the quantifier over $x_i \in \Omega_N \cap
\Omega'$ precedes $\exists \hat{x}$), causing `paperLiteralRobustnessRadius` to vanish even when
predictions on $\Omega'$ remain strictly invariant; `robustnessRadius` restricts the evaluation
supremum to $x_j \in \Omega'$, and `exists_paperLiteralRobustnessRadius_zero_lt_robustnessRadius`
exhibits the strict separation.
-/

@[expose] public section

namespace Papers.arxiv_2104_10837

open Filter Metric Set
open scoped ContDiff ENNReal NNReal Topology

/-! ### 1. Standing Assumptions (A1)–(A4) -/

section Domain

/-- Standing Assumption (A1): $\Omega \subseteq \mathbb{R}^d$ is an open, connected, bounded
Lipschitz domain. -/
def IsAdmissibleDomain {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsOpen Ω ∧ IsConnected Ω ∧ MeasureTheory.IsBoundedLipschitzDomain Ω

lemma isAdmissibleDomain_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsAdmissibleDomain Ω =
      (IsOpen Ω ∧ IsConnected Ω ∧ MeasureTheory.IsBoundedLipschitzDomain Ω) := rfl

@[simp, grind =] lemma isAdmissibleDomain_iff {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsAdmissibleDomain Ω ↔
      IsOpen Ω ∧ IsConnected Ω ∧ MeasureTheory.IsBoundedLipschitzDomain Ω := Iff.rfl

namespace IsAdmissibleDomain

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

lemma isOpen (hΩ : IsAdmissibleDomain Ω) : IsOpen Ω := hΩ.1

lemma isConnected (hΩ : IsAdmissibleDomain Ω) : IsConnected Ω := hΩ.2.1

lemma isBoundedLipschitzDomain (hΩ : IsAdmissibleDomain Ω) :
    MeasureTheory.IsBoundedLipschitzDomain Ω := hΩ.2.2

lemma isBounded (hΩ : IsAdmissibleDomain Ω) : Bornology.IsBounded Ω :=
  (MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ.2.2).1

/-- Every admissible domain lies in positive ambient dimension $d > 0$. -/
theorem dim_pos (hΩ : IsAdmissibleDomain Ω) : 0 < d := by
  rcases MeasureTheory.isBoundedLipschitzDomain_iff.mp hΩ.2.2 with ⟨_, _, _, hL⟩
  exact (MeasureTheory.hasLipschitzBoundary_iff.mp hL).1

/-- Every admissible domain is nonempty. -/
theorem nonempty (hΩ : IsAdmissibleDomain Ω) : Ω.Nonempty := hΩ.2.1.nonempty

/-- Every admissible domain has nonempty complement in $\mathbb{R}^d$. -/
theorem compl_nonempty (hΩ : IsAdmissibleDomain Ω) : Ωᶜ.Nonempty := by
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by
      rw [finrank_euclideanSpace_fin]
      exact hΩ.dim_pos)
  by_contra hne
  rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hne
  exact NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin d)) (hne ▸ hΩ.isBounded)

/-- Every admissible domain has nonempty topological frontier $\partial\Omega$. -/
theorem frontier_nonempty (hΩ : IsAdmissibleDomain Ω) : (frontier Ω).Nonempty :=
  MeasureTheory.frontier_nonempty_of_nonempty_compl hΩ.nonempty hΩ.compl_nonempty

/-- Every admissible domain is Borel measurable. -/
theorem measurableSet (hΩ : IsAdmissibleDomain Ω) : MeasurableSet Ω := hΩ.1.measurableSet

/-- Every admissible domain has finite Lebesgue measure. -/
theorem volume_lt_top (hΩ : IsAdmissibleDomain Ω) : MeasureTheory.volume Ω < ⊤ :=
  hΩ.isBounded.measure_lt_top

/-- For every $x \in \Omega$, the distance to the topological frontier $\partial\Omega$ equals the
distance to $\Omega^{\mathrm{c}}$. -/
theorem infDist_frontier_eq_compl (hΩ : IsAdmissibleDomain Ω)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    Metric.infDist x (frontier Ω) = Metric.infDist x Ωᶜ :=
  (MeasureTheory.infDist_frontier_eq_compl hx hΩ.compl_nonempty).symm

end IsAdmissibleDomain

/-- Positive witness for `IsAdmissibleDomain`: every open ball $B(x_0, R) \subset \mathbb{R}^3$
with $R > 0$ is an admissible domain. -/
theorem isAdmissibleDomain_ball3 (x₀ : EuclideanSpace ℝ (Fin 3)) {R : ℝ} (hR : 0 < R) :
    IsAdmissibleDomain (Metric.ball x₀ R) :=
  ⟨Metric.isOpen_ball, (convex_ball x₀ R).isConnected (Metric.nonempty_ball.mpr hR),
    MeasureTheory.isBoundedLipschitzDomain_ball3 x₀ hR⟩

end Domain

section Density

/-- Standing Assumption (A2) regularity and positivity conditions on a density
$\rho : \mathbb{R}^d \to \mathbb{R}$ over $\Omega$: $\rho \in C^2(\Omega)$, $\rho$ is bounded
below on $\Omega$ by a positive constant $\rho_{\min} > 0$, and $\rho$, $D\rho$, $D^2\rho$, and
the Lipschitz constant of $\rho$ on $\Omega$ are uniformly bounded. -/
def IsAdmissibleDensity {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiffOn ℝ 2 ρ Ω ∧
    (∃ ρmin : ℝ, 0 < ρmin ∧ ∀ x ∈ Ω, ρmin ≤ ρ x) ∧
    (∃ M : ℝ,
      (∀ x ∈ Ω, |ρ x| ≤ M ∧ ‖fderiv ℝ ρ x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 ρ x‖ ≤ M) ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω, |ρ x - ρ y| ≤ M * ‖x - y‖)

lemma isAdmissibleDensity_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsAdmissibleDensity Ω ρ =
      (ContDiffOn ℝ 2 ρ Ω ∧
        (∃ ρmin : ℝ, 0 < ρmin ∧ ∀ x ∈ Ω, ρmin ≤ ρ x) ∧
        (∃ M : ℝ,
          (∀ x ∈ Ω, |ρ x| ≤ M ∧ ‖fderiv ℝ ρ x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 ρ x‖ ≤ M) ∧
          ∀ x ∈ Ω, ∀ y ∈ Ω, |ρ x - ρ y| ≤ M * ‖x - y‖)) := rfl

@[simp, grind =] lemma isAdmissibleDensity_iff {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    IsAdmissibleDensity Ω ρ ↔
      ContDiffOn ℝ 2 ρ Ω ∧
        (∃ ρmin : ℝ, 0 < ρmin ∧ ∀ x ∈ Ω, ρmin ≤ ρ x) ∧
        (∃ M : ℝ,
          (∀ x ∈ Ω, |ρ x| ≤ M ∧ ‖fderiv ℝ ρ x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 ρ x‖ ≤ M) ∧
          ∀ x ∈ Ω, ∀ y ∈ Ω, |ρ x - ρ y| ≤ M * ‖x - y‖) := Iff.rfl

namespace IsAdmissibleDensity

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))} {ρ : EuclideanSpace ℝ (Fin d) → ℝ}

lemma contDiffOn (hρ : IsAdmissibleDensity Ω ρ) : ContDiffOn ℝ 2 ρ Ω := hρ.1

lemma exists_lowerBound (hρ : IsAdmissibleDensity Ω ρ) :
    ∃ ρmin : ℝ, 0 < ρmin ∧ ∀ x ∈ Ω, ρmin ≤ ρ x := hρ.2.1

theorem nonneg (hρ : IsAdmissibleDensity Ω ρ) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    0 ≤ ρ x := by
  obtain ⟨ρmin, hmin, hle⟩ := hρ.exists_lowerBound
  exact hmin.le.trans (hle x hx)

lemma exists_upperBound (hρ : IsAdmissibleDensity Ω ρ) :
    ∃ M : ℝ, (∀ x ∈ Ω, |ρ x| ≤ M ∧ ‖fderiv ℝ ρ x‖ ≤ M ∧ ‖iteratedFDeriv ℝ 2 ρ x‖ ≤ M) ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω, |ρ x - ρ y| ≤ M * ‖x - y‖ := hρ.2.2

/-- Every admissible density is Lipschitz continuous on $\Omega$. -/
theorem lipschitzOnWith (hρ : IsAdmissibleDensity Ω ρ) : ∃ L : ℝ≥0, LipschitzOnWith L ρ Ω := by
  obtain ⟨M, _, hlip⟩ := hρ.exists_upperBound
  refine ⟨M.toNNReal, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [Real.dist_eq, dist_eq_norm]
  exact (hlip x hx y hy).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal M) (norm_nonneg _))

/-- Every admissible density on an admissible domain is Lebesgue integrable on $\Omega$. -/
theorem integrableOn (hΩ : IsAdmissibleDomain Ω) (hρ : IsAdmissibleDensity Ω ρ) :
    MeasureTheory.IntegrableOn ρ Ω := by
  obtain ⟨M, hbd, _⟩ := hρ.exists_upperBound
  refine MeasureTheory.IntegrableOn.of_bound hΩ.volume_lt_top
    (hρ.contDiffOn.continuousOn.aestronglyMeasurable hΩ.measurableSet) M ?_
  filter_upwards [MeasureTheory.ae_restrict_mem hΩ.measurableSet] with x hx
  simpa only [Real.norm_eq_abs] using (hbd x hx).1

end IsAdmissibleDensity

/-- Measure $\mu$ on $\mathbb{R}^d$ with density $\mathbf{1}_\Omega \rho$ relative to Lebesgue
measure. -/
noncomputable def densityMeasure {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)) :=
  MeasureTheory.volume.withDensity (fun x ↦ ENNReal.ofReal (Ω.indicator ρ x))

lemma densityMeasure_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    densityMeasure Ω ρ =
      MeasureTheory.volume.withDensity (fun x ↦ ENNReal.ofReal (Ω.indicator ρ x)) := rfl

/-- The measure `densityMeasure Ω ρ` assigns zero mass to $\Omega^{\mathrm{c}}$. -/
theorem densityMeasure_compl_eq_zero {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    densityMeasure Ω ρ Ωᶜ = 0 := by
  rw [densityMeasure_def, MeasureTheory.withDensity_apply _ hΩ.compl]
  refine MeasureTheory.setLIntegral_eq_zero hΩ.compl fun x hx ↦ ?_
  have hnx : x ∉ Ω := hx
  simp [Set.indicator_of_notMem hnx]

/-- Points drawn from `densityMeasure Ω ρ` lie in $\Omega$ almost surely. -/
theorem ae_mem_of_densityMeasure {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (ρ : EuclideanSpace ℝ (Fin d) → ℝ) :
    ∀ᵐ x ∂(densityMeasure Ω ρ), x ∈ Ω :=
  MeasureTheory.ae_iff.mpr (densityMeasure_compl_eq_zero hΩ ρ)

/-- For any measurable domain $\Omega$ and integrable nonnegative density $\rho$ on $\Omega$,
the real measure `(densityMeasure Ω ρ).real s` equals $\int_{s \cap \Omega} \rho(x)\,dx$. -/
theorem measureReal_densityMeasure_eq_integral {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_nonneg : ∀ x ∈ Ω, 0 ≤ ρ x) (hρ_int : MeasureTheory.IntegrableOn ρ Ω)
    (s : Set (EuclideanSpace ℝ (Fin d))) :
    (densityMeasure Ω ρ).real s = ∫ x in s ∩ Ω, ρ x := by
  have hind_nn : ∀ x, 0 ≤ Ω.indicator ρ x := fun x ↦
    Set.indicator_nonneg hρ_nonneg x
  have hind_int : MeasureTheory.Integrable (Ω.indicator ρ) :=
    (MeasureTheory.integrable_indicator_iff hΩ).mpr hρ_int
  have hofReal :
      ∫⁻ a in s, ENNReal.ofReal (Ω.indicator ρ a) ∂MeasureTheory.volume =
        ENNReal.ofReal (∫ a in s, Ω.indicator ρ a) := by
    refine (MeasureTheory.ofReal_integral_eq_lintegral_ofReal hind_int.integrableOn ?_).symm
    exact Filter.Eventually.of_forall hind_nn
  have hind_nn_ae : 0 ≤ᵐ[MeasureTheory.volume.restrict s] Ω.indicator ρ :=
    Filter.Eventually.of_forall hind_nn
  rw [densityMeasure_def, MeasureTheory.withDensity_real_apply', hofReal,
    ENNReal.toReal_ofReal (MeasureTheory.setIntegral_nonneg_of_ae_restrict hind_nn_ae),
    MeasureTheory.setIntegral_indicator hΩ]

/-- When $\rho \ge 0$ is integrable on a measurable set $\Omega$ with $\int_\Omega \rho = 1$,
`densityMeasure Ω ρ` is a probability measure. -/
theorem isProbabilityMeasure_densityMeasure {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) {ρ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ_nonneg : ∀ x ∈ Ω, 0 ≤ ρ x) (hρ_int : MeasureTheory.IntegrableOn ρ Ω)
    (hρ_one : ∫ x in Ω, ρ x = 1) :
    MeasureTheory.IsProbabilityMeasure (densityMeasure Ω ρ) := by
  rw [MeasureTheory.isProbabilityMeasure_iff_real,
    measureReal_densityMeasure_eq_integral hΩ hρ_nonneg hρ_int Set.univ,
    Set.univ_inter]
  exact hρ_one

/-- Joint non-vacuity witness for Assumptions (A1)–(A2): the uniform density on the
three-dimensional unit ball $B(0, 1) \subset \mathbb{R}^3$ is an admissible density yielding a
probability measure. -/
theorem exists_admissibleDomain_density_probMeasure :
    ∃ (Ω : Set (EuclideanSpace ℝ (Fin 3))) (ρ : EuclideanSpace ℝ (Fin 3) → ℝ),
      IsAdmissibleDomain Ω ∧ IsAdmissibleDensity Ω ρ ∧
        MeasureTheory.IsProbabilityMeasure (densityMeasure Ω ρ) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 1
  have hΩ : IsAdmissibleDomain Ω := isAdmissibleDomain_ball3 0 one_pos
  have hvol_pos : 0 < MeasureTheory.volume.real Ω :=
    ENNReal.toReal_pos (hΩ.isOpen.measure_pos MeasureTheory.volume hΩ.nonempty).ne'
      hΩ.volume_lt_top.ne
  let c : ℝ := (MeasureTheory.volume.real Ω)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hvol_pos
  let ρ : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ c
  have hρ_adm : IsAdmissibleDensity Ω ρ := by
    refine ⟨contDiffOn_const, ⟨c, hc_pos, fun _ _ ↦ le_rfl⟩,
      ⟨c, fun x hx ↦ ⟨?_, ?_, ?_⟩, fun _ _ _ _ ↦ ?_⟩⟩
    · simp [ρ, abs_of_pos hc_pos]
    · simp [ρ, hc_pos.le]
    · simp only [ρ, iteratedFDeriv_const_of_ne (by decide : 2 ≠ 0), Pi.zero_apply, norm_zero]
      exact hc_pos.le
    · simp only [ρ, sub_self, abs_zero]
      exact mul_nonneg hc_pos.le (norm_nonneg _)
  have hρ_one : ∫ x in Ω, ρ x = 1 := by
    simp only [ρ, MeasureTheory.setIntegral_const, smul_eq_mul]
    exact mul_inv_cancel₀ hvol_pos.ne'
  refine ⟨Ω, ρ, hΩ, hρ_adm,
    isProbabilityMeasure_densityMeasure hΩ.measurableSet (fun _ hx ↦ hρ_adm.nonneg hx)
      (hρ_adm.integrableOn hΩ) hρ_one⟩

end Density

section Kernel

/-- Standing Assumption (A4): a kernel $\eta : \mathbb{R} \to \mathbb{R}$ is nonnegative and
antitone on $[0, \infty)$, satisfies $\eta(t) \ge 1$ on $[0, 1]$ and $\eta(t) = 0$ on
$[2, \infty)$, and is either Lipschitz on $[0, \infty)$ or equals $\mathbf{1}_{[0,1]}$ on
$[0, \infty)$. -/
def IsAdmissibleKernel (η : ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, 0 ≤ η t) ∧
    AntitoneOn η (Set.Ici 0) ∧
    (∀ t, 0 ≤ t → t ≤ 1 → 1 ≤ η t) ∧
    (∀ t, 2 ≤ t → η t = 0) ∧
    ((∃ L : ℝ≥0, LipschitzOnWith L η (Set.Ici 0)) ∨
      (∀ t ≥ 0, η t = if t ≤ 1 then 1 else 0))

lemma isAdmissibleKernel_def (η : ℝ → ℝ) :
    IsAdmissibleKernel η =
      ((∀ t ≥ 0, 0 ≤ η t) ∧
        AntitoneOn η (Set.Ici 0) ∧
        (∀ t, 0 ≤ t → t ≤ 1 → 1 ≤ η t) ∧
        (∀ t, 2 ≤ t → η t = 0) ∧
        ((∃ L : ℝ≥0, LipschitzOnWith L η (Set.Ici 0)) ∨
          (∀ t ≥ 0, η t = if t ≤ 1 then 1 else 0))) := rfl

@[simp, grind =] lemma isAdmissibleKernel_iff (η : ℝ → ℝ) :
    IsAdmissibleKernel η ↔
      (∀ t ≥ 0, 0 ≤ η t) ∧
        AntitoneOn η (Set.Ici 0) ∧
        (∀ t, 0 ≤ t → t ≤ 1 → 1 ≤ η t) ∧
        (∀ t, 2 ≤ t → η t = 0) ∧
        ((∃ L : ℝ≥0, LipschitzOnWith L η (Set.Ici 0)) ∨
          (∀ t ≥ 0, η t = if t ≤ 1 then 1 else 0)) := Iff.rfl

namespace IsAdmissibleKernel

variable {η : ℝ → ℝ}

theorem eta_nonneg (hη : IsAdmissibleKernel η) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ η t :=
  hη.1 t ht

theorem eta_le_eta_zero (hη : IsAdmissibleKernel η) {t : ℝ} (ht : 0 ≤ t) : η t ≤ η 0 :=
  hη.2.1 (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) ht ht

theorem eta_ge_one_of_le_one (hη : IsAdmissibleKernel η) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 ≤ η t :=
  hη.2.2.1 t ht0 ht1

theorem eta_eq_zero_of_ge_two (hη : IsAdmissibleKernel η) {t : ℝ} (ht : 2 ≤ t) : η t = 0 :=
  hη.2.2.2.1 t ht

/-- For any admissible kernel $\eta$ and $\varepsilon > 0$, the scaled radial kernel
$x \mapsto \eta(\|x\| / \varepsilon)$ is Borel measurable on $\mathbb{R}^d$. -/
theorem measurable_eta_norm_div {d : ℕ} (hη : IsAdmissibleKernel η) {ε : ℝ} (hε : 0 < ε) :
    Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ η (‖x‖ / ε)) := by
  have hanti : Antitone (fun t : Set.Ici (0 : ℝ) ↦ η t.1) := fun a b hab ↦
    hη.2.1 a.2 b.2 hab
  have hsub : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (⟨‖x‖ / ε, div_nonneg (norm_nonneg x) hε.le⟩ : Set.Ici (0 : ℝ))) :=
    ((continuous_norm.div_const ε).subtype_mk _).measurable
  exact hanti.measurable.comp hsub

end IsAdmissibleKernel

/-- The indicator kernel $t \mapsto \mathbf{1}_{[0, 1]}(t)$ satisfies `IsAdmissibleKernel`. -/
theorem isAdmissibleKernel_indicator :
    IsAdmissibleKernel (fun t ↦ if t < 0 then 0 else if t ≤ 1 then 1 else 0) := by
  refine ⟨fun t ht ↦ ?_, fun a ha b hb hab ↦ ?_, fun t ht0 ht1 ↦ ?_, fun t ht ↦ ?_,
    Or.inr fun t ht ↦ ?_⟩
  · dsimp only; split_ifs <;> norm_num
  · dsimp only
    rw [ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr (show (0 : ℝ) ≤ a from ha) hlt).elim,
      ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr (show (0 : ℝ) ≤ b from hb) hlt).elim]
    split_ifs <;> linarith
  · dsimp only; split_ifs <;> first | exact le_rfl | linarith
  · dsimp only; split_ifs <;> first | rfl | linarith
  · dsimp only; rw [ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr ht hlt).elim]

/-- The piecewise linear tent kernel $t \mapsto \mathbf{1}_{t \ge 0} \max(0, 2 - t)$ satisfies
`IsAdmissibleKernel`. -/
theorem isAdmissibleKernel_tent :
    IsAdmissibleKernel (fun t ↦ if t < 0 then 0 else max 0 (2 - t)) := by
  refine ⟨fun t ht ↦ ?_, fun a ha b hb hab ↦ ?_, fun t ht0 ht1 ↦ ?_, fun t ht ↦ ?_,
    Or.inl ⟨1, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_⟩⟩
  · dsimp only; split_ifs
    · exact le_rfl
    · exact le_max_left _ _
  · dsimp only
    rw [ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr (show (0 : ℝ) ≤ a from ha) hlt).elim,
      ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr (show (0 : ℝ) ≤ b from hb) hlt).elim]
    exact max_le_max_left 0 (sub_le_sub_left hab 2)
  · dsimp only
    rw [ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr ht0 hlt).elim]
    exact le_max_of_le_right (by linarith)
  · dsimp only
    rw [ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr (by linarith) hlt).elim]
    exact max_eq_left (by linarith)
  · rw [ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr (show (0 : ℝ) ≤ a from ha) hlt).elim,
      ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr (show (0 : ℝ) ≤ b from hb) hlt).elim,
      NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    calc |max 0 (2 - a) - max 0 (2 - b)|
        ≤ |(2 - a) - (2 - b)| := by
          rcases le_total 0 (2 - a) with ha2 | ha2 <;> rcases le_total 0 (2 - b) with hb2 | hb2
          · rw [max_eq_right ha2, max_eq_right hb2]
          · rw [max_eq_right ha2, max_eq_left hb2, sub_zero, abs_of_nonneg ha2,
              abs_of_nonneg (by linarith)]; linarith
          · rw [max_eq_left ha2, max_eq_right hb2, zero_sub, abs_neg, abs_of_nonneg hb2,
              abs_of_nonpos (by linarith)]; linarith
          · rw [max_eq_left ha2, max_eq_left hb2, sub_self, abs_zero]; exact abs_nonneg _
      _ = |a - b| := by rw [show (2 - a) - (2 - b) = -(a - b) by ring, abs_neg]

end Kernel

/-! ### 2. Geometric Graph Weights, Energies, Laplacian, Regression, and Classifier -/

section GraphSetup

/-- Scaled kernel $\eta_\varepsilon(t) = \varepsilon^{-d} \eta(t / \varepsilon)$. -/
noncomputable def etaEps {d : ℕ} (η : ℝ → ℝ) (ε t : ℝ) : ℝ := (ε ^ d)⁻¹ * η (t / ε)

lemma etaEps_def {d : ℕ} (η : ℝ → ℝ) (ε t : ℝ) :
    etaEps (d := d) η ε t = (ε ^ d)⁻¹ * η (t / ε) := rfl

@[simp, grind =] lemma etaEps_apply {d : ℕ} (η : ℝ → ℝ) (ε t : ℝ) :
    etaEps (d := d) η ε t = (ε ^ d)⁻¹ * η (t / ε) := rfl

theorem etaEps_nonneg {d : ℕ} {η : ℝ → ℝ} (hη : IsAdmissibleKernel η) {ε : ℝ} (hε : 0 < ε)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ etaEps (d := d) η ε t := by
  rw [etaEps_def]
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hε.le d)) (hη.eta_nonneg (div_nonneg ht hε.le))

theorem etaEps_eq_zero_of_ge_two_mul {d : ℕ} {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 2 * ε ≤ t) : etaEps (d := d) η ε t = 0 := by
  rw [etaEps_def, hη.eta_eq_zero_of_ge_two ((le_div_iff₀ hε).mpr ht), mul_zero]

theorem etaEps_ge_inv_pow_of_le {d : ℕ} {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht0 : 0 ≤ t) (htε : t ≤ ε) :
    (ε ^ d)⁻¹ ≤ etaEps (d := d) η ε t := by
  rw [etaEps_def]
  have h1 : 1 ≤ η (t / ε) :=
    hη.eta_ge_one_of_le_one (div_nonneg ht0 hε.le) ((div_le_one hε).mpr htε)
  simpa using mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (pow_nonneg hε.le d))

/-- Raw geometric random-graph weight $W_{\varepsilon, x_i, x_j} = \eta_\varepsilon(\|x_i - x_j\|)$
(including diagonal self-weights when $i = j$). -/
noncomputable def rawWeight {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) : ℝ :=
  etaEps (d := d) η ε ‖x i - x j‖

lemma rawWeight_def {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    rawWeight η ε x i j = etaEps (d := d) η ε ‖x i - x j‖ := rfl

@[simp, grind =] lemma rawWeight_apply {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    rawWeight η ε x i j = (ε ^ d)⁻¹ * η (‖x i - x j‖ / ε) := rfl

theorem rawWeight_nonneg {d N : ℕ} {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {ε : ℝ} (hε : 0 < ε) (x : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    0 ≤ rawWeight η ε x i j :=
  etaEps_nonneg hη hε (norm_nonneg _)

theorem rawWeight_symm {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    rawWeight η ε x i j = rawWeight η ε x j i := by
  simp only [rawWeight_def, norm_sub_rev]

theorem rawWeight_eq_zero_of_ge_two_mul {d N : ℕ} {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {ε : ℝ} (hε : 0 < ε) (x : Fin N → EuclideanSpace ℝ (Fin d)) {i j : Fin N}
    (hdist : 2 * ε ≤ dist (x i) (x j)) : rawWeight η ε x i j = 0 := by
  rw [rawWeight_def]
  exact etaEps_eq_zero_of_ge_two_mul hη hε (by simpa [dist_eq_norm] using hdist)

theorem rawWeight_ge_inv_pow_of_le {d N : ℕ} {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {ε : ℝ} (hε : 0 < ε) (x : Fin N → EuclideanSpace ℝ (Fin d)) {i j : Fin N}
    (hdist : dist (x i) (x j) ≤ ε) : (ε ^ d)⁻¹ ≤ rawWeight η ε x i j := by
  rw [rawWeight_def]
  exact etaEps_ge_inv_pow_of_le hη hε (norm_nonneg _) (by simpa [dist_eq_norm] using hdist)

/-- Loop-free adjacency weight $W^{\mathrm{adj}}_{i,j}$ coinciding with `rawWeight` off the
diagonal and vanishing at $i = j$. -/
noncomputable def adjWeight {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) : ℝ :=
  if i = j then 0 else rawWeight η ε x i j

lemma adjWeight_def {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    adjWeight η ε x i j = if i = j then 0 else rawWeight η ε x i j := rfl

@[simp, grind =] lemma adjWeight_apply {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i j : Fin N) :
    adjWeight η ε x i j = if i = j then 0 else rawWeight η ε x i j := rfl

lemma adjWeight_self {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    adjWeight η ε x i i = 0 := by
  rw [adjWeight_def, ite_eq_left_iff]; exact fun h ↦ (h rfl).elim

lemma adjWeight_of_ne {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {i j : Fin N} (hij : i ≠ j) :
    adjWeight η ε x i j = rawWeight η ε x i j := by
  rw [adjWeight_def, ite_eq_right_iff]; exact fun h ↦ (hij h).elim

/-- For any admissible kernel $\eta$ and scale $\varepsilon > 0$, `adjWeight η ε x` is a valid
graph weight (`WeightedGraph.IsGraphWeight`). -/
theorem isGraphWeight_adjWeight {d N : ℕ} {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {ε : ℝ} (hε : 0 < ε) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    WeightedGraph.IsGraphWeight (adjWeight η ε x) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ adjWeight_self η ε x i, fun i ↦ ?_⟩
  · rw [adjWeight_def]
    split_ifs
    · exact le_rfl
    · exact rawWeight_nonneg hη hε x i j
  · rw [adjWeight_def, adjWeight_def]
    split_ifs with hij hji hji
    · rfl
    · exact (hji hij.symm).elim
    · exact (hij hji.symm).elim
    · exact rawWeight_symm η ε x i j
  · exact summable_of_ne_finset_zero (s := Finset.univ) fun j hj ↦ (hj (Finset.mem_univ j)).elim

/-- Total degree $d_{N,\varepsilon}(x_i; \Omega_N) = \sum_{j} W_{\varepsilon, x_i, x_j}$. -/
noncomputable def nodeDegree {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : ℝ :=
  ∑ j : Fin N, rawWeight η ε x i j

lemma nodeDegree_def {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    nodeDegree η ε x i = ∑ j : Fin N, rawWeight η ε x i j := rfl

@[simp, grind =] lemma nodeDegree_apply {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    nodeDegree η ε x i = ∑ j : Fin N, rawWeight η ε x i j := rfl

/-- Labeled degree $p_{N,\varepsilon}(x_i; \Gamma_N) = \sum_{j \in Z} W_{\varepsilon, x_i, x_j}$. -/
noncomputable def labeledDegree {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (Z : Finset (Fin N)) (i : Fin N) : ℝ :=
  ∑ j ∈ Z, rawWeight η ε x i j

lemma labeledDegree_def {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (Z : Finset (Fin N)) (i : Fin N) :
    labeledDegree η ε x Z i = ∑ j ∈ Z, rawWeight η ε x i j := rfl

@[simp, grind =] lemma labeledDegree_apply {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (Z : Finset (Fin N)) (i : Fin N) :
    labeledDegree η ε x Z i = ∑ j ∈ Z, rawWeight η ε x i j := rfl

/-- Relation between `nodeDegree` (including the diagonal self-weight) and the loop-free
`WeightedGraph.weightedDegree` of `adjWeight`. -/
theorem nodeDegree_eq_weightedDegree_add_self {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    nodeDegree η ε x i =
      WeightedGraph.weightedDegree (adjWeight η ε x) i + rawWeight η ε x i i := by
  rw [nodeDegree_def, WeightedGraph.weightedDegree_eq_sum]
  rw [← Finset.add_sum_erase Finset.univ (rawWeight η ε x i) (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (adjWeight η ε x i) (Finset.mem_univ i),
    adjWeight_self, zero_add]
  have hrest : ∑ j ∈ Finset.univ.erase i, adjWeight η ε x i j =
      ∑ j ∈ Finset.univ.erase i, rawWeight η ε x i j := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact adjWeight_of_ne η ε x (Finset.ne_of_mem_erase hj).symm
  rw [hrest, add_comm]

/-- At any unlabeled node $i \notin Z$, the labeled degree is bounded above by the loop-free
weighted graph degree. -/
theorem labeledDegree_le_weightedDegree_of_notMem {d N : ℕ} {η : ℝ → ℝ}
    (hη : IsAdmissibleKernel η) {ε : ℝ} (hε : 0 < ε)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {Z : Finset (Fin N)} {i : Fin N} (hi : i ∉ Z) :
    labeledDegree η ε x Z i ≤ WeightedGraph.weightedDegree (adjWeight η ε x) i := by
  have hw := isGraphWeight_adjWeight hη hε x
  rw [labeledDegree_def, WeightedGraph.weightedDegree_eq_sum]
  calc ∑ j ∈ Z, rawWeight η ε x i j
      = ∑ j ∈ Z, adjWeight η ε x i j := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hij : i ≠ j := fun h ↦ hi (h ▸ hj)
        exact (adjWeight_of_ne η ε x hij).symm
    _ ≤ ∑ j : Fin N, adjWeight η ε x i j :=
        Finset.sum_le_univ_sum_of_nonneg fun j ↦ hw.nonneg i j

theorem labeledDegree_le_nodeDegree {d N : ℕ} {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {ε : ℝ} (hε : 0 < ε) (x : Fin N → EuclideanSpace ℝ (Fin d)) (Z : Finset (Fin N))
    (i : Fin N) : labeledDegree η ε x Z i ≤ nodeDegree η ε x i := by
  rw [labeledDegree_def, nodeDegree_def]
  exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ rawWeight_nonneg hη hε x i j

/-- Graph Dirichlet energy $\mathcal{E}(u; \Omega_N) = \sum_{i,j} W_{i,j}(u_i - u_j)^2$. -/
noncomputable def graphDirichletEnergy {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) : ℝ :=
  WeightedGraph.dirichletEnergy (adjWeight η ε x) u

lemma graphDirichletEnergy_def {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    graphDirichletEnergy η ε x u = WeightedGraph.dirichletEnergy (adjWeight η ε x) u := rfl

theorem graphDirichletEnergy_eq_sum_rawWeight {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    graphDirichletEnergy η ε x u =
      ∑ i : Fin N, ∑ j : Fin N, rawWeight η ε x i j * (u i - u j) ^ 2 := by
  rw [graphDirichletEnergy_def, WeightedGraph.dirichletEnergy_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · rw [adjWeight_of_ne η ε x hij]

theorem graphDirichletEnergy_nonneg {d N : ℕ} {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {ε : ℝ} (hε : 0 < ε) (x : Fin N → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) :
    0 ≤ graphDirichletEnergy η ε x u :=
  WeightedGraph.dirichletEnergy_nonneg (isGraphWeight_adjWeight hη hε x) u

/-- Constrained graph Dirichlet energy $\mathcal{E}_{\mathrm{con}}(u; D_N) \in [0, \infty]$
taking value $\mathcal{E}(u; \Omega_N)$ when $u_i = y_i$ for all $i \in Z$ and $\infty$
otherwise. -/
noncomputable def constrainedDirichletEnergy {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (Z : Finset (Fin N))
    (y u : Fin N → ℝ) : ℝ≥0∞ := by
  classical
  exact if ∀ i ∈ Z, u i = y i then ENNReal.ofReal (graphDirichletEnergy η ε x u) else ⊤

lemma constrainedDirichletEnergy_def {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (Z : Finset (Fin N)) (y u : Fin N → ℝ) :
    constrainedDirichletEnergy η ε x Z y u = by
      classical
      exact if ∀ i ∈ Z, u i = y i then ENNReal.ofReal (graphDirichletEnergy η ε x u) else ⊤ :=
  rfl

@[simp] theorem constrainedDirichletEnergy_of_eqOn {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {Z : Finset (Fin N)} {y u : Fin N → ℝ}
    (h : ∀ i ∈ Z, u i = y i) :
    constrainedDirichletEnergy η ε x Z y u = ENNReal.ofReal (graphDirichletEnergy η ε x u) := by
  classical
  rw [constrainedDirichletEnergy_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot h).elim

@[simp] theorem constrainedDirichletEnergy_of_not_eqOn {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {Z : Finset (Fin N)} {y u : Fin N → ℝ}
    (h : ¬ ∀ i ∈ Z, u i = y i) :
    constrainedDirichletEnergy η ε x Z y u = ⊤ := by
  classical
  rw [constrainedDirichletEnergy_def]
  exact ite_eq_right_iff.mpr fun hpos ↦ (h hpos).elim

theorem isMinOn_constrainedDirichletEnergy_iff {d N : ℕ} {η : ℝ → ℝ}
    (hη : IsAdmissibleKernel η) {ε : ℝ} (hε : 0 < ε)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (Z : Finset (Fin N)) (y u : Fin N → ℝ) :
    IsMinOn (constrainedDirichletEnergy η ε x Z y) Set.univ u ↔
      (∀ i ∈ Z, u i = y i) ∧
        IsMinOn (graphDirichletEnergy η ε x) {v : Fin N → ℝ | ∀ i ∈ Z, v i = y i} u := by
  constructor
  · intro hmin
    have hbc : ∀ i ∈ Z, u i = y i := by
      let v₀ : Fin N → ℝ := fun i ↦ if i ∈ Z then y i else 0
      have hv₀ : ∀ i ∈ Z, v₀ i = y i := fun i hi ↦ ite_eq_left_iff.mpr (fun hni ↦ (hni hi).elim)
      have hle := isMinOn_iff.mp hmin v₀ (Set.mem_univ v₀)
      rw [constrainedDirichletEnergy_of_eqOn η ε x hv₀] at hle
      by_contra hnot
      rw [constrainedDirichletEnergy_of_not_eqOn η ε x hnot] at hle
      exact ENNReal.coe_ne_top (top_le_iff.mp hle)
    refine ⟨hbc, isMinOn_iff.mpr fun v hv ↦ ?_⟩
    have hle := isMinOn_iff.mp hmin v (Set.mem_univ v)
    rw [constrainedDirichletEnergy_of_eqOn η ε x hbc,
      constrainedDirichletEnergy_of_eqOn η ε x hv] at hle
    exact (ENNReal.ofReal_le_ofReal_iff (graphDirichletEnergy_nonneg hη hε x v)).mp hle
  · rintro ⟨hbc, hmin⟩
    refine isMinOn_iff.mpr fun v _ ↦ ?_
    by_cases hv : ∀ i ∈ Z, v i = y i
    · rw [constrainedDirichletEnergy_of_eqOn η ε x hbc,
        constrainedDirichletEnergy_of_eqOn η ε x hv]
      exact ENNReal.ofReal_le_ofReal (isMinOn_iff.mp hmin v hv)
    · rw [constrainedDirichletEnergy_of_not_eqOn η ε x hv]
      exact le_top

/-- Graph Laplacian $(\mathcal{L}_N(u; \Omega_N))(x_i) = \sum_{j} W_{i,j} (u_i - u_j)$. -/
noncomputable def graphLaplacian {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) (i : Fin N) : ℝ :=
  WeightedGraph.formalLaplacian (adjWeight η ε x) u i

lemma graphLaplacian_def {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) (i : Fin N) :
    graphLaplacian η ε x u i = WeightedGraph.formalLaplacian (adjWeight η ε x) u i := rfl

theorem graphLaplacian_eq_sum_rawWeight {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (u : Fin N → ℝ) (i : Fin N) :
    graphLaplacian η ε x u i = ∑ j : Fin N, rawWeight η ε x i j * (u i - u j) := by
  rw [graphLaplacian_def, WeightedGraph.formalLaplacian_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · rw [adjWeight_of_ne η ε x hij]

/-- Predicate characterizing solutions to the graph Laplace regression problem:
$u_i = y_i$ for $i \in Z$ and $(\mathcal{L}_N u)(x_i) = 0$ for $i \notin Z$. -/
def IsLaplaceRegression {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (Z : Finset (Fin N)) (y u : Fin N → ℝ) : Prop :=
  WeightedGraph.IsDirichletSolution (adjWeight η ε x) Z y u

lemma isLaplaceRegression_def {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (Z : Finset (Fin N)) (y u : Fin N → ℝ) :
    IsLaplaceRegression η ε x Z y u =
      WeightedGraph.IsDirichletSolution (adjWeight η ε x) Z y u := rfl

@[simp, grind =] lemma isLaplaceRegression_iff {d N : ℕ} (η : ℝ → ℝ) (ε : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (Z : Finset (Fin N)) (y u : Fin N → ℝ) :
    IsLaplaceRegression η ε x Z y u ↔
      (∀ i ∈ Z, u i = y i) ∧ ∀ i ∉ Z, graphLaplacian η ε x u i = 0 := by
  rw [isLaplaceRegression_def, WeightedGraph.isDirichletSolution_iff]
  rfl

/-- Variational equivalence: $u$ solves Laplace regression if and only if $u = y$ on $Z$ and
$u$ minimizes the graph Dirichlet energy subject to the boundary constraint on $Z$. -/
theorem isLaplaceRegression_iff_isMinOn_dirichletEnergy {d N : ℕ} {η : ℝ → ℝ}
    (hη : IsAdmissibleKernel η) {ε : ℝ} (hε : 0 < ε)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (Z : Finset (Fin N)) (y u : Fin N → ℝ) :
    IsLaplaceRegression η ε x Z y u ↔
      (∀ i ∈ Z, u i = y i) ∧
        IsMinOn (graphDirichletEnergy η ε x) {v : Fin N → ℝ | ∀ i ∈ Z, v i = y i} u :=
  WeightedGraph.isDirichletSolution_iff_isMinOn_dirichletEnergy
    (isGraphWeight_adjWeight hη hε x) Z y u

/-- Constrained variational equivalence: $u$ solves Laplace regression if and only if $u$
minimizes the extended-valued constrained energy $\mathcal{E}_{\mathrm{con}}(\cdot; D_N)$. -/
theorem isLaplaceRegression_iff_isMinOn_constrainedDirichletEnergy {d N : ℕ} {η : ℝ → ℝ}
    (hη : IsAdmissibleKernel η) {ε : ℝ} (hε : 0 < ε)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (Z : Finset (Fin N)) (y u : Fin N → ℝ) :
    IsLaplaceRegression η ε x Z y u ↔
      IsMinOn (constrainedDirichletEnergy η ε x Z y) Set.univ u :=
  (isLaplaceRegression_iff_isMinOn_dirichletEnergy hη hε x Z y u).trans
    (isMinOn_constrainedDirichletEnergy_iff hη hε x Z y u).symm

/-- Global existence of a Laplace regression solution on any finite point cloud. -/
theorem exists_isLaplaceRegression {d N : ℕ} {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {ε : ℝ} (hε : 0 < ε) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (Z : Finset (Fin N)) (y : Fin N → ℝ) :
    ∃ u : Fin N → ℝ, IsLaplaceRegression η ε x Z y u :=
  WeightedGraph.exists_isDirichletSolution (isGraphWeight_adjWeight hη hε x) Z y

/-- Chosen Laplace regression solution $u(\cdot; D_N)$ for an admissible kernel $\eta$ and
scale $\varepsilon > 0$. -/
noncomputable def laplaceRegression {d N : ℕ} {η : ℝ → ℝ} (hη : IsAdmissibleKernel η)
    {ε : ℝ} (hε : 0 < ε) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (Z : Finset (Fin N)) (y : Fin N → ℝ) : Fin N → ℝ :=
  Classical.choose (exists_isLaplaceRegression hη hε x Z y)

theorem isLaplaceRegression_laplaceRegression {d N : ℕ} {η : ℝ → ℝ}
    (hη : IsAdmissibleKernel η) {ε : ℝ} (hε : 0 < ε)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (Z : Finset (Fin N)) (y : Fin N → ℝ) :
    IsLaplaceRegression η ε x Z y (laplaceRegression hη hε x Z y) :=
  Classical.choose_spec (exists_isLaplaceRegression hη hε x Z y)

/-- Componentwise uniqueness: any two Laplace regression solutions with the same labels on $Z$
agree at every vertex reachable from $Z$ in the support graph of `adjWeight η ε x`. -/
theorem eq_of_isLaplaceRegression_of_reachable {d N : ℕ} {η : ℝ → ℝ}
    (hη : IsAdmissibleKernel η) {ε : ℝ} (hε : 0 < ε)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {Z : Finset (Fin N)} {y u₁ u₂ : Fin N → ℝ}
    (hu₁ : IsLaplaceRegression η ε x Z y u₁) (hu₂ : IsLaplaceRegression η ε x Z y u₂)
    {i : Fin N}
    (hreach : ∃ z ∈ Z, (WeightedGraph.supportGraph (adjWeight η ε x)
      (isGraphWeight_adjWeight hη hε x)).Reachable i z) :
    u₁ i = u₂ i :=
  WeightedGraph.IsDirichletSolution.eq_of_exists_reachable hu₁ hu₂ hreach

theorem laplaceRegression_eq_of_reachable {d N : ℕ} {η : ℝ → ℝ}
    (hη : IsAdmissibleKernel η) {ε : ℝ} (hε : 0 < ε)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {Z : Finset (Fin N)} {y u : Fin N → ℝ}
    (hu : IsLaplaceRegression η ε x Z y u) {i : Fin N}
    (hreach : ∃ z ∈ Z, (WeightedGraph.supportGraph (adjWeight η ε x)
      (isGraphWeight_adjWeight hη hε x)).Reachable i z) :
    laplaceRegression hη hε x Z y i = u i :=
  eq_of_isLaplaceRegression_of_reachable hη hε
    (isLaplaceRegression_laplaceRegression hη hε x Z y) hu hreach

/-- Global uniqueness when the support graph is connected and $Z$ is nonempty. -/
theorem eq_of_isLaplaceRegression_of_connected {d N : ℕ} {η : ℝ → ℝ}
    (hη : IsAdmissibleKernel η) {ε : ℝ} (hε : 0 < ε)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {Z : Finset (Fin N)} (hZ : Z.Nonempty)
    (hconn : (WeightedGraph.supportGraph (adjWeight η ε x)
      (isGraphWeight_adjWeight hη hε x)).Connected)
    {y u₁ u₂ : Fin N → ℝ} (hu₁ : IsLaplaceRegression η ε x Z y u₁)
    (hu₂ : IsLaplaceRegression η ε x Z y u₂) :
    u₁ = u₂ := by
  ext i
  obtain ⟨z, hz⟩ := hZ
  exact eq_of_isLaplaceRegression_of_reachable hη hε hu₁ hu₂ ⟨z, hz, hconn.preconnected i z⟩

theorem laplaceRegression_eq_of_connected {d N : ℕ} {η : ℝ → ℝ}
    (hη : IsAdmissibleKernel η) {ε : ℝ} (hε : 0 < ε)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {Z : Finset (Fin N)} (hZ : Z.Nonempty)
    (hconn : (WeightedGraph.supportGraph (adjWeight η ε x)
      (isGraphWeight_adjWeight hη hε x)).Connected)
    {y u : Fin N → ℝ} (hu : IsLaplaceRegression η ε x Z y u) :
    laplaceRegression hη hε x Z y = u :=
  eq_of_isLaplaceRegression_of_connected hη hε hZ hconn
    (isLaplaceRegression_laplaceRegression hη hε x Z y) hu

theorem IsLaplaceRegression.congr_boundary {d N : ℕ} {η : ℝ → ℝ} {ε : ℝ}
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {Z : Finset (Fin N)} {y₁ y₂ u : Fin N → ℝ}
    (h : ∀ i ∈ Z, y₁ i = y₂ i) (hu : IsLaplaceRegression η ε x Z y₁ u) :
    IsLaplaceRegression η ε x Z y₂ u := by
  rw [isLaplaceRegression_iff] at hu ⊢
  exact ⟨fun i hi ↦ (hu.1 i hi).trans (h i hi), hu.2⟩

/-- Binary Graph Laplacian classifier $v(x_i) = \mathbf{1}_{u(x_i) \ge 1/2}$. -/
noncomputable def glClassifier {N : ℕ} (u : Fin N → ℝ) (i : Fin N) : ℝ :=
  if 1 / 2 ≤ u i then 1 else 0

lemma glClassifier_def {N : ℕ} (u : Fin N → ℝ) (i : Fin N) :
    glClassifier u i = if 1 / 2 ≤ u i then 1 else 0 := rfl

@[simp, grind =] lemma glClassifier_apply {N : ℕ} (u : Fin N → ℝ) (i : Fin N) :
    glClassifier u i = if 1 / 2 ≤ u i then 1 else 0 := rfl

theorem glClassifier_eq_one_iff {N : ℕ} (u : Fin N → ℝ) (i : Fin N) :
    glClassifier u i = 1 ↔ 1 / 2 ≤ u i := by
  rw [glClassifier_def]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

theorem glClassifier_eq_zero_iff {N : ℕ} (u : Fin N → ℝ) (i : Fin N) :
    glClassifier u i = 0 ↔ u i < 1 / 2 := by
  rw [glClassifier_def]
  split_ifs with h
  · exact iff_of_false one_ne_zero (not_lt.mpr h)
  · exact iff_of_true rfl (lt_of_not_ge h)

theorem glClassifier_mem_zero_one {N : ℕ} (u : Fin N → ℝ) (i : Fin N) :
    glClassifier u i = 0 ∨ glClassifier u i = 1 := by
  rw [glClassifier_def]; split_ifs <;> simp

theorem abs_sub_glClassifier_pos_iff {N : ℕ} (u v : Fin N → ℝ) (i j : Fin N) :
    0 < |glClassifier u i - glClassifier v j| ↔ glClassifier u i ≠ glClassifier v j :=
  abs_sub_pos

theorem glClassifier_eq_of_abs_sub_le {N : ℕ} {u v : Fin N → ℝ} {i j : Fin N}
    {l δ : ℝ} (hu : |u i - l| ≤ δ) (hv : |v j - l| ≤ δ)
    (hl : l < 1 / 2 - δ ∨ 1 / 2 + δ ≤ l) :
    glClassifier u i = glClassifier v j := by
  rcases hl with hl_lo | hl_hi
  · have hu_lt : u i < 1 / 2 := by linarith [(abs_le.mp hu).2]
    have hv_lt : v j < 1 / 2 := by linarith [(abs_le.mp hv).2]
    rw [(glClassifier_eq_zero_iff u i).mpr hu_lt, (glClassifier_eq_zero_iff v j).mpr hv_lt]
  · have hu_ge : 1 / 2 ≤ u i := by linarith [(abs_le.mp hu).1]
    have hv_ge : 1 / 2 ≤ v j := by linarith [(abs_le.mp hv).1]
    rw [(glClassifier_eq_one_iff u i).mpr hu_ge, (glClassifier_eq_one_iff v j).mpr hv_ge]

end GraphSetup

/-! ### 3. Thickened Boundary, Robustness Radius, McShane Extension, and Stability -/

section BoundaryRegions

/-- Thickened boundary
$\partial_r \Omega = \{x \in \Omega : \mathrm{dist}(x, \partial\Omega) < r\}$. -/
def thickenedBoundary {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ Ω | Metric.infDist x (frontier Ω) < r}

lemma thickenedBoundary_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    thickenedBoundary Ω r = {x ∈ Ω | Metric.infDist x (frontier Ω) < r} := rfl

@[simp, grind =] lemma mem_thickenedBoundary {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {r : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ thickenedBoundary Ω r ↔ x ∈ Ω ∧ Metric.infDist x (frontier Ω) < r := Iff.rfl

theorem thickenedBoundary_subset {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    thickenedBoundary Ω r ⊆ Ω := fun _ hx ↦ hx.1

theorem thickenedBoundary_mono {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : thickenedBoundary Ω r₁ ⊆ thickenedBoundary Ω r₂ :=
  fun _ hx ↦ ⟨hx.1, hx.2.trans_le h⟩

theorem isOpen_thickenedBoundary {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsOpen Ω) (r : ℝ) : IsOpen (thickenedBoundary Ω r) :=
  hΩ.inter (isOpen_lt (Metric.continuous_infDist_pt (frontier Ω)) continuous_const)

theorem measurableSet_thickenedBoundary {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (r : ℝ) : MeasurableSet (thickenedBoundary Ω r) :=
  hΩ.inter
    (measurableSet_lt (Metric.continuous_infDist_pt (frontier Ω)).measurable measurable_const)

/-- Interior region $\Omega \setminus \partial_r \Omega =
\{x \in \Omega : r \le \mathrm{dist}(x, \partial\Omega)\}$. -/
def interiorRegion {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ Ω | r ≤ Metric.infDist x (frontier Ω)}

lemma interiorRegion_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    interiorRegion Ω r = {x ∈ Ω | r ≤ Metric.infDist x (frontier Ω)} := rfl

@[simp, grind =] lemma mem_interiorRegion {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {r : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ interiorRegion Ω r ↔ x ∈ Ω ∧ r ≤ Metric.infDist x (frontier Ω) := Iff.rfl

theorem interiorRegion_subset {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    interiorRegion Ω r ⊆ Ω := fun _ hx ↦ hx.1

theorem interiorRegion_anti {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) : interiorRegion Ω r₂ ⊆ interiorRegion Ω r₁ :=
  fun _ hx ↦ ⟨hx.1, h.trans hx.2⟩

theorem interiorRegion_eq_diff_thickenedBoundary {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (r : ℝ) :
    interiorRegion Ω r = Ω \ thickenedBoundary Ω r := by
  ext x
  simp only [mem_interiorRegion, Set.mem_sdiff, mem_thickenedBoundary, not_and, not_lt]
  exact ⟨fun ⟨hx, hr⟩ ↦ ⟨hx, fun _ ↦ hr⟩, fun ⟨hx, hr⟩ ↦ ⟨hx, hr hx⟩⟩

theorem measurableSet_interiorRegion {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω) (r : ℝ) : MeasurableSet (interiorRegion Ω r) := by
  rw [interiorRegion_eq_diff_thickenedBoundary]
  exact hΩ.diff (measurableSet_thickenedBoundary hΩ r)

theorem ball_subset_of_mem_interiorRegion {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsAdmissibleDomain Ω) {r : ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ interiorRegion Ω r) : Metric.ball x r ⊆ Ω := by
  intro y hy
  by_contra hyΩ
  have hdist_compl : Metric.infDist x Ωᶜ ≤ dist x y := Metric.infDist_le_dist_of_mem hyΩ
  rw [← hΩ.infDist_frontier_eq_compl hx.1] at hdist_compl
  have hyx : dist x y < r := by simpa [dist_comm] using Metric.mem_ball.mp hy
  linarith [hx.2]

theorem mem_interiorRegion_of_dist_le {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsAdmissibleDomain Ω) {r₁ r₂ : ℝ} (hr₂ : 0 ≤ r₂)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ interiorRegion Ω (r₁ + r₂))
    (hxy : dist x y < r₁) : y ∈ interiorRegion Ω r₂ := by
  have htri : Metric.infDist x (frontier Ω) ≤ Metric.infDist y (frontier Ω) + dist x y :=
    Metric.infDist_le_infDist_add_dist
  refine ⟨ball_subset_of_mem_interiorRegion hΩ hx ?_, by linarith [hx.2, hxy, htri]⟩
  rw [Metric.mem_ball, dist_comm]
  linarith [hxy, hr₂]

end BoundaryRegions

section RobustnessRadius

/-- The $\delta$-robustness radius
$\mathcal{R}_\delta(\Omega', \mathrm{strat}, D_N) \in [0, \infty]$
restricted to target evaluation indices $j$ with $x_j \in \Omega'$. This equals the infimum of
perturbation radii $r > 0$ at which some admissible perturbation $\hat{x}$ with
$\mathrm{dist}(x_j, \hat{x}_j) < r$ for all $j$ alters the prediction at some $x_j \in \Omega'$ by
strictly more than $\delta$. -/
noncomputable def robustnessRadius {d N : ℕ}
    (Ω' : Set (EuclideanSpace ℝ (Fin d)))
    (strat : (Fin N → EuclideanSpace ℝ (Fin d)) → Finset (Fin N) → (Fin N → ℝ) → Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (Z : Finset (Fin N)) (y : Fin N → ℝ)
    (δ : ℝ) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | 0 < r ∧
    ∃ xHat : Fin N → EuclideanSpace ℝ (Fin d),
      (∀ j, ENNReal.ofReal (dist (x j) (xHat j)) < r) ∧
      ∃ j, x j ∈ Ω' ∧ δ < |strat x Z y j - strat xHat Z y j|}

lemma robustnessRadius_def {d N : ℕ}
    (Ω' : Set (EuclideanSpace ℝ (Fin d)))
    (strat : (Fin N → EuclideanSpace ℝ (Fin d)) → Finset (Fin N) → (Fin N → ℝ) → Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (Z : Finset (Fin N)) (y : Fin N → ℝ) (δ : ℝ) :
    robustnessRadius Ω' strat x Z y δ =
      sInf {r : ℝ≥0∞ | 0 < r ∧
        ∃ xHat : Fin N → EuclideanSpace ℝ (Fin d),
          (∀ j, ENNReal.ofReal (dist (x j) (xHat j)) < r) ∧
          ∃ j, x j ∈ Ω' ∧ δ < |strat x Z y j - strat xHat Z y j|} := rfl

/-- Literal reading of the robustness radius formula in the source paper, where the outer
quantifier ranges over $x_i \in \Omega_N \cap \Omega'$ and the evaluation supremum inside ranges
over all $j \in \mathrm{Fin}\,N$ (including indices outside $\Omega'$). -/
noncomputable def paperLiteralRobustnessRadius {d N : ℕ}
    (Ω' : Set (EuclideanSpace ℝ (Fin d)))
    (strat : (Fin N → EuclideanSpace ℝ (Fin d)) → Finset (Fin N) → (Fin N → ℝ) → Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (Z : Finset (Fin N)) (y : Fin N → ℝ)
    (δ : ℝ) : ℝ≥0∞ :=
  sInf {r : ℝ≥0∞ | 0 < r ∧
    ∀ i : Fin N, x i ∈ Ω' →
      ∃ xHat : Fin N → EuclideanSpace ℝ (Fin d),
        (∀ j, ENNReal.ofReal (dist (x j) (xHat j)) < r) ∧
        ∃ j : Fin N, δ < |strat x Z y j - strat xHat Z y j|}

lemma paperLiteralRobustnessRadius_def {d N : ℕ}
    (Ω' : Set (EuclideanSpace ℝ (Fin d)))
    (strat : (Fin N → EuclideanSpace ℝ (Fin d)) → Finset (Fin N) → (Fin N → ℝ) → Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (Z : Finset (Fin N)) (y : Fin N → ℝ) (δ : ℝ) :
    paperLiteralRobustnessRadius Ω' strat x Z y δ =
      sInf {r : ℝ≥0∞ | 0 < r ∧
        ∀ i : Fin N, x i ∈ Ω' →
          ∃ xHat : Fin N → EuclideanSpace ℝ (Fin d),
            (∀ j, ENNReal.ofReal (dist (x j) (xHat j)) < r) ∧
            ∃ j : Fin N, δ < |strat x Z y j - strat xHat Z y j|} := rfl

theorem paperLiteralRobustnessRadius_le_robustnessRadius {d N : ℕ}
    (Ω' : Set (EuclideanSpace ℝ (Fin d)))
    (strat : (Fin N → EuclideanSpace ℝ (Fin d)) → Finset (Fin N) → (Fin N → ℝ) → Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (Z : Finset (Fin N)) (y : Fin N → ℝ) (δ : ℝ) :
    paperLiteralRobustnessRadius Ω' strat x Z y δ ≤ robustnessRadius Ω' strat x Z y δ := by
  rw [paperLiteralRobustnessRadius_def, robustnessRadius_def]
  refine sInf_le_sInf fun r ⟨hr0, xHat, hdist, j, _, hδ⟩ ↦ ⟨hr0, fun _ _ ↦ ⟨xHat, hdist, j, hδ⟩⟩

theorem robustnessRadius_eq_sInf_forall_of_exists_mem {d N : ℕ}
    {Ω' : Set (EuclideanSpace ℝ (Fin d))}
    (strat : (Fin N → EuclideanSpace ℝ (Fin d)) → Finset (Fin N) → (Fin N → ℝ) → Fin N → ℝ)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hx : ∃ i : Fin N, x i ∈ Ω')
    (Z : Finset (Fin N)) (y : Fin N → ℝ) (δ : ℝ) :
    robustnessRadius Ω' strat x Z y δ =
      sInf {r : ℝ≥0∞ | 0 < r ∧
        ∀ i : Fin N, x i ∈ Ω' →
          ∃ xHat : Fin N → EuclideanSpace ℝ (Fin d),
            (∀ j, ENNReal.ofReal (dist (x j) (xHat j)) < r) ∧
            ∃ j, x j ∈ Ω' ∧ δ < |strat x Z y j - strat xHat Z y j|} := by
  rw [robustnessRadius_def]
  congr 1
  ext r
  obtain ⟨i₀, hi₀⟩ := hx
  exact ⟨fun ⟨hr, h⟩ ↦ ⟨hr, fun _ _ ↦ h⟩, fun ⟨hr, h⟩ ↦ ⟨hr, h i₀ hi₀⟩⟩

theorem robustnessRadius_eq_top_of_disjoint {d N : ℕ}
    {Ω' : Set (EuclideanSpace ℝ (Fin d))}
    (strat : (Fin N → EuclideanSpace ℝ (Fin d)) → Finset (Fin N) → (Fin N → ℝ) → Fin N → ℝ)
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (hx : ∀ i : Fin N, x i ∉ Ω')
    (Z : Finset (Fin N)) (y : Fin N → ℝ) (δ : ℝ) :
    robustnessRadius Ω' strat x Z y δ = ⊤ := by
  rw [robustnessRadius_def]
  have hempty : {r : ℝ≥0∞ | 0 < r ∧
      ∃ xHat : Fin N → EuclideanSpace ℝ (Fin d),
        (∀ j, ENNReal.ofReal (dist (x j) (xHat j)) < r) ∧
        ∃ j, x j ∈ Ω' ∧ δ < |strat x Z y j - strat xHat Z y j|} = ∅ := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
    intro _ _ _ j hj _
    exact hx j hj
  rw [hempty, sInf_empty]

theorem le_robustnessRadius_iff {d N : ℕ}
    {Ω' : Set (EuclideanSpace ℝ (Fin d))}
    {strat : (Fin N → EuclideanSpace ℝ (Fin d)) → Finset (Fin N) → (Fin N → ℝ) → Fin N → ℝ}
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {Z : Finset (Fin N)} {y : Fin N → ℝ}
    {δ : ℝ} {r₀ : ℝ≥0∞} :
    r₀ ≤ robustnessRadius Ω' strat x Z y δ ↔
      ∀ r : ℝ≥0∞, 0 < r → r < r₀ →
        ∀ xHat : Fin N → EuclideanSpace ℝ (Fin d),
          (∀ j, ENNReal.ofReal (dist (x j) (xHat j)) < r) →
          ∀ j, x j ∈ Ω' → |strat x Z y j - strat xHat Z y j| ≤ δ := by
  rw [robustnessRadius_def]
  constructor
  · intro hle r hr0 hrr₀ xHat hdist j hj
    by_contra hlt
    push Not at hlt
    have hmem : r ∈ {r : ℝ≥0∞ | 0 < r ∧
        ∃ xHat : Fin N → EuclideanSpace ℝ (Fin d),
          (∀ j, ENNReal.ofReal (dist (x j) (xHat j)) < r) ∧
          ∃ j, x j ∈ Ω' ∧ δ < |strat x Z y j - strat xHat Z y j|} :=
      ⟨hr0, xHat, hdist, j, hj, hlt⟩
    exact absurd (hle.trans (sInf_le hmem)) (not_le_of_gt hrr₀)
  · intro hforall
    refine le_sInf fun r ⟨hr0, xHat, hdist, j, hj, hδ⟩ ↦ ?_
    by_contra hlt
    push Not at hlt
    exact absurd (hforall r hr0 hlt xHat hdist j hj) (not_le_of_gt hδ)

theorem le_robustnessRadius_of_ball_bound {d N : ℕ}
    {Ω' : Set (EuclideanSpace ℝ (Fin d))}
    {strat : (Fin N → EuclideanSpace ℝ (Fin d)) → Finset (Fin N) → (Fin N → ℝ) → Fin N → ℝ}
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {Z : Finset (Fin N)} {y : Fin N → ℝ}
    {δ r₀ : ℝ}
    (hbound : ∀ xHat : Fin N → EuclideanSpace ℝ (Fin d),
      (∀ j, dist (x j) (xHat j) < r₀) →
      ∀ j, x j ∈ Ω' → |strat x Z y j - strat xHat Z y j| ≤ δ) :
    ENNReal.ofReal r₀ ≤ robustnessRadius Ω' strat x Z y δ := by
  refine le_robustnessRadius_iff.mpr fun r hr0 hrr₀ xHat hdist j hj ↦ ?_
  refine hbound xHat (fun k ↦ ?_) j hj
  have hlt : ENNReal.ofReal (dist (x k) (xHat k)) < ENNReal.ofReal r₀ := (hdist k).trans hrr₀
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg dist_nonneg).mp hlt

/-- Separation witness between `paperLiteralRobustnessRadius` and `robustnessRadius`: on the
admissible ball $B(0, 2) \subset \mathbb{R}^3$ with the admissible tent kernel and binary
GL classifier, there exists a 3-point sample with a point in $\Omega' = B(0, 1/2)$ whose
predictions on $\Omega'$ are unconditionally invariant (`robustnessRadius = ⊤`) while
`paperLiteralRobustnessRadius = 0` due to an unlabeled point on the decision boundary outside
$\Omega'$. -/
theorem exists_paperLiteralRobustnessRadius_zero_lt_robustnessRadius :
    ∃ (Ω Ω' : Set (EuclideanSpace ℝ (Fin 3))) (η : ℝ → ℝ) (hη : IsAdmissibleKernel η)
      (x : Fin 3 → EuclideanSpace ℝ (Fin 3)) (Z : Finset (Fin 3)) (y : Fin 3 → ℝ),
      IsAdmissibleDomain Ω ∧ Ω' ⊆ Ω ∧ (∃ i, x i ∈ Ω') ∧
        let strat := fun x' Z' y' ↦ glClassifier (laplaceRegression hη one_pos x' Z' y')
        paperLiteralRobustnessRadius Ω' strat x Z y 0 = 0 ∧
        robustnessRadius Ω' strat x Z y 0 = ⊤ := by
  let Ω : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 2
  let Ω' : Set (EuclideanSpace ℝ (Fin 3)) := Metric.ball 0 (1 / 2)
  let η : ℝ → ℝ := fun t ↦ if t < 0 then 0 else max 0 (2 - t)
  have hη : IsAdmissibleKernel η := isAdmissibleKernel_tent
  let p₀ : EuclideanSpace ℝ (Fin 3) := 0
  let p₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3 / 2, 0, 0]
  let p₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3 / 4, 0, 0]
  let x : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![p₀, p₁, p₂]
  let Z : Finset (Fin 3) := {0, 1}
  let y : Fin 3 → ℝ := ![0, 1, 0]
  have hp₀_mem : x 0 ∈ Ω' := by simp [Ω', x, p₀]
  have hp₁_not : x 1 ∉ Ω' := by
    simp only [Ω', x, p₁, Metric.mem_ball, dist_zero_right, not_lt, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    norm_num
  have hp₂_not : x 2 ∉ Ω' := by
    simp only [Ω', x, p₂, Metric.mem_ball, dist_zero_right, not_lt, Matrix.cons_val_two]
    rw [← sq_le_sq₀ (by norm_num) (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    norm_num
  refine ⟨Ω, Ω', η, hη, x, Z, y, isAdmissibleDomain_ball3 0 (by norm_num),
    Metric.ball_subset_ball (by norm_num), ⟨0, hp₀_mem⟩, ?_⟩
  dsimp only
  set strat := fun x' Z' y' ↦ glClassifier (laplaceRegression hη one_pos x' Z' y')
  have hrob_top : robustnessRadius Ω' strat x Z y 0 = ⊤ := by
    rw [eq_top_iff, le_robustnessRadius_iff]
    intro r _ _ xHat _ j hj
    have hj0 : j = 0 := by
      fin_cases j
      · rfl
      · exact absurd hj hp₁_not
      · exact absurd hj hp₂_not
    subst hj0
    have hz0 : (0 : Fin 3) ∈ Z := by simp [Z]
    have hu : laplaceRegression hη one_pos x Z y 0 = y 0 :=
      (isLaplaceRegression_iff η 1 x Z y _).mp
        (isLaplaceRegression_laplaceRegression hη one_pos x Z y) |>.1 0 hz0
    have huHat : laplaceRegression hη one_pos xHat Z y 0 = y 0 :=
      (isLaplaceRegression_iff η 1 xHat Z y _).mp
        (isLaplaceRegression_laplaceRegression hη one_pos xHat Z y) |>.1 0 hz0
    simp [strat, hu, huHat]
  have hlit_zero : paperLiteralRobustnessRadius Ω' strat x Z y 0 = 0 := by
    rw [paperLiteralRobustnessRadius_def]
    by_contra hne
    have hpos : 0 < sInf {r : ℝ≥0∞ | 0 < r ∧ ∀ i : Fin 3, x i ∈ Ω' →
        ∃ xHat : Fin 3 → EuclideanSpace ℝ (Fin 3),
          (∀ j, ENNReal.ofReal (dist (x j) (xHat j)) < r) ∧
          ∃ j : Fin 3, 0 < |strat x Z y j - strat xHat Z y j|} :=
      pos_iff_ne_zero.mpr hne
    set S := {r : ℝ≥0∞ | 0 < r ∧ ∀ i : Fin 3, x i ∈ Ω' →
        ∃ xHat : Fin 3 → EuclideanSpace ℝ (Fin 3),
          (∀ j, ENNReal.ofReal (dist (x j) (xHat j)) < r) ∧
          ∃ j : Fin 3, 0 < |strat x Z y j - strat xHat Z y j|}
    let r : ℝ≥0∞ := min (sInf S / 2) 1
    have hr_pos : 0 < r := by
      refine lt_min ?_ zero_lt_one
      rcases eq_or_ne (sInf S) ⊤ with htop | hntop
      · simp [htop]
      · exact ENNReal.div_pos hpos.ne' (by norm_num)
    have hr_lt : r < sInf S := by
      rcases eq_or_ne (sInf S) ⊤ with htop | hntop
      · exact (min_le_right _ _).trans_lt (htop ▸ ENNReal.one_lt_top)
      · exact (min_le_left _ _).trans_lt (ENNReal.half_lt_self hpos.ne' hntop)
    have hr_le_one : r ≤ 1 := min_le_right _ _
    have hr_ntop : r ≠ ⊤ := (hr_le_one.trans_lt ENNReal.one_lt_top).ne
    let δ₀ : ℝ := min (ENNReal.toReal r / 2) (1 / 4)
    have hr_toReal_pos : 0 < ENNReal.toReal r := ENNReal.toReal_pos hr_pos.ne' hr_ntop
    have hδ₀_pos : 0 < δ₀ := lt_min (half_pos hr_toReal_pos) (by norm_num)
    have hδ₀_lt_r : ENNReal.ofReal δ₀ < r := by
      have h1 : δ₀ < ENNReal.toReal r := (min_le_left _ _).trans_lt (half_lt_self hr_toReal_pos)
      rw [← ENNReal.ofReal_toReal hr_ntop]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hδ₀_pos.le).mpr h1
    have hδ₀_le_qtr : δ₀ ≤ 1 / 4 := min_le_right _ _
    let p₀Hat : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![δ₀, 0, 0]
    let xHat : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![p₀Hat, p₁, p₂]
    have hdist_all : ∀ j, ENNReal.ofReal (dist (x j) (xHat j)) < r := by
      intro j
      fin_cases j
      · have hdist0 : dist p₀ p₀Hat = δ₀ := by
          rw [dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hδ₀_pos.le, EuclideanSpace.norm_sq_eq,
            Fin.sum_univ_three]
          simp [p₀, p₀Hat, Real.norm_eq_abs, sq_abs]
        simpa [x, xHat, hdist0] using hδ₀_lt_r
      · simpa [x, xHat, p₁] using hr_pos
      · simpa [x, xHat, p₂] using hr_pos
    have hw_x : ‖x 2 - x 0‖ = 3 / 4 ∧ ‖x 2 - x 1‖ = 3 / 4 := by
      have h0 : ‖p₂ - p₀‖ = 3 / 4 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_three]
        simp [p₂, p₀]
      have h1 : ‖p₂ - p₁‖ = 3 / 4 := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_three]
        simp [p₂, p₁]; norm_num
      exact ⟨h0, h1⟩
    have hw_xHat : ‖xHat 2 - xHat 0‖ = 3 / 4 - δ₀ ∧ ‖xHat 2 - xHat 1‖ = 3 / 4 := by
      have h0 : ‖p₂ - p₀Hat‖ = 3 / 4 - δ₀ := by
        rw [← sq_eq_sq₀ (norm_nonneg _) (by linarith), EuclideanSpace.norm_sq_eq,
          Fin.sum_univ_three]
        simp [p₂, p₀Hat]
      exact ⟨h0, hw_x.2⟩
    have hlap_x := isLaplaceRegression_laplaceRegression hη one_pos x Z y
    have hlap_xHat := isLaplaceRegression_laplaceRegression hη one_pos xHat Z y
    have h2nZ : (2 : Fin 3) ∉ Z := by decide
    have hu0 : laplaceRegression hη one_pos x Z y 0 = 0 := by
      simpa [y] using ((isLaplaceRegression_iff η 1 x Z y _).mp hlap_x).1 0 (by simp [Z])
    have hu1 : laplaceRegression hη one_pos x Z y 1 = 1 := by
      simpa [y] using ((isLaplaceRegression_iff η 1 x Z y _).mp hlap_x).1 1 (by simp [Z])
    have hu2_lap := ((isLaplaceRegression_iff η 1 x Z y _).mp hlap_x).2 2 h2nZ
    rw [graphLaplacian_eq_sum_rawWeight, Fin.sum_univ_three, rawWeight_apply, rawWeight_apply,
      rawWeight_apply, hw_x.1, hw_x.2, hu0, hu1] at hu2_lap
    simp only [one_pow, inv_one, div_one, sub_self, mul_zero, add_zero, one_mul, η] at hu2_lap
    have hu2 : laplaceRegression hη one_pos x Z y 2 = 1 / 2 := by
      norm_num at hu2_lap; linarith
    have huHat0 : laplaceRegression hη one_pos xHat Z y 0 = 0 := by
      simpa [y] using ((isLaplaceRegression_iff η 1 xHat Z y _).mp hlap_xHat).1 0 (by simp [Z])
    have huHat1 : laplaceRegression hη one_pos xHat Z y 1 = 1 := by
      simpa [y] using ((isLaplaceRegression_iff η 1 xHat Z y _).mp hlap_xHat).1 1 (by simp [Z])
    have huHat2_lap := ((isLaplaceRegression_iff η 1 xHat Z y _).mp hlap_xHat).2 2 h2nZ
    rw [graphLaplacian_eq_sum_rawWeight, Fin.sum_univ_three, rawWeight_apply, rawWeight_apply,
      rawWeight_apply, hw_xHat.1, hw_xHat.2, huHat0, huHat1] at huHat2_lap
    simp only [one_pow, inv_one, div_one, sub_self, mul_zero, add_zero, one_mul, η] at huHat2_lap
    rw [ite_eq_right_iff.mpr (fun hlt ↦ (not_lt.mpr (by linarith) hlt).elim),
      ite_eq_right_iff.mpr (fun hlt ↦ (not_lt.mpr (by norm_num) hlt).elim),
      max_eq_right (by linarith), max_eq_right (by norm_num)] at huHat2_lap
    have huHat2_lt : laplaceRegression hη one_pos xHat Z y 2 < 1 / 2 := by nlinarith
    have hc1 : strat x Z y 2 = 1 := (glClassifier_eq_one_iff _ 2).mpr (by linarith)
    have hc2 : strat xHat Z y 2 = 0 := (glClassifier_eq_zero_iff _ 2).mpr huHat2_lt
    have hr_mem : r ∈ S := ⟨hr_pos, fun _ _ ↦ ⟨xHat, hdist_all, 2, by rw [hc1, hc2]; norm_num⟩⟩
    exact absurd (sInf_le hr_mem) (not_le_of_gt hr_lt)
  exact ⟨hlit_zero, hrob_top⟩

end RobustnessRadius

section McShaneAndStability

theorem exists_mcShaneExtend {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Ω.Nonempty) {L : ℝ≥0} {ℓ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hℓ : LipschitzOnWith L ℓ Ω) :
    ∃ g : EuclideanSpace ℝ (Fin d) → ℝ, LipschitzWith L g ∧ ∀ x ∈ Ω, g x = ℓ x := by
  have : Nonempty Ω := hΩ.to_subtype
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ ⨅ y : Ω, ℓ y.1 + (L : ℝ) * dist x y.1
  have hbdd : ∀ x, BddBelow (Set.range fun y : Ω ↦ ℓ y.1 + (L : ℝ) * dist x y.1) := fun x ↦ by
    obtain ⟨z, hz⟩ := hΩ
    refine ⟨ℓ z - (L : ℝ) * dist x z, ?_⟩
    rintro _ ⟨y, rfl⟩
    dsimp only
    rw [sub_le_iff_le_add, add_assoc, ← mul_add, add_comm (dist x y.1)]
    calc ℓ z ≤ ℓ y.1 + (L : ℝ) * dist z y.1 := hℓ.le_add_mul hz y.2
      _ ≤ ℓ y.1 + (L : ℝ) * (dist x z + dist x y.1) := by
          gcongr
          exact dist_triangle_left z y.1 x
  refine ⟨g, LipschitzWith.of_le_add_mul L fun x₁ x₂ ↦ ?_, fun x hx ↦ ?_⟩
  · rw [← sub_le_iff_le_add]
    refine le_ciInf fun y ↦ ?_
    rw [sub_le_iff_le_add]
    calc g x₁ ≤ ℓ y.1 + (L : ℝ) * dist x₁ y.1 := ciInf_le (hbdd x₁) y
      _ ≤ ℓ y.1 + (L : ℝ) * dist x₂ y.1 + (L : ℝ) * dist x₁ x₂ := by
          rw [add_assoc, ← mul_add, add_comm (dist x₂ y.1)]
          gcongr
          exact dist_triangle x₁ x₂ y.1
  · refine le_antisymm ?_ (le_ciInf fun y ↦ hℓ.le_add_mul hx y.2)
    simpa only [add_zero, mul_zero, dist_self] using ciInf_le (hbdd x) ⟨x, hx⟩

/-- McShane–Whitney Lipschitz extension of a $L$-Lipschitz function $\ell : \Omega \to \mathbb{R}$
from a nonempty domain $\Omega$ to all of $\mathbb{R}^d$. -/
noncomputable def mcShaneExtend {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Ω.Nonempty) {L : ℝ≥0} {ℓ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hℓ : LipschitzOnWith L ℓ Ω) : EuclideanSpace ℝ (Fin d) → ℝ :=
  Classical.choose (exists_mcShaneExtend hΩ hℓ)

theorem mcShaneExtend_eq_of_mem {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Ω.Nonempty) {L : ℝ≥0} {ℓ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hℓ : LipschitzOnWith L ℓ Ω) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    mcShaneExtend hΩ hℓ x = ℓ x :=
  (Classical.choose_spec (exists_mcShaneExtend hΩ hℓ)).2 x hx

theorem lipschitzWith_mcShaneExtend {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Ω.Nonempty) {L : ℝ≥0} {ℓ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hℓ : LipschitzOnWith L ℓ Ω) :
    LipschitzWith L (mcShaneExtend hΩ hℓ) :=
  (Classical.choose_spec (exists_mcShaneExtend hΩ hℓ)).1

/-- Componentwise Laplace stability: if $\hat{u}$ and $\hat{w}$ solve the graph Dirichlet problem on
$\hat{x}$ with labels $\ell(x_i)$ and $\ell(\hat{x}_i)$ on $Z$, respectively, and vertex $i$ is
reachable from $Z$ in the support graph on $\hat{x}$, then $|\hat{u}_i - \hat{w}_i| \le L r$. -/
theorem laplaceRegression_sub_le_of_reachable {d N : ℕ} {η : ℝ → ℝ}
    (hη : IsAdmissibleKernel η) {ε : ℝ} (hε : 0 < ε)
    {x xHat : Fin N → EuclideanSpace ℝ (Fin d)} {Z : Finset (Fin N)}
    {L : ℝ≥0} {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : LipschitzWith L ℓ)
    {r : ℝ} (hr : ∀ z ∈ Z, dist (x z) (xHat z) ≤ r)
    {uHat wHat : Fin N → ℝ}
    (huHat : IsLaplaceRegression η ε xHat Z (fun j ↦ ℓ (x j)) uHat)
    (hwHat : IsLaplaceRegression η ε xHat Z (fun j ↦ ℓ (xHat j)) wHat)
    {i : Fin N}
    (hreach : ∃ z ∈ Z, (WeightedGraph.supportGraph (adjWeight η ε xHat)
      (isGraphWeight_adjWeight hη hε xHat)).Reachable i z) :
    |uHat i - wHat i| ≤ (L : ℝ) * r := by
  have hstab := WeightedGraph.IsDirichletSolution.abs_sub_le_sup'_of_exists_reachable
    huHat hwHat hreach
  refine hstab.trans (Finset.sup'_le _ _ fun z hz ↦ ?_)
  have hlip : |ℓ (x z) - ℓ (xHat z)| ≤ (L : ℝ) * dist (x z) (xHat z) := by
    simpa only [Real.dist_eq] using hℓ.dist_le_mul (x z) (xHat z)
  exact hlip.trans (mul_le_mul_of_nonneg_left (hr z hz) L.coe_nonneg)

/-- Global Laplace stability on connected perturbed graphs when $Z$ is nonempty. -/
theorem laplaceRegression_sub_le_of_connected {d N : ℕ} {η : ℝ → ℝ}
    (hη : IsAdmissibleKernel η) {ε : ℝ} (hε : 0 < ε)
    {x xHat : Fin N → EuclideanSpace ℝ (Fin d)} {Z : Finset (Fin N)} (hZ : Z.Nonempty)
    (hconn : (WeightedGraph.supportGraph (adjWeight η ε xHat)
      (isGraphWeight_adjWeight hη hε xHat)).Connected)
    {L : ℝ≥0} {ℓ : EuclideanSpace ℝ (Fin d) → ℝ} (hℓ : LipschitzWith L ℓ)
    {r : ℝ} (hr : ∀ z ∈ Z, dist (x z) (xHat z) ≤ r)
    {uHat wHat : Fin N → ℝ}
    (huHat : IsLaplaceRegression η ε xHat Z (fun j ↦ ℓ (x j)) uHat)
    (hwHat : IsLaplaceRegression η ε xHat Z (fun j ↦ ℓ (xHat j)) wHat)
    (i : Fin N) :
    |uHat i - wHat i| ≤ (L : ℝ) * r := by
  obtain ⟨z, hz⟩ := hZ
  exact laplaceRegression_sub_le_of_reachable hη hε hℓ hr huHat hwHat
    ⟨z, hz, hconn.preconnected i z⟩

end McShaneAndStability

end Papers.arxiv_2104_10837
