module
/-
Source paper attribution (adapted work):
Authors: Daewa Kim and Annalisa Quaini.
Title: "A kinetic theory approach to model crowd dynamics with disease contagion",
arXiv:2103.15151 (arXiv:2103.15151v2), https://arxiv.org/abs/2103.15151.
Copyright (c) 2021 Daewa Kim and Annalisa Quaini, retained under CC BY 4.0:
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties of any kind (see Section 5 of CC BY 4.0, Disclaimer of Warranties).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint;
no endorsement by the original authors is implied.
-/

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Papers.arxiv_2103_15151.ContagionAgent
public import Papers.arxiv_2103_15151.ContagionDiscretization

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli

/-!
# Kinetic Contagion Derivation and Mean-Field Limit in One Dimension

Formalization under standard Lean axioms of the kinetic crowd-contagion derivation, Prokhorov
relative compactness, marginal kernel convolutions, weak and classical kinetic equations, rigorous
mean-field limit, and narrow-corridor discretization bridges from Section 3
(`\label{sec:contagion}`, lines 968–1036 and 1058–1244) of Daewa Kim and Annalisa Quaini,
*"A kinetic theory approach to model crowd dynamics with disease contagion"*, `arXiv:2103.15151v2`.

## Main declarations

* `empiricalMeasure`, `empiricalProbMeasure`,
  `integral_empiricalMeasure`, `integral_empiricalProbMeasure`,
  `empiricalMeasure_compl_eq_zero`.
* `isTightMeasureSet_empiricalProbMeasure`,
  `isCompact_closure_range_empiricalProbMeasure`,
  `exists_subseq_tendsto_empiricalProbMeasure`,
  `levyProkhorovDist_empiricalMeasure_time_le`,
  `exists_subseq_tendsto_empiricalProbMeasure_time`.
* `empiricalSpatialMeasure`, `empiricalMomentMeasure`,
  `kernelConvMeasure`, `sum_pairwiseKernel_eq_kernelConvMeasure`,
  `sum_pairwiseKernel_mul_eq_kernelConvMeasure`,
  `surroundingSickness_eq_div_kernelConvMeasure`.
* `hasDerivWithinAt_integral_empiricalProbMeasure`,
  `hasDerivWithinAt_integral_empiricalProbMeasure_conv`,
  `literal_line986_contagion_sum_eq_zero`,
  `exists_counterexample_eq_testfunction_line986`.
* `continuumSickness`, `continuumSickness_empiricalProbMeasure`,
  `integral_contagionKernel_probMeasure_pos`, `continuumSickness_mem_Icc`,
  `IsWeakContagionKineticSolution`,
  `isWeakContagionKineticSolution_empiricalProbMeasure`,
  `exists_subseq_weakContagionKineticSolution`.
* `IsClassicalContagionKineticSolution`,
  `integral_classicalContagionKinetic_ibp`,
  `IsClassicalContagionKineticSolution.integral_deriv_mul_eq`,
  `corridorGraphMeasure`, `continuumSickness_corridorGraphMeasure`,
  `continuumSickness_corridorMixture`,
  `continuumSickness_contagionNodeX_euler_nonneg`.

## Source correspondence

* `arXiv:2103.15151v2`, Section 3 (`\label{sec:contagion}`, lines 968–1036 and 1058–1213):
  empirical distribution $h^N$ and Prokhorov extraction (lines 969–978); `\label{eq:testfunction}`,
  marginals $\rho, m$, convolutions $\kappa \ast \rho, \kappa \ast m$, and `\label{eq3_rewritten}`
  (lines 980–1010); `\label{eq:Nkineticsystem}`, integration by parts, and
  `\label{eq:2kineticeq}` (lines 1011–1036); Section 3.1/3.2 corridor bridges (lines 1058–1213).

## Formalization Notes

* **Summation index in `\eqref{eq:testfunction}` (`crowd_dynamics_v2.tex`, line 986)**: As a
  formalization note on statement discrepancies, line 986 writes $\frac{\sum_{m=1}^{N}
  \kappa_{n,m} q_n}{\sum_{m=1}^{N} \kappa_{n,m}} - q_n$ with $q_n$ rather than $q_m$ in the
  numerator, whereas `\eqref{eq:diseasef}` (line 945) and `\eqref{eq3_rewritten}` (line 1009) use
  $q_m$. For $R > 0$ the literal quotient equals $q_n$ (`literal_line986_contagion_sum_eq_zero`);
  `exists_counterexample_eq_testfunction_line986` gives a two-agent stationary corridor witness on
  $[0, 10]$ and $\psi \in C_c^\infty(\mathbb{R}^2)$ with $\frac{\mathrm{d}}{\mathrm{d}t}\langle
  h^N, \psi\rangle|_{t=0} > 0$ while the literal line-986 right-hand side is $0$.
-/

@[expose] public section

namespace Papers.arxiv_2103_15151

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

/-! ### 1. Empirical Phase-Space Distribution $h^N$ -/

section EmpiricalMeasure

/-- Empirical phase-space distribution $h^N = \frac{1}{N} \sum_{n=1}^{N} \delta_{(x_n, q_n)}$ on
$\mathbb{R} \times \mathbb{R}$. -/
noncomputable def empiricalMeasure {N : ℕ} (x q : Fin N → ℝ) : Measure (ℝ × ℝ) :=
  ((N : ℝ≥0∞)⁻¹) • ∑ n : Fin N, Measure.dirac (x n, q n)

/-- Definitional expansion of `empiricalMeasure`. -/
theorem empiricalMeasure_def {N : ℕ} (x q : Fin N → ℝ) :
    empiricalMeasure x q = ((N : ℝ≥0∞)⁻¹) • ∑ n : Fin N, Measure.dirac (x n, q n) := rfl

@[simp, grind =]
theorem empiricalMeasure_apply {N : ℕ} (x q : Fin N → ℝ) (s : Set (ℝ × ℝ)) :
    empiricalMeasure x q s = (N : ℝ≥0∞)⁻¹ * ∑ n : Fin N, s.indicator 1 (x n, q n) := by
  simp [empiricalMeasure_def, Measure.dirac_apply]

/-- Total mass normalization `empiricalMeasure x q univ = 1` for `N ≠ 0`. -/
theorem empiricalMeasure_univ {N : ℕ} [NeZero N] (x q : Fin N → ℝ) :
    empiricalMeasure x q Set.univ = 1 := by
  simp [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (NeZero.ne N)) (ENNReal.natCast_ne_top N)]

/-- Every empirical phase-space distribution `empiricalMeasure x q` is a finite Borel measure. -/
instance instIsFiniteMeasureEmpiricalMeasure {N : ℕ} (x q : Fin N → ℝ) :
    IsFiniteMeasure (empiricalMeasure x q) := by
  constructor; rcases eq_or_ne N 0 with rfl | hN
  · simp [empiricalMeasure_def]
  · have : NeZero N := ⟨hN⟩; rw [empiricalMeasure_univ]; exact ENNReal.one_lt_top

/-- For `N ≠ 0`, `empiricalMeasure x q` is a Borel probability measure on `ℝ × ℝ`. -/
instance instIsProbabilityMeasureEmpiricalMeasure {N : ℕ} [NeZero N] (x q : Fin N → ℝ) :
    IsProbabilityMeasure (empiricalMeasure x q) := ⟨empiricalMeasure_univ x q⟩

/-- Bundled empirical phase-space probability measure $h^N \in \mathcal{P}(\mathbb{R}^2)$ for
`N ≠ 0`. -/
noncomputable def empiricalProbMeasure {N : ℕ} [NeZero N] (x q : Fin N → ℝ) :
    ProbabilityMeasure (ℝ × ℝ) := ⟨empiricalMeasure x q, inferInstance⟩

/-- Definitional expansion of `empiricalProbMeasure`. -/
theorem empiricalProbMeasure_def {N : ℕ} [NeZero N] (x q : Fin N → ℝ) :
    empiricalProbMeasure x q = ⟨empiricalMeasure x q, inferInstance⟩ := rfl

@[simp, grind =]
theorem coe_empiricalProbMeasure {N : ℕ} [NeZero N] (x q : Fin N → ℝ) :
    (empiricalProbMeasure x q : Measure (ℝ × ℝ)) = empiricalMeasure x q := rfl

private lemma integrable_finsetSum_measure {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) {μ : ι → Measure α} {f : α → ℝ} (hf : ∀ i ∈ s, Integrable f (μ i)) :
    Integrable f (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
      rw [Finset.sum_insert hat]
      exact (hf a (Finset.mem_insert_self a t)).add_measure
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Every function `ψ : ℝ × ℝ → ℝ` is Bochner integrable against `empiricalMeasure x q`. -/
theorem integrable_empiricalMeasure {N : ℕ} (x q : Fin N → ℝ) (ψ : ℝ × ℝ → ℝ) :
    Integrable ψ (empiricalMeasure x q) := by
  rcases eq_or_ne N 0 with rfl | hN
  · rw [show empiricalMeasure x q = 0 by simp [empiricalMeasure_def]]; exact integrable_zero_measure
  · rw [empiricalMeasure_def]
    exact (integrable_finsetSum_measure Finset.univ fun _ _ ↦
      integrable_dirac (by simp)).smul_measure (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr hN))

@[simp, grind =]
theorem integral_empiricalMeasure {N : ℕ} (x q : Fin N → ℝ) (ψ : ℝ × ℝ → ℝ) :
    (∫ z, ψ z ∂empiricalMeasure x q) = (N : ℝ)⁻¹ * ∑ n : Fin N, ψ (x n, q n) := by
  rcases eq_or_ne N 0 with rfl | _
  · simp [show empiricalMeasure x q = 0 by simp [empiricalMeasure_def]]
  · rw [empiricalMeasure_def, integral_smul_measure,
      integral_finsetSum_measure (fun n _ ↦ integrable_dirac (by simp))]
    simp [ENNReal.toReal_inv, smul_eq_mul]

/-- Integration against `empiricalProbMeasure x q` averages `ψ` over the $N$ agent states. -/
theorem integral_empiricalProbMeasure {N : ℕ} [NeZero N] (x q : Fin N → ℝ) (ψ : ℝ × ℝ → ℝ) :
    (∫ z, ψ z ∂(empiricalProbMeasure x q : Measure (ℝ × ℝ))) =
      (N : ℝ)⁻¹ * ∑ n : Fin N, ψ (x n, q n) := by simp

/-- Support confinement: if all $N$ agents lie in $\Omega \subseteq \mathbb{R}^2$, then
`empiricalMeasure x q` assigns zero mass to $\Omega^c$. -/
theorem empiricalMeasure_compl_eq_zero {N : ℕ} {x q : Fin N → ℝ} {Ω : Set (ℝ × ℝ)}
    (hΩ : ∀ n, (x n, q n) ∈ Ω) : empiricalMeasure x q Ωᶜ = 0 := by
  rw [empiricalMeasure_apply, Finset.sum_eq_zero fun n _ ↦
    Set.indicator_of_notMem (by simp [hΩ n]) 1, mul_zero]

end EmpiricalMeasure

/-! ### 2. Prokhorov Relative Compactness & Pointwise-in-Time Weak* Extraction -/

section ProkhorovCompactness

private lemma probMeasure_compl_eq_zero_of_tendsto {ι : Type*} {L : Filter ι} [L.NeBot]
    {Ω : Set (ℝ × ℝ)} (hΩ_closed : IsClosed Ω) {μs : ι → ProbabilityMeasure (ℝ × ℝ)}
    {μLim : ProbabilityMeasure (ℝ × ℝ)} (hlim : Tendsto μs L (𝓝 μLim))
    (hsupp : ∀ i, (μs i : Measure (ℝ × ℝ)) Ωᶜ = 0) :
    (μLim : Measure (ℝ × ℝ)) Ωᶜ = 0 := by
  simpa [hsupp, liminf_const, nonpos_iff_eq_zero] using
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hΩ_closed.isOpen_compl

/-- Any family of empirical probability measures whose particles remain in a fixed compact set
$\Omega \subseteq \mathbb{R}^2$ is tight. -/
theorem isTightMeasureSet_empiricalProbMeasure {ι : Type*} {N : ι → ℕ} [∀ i, NeZero (N i)]
    {x q : ∀ i : ι, Fin (N i) → ℝ} {Ω : Set (ℝ × ℝ)} (hΩ_comp : IsCompact Ω)
    (hΩ : ∀ i n, (x i n, q i n) ∈ Ω) :
    IsTightMeasureSet {((μ : ProbabilityMeasure (ℝ × ℝ)) : Measure (ℝ × ℝ)) |
      μ ∈ Set.range fun i ↦ empiricalProbMeasure (x i) (q i)} := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]; refine fun _ _ ↦ ⟨Ω, hΩ_comp, ?_⟩
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩; simp [empiricalMeasure_compl_eq_zero (hΩ i)]

/-- **Prokhorov relative compactness** for empirical probability measures in compact $\Omega$. -/
theorem isCompact_closure_range_empiricalProbMeasure {ι : Type*} {N : ι → ℕ} [∀ i, NeZero (N i)]
    {x q : ∀ i : ι, Fin (N i) → ℝ} {Ω : Set (ℝ × ℝ)} (hΩ_comp : IsCompact Ω)
    (hΩ : ∀ i n, (x i n, q i n) ∈ Ω) :
    IsCompact (closure (Set.range fun i ↦ empiricalProbMeasure (x i) (q i))) :=
  isCompact_closure_of_isTightMeasureSet (isTightMeasureSet_empiricalProbMeasure hΩ_comp hΩ)

/-- Sequential weak$^\ast$ compactness for empirical probability measures in compact $\Omega$. -/
theorem exists_subseq_tendsto_empiricalProbMeasure {N : ℕ → ℕ} [∀ k, NeZero (N k)]
    {x q : ∀ k : ℕ, Fin (N k) → ℝ} {Ω : Set (ℝ × ℝ)} (hΩ_comp : IsCompact Ω)
    (hΩ : ∀ k n, (x k n, q k n) ∈ Ω) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ hLim : ProbabilityMeasure (ℝ × ℝ),
      (hLim : Measure (ℝ × ℝ)) Ωᶜ = 0 ∧
        Tendsto (fun k ↦ empiricalProbMeasure (x (φ k)) (q (φ k))) atTop (𝓝 hLim) := by
  obtain ⟨hLim, _, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_closure_range_empiricalProbMeasure hΩ_comp hΩ).isSeqCompact
      fun k ↦ subset_closure (Set.mem_range_self k)
  exact ⟨φ, hφ_mono, hLim, probMeasure_compl_eq_zero_of_tendsto hΩ_comp.isClosed hφ_lim
    (fun k ↦ empiricalMeasure_compl_eq_zero (hΩ (φ k))), hφ_lim⟩

/-- Lévy–Prokhorov extended-distance coupling bound for empirical measures. -/
theorem levyProkhorovEDist_empiricalMeasure_le {N : ℕ} {x₁ q₁ x₂ q₂ : Fin N → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hdist : ∀ n, dist (x₁ n, q₁ n) (x₂ n, q₂ n) ≤ δ) :
    levyProkhorovEDist (empiricalMeasure x₁ q₁) (empiricalMeasure x₂ q₂) ≤ ENNReal.ofReal δ := by
  refine levyProkhorovEDist_le_of_forall _ _ (ENNReal.ofReal δ) fun ε B hδε hε_top _ ↦ ?_
  have hlt : δ < ε.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hδ hε_top.ne).mp hδε
  have hbound : ∀ (xa qa xb qb : Fin N → ℝ), (∀ n, dist (xa n, qa n) (xb n, qb n) ≤ δ) →
      empiricalMeasure xa qa B ≤ empiricalMeasure xb qb (Metric.thickening ε.toReal B) + ε := by
    intro xa qa xb qb hd
    refine (?_ : empiricalMeasure xa qa B ≤
      empiricalMeasure xb qb (Metric.thickening ε.toReal B)).trans le_self_add
    rw [empiricalMeasure_apply, empiricalMeasure_apply]; gcongr with n
    by_cases hmem : (xa n, qa n) ∈ B
    · simp [hmem, Metric.mem_thickening_iff.mpr
        ⟨(xa n, qa n), hmem, by rw [dist_comm]; exact (hd n).trans_lt hlt⟩]
    · simp [hmem]
  exact ⟨hbound x₁ q₁ x₂ q₂ hdist, hbound x₂ q₂ x₁ q₁ fun n ↦ by rw [dist_comm]; exact hdist n⟩

/-- Lévy–Prokhorov distance coupling bound for empirical measures. -/
theorem levyProkhorovDist_empiricalMeasure_le {N : ℕ} {x₁ q₁ x₂ q₂ : Fin N → ℝ} {δ : ℝ}
    (hδ : 0 ≤ δ) (hdist : ∀ n, dist (x₁ n, q₁ n) (x₂ n, q₂ n) ≤ δ) :
    levyProkhorovDist (empiricalMeasure x₁ q₁) (empiricalMeasure x₂ q₂) ≤ δ :=
  ENNReal.toReal_le_of_le_ofReal hδ (levyProkhorovEDist_empiricalMeasure_le hδ hdist)

/-- Uniform Lévy–Prokhorov time-Lipschitz bound with constant $\max(V_M, \gamma)$ on $[0, T]$ for
any microscopic contagion trajectory with initial exposures in $[0, 1]$ and speed bound $V_M$. -/
theorem levyProkhorovDist_empiricalMeasure_time_le {N : ℕ} {R γ T VM : ℝ}
    (hR : 0 < R) (hγ : 0 ≤ γ) (hVM : 0 ≤ VM) {v θ x q : ℝ → Fin N → ℝ}
    (hsol : IsMicroContagionSolution R γ v θ x q 0 T)
    (hq₀ : ∀ n, q 0 n ∈ Set.Icc 0 1) (hv : ∀ t ∈ Set.Icc 0 T, ∀ n, |v t n| ≤ VM)
    {t s : ℝ} (ht : t ∈ Set.Icc 0 T) (hs : s ∈ Set.Icc 0 T) :
    levyProkhorovDist (empiricalMeasure (x t) (q t)) (empiricalMeasure (x s) (q s)) ≤
      max VM γ * |t - s| := by
  have hq_Icc := exposure_mem_Icc_of_init_mem_Icc hsol hR hγ hq₀
  refine levyProkhorovDist_empiricalMeasure_le
    (mul_nonneg (le_max_of_le_left hVM) (abs_nonneg _)) fun n ↦ ?_
  have hx_lip : |x t n - x s n| ≤ VM * |t - s| := by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ ↦ hsol.hasDerivWithinAt_pos τ hτ n) (fun τ hτ ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact (mul_le_mul (hv τ hτ n) (Real.abs_cos_le_one _) (abs_nonneg _) hVM).trans_eq
          (mul_one VM)) (convex_Icc 0 T) hs ht
  have hq_lip : |q t n - q s n| ≤ γ * |t - s| := by
    simpa [Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ ↦ hsol.hasDerivWithinAt_exposure τ hτ n) (fun τ hτ ↦ by
        have hsurr := surroundingSickness_mem_Icc (x := x τ) hR (hq_Icc τ hτ) n
        have hmax_le : max (surroundingSickness R (x τ) (q τ) n - q τ n) 0 ≤ 1 :=
          max_le (by linarith [hsurr.2, (hq_Icc τ hτ n).1]) zero_le_one
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hγ (le_max_right _ _))]
        exact (mul_le_mul_of_nonneg_left hmax_le hγ).trans_eq (mul_one γ)) (convex_Icc 0 T) hs ht
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le (hx_lip.trans (mul_le_mul_of_nonneg_right (le_max_left VM γ) (abs_nonneg _)))
    (hq_lip.trans (mul_le_mul_of_nonneg_right (le_max_right VM γ) (abs_nonneg _)))

private lemma lipschitzWith_empiricalLP_Icc {N : ℕ} [NeZero N] {R γ T VM : ℝ}
    (hR : 0 < R) (hγ : 0 ≤ γ) (hVM : 0 ≤ VM) {v θ x q : ℝ → Fin N → ℝ}
    (hsol : IsMicroContagionSolution R γ v θ x q 0 T)
    (hq₀ : ∀ n, q 0 n ∈ Set.Icc 0 1) (hv : ∀ t ∈ Set.Icc 0 T, ∀ n, |v t n| ≤ VM) :
    LipschitzWith (Real.toNNReal (max VM γ))
      (fun t : ↥(Set.Icc (0 : ℝ) T) ↦
        LevyProkhorov.ofMeasure (empiricalProbMeasure (x t.1) (q t.1))) :=
  LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ by
    rw [Real.coe_toNNReal _ (le_max_of_le_left hVM), LevyProkhorov.dist_probabilityMeasure_def,
      Subtype.dist_eq, Real.dist_eq]
    exact levyProkhorovDist_empiricalMeasure_time_le hR hγ hVM hsol hq₀ hv t₁.2 t₂.2

/-- **Pointwise-in-time weak$^\ast$ subsequence convergence on $[0, T]$**: any sequence of
microscopic contagion solutions remaining in a compact domain $\Omega \subseteq \mathbb{R}^2$ with
initial exposures in $[0, 1]$ and uniformly bounded speeds $|v_n^k(t)| \le V_M$ admits a single
time-independent subsequence $\varphi$ converging weakly at every $t \in [0, T]$ to a continuous
curve $h : \mathbb{R} \to \mathcal{P}(\mathbb{R}^2)$ supported in $\Omega$. -/
theorem exists_subseq_tendsto_empiricalProbMeasure_time {R γ T VM : ℝ}
    (hR : 0 < R) (hγ : 0 ≤ γ) (hT : 0 ≤ T) (hVM : 0 ≤ VM)
    {Ω : Set (ℝ × ℝ)} (hΩ_comp : IsCompact Ω) {N : ℕ → ℕ} [∀ k, NeZero (N k)]
    {v θ x q : ∀ k : ℕ, ℝ → Fin (N k) → ℝ}
    (hsol : ∀ k, IsMicroContagionSolution R γ (v k) (θ k) (x k) (q k) 0 T)
    (hΩ : ∀ k, ∀ t ∈ Set.Icc 0 T, ∀ n, (x k t n, q k t n) ∈ Ω)
    (hq₀ : ∀ k n, q k 0 n ∈ Set.Icc 0 1)
    (hv : ∀ k, ∀ t ∈ Set.Icc 0 T, ∀ n, |v k t n| ≤ VM) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : ℝ → ProbabilityMeasure (ℝ × ℝ),
      ContinuousOn h (Set.Icc 0 T) ∧ (∀ t ∈ Set.Icc 0 T, (h t : Measure (ℝ × ℝ)) Ωᶜ = 0) ∧
      ∀ t ∈ Set.Icc 0 T,
        Tendsto (fun k ↦ empiricalProbMeasure (x (φ k) t) (q (φ k) t)) atTop (𝓝 (h t)) := by
  let I := ↥(Set.Icc (0 : ℝ) T)
  let LP := LevyProkhorov (ProbabilityMeasure (ℝ × ℝ))
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  let L : ℝ≥0 := Real.toNNReal (max VM γ)
  have hg_lip : ∀ k, LipschitzWith L (fun t : I ↦
      LevyProkhorov.ofMeasure (empiricalProbMeasure (x k t.1) (q k t.1))) :=
    fun k ↦ lipschitzWith_empiricalLP_Icc hR hγ hVM (hsol k) (hq₀ k) (hv k)
  let F : ℕ → (I →ᵇ LP) := fun k ↦ BoundedContinuousFunction.mkOfCompact ⟨_, (hg_lip k).continuous⟩
  let s : Set LP := LevyProkhorov.probabilityMeasureHomeomorph ''
    closure (Set.range fun p : ℕ × I ↦ empiricalProbMeasure (x p.1 p.2.1) (q p.1 p.2.1))
  have hs_comp : IsCompact s := (isCompact_closure_range_empiricalProbMeasure
    (N := fun p : ℕ × I ↦ N p.1) hΩ_comp fun p n ↦ hΩ p.1 p.2.1 p.2.2 n).image
      LevyProkhorov.probabilityMeasureHomeomorph.continuous
  have hin_s : ∀ (f : I →ᵇ LP) (t : I), f ∈ Set.range F → f t ∈ s := by
    rintro _ t ⟨k, rfl⟩
    exact ⟨empiricalProbMeasure (x k t.1) (q k t.1),
      subset_closure (Set.mem_range.mpr ⟨(k, t), rfl⟩), rfl⟩
  have hequi : Equicontinuous ((↑) : Set.range F → I → LP) :=
    Metric.equicontinuous_of_continuity_modulus (fun d ↦ (L : ℝ) * d)
      (by simpa using (tendsto_const_nhds (x := (L : ℝ))).mul (tendsto_id (x := 𝓝 (0 : ℝ)))) _
      fun t₁ t₂ ⟨_, k, rfl⟩ ↦ by simpa [F] using (hg_lip k).dist_le_mul t₁ t₂
  obtain ⟨fLim, _, φ, hφ_mono, hφ_lim⟩ :=
    (BoundedContinuousFunction.arzela_ascoli s hs_comp (Set.range F) hin_s hequi).isSeqCompact
      fun k ↦ subset_closure (Set.mem_range_self k)
  let clampI : ℝ → I := fun t ↦ ⟨max 0 (min T t), le_max_left _ _, max_le hT (min_le_left _ _)⟩
  let h : ℝ → ProbabilityMeasure (ℝ × ℝ) := fun t ↦ LevyProkhorov.toMeasure (fLim (clampI t))
  have hh_cont : Continuous h := LevyProkhorov.continuous_toMeasure_probabilityMeasure.comp
    (fLim.continuous.comp
      ((continuous_const.max (continuous_const.min continuous_id)).subtype_mk _))
  have hh_tendsto : ∀ t ∈ Set.Icc 0 T,
      Tendsto (fun k ↦ empiricalProbMeasure (x (φ k) t) (q (φ k) t)) atTop (𝓝 (h t)) := by
    intro t ht
    have hclamp_eq : clampI t = ⟨t, ht⟩ :=
      Subtype.ext (by simp [clampI, min_eq_right ht.2, max_eq_right ht.1])
    have heval : Tendsto (fun k ↦ F (φ k) ⟨t, ht⟩) atTop (𝓝 (fLim ⟨t, ht⟩)) :=
      tendsto_iff_dist_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ dist_nonneg)
        (fun k ↦ (F (φ k)).dist_coe_le_dist ⟨t, ht⟩) (tendsto_iff_dist_tendsto_zero.mp hφ_lim)
    have hmeas := (LevyProkhorov.continuous_toMeasure_probabilityMeasure.tendsto _).comp heval
    change Tendsto (fun k ↦ empiricalProbMeasure (x (φ k) t) (q (φ k) t)) atTop
      (𝓝 (LevyProkhorov.toMeasure (fLim (clampI t)))); rwa [hclamp_eq]
  exact ⟨φ, hφ_mono, h, hh_cont.continuousOn, fun t ht ↦ probMeasure_compl_eq_zero_of_tendsto
    hΩ_comp.isClosed (hh_tendsto t ht) (fun k ↦ empiricalMeasure_compl_eq_zero (hΩ (φ k) t ht)),
    hh_tendsto⟩

end ProkhorovCompactness

/-! ### 3. Marginals $\rho, m$, Convolutions $\kappa \ast \rho, \kappa \ast m$, and Weak Identities
-/

section MarginalsAndTestFunctions

/-- Empirical spatial marginal measure $\rho = \frac{1}{N} \sum_{n=1}^{N} \delta_{x_n}$ on
$\mathbb{R}$. -/
noncomputable def empiricalSpatialMeasure {N : ℕ} (x : Fin N → ℝ) : Measure ℝ :=
  ((N : ℝ≥0∞)⁻¹) • ∑ n : Fin N, Measure.dirac (x n)

/-- Definitional expansion of `empiricalSpatialMeasure`. -/
theorem empiricalSpatialMeasure_def {N : ℕ} (x : Fin N → ℝ) :
    empiricalSpatialMeasure x = ((N : ℝ≥0∞)⁻¹) • ∑ n : Fin N, Measure.dirac (x n) := rfl

@[simp, grind =]
theorem empiricalSpatialMeasure_apply {N : ℕ} (x : Fin N → ℝ) (s : Set ℝ) :
    empiricalSpatialMeasure x s = (N : ℝ≥0∞)⁻¹ * ∑ n : Fin N, s.indicator 1 (x n) := by
  simp [empiricalSpatialMeasure_def, Measure.dirac_apply]

/-- `empiricalSpatialMeasure x` is the first-coordinate marginal of `empiricalMeasure x q`. -/
theorem empiricalSpatialMeasure_eq_map_fst {N : ℕ} (x q : Fin N → ℝ) :
    empiricalSpatialMeasure x = (empiricalMeasure x q).map Prod.fst := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, empiricalMeasure_apply, empiricalSpatialMeasure_apply]
  rfl

/-- Every empirical spatial measure is a finite Borel measure on `ℝ`. -/
instance instIsFiniteMeasureEmpiricalSpatialMeasure {N : ℕ} (x : Fin N → ℝ) :
    IsFiniteMeasure (empiricalSpatialMeasure x) := by
  rw [empiricalSpatialMeasure_eq_map_fst x (fun _ ↦ 0)]; infer_instance

/-- For `N ≠ 0`, `empiricalSpatialMeasure x` is a Borel probability measure on `ℝ`. -/
instance instIsProbabilityMeasureEmpiricalSpatialMeasure {N : ℕ} [NeZero N] (x : Fin N → ℝ) :
    IsProbabilityMeasure (empiricalSpatialMeasure x) :=
  ⟨by rw [empiricalSpatialMeasure_eq_map_fst x (fun _ ↦ 0),
        Measure.map_apply measurable_fst MeasurableSet.univ]
      exact empiricalMeasure_univ x (fun _ ↦ 0)⟩

@[simp, grind =]
theorem integral_empiricalSpatialMeasure {N : ℕ} (x : Fin N → ℝ) (f : ℝ → ℝ) :
    (∫ y, f y ∂empiricalSpatialMeasure x) = (N : ℝ)⁻¹ * ∑ m : Fin N, f (x m) := by
  rcases eq_or_ne N 0 with rfl | _
  · simp [show empiricalSpatialMeasure x = 0 by simp [empiricalSpatialMeasure_def]]
  · rw [empiricalSpatialMeasure_def, integral_smul_measure,
      integral_finsetSum_measure (fun m _ ↦ integrable_dirac (by simp))]
    simp [ENNReal.toReal_inv, smul_eq_mul]

/-- Empirical exposure-moment marginal $m = \frac{1}{N} \sum_{m=1}^{N} q_m \, \delta_{x_m}$. -/
noncomputable def empiricalMomentMeasure {N : ℕ} (x q : Fin N → ℝ) : Measure ℝ :=
  ((N : ℝ≥0∞)⁻¹) • ∑ m : Fin N, ENNReal.ofReal (q m) • Measure.dirac (x m)

/-- Definitional expansion of `empiricalMomentMeasure`. -/
theorem empiricalMomentMeasure_def {N : ℕ} (x q : Fin N → ℝ) :
    empiricalMomentMeasure x q =
      ((N : ℝ≥0∞)⁻¹) • ∑ m : Fin N, ENNReal.ofReal (q m) • Measure.dirac (x m) := rfl

@[simp, grind =]
theorem empiricalMomentMeasure_apply {N : ℕ} (x q : Fin N → ℝ) (s : Set ℝ) :
    empiricalMomentMeasure x q s =
      (N : ℝ≥0∞)⁻¹ * ∑ m : Fin N, ENNReal.ofReal (q m) * s.indicator 1 (x m) := by
  simp [empiricalMomentMeasure_def, Measure.dirac_apply]

/-- Every empirical exposure-moment measure is a finite Borel measure on `ℝ`. -/
instance instIsFiniteMeasureEmpiricalMomentMeasure {N : ℕ} (x q : Fin N → ℝ) :
    IsFiniteMeasure (empiricalMomentMeasure x q) := by
  constructor; rcases eq_or_ne N 0 with rfl | hN
  · simp [empiricalMomentMeasure_def]
  · rw [empiricalMomentMeasure_apply]; simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)))
      (ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top)

/-- Integration against `empiricalMomentMeasure x q` when $q_m \ge 0$. -/
theorem integral_empiricalMomentMeasure {N : ℕ} {x q : Fin N → ℝ} (hq : ∀ m, 0 ≤ q m)
    (f : ℝ → ℝ) :
    (∫ y, f y ∂empiricalMomentMeasure x q) = (N : ℝ)⁻¹ * ∑ m : Fin N, f (x m) * q m := by
  rcases eq_or_ne N 0 with rfl | _
  · simp [show empiricalMomentMeasure x q = 0 by simp [empiricalMomentMeasure_def]]
  · rw [empiricalMomentMeasure_def, integral_smul_measure,
      integral_finsetSum_measure (fun m _ ↦
        (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, integral_smul_measure, integral_dirac,
      smul_eq_mul]
    congr 1; exact Finset.sum_congr rfl fun m _ ↦ by rw [ENNReal.toReal_ofReal (hq m), mul_comm]

/-- First-moment marginal identity $\langle m, f \rangle_x = \langle h^N, f(x) q \rangle_{x,q}$. -/
theorem integral_empiricalMomentMeasure_eq_empiricalMeasure {N : ℕ} {x q : Fin N → ℝ}
    (hq : ∀ m, 0 ≤ q m) (f : ℝ → ℝ) :
    (∫ y, f y ∂empiricalMomentMeasure x q) = ∫ z, f z.1 * z.2 ∂empiricalMeasure x q := by
  rw [integral_empiricalMomentMeasure hq, integral_empiricalMeasure]

/-- Spatial convolution $(\kappa \ast \nu)(x) = \int \kappa(|x - y|) \, \mathrm{d}\nu(y)$. -/
noncomputable def kernelConvMeasure (R : ℝ) (ν : Measure ℝ) (x : ℝ) : ℝ :=
  ∫ y, contagionKernel R |x - y| ∂ν

/-- Definitional expansion of `kernelConvMeasure`. -/
theorem kernelConvMeasure_def (R : ℝ) (ν : Measure ℝ) (x : ℝ) :
    kernelConvMeasure R ν x = ∫ y, contagionKernel R |x - y| ∂ν := rfl

/-- Spatial kernel convolution identity $\frac{1}{N} \sum_m \kappa_{n,m} = (\kappa \ast \rho)(x_n)$.
-/
theorem sum_pairwiseKernel_eq_kernelConvMeasure {N : ℕ} (R : ℝ) (x : Fin N → ℝ) (n : Fin N) :
    (N : ℝ)⁻¹ * ∑ m : Fin N, pairwiseKernel R x n m =
      kernelConvMeasure R (empiricalSpatialMeasure x) (x n) := by
  rw [kernelConvMeasure_def, integral_empiricalSpatialMeasure]; simp_rw [pairwiseKernel_def]

/-- Exposure-moment convolution identity $\frac{1}{N} \sum_m \kappa_{n,m} q_m =
(\kappa \ast m)(x_n)$ for $q_m \ge 0$. -/
theorem sum_pairwiseKernel_mul_eq_kernelConvMeasure {N : ℕ} (R : ℝ) {x q : Fin N → ℝ}
    (hq : ∀ m, 0 ≤ q m) (n : Fin N) :
    (N : ℝ)⁻¹ * ∑ m : Fin N, pairwiseKernel R x n m * q m =
      kernelConvMeasure R (empiricalMomentMeasure x q) (x n) := by
  rw [kernelConvMeasure_def, integral_empiricalMomentMeasure hq]; simp_rw [pairwiseKernel_def]

/-- Surrounding sickness as convolution ratio $q_n^\ast = (\kappa \ast m)(x_n) /
(\kappa \ast \rho)(x_n)$ when $R > 0$ and $q_m \ge 0$. -/
theorem surroundingSickness_eq_div_kernelConvMeasure {N : ℕ} {R : ℝ} (hR : 0 < R)
    {x q : Fin N → ℝ} (hq : ∀ m, 0 ≤ q m) (n : Fin N) :
    surroundingSickness R x q n = kernelConvMeasure R (empiricalMomentMeasure x q) (x n) /
      kernelConvMeasure R (empiricalSpatialMeasure x) (x n) := by
  rw [← sum_pairwiseKernel_mul_eq_kernelConvMeasure R hq n,
    ← sum_pairwiseKernel_eq_kernelConvMeasure R x n, surroundingSickness_def]
  have hN : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Fin.pos n).ne')
  have hden : ∑ m : Fin N, pairwiseKernel R x n m ≠ 0 := (sum_pairwiseKernel_pos hR x n).ne'
  rw [div_eq_div_iff hden (mul_ne_zero hN hden)]; ring

private lemma fderiv_prod_apply (ψ : ℝ × ℝ → ℝ) (z : ℝ × ℝ) (u₁ u₂ : ℝ) :
    fderiv ℝ ψ z (u₁, u₂) = fderiv ℝ ψ z (1, 0) * u₁ + fderiv ℝ ψ z (0, 1) * u₂ := by
  rw [show (u₁, u₂) = u₁ • ((1, 0) : ℝ × ℝ) + u₂ • ((0, 1) : ℝ × ℝ) by ext <;> simp,
    map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring

/-- **Weak test-function evolution identity**: for any solution of `IsMicroContagionSolution` on
$[a, b]$ and any $C^1$ test function $\psi : \mathbb{R}^2 \to \mathbb{R}$,
$\frac{\mathrm{d}}{\mathrm{d}t}\langle h^N, \psi\rangle = \frac{1}{N} \sum_{n=1}^{N}
(\psi_x v_n \cos\theta_n + \psi_q \gamma \max\{q_n^\ast - q_n, 0\})$ within $[a, b]$. -/
theorem hasDerivWithinAt_integral_empiricalProbMeasure {N : ℕ} [NeZero N] {R γ a b : ℝ}
    {v θ x q : ℝ → Fin N → ℝ} (hsol : IsMicroContagionSolution R γ v θ x q a b)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    HasDerivWithinAt (fun s ↦ ∫ z, ψ z ∂(empiricalProbMeasure (x s) (q s) : Measure (ℝ × ℝ)))
      ((N : ℝ)⁻¹ * ∑ n : Fin N, (fderiv ℝ ψ (x t n, q t n) (1, 0) * (v t n * Real.cos (θ t n)) +
        fderiv ℝ ψ (x t n, q t n) (0, 1) *
          (γ * max (surroundingSickness R (x t) (q t) n - q t n) 0))) (Set.Icc a b) t := by
  rw [show (fun s ↦ ∫ z, ψ z ∂(empiricalProbMeasure (x s) (q s) : Measure (ℝ × ℝ))) =
      fun s ↦ (N : ℝ)⁻¹ * ∑ n : Fin N, ψ (x s n, q s n) from funext fun _ ↦ by simp]
  refine HasDerivWithinAt.const_mul (N : ℝ)⁻¹ (HasDerivWithinAt.fun_sum fun n _ ↦ ?_)
  have hcurve : HasDerivWithinAt (fun s ↦ (x s n, q s n))
      (v t n * Real.cos (θ t n), γ * max (surroundingSickness R (x t) (q t) n - q t n) 0)
      (Set.Icc a b) t :=
    (hsol.hasDerivWithinAt_pos t ht n).prodMk (hsol.hasDerivWithinAt_exposure t ht n)
  exact ((hψ.differentiable one_ne_zero (x t n, q t n)).hasFDerivAt.comp_hasDerivWithinAt t
    hcurve).congr_deriv (fderiv_prod_apply ψ (x t n, q t n) _ _)

/-- **Convolution weak evolution identity**: when agent velocities come from fields `vField`,
`θField`, $R > 0$, and $q_m(t) \ge 0$, the weak time derivative of $\langle h^N, \psi\rangle$
within $[a, b]$ equals $\langle h^N, \psi_x v \cos\theta\rangle + \gamma \langle h^N,
\psi_q \max\{\frac{\kappa \ast m}{\kappa \ast \rho} - q, 0\}\rangle$. -/
theorem hasDerivWithinAt_integral_empiricalProbMeasure_conv {N : ℕ} [NeZero N] {R γ a b : ℝ}
    (hR : 0 < R) {v θ x q : ℝ → Fin N → ℝ} {vField θField : ℝ → ℝ → ℝ}
    (hsol : IsMicroContagionSolution R γ v θ x q a b)
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {t : ℝ} (ht : t ∈ Set.Icc a b)
    (hv : ∀ n, v t n = vField t (x t n)) (hθ : ∀ n, θ t n = θField t (x t n))
    (hq : ∀ m, 0 ≤ q t m) :
    HasDerivWithinAt (fun s ↦ ∫ z, ψ z ∂(empiricalProbMeasure (x s) (q s) : Measure (ℝ × ℝ)))
      ((∫ z, fderiv ℝ ψ z (1, 0) * (vField t z.1 * Real.cos (θField t z.1))
          ∂(empiricalProbMeasure (x t) (q t) : Measure (ℝ × ℝ))) +
        γ * ∫ z, fderiv ℝ ψ z (0, 1) *
          max (kernelConvMeasure R (empiricalMomentMeasure (x t) (q t)) z.1 /
            kernelConvMeasure R (empiricalSpatialMeasure (x t)) z.1 - z.2) 0
          ∂(empiricalProbMeasure (x t) (q t) : Measure (ℝ × ℝ))) (Set.Icc a b) t := by
  refine (hasDerivWithinAt_integral_empiricalProbMeasure hsol hψ ht).congr_deriv ?_
  rw [integral_empiricalProbMeasure, integral_empiricalProbMeasure, Finset.sum_add_distrib]
  simp_rw [hv, hθ, surroundingSickness_eq_div_kernelConvMeasure hR hq, mul_left_comm _ γ,
    ← Finset.mul_sum]; ring

/-- When the surrounding-sickness numerator sums $\kappa_{n,m} q_n$ rather than $\kappa_{n,m} q_m$,
the resulting contagion sum vanishes identically for $R > 0$ across every configuration and test
function. -/
theorem literal_line986_contagion_sum_eq_zero {N : ℕ} {R : ℝ} (hR : 0 < R) (γ : ℝ)
    (ψ : ℝ × ℝ → ℝ) (x q : Fin N → ℝ) :
    (γ / (N : ℝ)) * ∑ n : Fin N, fderiv ℝ ψ (x n, q n) (0, 1) *
      max (((∑ m : Fin N, pairwiseKernel R x n m * q n) /
        (∑ m : Fin N, pairwiseKernel R x n m)) - q n) 0 = 0 := by
  rw [Finset.sum_eq_zero fun n _ ↦ ?_, mul_zero]
  rw [← Finset.sum_mul, mul_div_cancel_left₀ (q n) (sum_pairwiseKernel_pos hR x n).ne',
    sub_self, max_self, mul_zero]

/-- Two-agent stationary corridor witness on $[0, 10]$ (`x = fun _ ↦ ![3, 5]`,
`q = twoAgentStationaryExposure 1 50 ![3, 5]`) with $\psi \in C_c^\infty(\mathbb{R}^2)$ whose
empirical integral has strictly positive right-derivative $d > 0$ at $t = 0$, whereas the
unindexed-$q_n$ contagion formula evaluates to $0$. -/
theorem exists_counterexample_eq_testfunction_line986 :
    let x : ℝ → Fin 2 → ℝ := fun _ ↦ ![3, 5]
    let q : ℝ → Fin 2 → ℝ := twoAgentStationaryExposure 1 50 ![3, 5]
    IsMicroContagionSolution 1 50 (fun _ _ ↦ 0) (fun _ _ ↦ 0) x q 0 10 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 10, ∀ n : Fin 2,
        (x t n, q t n) ∈ Set.Icc (0 : ℝ) 10 ×ˢ Set.Icc (0 : ℝ) 1) ∧ q 0 0 = 0 ∧ q 0 1 = 1 ∧
      ∃ ψ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
        ∃ d : ℝ, HasDerivWithinAt
            (fun s ↦ ∫ z, ψ z ∂(empiricalProbMeasure (x s) (q s) : Measure (ℝ × ℝ)))
            d (Set.Icc 0 10) 0 ∧ 0 < d ∧
          (∫ z, fderiv ℝ ψ z (1, 0) * ((0 : ℝ) * Real.cos 0)
              ∂(empiricalProbMeasure (x 0) (q 0) : Measure (ℝ × ℝ))) +
            (50 / (2 : ℝ)) * ∑ n : Fin 2, fderiv ℝ ψ (x 0 n, q 0 n) (0, 1) *
              max (((∑ m : Fin 2, pairwiseKernel 1 (x 0) n m * q 0 n) /
                (∑ m : Fin 2, pairwiseKernel 1 (x 0) n m)) - q 0 n) 0 = 0 := by
  intro x q
  have hsol : IsMicroContagionSolution 1 50 (fun _ _ ↦ 0) (fun _ _ ↦ 0) x q 0 10 :=
    isMicroContagionSolution_twoAgentStationary one_pos 50 (fun _ _ ↦ 0) ![3, 5]
  have hq00 : q 0 0 = 0 := twoAgentStationaryExposure_init_zero 1 50 ![3, 5]
  have hq01 : q 0 1 = 1 := twoAgentStationaryExposure_spreader 1 50 ![3, 5] 0
  have hq0_Icc : ∀ m : Fin 2, q 0 m ∈ Set.Icc (0 : ℝ) 1 := fun m ↦ by
    fin_cases m <;> simp [hq00, hq01]
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 10, ∀ n : Fin 2,
      (x t n, q t n) ∈ Set.Icc (0 : ℝ) 10 ×ˢ Set.Icc (0 : ℝ) 1 := fun t ht n ↦
    ⟨by fin_cases n <;> simp [x] <;> norm_num,
      exposure_mem_Icc_of_init_mem_Icc hsol one_pos (by norm_num) hq0_Icc t ht n⟩
  let b : ContDiffBump ((3, 0) : ℝ × ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  let ψ : ℝ × ℝ → ℝ := fun z ↦ z.2 * b z
  have hb51 : b (5, 1) = 0 :=
    b.zero_of_le_dist (by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; norm_num [b])
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 10 := ⟨le_rfl, by norm_num⟩
  have hnhds : ∀ᶠ s in 𝓝[Set.Icc 0 10] 0, |q s 0| < 1 / 2 := by
    have htend := (hsol.continuousOn_exposure_coord 0 0 h0_mem).tendsto; rw [hq00] at htend
    exact (Metric.tendsto_nhds.mp htend (1 / 2) (by norm_num)).mono fun s hs ↦ by
      simpa [Real.dist_eq] using hs
  have hev : (fun s ↦ ∫ z, ψ z ∂(empiricalProbMeasure (x s) (q s) : Measure (ℝ × ℝ))) =ᶠ[
      𝓝[Set.Icc 0 10] 0] fun s ↦ (2 : ℝ)⁻¹ * q s 0 := by
    filter_upwards [hnhds] with s hs
    have hb0 : b (3, q s 0) = 1 := b.one_of_mem_closedBall <| by
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      simp only [sub_self, abs_zero, sub_zero]; exact max_le (by norm_num [b]) hs.le
    have hq1 : q s 1 = 1 := twoAgentStationaryExposure_spreader 1 50 ![3, 5] s
    simp [Fin.sum_univ_two, x, ψ, hq1, hb0, hb51]
  let d : ℝ := (2 : ℝ)⁻¹ * (50 * max (surroundingSickness 1 (x 0) (q 0) 0 - q 0 0) 0)
  have hd_deriv := ((hsol.hasDerivWithinAt_exposure 0 h0_mem 0).const_mul
    (2 : ℝ)⁻¹).congr_of_eventuallyEq hev (by simp [Fin.sum_univ_two, x, ψ, hq00, hq01, hb51])
  have hd_pos : 0 < d := by
    have hw0 := pairwiseKernel_pos one_pos (x 0) 0 0
    have hw1 := pairwiseKernel_pos one_pos (x 0) 0 1
    have hsurr_pos : 0 < surroundingSickness 1 (x 0) (q 0) 0 := by
      rw [surroundingSickness_def, Fin.sum_univ_two, Fin.sum_univ_two, hq00, hq01]; positivity
    dsimp only [d]; rw [hq00, sub_zero, max_eq_left hsurr_pos.le]; positivity
  refine ⟨hsol, hmem, hq00, hq01, ψ, contDiff_snd.mul b.contDiff, b.hasCompactSupport.mul_left,
    d, hd_deriv, hd_pos, ?_⟩
  have hlit := literal_line986_contagion_sum_eq_zero one_pos 50 ψ (x 0) (q 0)
  norm_num at hlit ⊢; exact hlit

end MarginalsAndTestFunctions

/-! ### 4. Continuum Surrounding Sickness, Kinetic PDE, Mean-Field Limit, and IBP -/

section KineticMeanFieldLimit

/-- Continuum local average sickness level weighted by the Cauchy kernel $\kappa$:
$q^\ast(x) = \frac{\iint \kappa(|x - \bar{x}|) q \, \mathrm{d}\mu(\bar{x}, q)}{\iint
\kappa(|x - \bar{x}|) \, \mathrm{d}\mu(\bar{x}, q)}$. -/
noncomputable def continuumSickness (R : ℝ) (μ : Measure (ℝ × ℝ)) (x : ℝ) : ℝ :=
  (∫ z, contagionKernel R |x - z.1| * z.2 ∂μ) / (∫ z, contagionKernel R |x - z.1| ∂μ)

/-- Definitional expansion of `continuumSickness`. -/
theorem continuumSickness_def (R : ℝ) (μ : Measure (ℝ × ℝ)) (x : ℝ) :
    continuumSickness R μ x =
      (∫ z, contagionKernel R |x - z.1| * z.2 ∂μ) / (∫ z, contagionKernel R |x - z.1| ∂μ) := rfl

/-- Evaluating `continuumSickness` on the empirical probability measure $h^N$ at agent $n$'s
position recovers the microscopic surrounding sickness $q_n^\ast$. -/
theorem continuumSickness_empiricalProbMeasure {N : ℕ} [NeZero N] {R : ℝ} (hR : 0 < R)
    (x q : Fin N → ℝ) (n : Fin N) :
    continuumSickness R (empiricalProbMeasure x q : Measure (ℝ × ℝ)) (x n) =
      surroundingSickness R x q n := by
  rw [continuumSickness_def, coe_empiricalProbMeasure, integral_empiricalMeasure,
    integral_empiricalMeasure, surroundingSickness_def]
  simp_rw [← pairwiseKernel_def]
  have hN : (N : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have hden : ∑ m : Fin N, pairwiseKernel R x n m ≠ 0 := (sum_pairwiseKernel_pos hR x n).ne'
  rw [div_eq_div_iff (mul_ne_zero hN hden) hden]; ring

private noncomputable def kernelWeightBCF (R : ℝ) (hR : 0 < R) (w : ℝ → ℝ)
    (hw : Continuous w) (hw_Icc : ∀ u, w u ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) : (ℝ × ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z : ℝ × ℝ ↦ contagionKernel R |x - z.1| * w z.2)
    (((continuous_contagionKernel hR).comp (continuous_const.sub continuous_fst).abs).mul
      (hw.comp continuous_snd)) (1 / (Real.pi * R)) fun z ↦ by
      have hc := hw_Icc z.2
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (contagionKernel_pos hR _), abs_of_nonneg hc.1]
      exact (mul_le_mul (contagionKernel_le_zero hR _) hc.2 hc.1 (by positivity)).trans_eq
        (mul_one _)

private lemma integrable_kernel_measure {R : ℝ} (hR : 0 < R) (ν : Measure (ℝ × ℝ))
    [IsFiniteMeasure ν] (x : ℝ) :
    Integrable (fun z : ℝ × ℝ ↦ contagionKernel R |x - z.1|) ν :=
  ((kernelWeightBCF R hR (fun _ ↦ 1) continuous_const (fun _ ↦ ⟨zero_le_one, le_rfl⟩)
    x).integrable ν).congr (.of_forall fun z ↦ by simp [kernelWeightBCF])

/-- For $R > 0$ and any probability measure $\mu \in \mathcal{P}(\mathbb{R}^2)$, the Cauchy kernel
denominator $\iint \kappa(|x - \bar{x}|) \, \mathrm{d}\mu(\bar{x}, q)$ is strictly positive. -/
theorem integral_contagionKernel_probMeasure_pos {R : ℝ} (hR : 0 < R)
    (μ : ProbabilityMeasure (ℝ × ℝ)) (x : ℝ) :
    0 < ∫ z, contagionKernel R |x - z.1| ∂(μ : Measure (ℝ × ℝ)) := by
  rw [integral_pos_iff_support_of_nonneg (μ := (μ : Measure (ℝ × ℝ)))
    (fun z ↦ (contagionKernel_pos hR |x - z.1|).le)
    (integrable_kernel_measure hR (μ : Measure (ℝ × ℝ)) x)]
  have hsupp : (Function.support fun z : ℝ × ℝ ↦ contagionKernel R |x - z.1|) = Set.univ :=
    Set.eq_univ_of_forall fun z ↦ (contagionKernel_pos hR |x - z.1|).ne'
  rw [hsupp, measure_univ]; exact zero_lt_one

private lemma integrable_contagionKernel_mul_of_supp_Icc {R : ℝ} (hR : 0 < R)
    (μ : ProbabilityMeasure (ℝ × ℝ))
    (hsupp : (μ : Measure (ℝ × ℝ)) (Set.univ ×ˢ Set.Icc 0 1)ᶜ = 0) (x : ℝ) :
    Integrable (fun z : ℝ × ℝ ↦ contagionKernel R |x - z.1| * z.2) (μ : Measure (ℝ × ℝ)) := by
  refine (integrable_kernel_measure hR (μ : Measure (ℝ × ℝ)) x).mono'
    ((((continuous_contagionKernel hR).comp
      (continuous_const.sub continuous_fst).abs).mul continuous_snd).aestronglyMeasurable) ?_
  filter_upwards [ae_iff.mpr hsupp] with z hz
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (contagionKernel_pos hR _), abs_of_nonneg hz.2.1]
  exact (mul_le_mul_of_nonneg_left hz.2.2 (contagionKernel_pos hR _).le).trans_eq (mul_one _)

/-- Convex-hull range bound $q^\ast(x) \in [0, 1]$ for any probability measure supported in
$\mathbb{R} \times [0, 1]$ when $R > 0$. -/
theorem continuumSickness_mem_Icc {R : ℝ} (hR : 0 < R) (μ : ProbabilityMeasure (ℝ × ℝ))
    (hsupp : (μ : Measure (ℝ × ℝ)) (Set.univ ×ˢ Set.Icc 0 1)ᶜ = 0) (x : ℝ) :
    continuumSickness R (μ : Measure (ℝ × ℝ)) x ∈ Set.Icc 0 1 := by
  have hae : ∀ᵐ z ∂(μ : Measure (ℝ × ℝ)), z ∈ Set.univ ×ˢ Set.Icc (0 : ℝ) 1 := ae_iff.mpr hsupp
  have hden_pos := integral_contagionKernel_probMeasure_pos hR μ x
  rw [continuumSickness_def, Set.mem_Icc, le_div_iff₀ hden_pos, div_le_iff₀ hden_pos, zero_mul,
    one_mul]
  refine ⟨integral_nonneg_of_ae ?_, integral_mono_ae
    (integrable_contagionKernel_mul_of_supp_Icc hR μ hsupp x)
    (integrable_kernel_measure hR (μ : Measure (ℝ × ℝ)) x) ?_⟩
  · filter_upwards [hae] with z hz using mul_nonneg (contagionKernel_pos hR _).le hz.2.1
  · filter_upwards [hae] with z hz using
      (mul_le_mul_of_nonneg_left hz.2.2 (contagionKernel_pos hR _).le).trans_eq (mul_one _)

/-- Weak measure-valued solution predicate on $[a, b]$ for the 1D kinetic crowd-contagion transport
equation coupled with `continuumSickness`, tested against all $\psi \in C_c^1(\mathbb{R}^2)$. -/
def IsWeakContagionKineticSolution (R γ : ℝ) (vField θField : ℝ → ℝ → ℝ)
    (h : ℝ → ProbabilityMeasure (ℝ × ℝ)) (a b : ℝ) : Prop :=
  ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → ∀ t ∈ Set.Icc a b,
    HasDerivWithinAt (fun s ↦ ∫ z, ψ z ∂(h s : Measure (ℝ × ℝ)))
      ((∫ z, fderiv ℝ ψ z (1, 0) * (vField t z.1 * Real.cos (θField t z.1))
          ∂(h t : Measure (ℝ × ℝ))) +
        γ * ∫ z, fderiv ℝ ψ z (0, 1) *
          max (continuumSickness R (h t : Measure (ℝ × ℝ)) z.1 - z.2) 0
          ∂(h t : Measure (ℝ × ℝ))) (Set.Icc a b) t

@[simp, grind =]
theorem isWeakContagionKineticSolution_iff (R γ : ℝ) (vField θField : ℝ → ℝ → ℝ)
    (h : ℝ → ProbabilityMeasure (ℝ × ℝ)) (a b : ℝ) :
    IsWeakContagionKineticSolution R γ vField θField h a b ↔
      ∀ ψ : ℝ × ℝ → ℝ, ContDiff ℝ 1 ψ → HasCompactSupport ψ → ∀ t ∈ Set.Icc a b,
        HasDerivWithinAt (fun s ↦ ∫ z, ψ z ∂(h s : Measure (ℝ × ℝ)))
          ((∫ z, fderiv ℝ ψ z (1, 0) * (vField t z.1 * Real.cos (θField t z.1))
              ∂(h t : Measure (ℝ × ℝ))) +
            γ * ∫ z, fderiv ℝ ψ z (0, 1) *
              max (continuumSickness R (h t : Measure (ℝ × ℝ)) z.1 - z.2) 0
              ∂(h t : Measure (ℝ × ℝ))) (Set.Icc a b) t := Iff.rfl

/-- **Empirical kinetic hierarchy**: for any $N$-agent solution of `IsMicroContagionSolution`
driven by velocity fields `vField`, `θField` with $R > 0$, the empirical distribution curve
$t \mapsto h^N(t)$ satisfies `IsWeakContagionKineticSolution` on $[a, b]$. -/
theorem isWeakContagionKineticSolution_empiricalProbMeasure {N : ℕ} [NeZero N] {R γ a b : ℝ}
    (hR : 0 < R) {vField θField : ℝ → ℝ → ℝ} {x q : ℝ → Fin N → ℝ}
    (hsol : IsMicroContagionSolution R γ (fun t n ↦ vField t (x t n))
      (fun t n ↦ θField t (x t n)) x q a b) :
    IsWeakContagionKineticSolution R γ vField θField
      (fun t ↦ empiricalProbMeasure (x t) (q t)) a b := by
  intro ψ hψ _ t ht
  refine (hasDerivWithinAt_integral_empiricalProbMeasure hsol hψ ht).congr_deriv ?_
  rw [integral_empiricalProbMeasure, integral_empiricalProbMeasure, Finset.sum_add_distrib]
  simp_rw [continuumSickness_empiricalProbMeasure hR (x t) (q t), mul_left_comm _ γ,
    ← Finset.mul_sum]
  ring

/-! #### Continuity of the Nonlinear Kinetic Test Operator and Mean-Field Limit -/

private noncomputable def clamp01 (u : ℝ) : ℝ := max 0 (min 1 u)
private lemma continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)
private lemma clamp01_mem_Icc (u : ℝ) : clamp01 u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
private lemma clamp01_eq_of_mem_Icc {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) : clamp01 u = u := by
  simp [clamp01, min_eq_right hu.2, max_eq_right hu.1]

private lemma continuous_integral_kernelWeightBCF {R : ℝ} (hR : 0 < R) (w : ℝ → ℝ)
    (hw : Continuous w) (hw_Icc : ∀ u, w u ∈ Set.Icc (0 : ℝ) 1) :
    Continuous (fun q : ProbabilityMeasure (ℝ × ℝ) × ℝ ↦
      ∫ z, kernelWeightBCF R hR w hw hw_Icc q.2 z ∂(q.1 : Measure (ℝ × ℝ))) := by
  refine SeqContinuous.continuous fun qs q₀ hqs ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hμ : Tendsto (fun k ↦ (qs k).1) atTop (𝓝 q₀.1) := (continuous_fst.tendsto q₀).comp hqs
  have hx : Tendsto (fun k ↦ (qs k).2) atTop (𝓝 q₀.2) := (continuous_snd.tendsto q₀).comp hqs
  have h1 := Metric.tendsto_nhds.mp (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ
    (kernelWeightBCF R hR w hw hw_Icc q₀.2)) (ε / 2) (half_pos hε)
  have hL : 0 < 1 / (Real.pi * R ^ 2) := by positivity
  filter_upwards [h1, Metric.tendsto_nhds.mp hx ((ε / 2) / (1 / (Real.pi * R ^ 2)))
    (div_pos (half_pos hε) hL)] with k hk1 hk2
  rw [Real.dist_eq] at hk1 hk2 ⊢; dsimp only [Function.comp_apply] at hk1 hk2 ⊢
  have hsub : |(∫ z, kernelWeightBCF R hR w hw hw_Icc (qs k).2 z ∂((qs k).1 : Measure (ℝ × ℝ))) -
      ∫ z, kernelWeightBCF R hR w hw hw_Icc q₀.2 z ∂((qs k).1 : Measure (ℝ × ℝ))| < ε / 2 := by
    rw [← integral_sub ((kernelWeightBCF R hR w hw hw_Icc (qs k).2).integrable _)
      ((kernelWeightBCF R hR w hw hw_Icc q₀.2).integrable _)]
    refine abs_integral_le_integral_abs.trans_lt (lt_of_le_of_lt ?_
      ((mul_lt_mul_of_pos_left hk2 hL).trans_eq (mul_div_cancel₀ _ hL.ne')))
    refine (integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
      (integrable_const ((1 / (Real.pi * R ^ 2)) * |(qs k).2 - q₀.2|))
      (.of_forall fun z ↦ ?_)).trans_eq (by simp)
    have hc := hw_Icc z.2
    simp only [kernelWeightBCF, BoundedContinuousFunction.coe_ofNormedAddCommGroup]
    rw [← sub_mul, abs_mul, abs_of_nonneg hc.1, contagionKernel_abs, contagionKernel_abs]
    have hk := abs_contagionKernel_sub_le hR ((qs k).2 - z.1) (q₀.2 - z.1)
    rw [show ((qs k).2 - z.1) - (q₀.2 - z.1) = (qs k).2 - q₀.2 by ring] at hk
    exact (mul_le_mul hk hc.2 hc.1 (mul_nonneg hL.le (abs_nonneg _))).trans_eq (mul_one _)
  linarith [abs_sub_le
    (∫ z, kernelWeightBCF R hR w hw hw_Icc (qs k).2 z ∂((qs k).1 : Measure (ℝ × ℝ)))
    (∫ z, kernelWeightBCF R hR w hw hw_Icc q₀.2 z ∂((qs k).1 : Measure (ℝ × ℝ)))
    (∫ z, kernelWeightBCF R hR w hw hw_Icc q₀.2 z ∂(q₀.1 : Measure (ℝ × ℝ)))]

private lemma continuousOn_continuumSickness_joint {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun q : ProbabilityMeasure (ℝ × ℝ) × ℝ ↦
        continuumSickness R (q.1 : Measure (ℝ × ℝ)) q.2)
      ({μ : ProbabilityMeasure (ℝ × ℝ) |
        (μ : Measure (ℝ × ℝ)) (Set.univ ×ˢ Set.Icc 0 1)ᶜ = 0} ×ˢ (Set.univ : Set ℝ)) := by
  have hw1 : ∀ _ : ℝ, (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ Set.mem_Icc.mpr ⟨zero_le_one, le_rfl⟩
  have h1_eq : ∀ (μ : ProbabilityMeasure (ℝ × ℝ)) (x : ℝ),
      (∫ z, kernelWeightBCF R hR (fun _ ↦ 1) continuous_const hw1 x z ∂(μ : Measure (ℝ × ℝ))) =
        ∫ z, contagionKernel R |x - z.1| ∂(μ : Measure (ℝ × ℝ)) :=
    fun _ _ ↦ integral_congr_ae (.of_forall fun _ ↦ by simp [kernelWeightBCF])
  have hcont : Continuous (fun q : ProbabilityMeasure (ℝ × ℝ) × ℝ ↦
      (∫ z, kernelWeightBCF R hR clamp01 continuous_clamp01 clamp01_mem_Icc q.2 z
          ∂(q.1 : Measure (ℝ × ℝ))) /
        ∫ z, kernelWeightBCF R hR (fun _ ↦ 1) continuous_const hw1 q.2 z
          ∂(q.1 : Measure (ℝ × ℝ))) :=
    (continuous_integral_kernelWeightBCF hR clamp01 continuous_clamp01 clamp01_mem_Icc).div
      (continuous_integral_kernelWeightBCF hR (fun _ ↦ 1) continuous_const hw1)
      fun ⟨μ, x⟩ ↦ by rw [h1_eq]; exact (integral_contagionKernel_probMeasure_pos hR μ x).ne'
  refine hcont.continuousOn.congr fun ⟨μ, x⟩ ⟨hμ, _⟩ ↦ ?_
  dsimp only; rw [continuumSickness_def, h1_eq]; congr 1; refine integral_congr_ae ?_
  filter_upwards [ae_iff.mpr hμ] with z hz; simp [kernelWeightBCF, clamp01_eq_of_mem_Icc hz.2]

private lemma fderiv_eq_zero_of_notMem_tsupport {ψ : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
    (hz : z ∉ tsupport ψ) : fderiv ℝ ψ z = 0 := by
  have hev : ψ =ᶠ[𝓝 z] 0 := by
    filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hz] with _ hw
    exact image_eq_zero_of_notMem_tsupport hw
  exact hev.fderiv_eq.trans (by simp)

private noncomputable def bcfOfCompactSupport {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hzero : ∀ z, z ∉ K → f z = 0) : (ℝ × ℝ) →ᵇ ℝ := by
  let hbdd := (hK.image (continuous_norm.comp hf)).bddAbove
  refine BoundedContinuousFunction.ofNormedAddCommGroup f hf (max hbdd.choose 0) fun z ↦ ?_
  by_cases hz : z ∈ K
  · exact (hbdd.choose_spec ⟨z, hz, rfl⟩).trans (le_max_left _ 0)
  · simp [hzero z hz, le_max_right hbdd.choose 0]

@[simp]
private lemma coe_bcfOfCompactSupport {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hzero : ∀ z, z ∉ K → f z = 0) :
    ⇑(bcfOfCompactSupport hf hK hzero) = f := by ext z; simp [bcfOfCompactSupport]

private lemma tendsto_integral_probMeasure_of_unif_compact
    {μs : ℕ → ProbabilityMeasure (ℝ × ℝ)} {μ₀ : ProbabilityMeasure (ℝ × ℝ)}
    (hμ : Tendsto μs atTop (𝓝 μ₀)) {gs : ℕ → ℝ × ℝ → ℝ} {g₀ : ℝ × ℝ → ℝ}
    (hgs_cont : ∀ k, Continuous (gs k)) (hg₀_cont : Continuous g₀) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hgs_zero : ∀ k z, z ∉ K → gs k z = 0) (hg₀_zero : ∀ z, z ∉ K → g₀ z = 0)
    (hunif : ∀ ε > 0, ∀ᶠ k in atTop, ∀ z ∈ K, |gs k z - g₀ z| < ε) :
    Tendsto (fun k ↦ ∫ z, gs k z ∂(μs k : Measure (ℝ × ℝ))) atTop
      (𝓝 (∫ z, g₀ z ∂(μ₀ : Measure (ℝ × ℝ)))) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  let b₀ := bcfOfCompactSupport hg₀_cont hK hg₀_zero
  have h1 := Metric.tendsto_nhds.mp
    (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ b₀) (ε / 2) (half_pos hε)
  filter_upwards [h1, hunif (ε / 2) (half_pos hε)] with k hk1 hk2
  rw [Real.dist_eq] at hk1 ⊢
  let bk := bcfOfCompactSupport (hgs_cont k) hK (hgs_zero k)
  have hbk_int : Integrable (gs k) (μs k : Measure (ℝ × ℝ)) := by
    simpa [bk] using bk.integrable (μs k : Measure (ℝ × ℝ))
  have hb₀_int : Integrable g₀ (μs k : Measure (ℝ × ℝ)) := by
    simpa [b₀] using b₀.integrable (μs k : Measure (ℝ × ℝ))
  have hbound : |∫ z, (gs k z - g₀ z) ∂(μs k : Measure (ℝ × ℝ))| ≤ ε / 2 :=
    abs_integral_le_integral_abs.trans <|
      (integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _) (integrable_const (ε / 2))
        (.of_forall fun z ↦ by
          by_cases hz : z ∈ K
          · exact (hk2 z hz).le
          · simp [hgs_zero k z hz, hg₀_zero z hz, (half_pos hε).le])).trans (by simp)
  have htri := abs_sub_le (∫ z, gs k z ∂(μs k : Measure (ℝ × ℝ)))
    (∫ z, g₀ z ∂(μs k : Measure (ℝ × ℝ))) (∫ z, g₀ z ∂(μ₀ : Measure (ℝ × ℝ)))
  rw [← integral_sub hbk_int hb₀_int] at htri
  have hk1' : |(∫ z, g₀ z ∂(μs k : Measure (ℝ × ℝ))) - ∫ z, g₀ z ∂(μ₀ : Measure (ℝ × ℝ))| <
      ε / 2 := by simpa [b₀] using hk1
  linarith

private noncomputable def kineticTestRHS (R γ : ℝ) (vField θField : ℝ → ℝ → ℝ) (ψ : ℝ × ℝ → ℝ)
    (p : ProbabilityMeasure (ℝ × ℝ) × ℝ) : ℝ :=
  (∫ z, fderiv ℝ ψ z (1, 0) * (vField p.2 z.1 * Real.cos (θField p.2 z.1))
      ∂(p.1 : Measure (ℝ × ℝ))) +
    γ * ∫ z, fderiv ℝ ψ z (0, 1) *
      max (continuumSickness R (p.1 : Measure (ℝ × ℝ)) z.1 - z.2) 0 ∂(p.1 : Measure (ℝ × ℝ))

private lemma continuousOn_kineticTestRHS {R γ T : ℝ} (hR : 0 < R)
    {vField θField : ℝ → ℝ → ℝ} (hv : Continuous (Function.uncurry vField))
    (hθ : Continuous (Function.uncurry θField))
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψ_supp : HasCompactSupport ψ) :
    ContinuousOn (kineticTestRHS R γ vField θField ψ)
      ({μ : ProbabilityMeasure (ℝ × ℝ) |
          (μ : Measure (ℝ × ℝ)) (Set.univ ×ˢ Set.Icc 0 1)ᶜ = 0} ×ˢ Set.Icc 0 T) := by
  refine continuousOn_iff_continuous_domRestrict.mpr (SeqContinuous.continuous fun ps p₀ hps ↦ ?_)
  have hμ_lim : Tendsto (fun k ↦ (ps k).1.1) atTop (𝓝 p₀.1.1) :=
    ((continuous_fst.comp continuous_subtype_val).tendsto p₀).comp hps
  have hs_lim : Tendsto (fun k ↦ (ps k).1.2) atTop (𝓝 p₀.1.2) :=
    ((continuous_snd.comp continuous_subtype_val).tendsto p₀).comp hps
  let Kψ : Set (ℝ × ℝ) := tsupport ψ
  have hKψ : IsCompact Kψ := hψ_supp
  have hψx_cont : Continuous (fun z : ℝ × ℝ ↦ fderiv ℝ ψ z (1, 0)) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hψq_cont : Continuous (fun z : ℝ × ℝ ↦ fderiv ℝ ψ z (0, 1)) :=
    (hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  let adv : ℝ → ℝ × ℝ → ℝ := fun s z ↦
    fderiv ℝ ψ z (1, 0) * (vField s z.1 * Real.cos (θField s z.1))
  have hadv_cont : ∀ s, Continuous (adv s) := fun s ↦ hψx_cont.mul
    ((hv.comp (continuous_const.prodMk continuous_fst)).mul
      (Real.continuous_cos.comp (hθ.comp (continuous_const.prodMk continuous_fst))))
  have hadv_zero : ∀ s z, z ∉ Kψ → adv s z = 0 := fun s z hz ↦ by
    simp [adv, fderiv_eq_zero_of_notMem_tsupport hz]
  have hadv_joint : Continuous (fun q : ℝ × (ℝ × ℝ) ↦ adv q.1 q.2) := (hψx_cont.comp continuous_snd)
    |>.mul ((hv.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mul
      (Real.continuous_cos.comp (hθ.comp (continuous_fst.prodMk (continuous_fst.comp
        continuous_snd)))))
  have hadv_lim := tendsto_integral_probMeasure_of_unif_compact hμ_lim
    (fun k ↦ hadv_cont (ps k).1.2) (hadv_cont p₀.1.2) hKψ
    (fun k ↦ hadv_zero (ps k).1.2) (hadv_zero p₀.1.2) fun ε hε ↦ by
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
        (((isCompact_Icc (a := (0 : ℝ)) (b := T)).prod hKψ).uniformContinuousOn_of_continuous
          hadv_joint.continuousOn) ε hε
      filter_upwards [Metric.tendsto_nhds.mp hs_lim δ hδ_pos] with k hk z hz
      simpa [Real.dist_eq] using hδ ((ps k).1.2, z) ⟨(ps k).2.2, hz⟩ (p₀.1.2, z) ⟨p₀.2.2, hz⟩
        (by simpa [Prod.dist_eq, hδ_pos] using hk)
  let ctg : ProbabilityMeasure (ℝ × ℝ) → ℝ × ℝ → ℝ := fun μ z ↦
    fderiv ℝ ψ z (0, 1) * max (continuumSickness R (μ : Measure (ℝ × ℝ)) z.1 - z.2) 0
  have hctg_zero : ∀ μ z, z ∉ Kψ → ctg μ z = 0 := fun μ z hz ↦ by
    simp [ctg, fderiv_eq_zero_of_notMem_tsupport hz]
  have hctg_cont : ∀ μ : ProbabilityMeasure (ℝ × ℝ),
      (μ : Measure (ℝ × ℝ)) (Set.univ ×ˢ Set.Icc 0 1)ᶜ = 0 → Continuous (ctg μ) := fun μ hμs ↦
    hψq_cont.mul ((((continuousOn_continuumSickness_joint hR).comp_continuous
      (continuous_const.prodMk continuous_fst) fun _ ↦ ⟨hμs, trivial⟩).sub continuous_snd).max
        continuous_const)
  let μLP : ℕ → LevyProkhorov (ProbabilityMeasure (ℝ × ℝ)) :=
    fun k ↦ LevyProkhorov.ofMeasure (ps k).1.1
  let μ₀LP : LevyProkhorov (ProbabilityMeasure (ℝ × ℝ)) := LevyProkhorov.ofMeasure p₀.1.1
  have hLP_lim : Tendsto μLP atTop (𝓝 μ₀LP) :=
    (LevyProkhorov.continuous_ofMeasure_probabilityMeasure.tendsto p₀.1.1).comp hμ_lim
  have hKLP_supp : ∀ ν ∈ insert μ₀LP (Set.range μLP),
      (ν.toMeasure : Measure (ℝ × ℝ)) (Set.univ ×ˢ Set.Icc 0 1)ᶜ = 0 := by
    rintro ν (rfl | ⟨k, rfl⟩); exacts [p₀.2.1, (ps k).2.1]
  let domLP : Set (LevyProkhorov (ProbabilityMeasure (ℝ × ℝ)) × (ℝ × ℝ)) :=
    insert μ₀LP (Set.range μLP) ×ˢ Kψ
  have hcs_comp : ContinuousOn (fun q : LevyProkhorov (ProbabilityMeasure (ℝ × ℝ)) × (ℝ × ℝ) ↦
      continuumSickness R (q.1.toMeasure : Measure (ℝ × ℝ)) q.2.1) domLP :=
    (continuousOn_continuumSickness_joint hR).comp
      ((LevyProkhorov.continuous_toMeasure_probabilityMeasure.comp continuous_fst).prodMk
        (continuous_fst.comp continuous_snd)).continuousOn fun q hq ↦ ⟨hKLP_supp q.1 hq.1, trivial⟩
  have hctg_joint : ContinuousOn
      (fun q : LevyProkhorov (ProbabilityMeasure (ℝ × ℝ)) × (ℝ × ℝ) ↦ ctg q.1.toMeasure q.2)
      domLP := (hψq_cont.comp continuous_snd).continuousOn.mul
    ((hcs_comp.sub (continuous_snd.comp continuous_snd).continuousOn).sup continuousOn_const)
  have hctg_lim := tendsto_integral_probMeasure_of_unif_compact hμ_lim
    (fun k ↦ hctg_cont (ps k).1.1 (ps k).2.1) (hctg_cont p₀.1.1 p₀.2.1) hKψ
    (fun k ↦ hctg_zero (ps k).1.1) (hctg_zero p₀.1.1) fun ε hε ↦ by
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
        ((hLP_lim.isCompact_insert_range.prod hKψ).uniformContinuousOn_of_continuous hctg_joint)
        ε hε
      filter_upwards [Metric.tendsto_nhds.mp hLP_lim δ hδ_pos] with k hk z hz
      simpa [Real.dist_eq] using hδ (μLP k, z) ⟨Or.inr ⟨k, rfl⟩, hz⟩ (μ₀LP, z)
        ⟨Or.inl rfl, hz⟩ (by simpa [Prod.dist_eq, hδ_pos] using hk)
  exact hadv_lim.add (hctg_lim.const_mul γ)

private lemma hasDerivWithinAt_of_dominated_ftc_limit {T C : ℝ} (hT : 0 ≤ T)
    {f : ℕ → ℝ → ℝ} {fLim : ℝ → ℝ} {g : ℕ → ℝ → ℝ} {gLim : ℝ → ℝ}
    (hf_deriv : ∀ k, ∀ s ∈ Set.Icc 0 T, HasDerivWithinAt (f k) (g k s) (Set.Icc 0 T) s)
    (hg_cont : ∀ k, ContinuousOn (g k) (Set.Icc 0 T))
    (hgLim_cont : ContinuousOn gLim (Set.Icc 0 T))
    (hg_bdd : ∀ k, ∀ s ∈ Set.Icc 0 T, |g k s| ≤ C)
    (hf_lim : ∀ s ∈ Set.Icc 0 T, Tendsto (fun k ↦ f k s) atTop (𝓝 (fLim s)))
    (hg_lim : ∀ s ∈ Set.Icc 0 T, Tendsto (fun k ↦ g k s) atTop (𝓝 (gLim s)))
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt fLim (gLim t) (Set.Icc 0 T) t := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  have hftc_lim : ∀ τ ∈ Set.Icc 0 T, fLim τ = fLim 0 + ∫ s in (0 : ℝ)..τ, gLim s := by
    intro τ hτ
    have hftc_k : ∀ k, f k τ - f k 0 = ∫ s in (0 : ℝ)..τ, g k s := fun k ↦
      (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1
        (fun s hs ↦ (hf_deriv k s ⟨hs.1, hs.2.trans hτ.2⟩).continuousWithinAt.mono
          (Set.Icc_subset_Icc_right hτ.2))
        (fun s hs ↦ (hf_deriv k s ⟨hs.1.le, (hs.2.trans_le hτ.2).le⟩).hasDerivAt
          (Icc_mem_nhds hs.1 (hs.2.trans_le hτ.2)))
        (((hg_cont k).mono (Set.Icc_subset_Icc_right hτ.2)).intervalIntegrable_of_Icc hτ.1)).symm
    have hrhs_lim : Tendsto (fun k ↦ ∫ s in (0 : ℝ)..τ, g k s) atTop
        (𝓝 (∫ s in (0 : ℝ)..τ, gLim s)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ C)
        (.of_forall fun k ↦ ?_) (.of_forall fun k ↦ .of_forall fun s hs ↦ ?_)
        intervalIntegrable_const (.of_forall fun s hs ↦ ?_)
      · exact ((hg_cont k).mono (by rw [Set.uIoc_of_le hτ.1]; exact fun s hs ↦
          ⟨hs.1.le, hs.2.trans hτ.2⟩)).aestronglyMeasurable measurableSet_uIoc
      · rw [Set.uIoc_of_le hτ.1] at hs; rw [Real.norm_eq_abs]
        exact hg_bdd k s ⟨hs.1.le, hs.2.trans hτ.2⟩
      · rw [Set.uIoc_of_le hτ.1] at hs; exact hg_lim s ⟨hs.1.le, hs.2.trans hτ.2⟩
    linarith [tendsto_nhds_unique ((hf_lim τ hτ).sub (hf_lim 0 h0_mem))
      (hrhs_lim.congr fun k ↦ (hftc_k k).symm)]
  let gExt : ℝ → ℝ := fun s ↦ gLim (max 0 (min T s))
  have hgExt_cont : Continuous gExt :=
    hgLim_cont.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      fun s ↦ ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hgExt_eq : ∀ s ∈ Set.Icc 0 T, gExt s = gLim s :=
    fun s hs ↦ by simp [gExt, min_eq_right hs.2, max_eq_right hs.1]
  have hprim : HasDerivAt (fun τ ↦ fLim 0 + ∫ s in (0 : ℝ)..τ, gExt s) (gExt t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hgExt_cont.intervalIntegrable 0 t)
      (hgExt_cont.stronglyMeasurableAtFilter _ _) hgExt_cont.continuousAt).const_add _
  have hcongr_Icc : ∀ τ ∈ Set.Icc 0 T, fLim τ = fLim 0 + ∫ s in (0 : ℝ)..τ, gExt s :=
    fun τ hτ ↦ by
      rw [hftc_lim τ hτ]; congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hτ.1] at hs; exact (hgExt_eq s ⟨hs.1, hs.2.trans hτ.2⟩).symm
  rw [hgExt_eq t ht] at hprim
  exact hprim.hasDerivWithinAt.congr hcongr_Icc (hcongr_Icc t ht)

/-- **Mean-Field Limit Theorem**: given $R > 0$, $\gamma \ge 0$, $T \ge 0$, a compact phase-space
domain $\Omega \subseteq \mathbb{R} \times [0, 1]$, continuous macroscopic fields `vField`,
`θField`, and a sequence of $N_k$-agent microscopic contagion solutions remaining in $\Omega$ on
$[0, T]$, there exist a subsequence $\varphi$ and a curve
$h : \mathbb{R} \to \mathcal{P}(\mathbb{R}^2)$ that is continuous on $[0, T]$, supported in
$\Omega$, the pointwise-in-time weak$^\ast$ limit of $h^{N_{\varphi(k)}}(t)$ on $[0, T]$, and a
weak solution of the nonlinear kinetic contagion PDE `IsWeakContagionKineticSolution` on $[0, T]$.
-/
theorem exists_subseq_weakContagionKineticSolution {R γ T : ℝ}
    (hR : 0 < R) (hγ : 0 ≤ γ) (hT : 0 ≤ T)
    {Ω : Set (ℝ × ℝ)} (hΩ_comp : IsCompact Ω) (hΩ_sub : Ω ⊆ Set.univ ×ˢ Set.Icc 0 1)
    {vField θField : ℝ → ℝ → ℝ}
    (hv : Continuous (Function.uncurry vField)) (hθ : Continuous (Function.uncurry θField))
    {N : ℕ → ℕ} [∀ k, NeZero (N k)] {x q : ∀ k : ℕ, ℝ → Fin (N k) → ℝ}
    (hsol : ∀ k, IsMicroContagionSolution R γ (fun t n ↦ vField t (x k t n))
      (fun t n ↦ θField t (x k t n)) (x k) (q k) 0 T)
    (hΩ : ∀ k, ∀ t ∈ Set.Icc 0 T, ∀ n, (x k t n, q k t n) ∈ Ω) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ h : ℝ → ProbabilityMeasure (ℝ × ℝ),
      ContinuousOn h (Set.Icc 0 T) ∧ (∀ t ∈ Set.Icc 0 T, (h t : Measure (ℝ × ℝ)) Ωᶜ = 0) ∧
      (∀ t ∈ Set.Icc 0 T,
        Tendsto (fun k ↦ empiricalProbMeasure (x (φ k) t) (q (φ k) t)) atTop (𝓝 (h t))) ∧
      IsWeakContagionKineticSolution R γ vField θField h 0 T := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := ⟨le_rfl, hT⟩
  obtain ⟨p_max, _, hp_max⟩ := (isCompact_Icc.prod (hΩ_comp.image continuous_fst)).exists_isMaxOn
    ⟨(0, (x 0 0 0, q 0 0 0).1), h0_mem, ⟨(x 0 0 0, q 0 0 0), hΩ 0 0 h0_mem 0, rfl⟩⟩
    (continuous_abs.comp hv).continuousOn
  let VM : ℝ := |Function.uncurry vField p_max|
  have hVM_nn : 0 ≤ VM := abs_nonneg _
  have hq₀ : ∀ k n, q k 0 n ∈ Set.Icc 0 1 := fun k n ↦ (hΩ_sub (hΩ k 0 h0_mem n)).2
  have hv_le : ∀ k, ∀ t ∈ Set.Icc 0 T, ∀ n, |vField t (x k t n)| ≤ VM := fun k t ht n ↦
    isMaxOn_iff.mp hp_max (t, x k t n) ⟨ht, ⟨(x k t n, q k t n), hΩ k t ht n, rfl⟩⟩
  obtain ⟨φ, hφ_mono, h, hh_cont, hh_supp, hh_lim⟩ :=
    exists_subseq_tendsto_empiricalProbMeasure_time hR hγ hT hVM_nn hΩ_comp hsol hΩ hq₀ hv_le
  refine ⟨φ, hφ_mono, h, hh_cont, hh_supp, hh_lim, fun ψ hψ hψ_supp t ht ↦ ?_⟩
  let μk : ℕ → ℝ → ProbabilityMeasure (ℝ × ℝ) := fun k s ↦
    empiricalProbMeasure (x (φ k) s) (q (φ k) s)
  have hsupp_Icc_of_Ω : ∀ μ : ProbabilityMeasure (ℝ × ℝ), (μ : Measure (ℝ × ℝ)) Ωᶜ = 0 →
      (μ : Measure (ℝ × ℝ)) (Set.univ ×ˢ Set.Icc 0 1)ᶜ = 0 :=
    fun μ hμ ↦ measure_mono_null (Set.compl_subset_compl.mpr hΩ_sub) hμ
  have hμk_supp : ∀ k, ∀ s ∈ Set.Icc 0 T,
      (μk k s : Measure (ℝ × ℝ)) (Set.univ ×ˢ Set.Icc 0 1)ᶜ = 0 :=
    fun k s hs ↦ hsupp_Icc_of_Ω _ (empiricalMeasure_compl_eq_zero (hΩ (φ k) s hs))
  have hh_supp_Icc : ∀ s ∈ Set.Icc 0 T,
      (h s : Measure (ℝ × ℝ)) (Set.univ ×ˢ Set.Icc 0 1)ᶜ = 0 :=
    fun s hs ↦ hsupp_Icc_of_Ω _ (hh_supp s hs)
  have hμk_cont : ∀ k, ContinuousOn (μk k) (Set.Icc 0 T) := fun k ↦
    continuousOn_iff_continuous_domRestrict.mpr <|
      LevyProkhorov.continuous_toMeasure_probabilityMeasure.comp
        (lipschitzWith_empiricalLP_Icc hR hγ hVM_nn (hsol (φ k)) (hq₀ (φ k))
          (hv_le (φ k))).continuous
  have hRHS_cont := continuousOn_kineticTestRHS (R := R) (γ := γ) (T := T) hR hv hθ hψ hψ_supp
  let S_Ω : Set (ProbabilityMeasure (ℝ × ℝ)) := {μ | (μ : Measure (ℝ × ℝ)) Ωᶜ = 0}
  have hSΩ_comp : IsCompact S_Ω := by
    rw [show S_Ω = {μ : ProbabilityMeasure (ℝ × ℝ) | ∀ _ : ℕ, μ Ωᶜ ≤ (0 : ℝ≥0)} by
      ext μ; simp [S_Ω, nonpos_iff_eq_zero]]
    exact isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
      tendsto_const_nhds (fun _ ↦ hΩ_comp) (Or.inr monotone_const)
  obtain ⟨C, hC⟩ := ((hSΩ_comp.prod isCompact_Icc).image_of_continuousOn
    (continuous_abs.comp_continuousOn
      (hRHS_cont.mono fun p hp ↦ ⟨hsupp_Icc_of_Ω p.1 hp.1, hp.2⟩))).bddAbove
  let bψ := bcfOfCompactSupport hψ.continuous (show IsCompact (tsupport ψ) from hψ_supp)
    fun _ hz ↦ image_eq_zero_of_notMem_tsupport hz
  exact hasDerivWithinAt_of_dominated_ftc_limit hT
    (fun k s hs ↦ isWeakContagionKineticSolution_empiricalProbMeasure hR (hsol (φ k)) ψ hψ
      hψ_supp s hs)
    (fun k ↦ hRHS_cont.comp ((hμk_cont k).prodMk continuousOn_id) fun s hs ↦ ⟨hμk_supp k s hs, hs⟩)
    (hRHS_cont.comp (hh_cont.prodMk continuousOn_id) fun s hs ↦ ⟨hh_supp_Icc s hs, hs⟩)
    (fun k s hs ↦ hC ⟨(μk k s, s), ⟨empiricalMeasure_compl_eq_zero (hΩ (φ k) s hs), hs⟩, rfl⟩)
    (fun s hs ↦ by
      simpa [bψ, μk] using ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hh_lim s hs)
        bψ)
    (fun s hs ↦ (hRHS_cont (h s, s) ⟨hh_supp_Icc s hs, hs⟩).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨(hh_lim s hs).prodMk_nhds tendsto_const_nhds,
        .of_forall fun k ↦ ⟨hμk_supp k s hs, hs⟩⟩)) ht

/-! #### Classical Kinetic PDE and Two-Dimensional Integration by Parts -/

/-- Classical pointwise PDE solution predicate on $[a, b] \times \mathbb{R}^2$ for the
one-dimensional kinetic contagion transport equation coupled with `continuumSickness`: for every
$t \in [a, b]$ and $(x, q) \in \mathbb{R}^2$, the spatial and exposure fluxes are partially
differentiable at $x$ and $q$ respectively, and
$\partial_t H + \partial_x (v \cos\theta \, H) + \gamma \, \partial_q (\max\{q^\ast - q, 0\} H)
= 0$ holds within $[a, b]$. -/
def IsClassicalContagionKineticSolution (R γ : ℝ) (vField θField : ℝ → ℝ → ℝ)
    (H : ℝ → ℝ × ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ t ∈ Set.Icc a b, ∀ x q : ℝ,
    DifferentiableAt ℝ (fun ξ ↦ vField t ξ * Real.cos (θField t ξ) * H t (ξ, q)) x ∧
    DifferentiableAt ℝ (fun ζ ↦
      max (continuumSickness R (volume.withDensity fun z ↦ ENNReal.ofReal (H t z)) x - ζ) 0 *
        H t (x, ζ)) q ∧
    HasDerivWithinAt (fun s ↦ H s (x, q))
      (-(deriv (fun ξ ↦ vField t ξ * Real.cos (θField t ξ) * H t (ξ, q)) x +
        γ * deriv (fun ζ ↦
          max (continuumSickness R (volume.withDensity fun z ↦ ENNReal.ofReal (H t z)) x - ζ)
            0 * H t (x, ζ)) q))
      (Set.Icc a b) t

@[simp, grind =]
theorem isClassicalContagionKineticSolution_iff (R γ : ℝ) (vField θField : ℝ → ℝ → ℝ)
    (H : ℝ → ℝ × ℝ → ℝ) (a b : ℝ) :
    IsClassicalContagionKineticSolution R γ vField θField H a b ↔
      ∀ t ∈ Set.Icc a b, ∀ x q : ℝ,
        DifferentiableAt ℝ (fun ξ ↦ vField t ξ * Real.cos (θField t ξ) * H t (ξ, q)) x ∧
        DifferentiableAt ℝ (fun ζ ↦
          max (continuumSickness R (volume.withDensity fun z ↦ ENNReal.ofReal (H t z)) x - ζ) 0 *
            H t (x, ζ)) q ∧
        HasDerivWithinAt (fun s ↦ H s (x, q))
          (-(deriv (fun ξ ↦ vField t ξ * Real.cos (θField t ξ) * H t (ξ, q)) x +
            γ * deriv (fun ζ ↦
              max (continuumSickness R (volume.withDensity fun z ↦ ENNReal.ofReal (H t z)) x - ζ)
                0 * H t (x, ζ)) q))
          (Set.Icc a b) t := Iff.rfl

private lemma integral_deriv_eq_zero_of_outside_abs {u u' : ℝ → ℝ}
    (hu_deriv : ∀ x, HasDerivAt u (u' x) x) (hu'_cont : Continuous u')
    {M : ℝ} (hM : 0 ≤ M) (hzero : ∀ x, M < |x| → u x = 0) : (∫ x : ℝ, u' x) = 0 := by
  let A : ℝ := M + 1
  have hu'_out : ∀ x, x ∉ Set.Ioc (-A) A → u' x = 0 := fun x hx ↦ by
    have habs : M < |x| := by
      rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
      rcases hx with hx | hx <;> [rw [abs_of_neg (by linarith)]; rw [abs_of_pos (by linarith)]] <;>
        linarith
    have hev : u =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds habs] with y hy
      exact hzero y hy
    exact (hu_deriv x).unique ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hu'_out,
    ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hu_deriv x)
      (hu'_cont.intervalIntegrable _ _),
    hzero A (by rw [abs_of_nonneg (by linarith)]; linarith),
    hzero (-A) (by rw [abs_neg, abs_of_nonneg (by linarith)]; linarith), sub_self]

private lemma integral_deriv_snd_ibp {F ψ : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hψ : ContDiff ℝ 1 ψ) (hψ_supp : HasCompactSupport ψ) :
    Integrable (fun z : ℝ × ℝ ↦ deriv (fun ζ ↦ F (z.1, ζ)) z.2 * ψ z) ∧
      Integrable (fun z : ℝ × ℝ ↦ fderiv ℝ ψ z (0, 1) * F z) ∧
      (∫ z : ℝ × ℝ, deriv (fun ζ ↦ F (z.1, ζ)) z.2 * ψ z) =
        -∫ z : ℝ × ℝ, fderiv ℝ ψ z (0, 1) * F z := by
  obtain ⟨M₀, hM₀⟩ := hψ_supp.isBounded.subset_closedBall (0 : ℝ × ℝ)
  have hdq : ∀ (G : ℝ × ℝ → ℝ), ContDiff ℝ 1 G → ∀ x q : ℝ,
      HasDerivAt (fun ζ ↦ G (x, ζ)) (fderiv ℝ G (x, q) (0, 1)) q :=
    fun G hG x q ↦ ((hG.differentiable one_ne_zero (x, q)).hasFDerivAt).comp_hasDerivAt q
      ((hasDerivAt_const q x).prodMk (hasDerivAt_id q))
  let g : ℝ × ℝ → ℝ := fun z ↦ deriv (fun ζ ↦ F (z.1, ζ)) z.2 * ψ z
  let r : ℝ × ℝ → ℝ := fun z ↦ fderiv ℝ ψ z (0, 1) * F z
  have hg_eq : g = fun z ↦ fderiv ℝ F z (0, 1) * ψ z :=
    funext fun ⟨x, q⟩ ↦ by dsimp only [g]; rw [(hdq F hF x q).deriv]
  have hg_int : Integrable g := by
    rw [hg_eq]; exact (((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hψ.continuous).integrable_of_hasCompactSupport hψ_supp.mul_left
  have hr_int : Integrable r :=
    (((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      hF.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hψ_supp fun z hz ↦ by
        by_contra hnot; exact hz (by simp [fderiv_eq_zero_of_notMem_tsupport hnot]))
  have hsum : (∫ z : ℝ × ℝ, (g z + r z)) = 0 := by
    change (∫ z : ℝ × ℝ, (g z + r z) ∂volume.prod volume) = 0
    rw [integral_prod (fun z ↦ g z + r z) (hg_int.add hr_int)]
    refine integral_eq_zero_of_ae (.of_forall fun x ↦ ?_)
    refine integral_deriv_eq_zero_of_outside_abs (u := fun q ↦ F (x, q) * ψ (x, q))
      (fun q ↦ ?_) ?_ (le_max_right M₀ 0) (fun q hq ↦ ?_)
    · convert (hdq F hF x q).mul (hdq ψ hψ x q) using 1
      dsimp only [g, r]; rw [(hdq F hF x q).deriv]; ring
    · simp only [hg_eq, r]
      exact ((((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
        (continuous_const.prodMk continuous_id)).mul
          (hψ.continuous.comp (continuous_const.prodMk continuous_id))).add
        ((((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).comp
          (continuous_const.prodMk continuous_id)).mul
            (hF.continuous.comp (continuous_const.prodMk continuous_id)))
    · suffices ψ (x, q) = 0 by simp [this]
      refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
      have hball := hM₀ hmem
      rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hball
      simp only [Prod.fst_zero, Prod.snd_zero, sub_zero] at hball
      linarith [le_max_left M₀ 0, (max_le_iff.mp hball).2]
  rw [integral_add hg_int hr_int] at hsum
  exact ⟨hg_int, hr_int, by linarith⟩

private lemma integral_deriv_fst_ibp {F ψ : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (hψ : ContDiff ℝ 1 ψ) (hψ_supp : HasCompactSupport ψ) :
    Integrable (fun z : ℝ × ℝ ↦ deriv (fun ξ ↦ F (ξ, z.2)) z.1 * ψ z) ∧
      Integrable (fun z : ℝ × ℝ ↦ fderiv ℝ ψ z (1, 0) * F z) ∧
      (∫ z : ℝ × ℝ, deriv (fun ξ ↦ F (ξ, z.2)) z.1 * ψ z) =
        -∫ z : ℝ × ℝ, fderiv ℝ ψ z (1, 0) * F z := by
  let S := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  have hψS_fderiv : ∀ z : ℝ × ℝ, fderiv ℝ (ψ ∘ S) z (0, 1) = fderiv ℝ ψ (S z) (1, 0) := fun z ↦ by
    rw [((hψ.differentiable one_ne_zero (S z)).hasFDerivAt.comp z S.hasFDerivAt).fderiv]; rfl
  obtain ⟨hgS, hrS, hibpS⟩ := integral_deriv_snd_ibp (hF.comp S.contDiff)
    (hψ.comp S.contDiff) (hψ_supp.comp_homeomorph S.toHomeomorph)
  simp_rw [hψS_fderiv] at hrS hibpS
  refine ⟨hgS.swap, hrS.swap, ?_⟩
  have hs₁ := integral_prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun z ↦ deriv (fun ξ ↦ F (ξ, z.2)) z.1 * ψ z)
  have hs₂ := integral_prod_swap (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun z ↦ fderiv ℝ ψ z (1, 0) * F z)
  change (∫ z : ℝ × ℝ, deriv (fun ξ ↦ F (ξ, z.2)) z.1 * ψ z ∂volume.prod volume) =
    -∫ z : ℝ × ℝ, fderiv ℝ ψ z (1, 0) * F z ∂volume.prod volume
  rw [← hs₁, ← hs₂]; exact hibpS

/-- **Two-dimensional phase-space integration-by-parts identity**: for $C^1$ phase-space fluxes
$F_1, F_2 : \mathbb{R}^2 \to \mathbb{R}$ and any compactly supported $C^1$ test function
$\psi \in C_c^1(\mathbb{R}^2)$,
$$\iint_{\mathbb{R}^2} (\partial_x F_1 + \partial_q F_2) \psi \, \mathrm{d}(x, q)
  = -\iint_{\mathbb{R}^2} (\psi_x F_1 + \psi_q F_2) \, \mathrm{d}(x, q).$$ -/
theorem integral_classicalContagionKinetic_ibp {F₁ F₂ ψ : ℝ × ℝ → ℝ}
    (hF₁ : ContDiff ℝ 1 F₁) (hF₂ : ContDiff ℝ 1 F₂)
    (hψ : ContDiff ℝ 1 ψ) (hψ_supp : HasCompactSupport ψ) :
    (∫ z : ℝ × ℝ, (deriv (fun ξ ↦ F₁ (ξ, z.2)) z.1 + deriv (fun ζ ↦ F₂ (z.1, ζ)) z.2) * ψ z) =
      -∫ z : ℝ × ℝ, (fderiv ℝ ψ z (1, 0) * F₁ z + fderiv ℝ ψ z (0, 1) * F₂ z) := by
  obtain ⟨hg₁, hr₁, hibp₁⟩ := integral_deriv_fst_ibp hF₁ hψ hψ_supp
  obtain ⟨hg₂, hr₂, hibp₂⟩ := integral_deriv_snd_ibp hF₂ hψ hψ_supp
  simp_rw [add_mul]; rw [integral_add hg₁ hg₂, integral_add hr₁ hr₂, hibp₁, hibp₂]; ring

/-- **Classical-to-weak test-function pairing identity**: for any classical solution `hsol` of
`IsClassicalContagionKineticSolution` on $[a, b]$ with $a < b$, time $t \in [a, b]$ at which the
spatial and exposure phase-space fluxes are $C^1$, and compactly supported test function
$\psi \in C_c^1(\mathbb{R}^2)$, integrating $\partial_t H(t, z)\,\psi(z)$ (taken within $[a, b]$)
over $\mathbb{R}^2$ recovers the weak kinetic pairing against $\psi_x$ and $\psi_q$. -/
theorem IsClassicalContagionKineticSolution.integral_deriv_mul_eq {R γ a b : ℝ}
    {vField θField : ℝ → ℝ → ℝ} {H : ℝ → ℝ × ℝ → ℝ}
    (hsol : IsClassicalContagionKineticSolution R γ vField θField H a b)
    (hab : a < b) {t : ℝ} (ht : t ∈ Set.Icc a b)
    (hF₁ : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ vField t z.1 * Real.cos (θField t z.1) * H t z))
    (hF₂ : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦
      max (continuumSickness R (volume.withDensity fun w ↦ ENNReal.ofReal (H t w)) z.1 - z.2)
        0 * H t z))
    {ψ : ℝ × ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψ_supp : HasCompactSupport ψ) :
    (∫ z : ℝ × ℝ, derivWithin (fun s ↦ H s z) (Set.Icc a b) t * ψ z) =
      (∫ z : ℝ × ℝ, fderiv ℝ ψ z (1, 0) *
          (vField t z.1 * Real.cos (θField t z.1) * H t z)) +
        γ * ∫ z : ℝ × ℝ, fderiv ℝ ψ z (0, 1) *
          (max (continuumSickness R (volume.withDensity fun w ↦ ENNReal.ofReal (H t w)) z.1 -
            z.2) 0 * H t z) := by
  obtain ⟨hg₁, _, hibp₁⟩ := integral_deriv_fst_ibp hF₁ hψ hψ_supp
  obtain ⟨hg₂, _, hibp₂⟩ := integral_deriv_snd_ibp hF₂ hψ hψ_supp
  have hpt : ∀ z : ℝ × ℝ, derivWithin (fun s ↦ H s z) (Set.Icc a b) t * ψ z =
      -(deriv (fun ξ ↦ vField t ξ * Real.cos (θField t ξ) * H t (ξ, z.2)) z.1 * ψ z +
        γ * (deriv (fun ζ ↦
          max (continuumSickness R (volume.withDensity fun w ↦ ENNReal.ofReal (H t w)) z.1 - ζ) 0 *
            H t (z.1, ζ)) z.2 * ψ z)) := fun ⟨x, q⟩ ↦ by
    rw [((hsol t ht x q).2.2).derivWithin (uniqueDiffOn_Icc hab t ht)]; ring
  simp_rw [hpt]
  rw [integral_neg, integral_add hg₁ (hg₂.const_mul γ), integral_const_mul, hibp₁, hibp₂]
  ring

end KineticMeanFieldLimit

/-! ### 5. Bridges to Section 3.1/3.2 Discretization and Narrow-Corridor Benchmarks -/

section CorridorBridges

/-- Phase-space graph measure on $(0, 10] \times \mathbb{R}$ concentrating uniform spatial corridor
density along an exposure profile $x \mapsto (x, q_{\mathrm{prof}}(x))$. -/
noncomputable def corridorGraphMeasure (qProf : ℝ → ℝ) : Measure (ℝ × ℝ) :=
  (Measure.restrict volume (Set.Ioc (0 : ℝ) 10)).map (fun x ↦ (x, qProf x))

/-- Definitional expansion of `corridorGraphMeasure`. -/
theorem corridorGraphMeasure_def (qProf : ℝ → ℝ) :
    corridorGraphMeasure qProf =
      (Measure.restrict volume (Set.Ioc (0 : ℝ) 10)).map (fun x ↦ (x, qProf x)) := rfl

/-- `corridorGraphMeasure qProf` is a finite Borel measure on `ℝ × ℝ`. -/
instance instIsFiniteMeasureCorridorGraphMeasure (qProf : ℝ → ℝ) :
    IsFiniteMeasure (corridorGraphMeasure qProf) := by
  have : Fact ((volume : Measure ℝ) (Set.Ioc 0 10) < ⊤) := ⟨measure_Ioc_lt_top⟩
  rw [corridorGraphMeasure_def]; infer_instance

/-- Borel measurability of the `IC1` corridor initial exposure profile. -/
theorem measurable_corridorIC1Profile : Measurable corridorIC1Profile := by
  rw [funext corridorIC1Profile_def]
  exact Measurable.ite measurableSet_Ioo measurable_const measurable_const

/-- Borel measurability of the `IC2` corridor initial exposure profile. -/
theorem measurable_corridorIC2Profile : Measurable corridorIC2Profile := by
  rw [funext corridorIC2Profile_def]
  exact Measurable.ite measurableSet_Ioo measurable_const measurable_const

private lemma integrable_kernel_mul_corridorGraphMeasure {R : ℝ} (hR : 0 < R)
    {qProf : ℝ → ℝ} (hq_meas : Measurable qProf) (hq_Icc : ∀ y, qProf y ∈ Set.Icc 0 1) (x : ℝ) :
    Integrable (fun z : ℝ × ℝ ↦ contagionKernel R |x - z.1| * z.2)
      (corridorGraphMeasure qProf) := by
  have hg : Measurable (fun y : ℝ ↦ (y, qProf y)) := measurable_id.prodMk hq_meas
  rw [corridorGraphMeasure_def]
  have hsm : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ contagionKernel R |x - z.1| * z.2)
      ((Measure.restrict volume (Set.Ioc (0 : ℝ) 10)).map (fun y ↦ (y, qProf y))) :=
    (((continuous_contagionKernel hR).comp
      (continuous_const.sub continuous_fst).abs).mul continuous_snd).aestronglyMeasurable
  refine (integrable_map_measure hsm hg.aemeasurable).mpr <|
    (((integrable_contagionKernel hR).comp_sub_left x).restrict).mono'
      (((((continuous_contagionKernel hR).comp
        (continuous_const.sub continuous_id).abs).measurable).mul hq_meas).aestronglyMeasurable) ?_
  filter_upwards with y; have hy := hq_Icc y
  change ‖contagionKernel R |x - y| * qProf y‖ ≤ contagionKernel R |x - y|
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (contagionKernel_pos hR _), abs_of_nonneg hy.1]
  exact (mul_le_mul_of_nonneg_left hy.2 (contagionKernel_pos hR _).le).trans_eq (mul_one _)

private lemma integral_corridorGraphMeasure_eq {qProf : ℝ → ℝ} (hq_meas : Measurable qProf)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    (∫ z, f z ∂corridorGraphMeasure qProf) = ∫ y in (0 : ℝ)..10, f (y, qProf y) := by
  have hg : Measurable (fun x : ℝ ↦ (x, qProf x)) := measurable_id.prodMk hq_meas
  rw [corridorGraphMeasure_def, integral_map hg.aemeasurable hf.aestronglyMeasurable,
    ← intervalIntegral.integral_of_le (by norm_num)]

/-- **Uncertain two-point corridor mixture bridge**: for $R > 0$ and measurable profiles `qBase`,
`qAlt` valued in $[0, 1]$, `continuumSickness` on the $60\%$–$40\%$ mixture measure
`(3 / 5) • corridorGraphMeasure qBase + (2 / 5) • corridorGraphMeasure qAlt` equals
`corridorQStar R (corridorICBisMean qAlt qBase) x`. -/
theorem continuumSickness_corridorMixture {R : ℝ} (hR : 0 < R)
    {qBase qAlt : ℝ → ℝ} (hBase_meas : Measurable qBase) (hAlt_meas : Measurable qAlt)
    (hBase_Icc : ∀ y, qBase y ∈ Set.Icc 0 1) (hAlt_Icc : ∀ y, qAlt y ∈ Set.Icc 0 1) (x : ℝ) :
    continuumSickness R
      ((3 / 5 : ℝ≥0∞) • corridorGraphMeasure qBase +
        (2 / 5 : ℝ≥0∞) • corridorGraphMeasure qAlt) x =
      corridorQStar R (corridorICBisMean qAlt qBase) x := by
  have hc1_top : (3 / 5 : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hc2_top : (2 / 5 : ℝ≥0∞) ≠ ⊤ := by finiteness
  have hc1_real : ((3 / 5 : ℝ≥0∞)).toReal = 3 / 5 := by norm_num
  have hc2_real : ((2 / 5 : ℝ≥0∞)).toReal = 2 / 5 := by norm_num
  have hf_den : Continuous (fun z : ℝ × ℝ ↦ contagionKernel R |x - z.1|) :=
    (continuous_contagionKernel hR).comp (continuous_const.sub continuous_fst).abs
  have hf_num : Continuous (fun z : ℝ × ℝ ↦ contagionKernel R |x - z.1| * z.2) :=
    hf_den.mul continuous_snd
  rw [continuumSickness_def, corridorQStar_def,
    integral_add_measure
      ((integrable_kernel_mul_corridorGraphMeasure hR hBase_meas hBase_Icc x).smul_measure hc1_top)
      ((integrable_kernel_mul_corridorGraphMeasure hR hAlt_meas hAlt_Icc x).smul_measure hc2_top),
    integral_add_measure
      ((integrable_kernel_measure hR (corridorGraphMeasure qBase) x).smul_measure hc1_top)
      ((integrable_kernel_measure hR (corridorGraphMeasure qAlt) x).smul_measure hc2_top),
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_smul_measure,
    hc1_real, hc2_real, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    integral_corridorGraphMeasure_eq hBase_meas hf_num,
    integral_corridorGraphMeasure_eq hAlt_meas hf_num,
    integral_corridorGraphMeasure_eq hBase_meas hf_den,
    integral_corridorGraphMeasure_eq hAlt_meas hf_den]
  simp_rw [contagionKernel_abs, contagionKernel_def]
  rw [show (3 / 5 : ℝ) * (∫ y in (0 : ℝ)..10, R / (((x - y) ^ 2 + R ^ 2) * Real.pi)) +
      (2 / 5 : ℝ) * (∫ y in (0 : ℝ)..10, R / (((x - y) ^ 2 + R ^ 2) * Real.pi)) =
      ∫ y in (0 : ℝ)..10, R / (((x - y) ^ 2 + R ^ 2) * Real.pi) by ring]; congr 1
  have hii : ∀ {qP : ℝ → ℝ}, Measurable qP → (∀ y, qP y ∈ Set.Icc 0 1) →
      IntervalIntegrable (fun y ↦ (R / (((x - y) ^ 2 + R ^ 2) * Real.pi)) * qP y) volume 0 10 := by
    intro qP hqm hqi; rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
    have hi := integrable_kernel_mul_corridorGraphMeasure hR hqm hqi x
    rw [corridorGraphMeasure_def,
      integrable_map_measure hi.aestronglyMeasurable (measurable_id.prodMk hqm).aemeasurable] at hi
    exact hi.congr (.of_forall fun y ↦ by simp [contagionKernel_def])
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((hii hBase_meas hBase_Icc).const_mul _)
      ((hii hAlt_meas hAlt_Icc).const_mul _)]
  exact intervalIntegral.integral_congr fun y _ ↦ by rw [corridorICBisMean_def]; ring

/-- **Deterministic corridor graph bridge**: for $R > 0$ and measurable `qProf` valued in $[0, 1]$,
`continuumSickness R (corridorGraphMeasure qProf) x = corridorQStar R qProf x`. -/
theorem continuumSickness_corridorGraphMeasure {R : ℝ} (hR : 0 < R)
    {qProf : ℝ → ℝ} (hq_meas : Measurable qProf) (hq_Icc : ∀ y, qProf y ∈ Set.Icc 0 1) (x : ℝ) :
    continuumSickness R (corridorGraphMeasure qProf) x = corridorQStar R qProf x := by
  have hsum : (3 / 5 : ℝ≥0∞) • corridorGraphMeasure qProf +
      (2 / 5 : ℝ≥0∞) • corridorGraphMeasure qProf = corridorGraphMeasure qProf := by
    rw [← add_smul, ENNReal.div_add_div_same]
    have h1 : ((3 : ℝ≥0∞) + 2) / 5 = 1 := by
      norm_num; exact ENNReal.div_self (by norm_num) (by finiteness)
    rw [h1, one_smul]
  rw [← hsum, continuumSickness_corridorMixture hR hq_meas hq_meas hq_Icc hq_Icc x]
  congr 1; ext y; exact corridorICBisMean_self qProf y

/-- Specialization of `continuumSickness_corridorGraphMeasure` to `IC1`. -/
theorem continuumSickness_corridorIC1Profile {R : ℝ} (hR : 0 < R) (x : ℝ) :
    continuumSickness R (corridorGraphMeasure corridorIC1Profile) x =
      corridorQStar R corridorIC1Profile x :=
  continuumSickness_corridorGraphMeasure hR measurable_corridorIC1Profile
    corridorIC1Profile_mem_Icc x

/-- Specialization of `continuumSickness_corridorGraphMeasure` to `IC2`. -/
theorem continuumSickness_corridorIC2Profile {R : ℝ} (hR : 0 < R) (x : ℝ) :
    continuumSickness R (corridorGraphMeasure corridorIC2Profile) x =
      corridorQStar R corridorIC2Profile x :=
  continuumSickness_corridorGraphMeasure hR measurable_corridorIC2Profile
    corridorIC2Profile_mem_Icc x

/-- Specialization of `continuumSickness_corridorMixture` to `IC1-bis`. -/
theorem continuumSickness_corridorIC1Bis {R : ℝ} (hR : 0 < R)
    {qAlt : ℝ → ℝ} (hAlt_meas : Measurable qAlt) (hAlt_Icc : ∀ y, qAlt y ∈ Set.Icc 0 1) (x : ℝ) :
    continuumSickness R ((3 / 5 : ℝ≥0∞) • corridorGraphMeasure corridorIC1Profile +
      (2 / 5 : ℝ≥0∞) • corridorGraphMeasure qAlt) x =
      corridorQStar R (corridorICBisMean qAlt corridorIC1Profile) x :=
  continuumSickness_corridorMixture hR measurable_corridorIC1Profile hAlt_meas
    corridorIC1Profile_mem_Icc hAlt_Icc x

/-- Specialization of `continuumSickness_corridorMixture` to `IC2-bis`. -/
theorem continuumSickness_corridorIC2Bis {R : ℝ} (hR : 0 < R)
    {qAlt : ℝ → ℝ} (hAlt_meas : Measurable qAlt) (hAlt_Icc : ∀ y, qAlt y ∈ Set.Icc 0 1) (x : ℝ) :
    continuumSickness R ((3 / 5 : ℝ≥0∞) • corridorGraphMeasure corridorIC2Profile +
      (2 / 5 : ℝ≥0∞) • corridorGraphMeasure qAlt) x =
      corridorQStar R (corridorICBisMean qAlt corridorIC2Profile) x :=
  continuumSickness_corridorMixture hR measurable_corridorIC2Profile hAlt_meas
    corridorIC2Profile_mem_Icc hAlt_Icc x

/-- **Kinetic-to-upwind positivity bridge**: for $R > 0$ and $\mu \in \mathcal{P}(\mathbb{R}^2)$
supported in $\mathbb{R} \times [0, 1]$, evaluating `continuumSickness` at
`contagionNodeX (1 / 10)` preserves nonnegativity of `contagionEulerStep` across all four
narrow-corridor regimes. -/
theorem continuumSickness_contagionNodeX_euler_nonneg {R : ℝ} (hR : 0 < R)
    (μ : ProbabilityMeasure (ℝ × ℝ))
    (hsupp : (μ : Measure (ℝ × ℝ)) (Set.univ ×ˢ Set.Icc 0 1)ᶜ = 0)
    {hGrid : ℤ → ℤ → ℝ} {j l : ℤ} (hl : 0 ≤ l) (hh : ∀ k m, 0 ≤ hGrid k m) :
    let qStar := fun k ↦ continuumSickness R (μ : Measure (ℝ × ℝ)) (contagionNodeX (1 / 10) k)
    0 ≤ contagionEulerStep (1 / 20000) (1 / 10) (1 / 100) 100 (fun _ ↦ 0) (fun _ ↦ 0) qStar hGrid
        j l ∧
      0 ≤ contagionEulerStep (1 / 10000) (1 / 10) (1 / 100) 50 (fun _ ↦ 0) (fun _ ↦ 0) qStar hGrid
        j l ∧
      0 ≤ contagionEulerStep (1 / 20000) (1 / 10) (1 / 100) 100 (fun _ ↦ 1) (fun _ ↦ 0) qStar hGrid
        j l ∧
      0 ≤ contagionEulerStep (1 / 10000) (1 / 10) (1 / 100) 50 (fun _ ↦ 1) (fun _ ↦ 0) qStar hGrid
        j l :=
  corridor_all_four_regimes_euler_nonneg
    (continuumSickness_mem_Icc hR μ hsupp (contagionNodeX (1 / 10) j)).2 hl hh

end CorridorBridges

end Papers.arxiv_2103_15151
