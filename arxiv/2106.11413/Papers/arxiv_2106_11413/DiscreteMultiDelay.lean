module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Doldo, Jamol Pender, "A Note on the
   Interpretation of Distributed Delay Equations", arXiv:2106.11413,
   https://arxiv.org/abs/2106.11413. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11413.SamplingSLLN
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Probability.StrongLaw

/-!
# Discrete Random Delays and Multi-Delay Differential Equations

This module formalizes Section 1.2 of Philip Doldo and Jamol Pender,
*"A Note on the Interpretation of Distributed Delay Equations"* (`arXiv:2106.11413v1`), under
standard Lean axioms.

## Mathematical overview

1. **Discrete delay probability law** (`discreteDelayMeasure`): Given $m$ point delays
   $d_0, \dots, d_{m-1} \in \mathbb{R}$ and weights $p_0, \dots, p_{m-1} \in \mathbb{R}$, the
   weighted Dirac measure $\mu = \sum_{k=0}^{m-1} p_k \delta_{d_k}$ is a Borel probability
   measure when $p_k \ge 0$ and $\sum_k p_k = 1$ (`isProbabilityMeasure_discreteDelayMeasure`),
   supported on $[0, \sum_k d_k]$ whenever $d_k \ge 0$ (`discreteDelayMeasure_Iio_eq_zero`,
   `exists_bddSupport_discreteDelayMeasure`), with singleton masses $\mu(\{d_k\}) = p_k$ when
   $d$ is injective (`discreteDelayMeasure_singleton_of_injective`).
2. **Component DDEs, sample-count grouping, and Strong Law for proportions** (`sampleCount`):
   Each component trajectory $v_k = \mathrm{constantDelaySol}\,\alpha\,(d_k)\,\phi$ solves
   $\dot{v}_k(t) = \alpha \cdot v_k(t - d_k)$ (`isConstantDelaySol_component`). Grouping $M$
   delay realizations by multiplicity $M_k(\omega)$ (`sampleCount`) yields
   $\sum_{k=0}^{m-1} M_k(\omega) = M$ (`sum_sampleCount_eq`) and rewrites the empirical sample
   mean as $v_{R_M}(\omega, t) = \sum_{k=0}^{m-1} (M_k(\omega) / M) \cdot v_k(t)$
   (`sampledMeanSol_eq_sum_sampleCount`). For an i.i.d. delay sequence drawn from
   `discreteDelayMeasure d p`, the proportions $M_k(\omega) / M$ converge almost surely to $p_k$
   (`tendsto_sampleCount_div_ae`), and $v_{R_M}(\omega, t)$ converges almost surely for all
   $t \in \mathbb{R}$ to $v_R(t) = \sum_{k=0}^{m-1} p_k v_k(t)$ (`sampledLimitDiscrete`,
   `tendsto_sampledMeanSol_discrete_ae`) without boundedness assumptions on $\phi$.
3. **Differential equation of the sampled solution average** (`sampledLimitDiscrete`):
   Differentiating $v_R(t) = \sum_{k=0}^{m-1} p_k v_k(t)$ on $[0, \infty)$ gives
   $\dot{v}_R(t) = \sum_{k=0}^{m-1} p_k \dot{v}_k(t) =
   \alpha \cdot \sum_{k=0}^{m-1} p_k v_k(t - d_k)$
   (`hasDerivWithinAt_sampledLimitDiscrete`, `hasDerivWithinAt_sampledLimitDiscrete_factor`).
4. **Multi-delay equation and right-hand-side operator averaging** (`sampledDelayOp`):
   By contrast, `distributedDelaySol α (discreteDelayMeasure d p) φ` solves the deterministic
   multi-delay equation $\dot{v}_D(t) = \alpha \cdot \sum_{k=0}^{m-1} p_k v_D(t - d_k) =
   \left(\sum_{k=0}^{m-1} p_k L_k\right)[v_D](t)$
   (`hasDerivWithinAt_distributedDelaySol_discrete`,
   `hasDerivWithinAt_distributedDelaySol_avgOp`), where $L_k = \mathrm{pointDelayOp}\,\alpha\,d_k$
   is the $k$-th right-hand-side delay operator and the empirical operator average
   $L_{R_M}(\omega) = M^{-1} \sum_{j=0}^{M-1} L_{\alpha, \Delta_j(\omega)}$ converges almost
   surely to $\sum_{k=0}^{m-1} p_k L_k$ (`tendsto_sampledDelayOp_forall_ae`).
-/

public section

namespace Papers.arxiv_2106_11413

open Dynamics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Discrete delay probability law -/

/-- Discrete Borel measure $\sum_{k=0}^{m-1} p_k \delta_{d_k}$ on $\mathbb{R}$ assigning weight
$p_k$ to each point delay $d_k$ ($k \in \mathrm{Fin}\,m$). -/
noncomputable def discreteDelayMeasure {m : ℕ} (d p : Fin m → ℝ) : Measure ℝ :=
  ∑ k : Fin m, ENNReal.ofReal (p k) • Measure.dirac (d k)

/-- Definitional unfolding of `discreteDelayMeasure` as a finite weighted sum of Dirac
measures. -/
theorem discreteDelayMeasure_def {m : ℕ} (d p : Fin m → ℝ) :
    discreteDelayMeasure d p = ∑ k : Fin m, ENNReal.ofReal (p k) • Measure.dirac (d k) := by
  rfl

/-- Evaluation of `discreteDelayMeasure` on any measurable set $s \subseteq \mathbb{R}$. -/
theorem discreteDelayMeasure_apply_of_measurableSet {m : ℕ} (d p : Fin m → ℝ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    discreteDelayMeasure d p s =
      ∑ k : Fin m, ENNReal.ofReal (p k) * s.indicator 1 (d k) := by
  rw [discreteDelayMeasure_def]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Measure.dirac_apply' (d k) hs]

/-- Every `discreteDelayMeasure d p` is a finite Borel measure on $\mathbb{R}$. -/
theorem isFiniteMeasure_discreteDelayMeasure {m : ℕ} (d p : Fin m → ℝ) :
    IsFiniteMeasure (discreteDelayMeasure d p) := by
  refine ⟨?_⟩
  rw [discreteDelayMeasure_apply_of_measurableSet d p MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  exact ENNReal.sum_lt_top.mpr fun k _ ↦ ENNReal.ofReal_lt_top

/-- When $p_k \ge 0$ for all $k$ and $\sum_{k=0}^{m-1} p_k = 1$, `discreteDelayMeasure d p` is a
Borel probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_discreteDelayMeasure {m : ℕ} (d : Fin m → ℝ) {p : Fin m → ℝ}
    (hp_nonneg : ∀ k : Fin m, 0 ≤ p k) (hp_sum : ∑ k : Fin m, p k = 1) :
    IsProbabilityMeasure (discreteDelayMeasure d p) := by
  refine ⟨?_⟩
  rw [discreteDelayMeasure_apply_of_measurableSet d p MeasurableSet.univ]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hp_nonneg k, hp_sum, ENNReal.ofReal_one]

/-- If every point delay satisfies $d_k \ge 0$, `discreteDelayMeasure d p` assigns zero mass to
$(-\infty, 0)$. -/
theorem discreteDelayMeasure_Iio_eq_zero {m : ℕ} {d : Fin m → ℝ} (p : Fin m → ℝ)
    (hd_nonneg : ∀ k : Fin m, 0 ≤ d k) :
    discreteDelayMeasure d p (Set.Iio 0) = 0 := by
  rw [discreteDelayMeasure_apply_of_measurableSet d p measurableSet_Iio]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Set.indicator_of_notMem (by simp [hd_nonneg k]), mul_zero]

/-- If every point delay satisfies $d_k \ge 0$, `discreteDelayMeasure d p` has bounded support
contained in $(-\infty, R]$ with $R = \sum_{k=0}^{m-1} d_k \ge 0$. -/
theorem exists_bddSupport_discreteDelayMeasure {m : ℕ} {d : Fin m → ℝ} (p : Fin m → ℝ)
    (hd_nonneg : ∀ k : Fin m, 0 ≤ d k) :
    ∃ R ≥ 0, discreteDelayMeasure d p (Set.Ioi R) = 0 := by
  refine ⟨∑ k : Fin m, d k, Finset.sum_nonneg fun k _ ↦ hd_nonneg k, ?_⟩
  rw [discreteDelayMeasure_apply_of_measurableSet d p measurableSet_Ioi]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hle : d k ≤ ∑ j : Fin m, d j :=
    Finset.single_le_sum (fun j _ ↦ hd_nonneg j) (Finset.mem_univ k)
  rw [Set.indicator_of_notMem (not_lt.mpr hle), mul_zero]

/-- When the delay tuple $d : \mathrm{Fin}\,m \to \mathbb{R}$ has pairwise distinct entries, the
measure of the singleton $\{d_k\}$ under `discreteDelayMeasure d p` equals
`ENNReal.ofReal (p k)`. -/
theorem discreteDelayMeasure_singleton_of_injective {m : ℕ} {d : Fin m → ℝ}
    (hd_inj : Function.Injective d) (p : Fin m → ℝ) (k : Fin m) :
    discreteDelayMeasure d p {d k} = ENNReal.ofReal (p k) := by
  rw [discreteDelayMeasure_apply_of_measurableSet d p (measurableSet_singleton (d k))]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hjk
    have hdj : d j ≠ d k := fun h ↦ hjk (hd_inj h)
    rw [Set.indicator_of_notMem (by simpa using hdj), mul_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Real-valued singleton mass `(discreteDelayMeasure d p).real {d k} = p k` when $d$ is injective
and $p_k \ge 0$. -/
theorem discreteDelayMeasure_real_singleton_of_injective {m : ℕ} {d : Fin m → ℝ}
    (hd_inj : Function.Injective d) {p : Fin m → ℝ} (hp_nonneg : ∀ j : Fin m, 0 ≤ p j)
    (k : Fin m) :
    (discreteDelayMeasure d p).real {d k} = p k := by
  rw [Measure.real, discreteDelayMeasure_singleton_of_injective hd_inj p k,
    ENNReal.toReal_ofReal (hp_nonneg k)]

/-- `discreteDelayMeasure d p` assigns zero mass to the complement of `Set.range d`. -/
theorem discreteDelayMeasure_compl_range_eq_zero {m : ℕ} (d p : Fin m → ℝ) :
    discreteDelayMeasure d p (Set.range d)ᶜ = 0 := by
  have hmeas : MeasurableSet (Set.range d)ᶜ := (Set.finite_range d).measurableSet.compl
  rw [discreteDelayMeasure_apply_of_measurableSet d p hmeas]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hnotMem : d k ∉ (Set.range d)ᶜ := by simp
  rw [Set.indicator_of_notMem hnotMem, mul_zero]

/-- Under an i.i.d. sample $\Delta$ from `discreteDelayMeasure d p`, almost surely every sample
realization $\Delta_j(\omega)$ lies in `Set.range d`. -/
theorem ae_forall_mem_range_discrete {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {d p : Fin m → ℝ} {Δ : ℕ → Ω → ℝ} {P : Measure Ω}
    (hΔ : IsIIDSample Δ (discreteDelayMeasure d p) P) :
    ∀ᵐ ω ∂P, ∀ j : ℕ, Δ j ω ∈ Set.range d := by
  rw [ae_all_iff]
  intro j
  rw [ae_iff]
  have hmeas : MeasurableSet (Set.range d)ᶜ := (Set.finite_range d).measurableSet.compl
  have hpre : {ω : Ω | ¬ Δ j ω ∈ Set.range d} = Δ j ⁻¹' (Set.range d)ᶜ := rfl
  rw [hpre, ← Measure.map_apply (hΔ.measurable j) hmeas, hΔ.map_eq j]
  exact discreteDelayMeasure_compl_range_eq_zero d p

/-! ### Component equations, sample-count grouping, and SLLN for sample proportions -/

/-- Each deterministic component trajectory `constantDelaySol α (d k) φ` solves the constant-delay
differential equation $\dot{v}_k(t) = \alpha \cdot v_k(t - d_k)$ when $d_k \ge 0$ and $\phi$ is
continuous on $(-\infty, 0]$. -/
theorem isConstantDelaySol_component {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m : ℕ} (α : ℝ) {d : Fin m → ℝ} (hd_nonneg : ∀ k : Fin m, 0 ≤ d k)
    {φ : ℝ → E} (hφ_cont : ContinuousOn φ (Set.Iic 0)) (k : Fin m) :
    IsConstantDelaySol α (d k) φ (constantDelaySol α (d k) φ) :=
  isConstantDelaySol_constantDelaySol (hd_nonneg k) hφ_cont

/-- Number $M_k(\omega)$ of samples among $\Delta_0(\omega), \dots, \Delta_{M-1}(\omega)$ taking
the $k$-th discrete delay value $d_k$. -/
noncomputable def sampleCount {Ω : Type*} {m : ℕ} (Δ : ℕ → Ω → ℝ) (d : Fin m → ℝ)
    (k : Fin m) (M : ℕ) (ω : Ω) : ℕ :=
  (@Finset.filter ℕ (fun j ↦ Δ j ω = d k) (fun _ ↦ Classical.propDecidable _)
    (Finset.range M)).card

/-- Unapplied definitional unfolding of `sampleCount`. -/
theorem sampleCount_def {Ω : Type*} {m : ℕ} (Δ : ℕ → Ω → ℝ) (d : Fin m → ℝ) :
    sampleCount Δ d = fun k M ω ↦
      (@Finset.filter ℕ (fun j ↦ Δ j ω = d k) (fun _ ↦ Classical.propDecidable _)
        (Finset.range M)).card := by
  rfl

/-- Pointwise evaluation of `sampleCount` as the cardinality of matching sample indices in
`Finset.range M`. -/
@[simp, grind =]
theorem sampleCount_apply {Ω : Type*} {m : ℕ} (Δ : ℕ → Ω → ℝ) (d : Fin m → ℝ)
    (k : Fin m) (M : ℕ) (ω : Ω) :
    sampleCount Δ d k M ω =
      (@Finset.filter ℕ (fun j ↦ Δ j ω = d k) (fun _ ↦ Classical.propDecidable _)
        (Finset.range M)).card := by
  rfl

/-- With zero samples, `sampleCount` evaluates to `0`. -/
theorem sampleCount_zero {Ω : Type*} {m : ℕ} (Δ : ℕ → Ω → ℝ) (d : Fin m → ℝ)
    (k : Fin m) (ω : Ω) :
    sampleCount Δ d k 0 ω = 0 := by
  simp

/-- Real-cast representation of `sampleCount` as the sum of indicator functions of $\{d_k\}$
across the first $M$ delay samples. -/
theorem sampleCount_cast_eq_sum_indicator {Ω : Type*} {m : ℕ} (Δ : ℕ → Ω → ℝ)
    (d : Fin m → ℝ) (k : Fin m) (M : ℕ) (ω : Ω) :
    (sampleCount Δ d k M ω : ℝ) =
      ∑ j ∈ Finset.range M, ({d k} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) (Δ j ω) := by
  classical
  rw [sampleCount_apply, Finset.filter_congr_decidable, Finset.card_eq_sum_ones, Nat.cast_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases h : Δ j ω = d k
  · simp [h]
  · simp [h]

private lemma fiber_biUnion_eq_range {Ω : Type*} {m : ℕ} {Δ : ℕ → Ω → ℝ} {d : Fin m → ℝ}
    {M : ℕ} {ω : Ω} (hmem : ∀ j < M, ∃ k : Fin m, Δ j ω = d k) :
    Finset.univ.biUnion
      (fun k : Fin m ↦ @Finset.filter ℕ (fun j ↦ Δ j ω = d k)
        (fun _ ↦ Classical.propDecidable _) (Finset.range M)) = Finset.range M := by
  ext j
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_range]
  exact ⟨fun ⟨_, hjM, _⟩ ↦ hjM, fun hjM ↦ let ⟨k, hk⟩ := hmem j hjM; ⟨k, hjM, hk⟩⟩

private lemma pairwiseDisjoint_fiber {Ω : Type*} {m : ℕ} (Δ : ℕ → Ω → ℝ) {d : Fin m → ℝ}
    (hd_inj : Function.Injective d) (M : ℕ) (ω : Ω) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)))
      (fun k : Fin m ↦ @Finset.filter ℕ (fun j ↦ Δ j ω = d k)
        (fun _ ↦ Classical.propDecidable _) (Finset.range M)) := by
  intro k₁ _ k₂ _ hk₁₂
  simp only [Function.onFun, Finset.disjoint_left]
  intro j hj₁ hj₂
  rw [Finset.mem_filter] at hj₁ hj₂
  exact hk₁₂ (hd_inj (hj₁.2.symm.trans hj₂.2))

private lemma tendsto_finset_sum_atTop {ι F : Type*} [AddCommMonoid F] [TopologicalSpace F]
    [ContinuousAdd F] (s : Finset ι) {f : ι → ℕ → F} {g : ι → F}
    (h : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun M : ℕ ↦ ∑ i ∈ s, f i M) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma continuous_finset_sum_fun {ι X F : Type*} [TopologicalSpace X] [AddCommMonoid F]
    [TopologicalSpace F] [ContinuousAdd F] (s : Finset ι) {f : ι → X → F}
    (h : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x : X ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => exact continuous_const
  | insert a s ha ih =>
    have hsum : (fun x : X ↦ ∑ i ∈ insert a s, f i x) =
        fun x : X ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hsum]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma inv_smul_sum_range_eq_sum_sampleCount {Ω F : Type*} [AddCommGroup F]
    [Module ℝ F] {m : ℕ} {Δ : ℕ → Ω → ℝ} {d : Fin m → ℝ} (hd_inj : Function.Injective d)
    {M : ℕ} {ω : Ω} (hmem : ∀ j < M, ∃ k : Fin m, Δ j ω = d k) (g : ℝ → F) :
    (M : ℝ)⁻¹ • ∑ j ∈ Finset.range M, g (Δ j ω) =
      ∑ k : Fin m, ((sampleCount Δ d k M ω : ℝ) / (M : ℝ)) • g (d k) := by
  let S : Fin m → Finset ℕ := fun k ↦
    @Finset.filter ℕ (fun j ↦ Δ j ω = d k) (fun _ ↦ Classical.propDecidable _) (Finset.range M)
  have hsum : ∑ j ∈ Finset.range M, g (Δ j ω) =
      ∑ k : Fin m, (sampleCount Δ d k M ω : ℝ) • g (d k) := by
    rw [← fiber_biUnion_eq_range hmem,
      Finset.sum_biUnion (pairwiseDisjoint_fiber Δ hd_inj M ω)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hconst : ∀ j ∈ S k, g (Δ j ω) = g (d k) := fun j hj ↦ by
      rw [(Finset.mem_filter.mp hj).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, sampleCount_apply,
      Nat.cast_smul_eq_nsmul]
  rw [hsum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, inv_mul_eq_div]

/-- When $d$ is injective and each of the first $M$ samples takes one of the values $d_k$, the
sample counts satisfy $M_0(\omega) + \dots + M_{m-1}(\omega) = M$. -/
theorem sum_sampleCount_eq {Ω : Type*} {m : ℕ} {Δ : ℕ → Ω → ℝ} {d : Fin m → ℝ}
    (hd_inj : Function.Injective d) {M : ℕ} {ω : Ω}
    (hmem : ∀ j < M, ∃ k : Fin m, Δ j ω = d k) :
    ∑ k : Fin m, sampleCount Δ d k M ω = M := by
  simp only [sampleCount_apply]
  rw [← Finset.card_biUnion (pairwiseDisjoint_fiber Δ hd_inj M ω),
    fiber_biUnion_eq_range hmem, Finset.card_range]

/-- For $M \ge 1$ samples taking values in $\{d_0, \dots, d_{m-1}\}$ with $d$ injective, the
empirical proportions $M_k(\omega) / M$ sum to $1$. -/
theorem sum_sampleCount_div_eq_one {Ω : Type*} {m : ℕ} {Δ : ℕ → Ω → ℝ} {d : Fin m → ℝ}
    (hd_inj : Function.Injective d) {M : ℕ} (hM : 1 ≤ M) {ω : Ω}
    (hmem : ∀ j < M, ∃ k : Fin m, Δ j ω = d k) :
    ∑ k : Fin m, (sampleCount Δ d k M ω : ℝ) / (M : ℝ) = 1 := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [← Finset.sum_div, ← Nat.cast_sum, sum_sampleCount_eq hd_inj hmem, div_self hM0]

/-- Grouping the $M$-sample empirical mean trajectory by discrete delay values rewrites
`sampledMeanSol α φ Δ M ω t` as $\sum_{k=0}^{m-1} (M_k(\omega) / M) \cdot v_k(t)$. -/
theorem sampledMeanSol_eq_sum_sampleCount {Ω E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} (α : ℝ) (φ : ℝ → E) {Δ : ℕ → Ω → ℝ} {d : Fin m → ℝ}
    (hd_inj : Function.Injective d) {M : ℕ} {ω : Ω}
    (hmem : ∀ j < M, ∃ k : Fin m, Δ j ω = d k) (t : ℝ) :
    sampledMeanSol α φ Δ M ω t =
      ∑ k : Fin m, ((sampleCount Δ d k M ω : ℝ) / (M : ℝ)) •
        constantDelaySol α (d k) φ t := by
  rw [sampledMeanSol_apply]
  simp only [randomDelaySol_apply]
  exact inv_smul_sum_range_eq_sum_sampleCount hd_inj hmem
    (fun δ ↦ constantDelaySol α δ φ t)

/-- **Strong Law of Large Numbers for discrete sample proportions**: for an i.i.d. delay sequence
$\Delta$ drawn from `discreteDelayMeasure d p` with $d$ injective and $p_k \ge 0$, the empirical
proportions $M_k(\omega) / M$ converge almost surely to $p_k$ as $M \to \infty$ simultaneously
for all $k \in \mathrm{Fin}\,m$. -/
theorem tendsto_sampleCount_div_ae {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {d p : Fin m → ℝ} (hd_inj : Function.Injective d) (hp_nonneg : ∀ k : Fin m, 0 ≤ p k)
    {Δ : ℕ → Ω → ℝ} {P : Measure Ω} (hΔ : IsIIDSample Δ (discreteDelayMeasure d p) P) :
    ∀ᵐ ω ∂P, ∀ k : Fin m,
      Tendsto (fun M : ℕ ↦ (sampleCount Δ d k M ω : ℝ) / (M : ℝ)) atTop (𝓝 (p k)) := by
  rw [ae_all_iff]
  intro k
  have hμ_prob : IsProbabilityMeasure (discreteDelayMeasure d p) := hΔ.isProbabilityMeasure_right
  let g : ℝ → ℝ := ({d k} : Set ℝ).indicator (fun _ ↦ (1 : ℝ))
  have hg_meas : Measurable g := measurable_const.indicator (measurableSet_singleton (d k))
  have hg_int : Integrable g (discreteDelayMeasure d p) :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_singleton (d k))
  let Y : ℕ → Ω → ℝ := fun j ↦ g ∘ Δ j
  have hY_iid : IsIIDSample Y (Measure.map g (discreteDelayMeasure d p)) P :=
    hΔ.comp_measurable hg_meas
  have hY0_int : Integrable (Y 0) P := (hΔ.hasLaw 0).integrable_comp hg_int
  have hY0_exp : ∫ ω, Y 0 ω ∂P = p k := by
    rw [(hΔ.hasLaw 0).integral_comp hg_meas.aestronglyMeasurable]
    simp only [g, integral_indicator (measurableSet_singleton (d k)), setIntegral_const,
      smul_eq_mul, mul_one]
    exact discreteDelayMeasure_real_singleton_of_injective hd_inj hp_nonneg k
  have hslln : ∀ᵐ ω ∂P, Tendsto (fun M : ℕ ↦ (M : ℝ)⁻¹ • ∑ j ∈ Finset.range M, Y j ω)
      atTop (𝓝 (∫ ω, Y 0 ω ∂P)) :=
    strong_law_ae Y hY0_int (fun _ _ hij ↦ hY_iid.iIndepFun.indepFun hij)
      (fun j ↦ hY_iid.identDistrib j 0)
  rw [hY0_exp] at hslln
  filter_upwards [hslln] with ω hω
  refine hω.congr fun M ↦ ?_
  simp only [Y, g, Function.comp_apply, smul_eq_mul, inv_mul_eq_div]
  rw [← sampleCount_cast_eq_sum_indicator]

/-! ### Limiting sampled trajectory $v_R$ and its differential equation -/

/-- Discrete-delay limiting sample-mean trajectory
$v_R(t) = \sum_{k=0}^{m-1} p_k \cdot v_{d_k}(t)$, taking the $p$-weighted linear combination of
the deterministic component solutions $v_{d_k}(t)$. -/
noncomputable def sampledLimitDiscrete {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (α : ℝ) (d p : Fin m → ℝ) (φ : ℝ → E) (t : ℝ) : E :=
  ∑ k : Fin m, p k • constantDelaySol α (d k) φ t

/-- Unapplied definitional unfolding of `sampledLimitDiscrete`. -/
theorem sampledLimitDiscrete_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (α : ℝ) (d p : Fin m → ℝ) (φ : ℝ → E) :
    sampledLimitDiscrete α d p φ = fun t ↦ ∑ k : Fin m, p k • constantDelaySol α (d k) φ t := by
  rfl

/-- Pointwise evaluation of `sampledLimitDiscrete` at time `t`. -/
@[simp, grind =]
theorem sampledLimitDiscrete_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} (α : ℝ) (d p : Fin m → ℝ) (φ : ℝ → E) (t : ℝ) :
    sampledLimitDiscrete α d p φ t = ∑ k : Fin m, p k • constantDelaySol α (d k) φ t := by
  rfl

/-- For nonnegative weights $p_k \ge 0$, the Bochner expectation
`expectedRandomDelaySol α (discreteDelayMeasure d p) φ` coincides with
`sampledLimitDiscrete α d p φ`. -/
theorem expectedRandomDelaySol_discreteDelayMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {m : ℕ} (α : ℝ) (d : Fin m → ℝ) {p : Fin m → ℝ}
    (hp_nonneg : ∀ k : Fin m, 0 ≤ p k) (φ : ℝ → E) :
    expectedRandomDelaySol α (discreteDelayMeasure d p) φ = sampledLimitDiscrete α d p φ := by
  ext t
  rw [expectedRandomDelaySol_apply, sampledLimitDiscrete_apply, discreteDelayMeasure_def]
  have hint : ∀ k ∈ (Finset.univ : Finset (Fin m)),
      Integrable (fun δ : ℝ ↦ constantDelaySol α δ φ t)
        (ENNReal.ofReal (p k) • Measure.dirac (d k)) :=
    fun k _ ↦ (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_finsetSum_measure hint]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp_nonneg k)]

/-- **Simultaneous Strong Law of Large Numbers for discrete random-delay DDEs**: for an i.i.d.
delay sequence $\Delta$ drawn from `discreteDelayMeasure d p` with $d$ injective and $p_k \ge 0$,
`sampledMeanSol α φ Δ M ω t` converges almost surely as $M \to \infty$ to
`sampledLimitDiscrete α d p φ t` simultaneously for all $t \in \mathbb{R}$, without boundedness
assumptions on $\phi$. -/
theorem tendsto_sampledMeanSol_discrete_ae {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} (α : ℝ) {d p : Fin m → ℝ}
    (hd_inj : Function.Injective d) (hp_nonneg : ∀ k : Fin m, 0 ≤ p k) (φ : ℝ → E)
    {Δ : ℕ → Ω → ℝ} {P : Measure Ω} (hΔ : IsIIDSample Δ (discreteDelayMeasure d p) P) :
    ∀ᵐ ω ∂P, ∀ t : ℝ,
      Tendsto (fun M : ℕ ↦ sampledMeanSol α φ Δ M ω t) atTop
        (𝓝 (sampledLimitDiscrete α d p φ t)) := by
  filter_upwards [ae_forall_mem_range_discrete hΔ,
    tendsto_sampleCount_div_ae hd_inj hp_nonneg hΔ] with ω hω_mem hω_lim t
  have hmem : ∀ M : ℕ, ∀ j < M, ∃ k : Fin m, Δ j ω = d k := fun M j _ ↦ by
    simpa only [Set.mem_range, eq_comm] using hω_mem j
  rw [sampledLimitDiscrete_apply]
  refine (tendsto_finset_sum_atTop Finset.univ fun k _ ↦
    (hω_lim k).smul_const (constantDelaySol α (d k) φ t)).congr fun M ↦ ?_
  exact (sampledMeanSol_eq_sum_sampleCount α φ hd_inj (hmem M) t).symm

/-- On the past $(-\infty, 0]$, `sampledLimitDiscrete α d p φ` coincides with the initial history
$\phi$ whenever $d_k \ge 0$, $\sum_k p_k = 1$, and $\phi$ is continuous on $(-\infty, 0]$. -/
theorem sampledLimitDiscrete_eq_history {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m : ℕ} (α : ℝ) {d p : Fin m → ℝ}
    (hd_nonneg : ∀ k : Fin m, 0 ≤ d k) (hp_sum : ∑ k : Fin m, p k = 1) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) {t : ℝ} (ht : t ≤ 0) :
    sampledLimitDiscrete α d p φ t = φ t := by
  rw [sampledLimitDiscrete_apply]
  have hterm : ∀ k ∈ (Finset.univ : Finset (Fin m)),
      p k • constantDelaySol α (d k) φ t = p k • φ t := fun k _ ↦ by
    rw [(isConstantDelaySol_component α hd_nonneg hφ_cont k).eq_history ht]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, hp_sum, one_smul]

/-- `sampledLimitDiscrete α d p φ` is globally continuous on $\mathbb{R}$ when $d_k \ge 0$ and
$\phi$ is continuous on $(-\infty, 0]$. -/
theorem continuous_sampledLimitDiscrete {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m : ℕ} (α : ℝ) {d : Fin m → ℝ} (hd_nonneg : ∀ k : Fin m, 0 ≤ d k)
    (p : Fin m → ℝ) {φ : ℝ → E} (hφ_cont : ContinuousOn φ (Set.Iic 0)) :
    Continuous (sampledLimitDiscrete α d p φ) := by
  rw [sampledLimitDiscrete_def]
  exact continuous_finset_sum_fun Finset.univ fun k _ ↦
    continuous_const.smul (isConstantDelaySol_component α hd_nonneg hφ_cont k).continuous

/-- Right-hand derivative of `sampledLimitDiscrete` on $[0, \infty)$ as the weighted sum of
component derivatives $\sum_{k=0}^{m-1} p_k (\alpha \cdot v_k(t - d_k))$. -/
theorem hasDerivWithinAt_sampledLimitDiscrete {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {m : ℕ} (α : ℝ) {d : Fin m → ℝ}
    (hd_nonneg : ∀ k : Fin m, 0 ≤ d k) (p : Fin m → ℝ) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (sampledLimitDiscrete α d p φ)
      (∑ k : Fin m, p k • (α • constantDelaySol α (d k) φ (t - d k))) (Set.Ici 0) t := by
  rw [sampledLimitDiscrete_def]
  exact HasDerivWithinAt.fun_sum fun k _ ↦
    ((isConstantDelaySol_component α hd_nonneg hφ_cont k).hasDerivWithinAt_Ici ht).const_smul
      (p k)

/-- Factored right-hand derivative of `sampledLimitDiscrete` on $[0, \infty)$:
$\dot{v}_R(t) = \alpha \cdot \sum_{k=0}^{m-1} p_k v_k(t - d_k)$. -/
theorem hasDerivWithinAt_sampledLimitDiscrete_factor {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {m : ℕ} (α : ℝ) {d : Fin m → ℝ}
    (hd_nonneg : ∀ k : Fin m, 0 ≤ d k) (p : Fin m → ℝ) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (sampledLimitDiscrete α d p φ)
      (α • ∑ k : Fin m, p k • constantDelaySol α (d k) φ (t - d k)) (Set.Ici 0) t := by
  have hfac : α • ∑ k : Fin m, p k • constantDelaySol α (d k) φ (t - d k) =
      ∑ k : Fin m, p k • (α • constantDelaySol α (d k) φ (t - d k)) := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ smul_comm α (p k) _
  rw [hfac]
  exact hasDerivWithinAt_sampledLimitDiscrete α hd_nonneg p hφ_cont ht

/-- Two-sided derivative of `sampledLimitDiscrete` at strictly positive times $t > 0$. -/
theorem hasDerivAt_sampledLimitDiscrete_of_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {m : ℕ} (α : ℝ) {d : Fin m → ℝ}
    (hd_nonneg : ∀ k : Fin m, 0 ≤ d k) (p : Fin m → ℝ) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (sampledLimitDiscrete α d p φ)
      (α • ∑ k : Fin m, p k • constantDelaySol α (d k) φ (t - d k)) t :=
  (hasDerivWithinAt_sampledLimitDiscrete_factor α hd_nonneg p hφ_cont ht.le).hasDerivAt
    (Ici_mem_nhds ht)

/-! ### Multi-delay differential equation $v_D$ and right-hand-side operator averaging -/

/-- For nonnegative discrete delays $d_k \ge 0$ and any continuous initial history $\phi$ on
$(-\infty, 0]$ (without boundedness assumptions), the trajectory
`distributedDelaySol α (discreteDelayMeasure d p) φ` solves
`IsMeasureDelaySol α (discreteDelayMeasure d p) φ`. -/
theorem isMeasureDelaySol_discreteDelayMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {m : ℕ} (α : ℝ) {d : Fin m → ℝ} (p : Fin m → ℝ)
    (hd_nonneg : ∀ k : Fin m, 0 ≤ d k) {φ : ℝ → E} (hφ_cont : ContinuousOn φ (Set.Iic 0)) :
    IsMeasureDelaySol α (discreteDelayMeasure d p) φ
      (distributedDelaySol α (discreteDelayMeasure d p) φ) := by
  have _ : IsFiniteMeasure (discreteDelayMeasure d p) :=
    isFiniteMeasure_discreteDelayMeasure d p
  exact isMeasureDelaySol_distributedDelaySol_of_bddSupport
    (discreteDelayMeasure_Iio_eq_zero p hd_nonneg)
    (exists_bddSupport_discreteDelayMeasure p hd_nonneg) hφ_cont

/-- Expectation-form right-hand derivative
$\dot{v}_D(t) = \alpha \cdot \mathbb{E}[v_D(t - \Delta)]$ for $t \ge 0$ of the discrete
distributed-delay trajectory when $\Delta$ has law `discreteDelayMeasure d p`. -/
theorem hasDerivWithinAt_distributedDelaySol_discrete_expectation {Ω E : Type*}
    [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {m : ℕ}
    (α : ℝ) {d p : Fin m → ℝ} (hd_nonneg : ∀ k : Fin m, 0 ≤ d k) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) {Δ : Ω → ℝ} {P : Measure Ω}
    (hΔ : HasLaw Δ (discreteDelayMeasure d p) P) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (distributedDelaySol α (discreteDelayMeasure d p) φ)
      (α • ∫ ω : Ω, distributedDelaySol α (discreteDelayMeasure d p) φ (t - Δ ω) ∂P)
      (Set.Ici 0) t := by
  have hu := isMeasureDelaySol_discreteDelayMeasure α p hd_nonneg hφ_cont
  have hmeas : AEStronglyMeasurable
      (fun τ : ℝ ↦ distributedDelaySol α (discreteDelayMeasure d p) φ (t - τ))
      (discreteDelayMeasure d p) :=
    (hu.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hint_eq : (∫ ω : Ω, distributedDelaySol α (discreteDelayMeasure d p) φ (t - Δ ω) ∂P) =
      ∫ τ : ℝ, distributedDelaySol α (discreteDelayMeasure d p) φ (t - τ)
        ∂(discreteDelayMeasure d p) :=
    hΔ.integral_comp hmeas
  rw [hint_eq]
  exact hu.hasDerivWithinAt_Ici ht

/-- Explicit multi-delay right-hand derivative on $[0, \infty)$ for $v_D$:
$\dot{v}_D(t) = \alpha \cdot \sum_{k=0}^{m-1} p_k v_D(t - d_k)$. -/
theorem hasDerivWithinAt_distributedDelaySol_discrete {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {m : ℕ} (α : ℝ) {d p : Fin m → ℝ}
    (hd_nonneg : ∀ k : Fin m, 0 ≤ d k) (hp_nonneg : ∀ k : Fin m, 0 ≤ p k) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (distributedDelaySol α (discreteDelayMeasure d p) φ)
      (α • ∑ k : Fin m, p k •
        distributedDelaySol α (discreteDelayMeasure d p) φ (t - d k))
      (Set.Ici 0) t := by
  have hu := isMeasureDelaySol_discreteDelayMeasure α p hd_nonneg hφ_cont
  rw [discreteDelayMeasure_def,
    isMeasureDelaySol_finset_sum_dirac_iff Finset.univ (fun k _ ↦ hp_nonneg k)] at hu
  have hderiv := hu.2.2 t ht
  rw [← discreteDelayMeasure_def] at hderiv
  have hfac : α • ∑ k : Fin m, p k •
        distributedDelaySol α (discreteDelayMeasure d p) φ (t - d k) =
      ∑ k : Fin m, p k •
        pointDelayOp α (d k) (distributedDelaySol α (discreteDelayMeasure d p) φ) t := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pointDelayOp_apply, smul_comm]
  rw [hfac]
  exact hderiv

/-- Two-sided multi-delay derivative of $v_D$ at strictly positive times $t > 0$. -/
theorem hasDerivAt_distributedDelaySol_discrete_of_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {m : ℕ} (α : ℝ) {d p : Fin m → ℝ}
    (hd_nonneg : ∀ k : Fin m, 0 ≤ d k) (hp_nonneg : ∀ k : Fin m, 0 ≤ p k) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (distributedDelaySol α (discreteDelayMeasure d p) φ)
      (α • ∑ k : Fin m, p k •
        distributedDelaySol α (discreteDelayMeasure d p) φ (t - d k)) t :=
  (hasDerivWithinAt_distributedDelaySol_discrete α hd_nonneg hp_nonneg hφ_cont ht.le).hasDerivAt
    (Ici_mem_nhds ht)

/-- Operator-form component derivative $\dot{v}_k(t) = L_k[v_k](t)$ on $[0, \infty)$, where
$L_k = \mathrm{pointDelayOp}\,\alpha\,(d_k)$. -/
theorem hasDerivWithinAt_component_pointDelayOp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {m : ℕ} (α : ℝ) {d : Fin m → ℝ}
    (hd_nonneg : ∀ k : Fin m, 0 ≤ d k) {φ : ℝ → E} (hφ_cont : ContinuousOn φ (Set.Iic 0))
    (k : Fin m) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (constantDelaySol α (d k) φ)
      (pointDelayOp α (d k) (constantDelaySol α (d k) φ) t) (Set.Ici 0) t := by
  rw [pointDelayOp_apply]
  exact (isConstantDelaySol_component α hd_nonneg hφ_cont k).hasDerivWithinAt_Ici ht

/-- Weighted-operator-sum right-hand derivative of $v_D$ on $[0, \infty)$:
$\dot{v}_D(t) = \sum_{k=0}^{m-1} p_k L_k[v_D](t)$. -/
theorem hasDerivWithinAt_distributedDelaySol_sum_pointDelayOp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {m : ℕ} (α : ℝ) {d p : Fin m → ℝ}
    (hd_nonneg : ∀ k : Fin m, 0 ≤ d k) (hp_nonneg : ∀ k : Fin m, 0 ≤ p k) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (distributedDelaySol α (discreteDelayMeasure d p) φ)
      (∑ k : Fin m, p k •
        pointDelayOp α (d k) (distributedDelaySol α (discreteDelayMeasure d p) φ) t)
      (Set.Ici 0) t := by
  have hu := isMeasureDelaySol_discreteDelayMeasure α p hd_nonneg hφ_cont
  rw [discreteDelayMeasure_def,
    isMeasureDelaySol_finset_sum_dirac_iff Finset.univ (fun k _ ↦ hp_nonneg k)] at hu
  have hderiv := hu.2.2 t ht
  rwa [← discreteDelayMeasure_def] at hderiv

/-- Averaged-operator right-hand derivative of $v_D$ on $[0, \infty)$:
$\dot{v}_D(t) = \left(\sum_{k=0}^{m-1} p_k L_k\right)[v_D](t)$. -/
theorem hasDerivWithinAt_distributedDelaySol_avgOp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {m : ℕ} (α : ℝ) {d p : Fin m → ℝ}
    (hd_nonneg : ∀ k : Fin m, 0 ≤ d k) (hp_nonneg : ∀ k : Fin m, 0 ≤ p k) {φ : ℝ → E}
    (hφ_cont : ContinuousOn φ (Set.Iic 0)) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (distributedDelaySol α (discreteDelayMeasure d p) φ)
      (((∑ k : Fin m, p k • pointDelayOp α (d k))
        (distributedDelaySol α (discreteDelayMeasure d p) φ)) t)
      (Set.Ici 0) t := by
  simpa only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply] using
    hasDerivWithinAt_distributedDelaySol_sum_pointDelayOp α hd_nonneg hp_nonneg hφ_cont ht

/-- Empirical average right-hand-side delay operator
$L_{R_M}(\omega) = M^{-1} \sum_{j=0}^{M-1} L_{\alpha, \Delta_j(\omega)}$ obtained by averaging the
$M$ sampled point-delay operators. -/
noncomputable def sampledDelayOp {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (Δ : ℕ → Ω → ℝ) (M : ℕ) (ω : Ω) : (ℝ → E) →ₗ[ℝ] (ℝ → E) :=
  (M : ℝ)⁻¹ • ∑ j ∈ Finset.range M, pointDelayOp α (Δ j ω)

/-- Definitional unfolding of `sampledDelayOp` as a linear map on $\mathbb{R} \to E$. -/
theorem sampledDelayOp_def {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (Δ : ℕ → Ω → ℝ) (M : ℕ) (ω : Ω) :
    (sampledDelayOp α Δ M ω : (ℝ → E) →ₗ[ℝ] (ℝ → E)) =
      (M : ℝ)⁻¹ • ∑ j ∈ Finset.range M, pointDelayOp α (Δ j ω) := by
  rfl

/-- Pointwise evaluation of `sampledDelayOp` on a trajectory $w$ at time $t$. -/
@[simp, grind =]
theorem sampledDelayOp_apply {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (Δ : ℕ → Ω → ℝ) (M : ℕ) (ω : Ω) (w : ℝ → E) (t : ℝ) :
    sampledDelayOp α Δ M ω w t =
      (M : ℝ)⁻¹ • ∑ j ∈ Finset.range M, α • w (t - Δ j ω) := by
  rw [sampledDelayOp_def]
  simp [LinearMap.sum_apply, Finset.sum_apply]

/-- Grouping `sampledDelayOp` by discrete delay multiplicities $M_k(\omega)$ rewrites the
empirical operator as $\sum_{k=0}^{m-1} (M_k(\omega) / M) \cdot L_k$. -/
theorem sampledDelayOp_eq_sum_sampleCount {Ω E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} (α : ℝ) {Δ : ℕ → Ω → ℝ} {d : Fin m → ℝ}
    (hd_inj : Function.Injective d) {M : ℕ} {ω : Ω}
    (hmem : ∀ j < M, ∃ k : Fin m, Δ j ω = d k) :
    (sampledDelayOp α Δ M ω : (ℝ → E) →ₗ[ℝ] (ℝ → E)) =
      ∑ k : Fin m, ((sampleCount Δ d k M ω : ℝ) / (M : ℝ)) • pointDelayOp α (d k) := by
  rw [sampledDelayOp_def]
  exact inv_smul_sum_range_eq_sum_sampleCount hd_inj hmem (fun δ ↦ pointDelayOp α δ)

/-- **Strong Law of Large Numbers for sampled right-hand-side delay operators**: for an i.i.d.
delay sequence $\Delta$ drawn from `discreteDelayMeasure d p` with $d$ injective and $p_k \ge 0$,
there is a single full-measure event on which `sampledDelayOp α Δ M ω w t` converges as
$M \to \infty$ to $\left(\sum_{k=0}^{m-1} p_k L_k\right)[w](t)$ simultaneously for all
trajectories $w : \mathbb{R} \to E$ and all times $t \in \mathbb{R}$. -/
theorem tendsto_sampledDelayOp_forall_ae {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {m : ℕ} (α : ℝ) {d p : Fin m → ℝ}
    (hd_inj : Function.Injective d) (hp_nonneg : ∀ k : Fin m, 0 ≤ p k)
    {Δ : ℕ → Ω → ℝ} {P : Measure Ω} (hΔ : IsIIDSample Δ (discreteDelayMeasure d p) P) :
    ∀ᵐ ω ∂P, ∀ (w : ℝ → E) (t : ℝ),
      Tendsto (fun M : ℕ ↦ sampledDelayOp α Δ M ω w t) atTop
        (𝓝 (((∑ k : Fin m, p k • pointDelayOp α (d k)) w) t)) := by
  filter_upwards [ae_forall_mem_range_discrete hΔ,
    tendsto_sampleCount_div_ae hd_inj hp_nonneg hΔ] with ω hω_mem hω_lim w t
  have hmem : ∀ M : ℕ, ∀ j < M, ∃ k : Fin m, Δ j ω = d k := fun M j _ ↦ by
    simpa only [Set.mem_range, eq_comm] using hω_mem j
  simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply]
  refine (tendsto_finset_sum_atTop Finset.univ fun k _ ↦
    (hω_lim k).smul_const (pointDelayOp α (d k) w t)).congr fun M ↦ ?_
  have hop := congrArg (fun L : (ℝ → E) →ₗ[ℝ] (ℝ → E) ↦ L w t)
    (sampledDelayOp_eq_sum_sampleCount (E := E) α hd_inj (hmem M))
  simpa only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply]
    using hop.symm

/-- Almost surely, for every $t \ge 0$, the right-hand derivative of the discrete
distributed-delay solution $v_D$ equals the $M \to \infty$ limit of the empirically sampled delay
operator `sampledDelayOp α Δ M ω` evaluated on $v_D$ at time $t$. -/
theorem tendsto_sampledDelayOp_distributedDelaySol_ae {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {m : ℕ} (α : ℝ)
    {d p : Fin m → ℝ} (hd_inj : Function.Injective d) (hd_nonneg : ∀ k : Fin m, 0 ≤ d k)
    (hp_nonneg : ∀ k : Fin m, 0 ≤ p k) {φ : ℝ → E} (hφ_cont : ContinuousOn φ (Set.Iic 0))
    {Δ : ℕ → Ω → ℝ} {P : Measure Ω} (hΔ : IsIIDSample Δ (discreteDelayMeasure d p) P) :
    ∀ᵐ ω ∂P, ∀ t ≥ 0,
      HasDerivWithinAt (distributedDelaySol α (discreteDelayMeasure d p) φ)
        (((∑ k : Fin m, p k • pointDelayOp α (d k))
          (distributedDelaySol α (discreteDelayMeasure d p) φ)) t) (Set.Ici 0) t ∧
      Tendsto
        (fun M : ℕ ↦ sampledDelayOp α Δ M ω
          (distributedDelaySol α (discreteDelayMeasure d p) φ) t)
        atTop
        (𝓝 (((∑ k : Fin m, p k • pointDelayOp α (d k))
          (distributedDelaySol α (discreteDelayMeasure d p) φ)) t)) := by
  filter_upwards [tendsto_sampledDelayOp_forall_ae (E := E) α hd_inj hp_nonneg hΔ] with ω hω
  intro t ht
  exact ⟨hasDerivWithinAt_distributedDelaySol_avgOp α hd_nonneg hp_nonneg hφ_cont ht,
    hω (distributedDelaySol α (discreteDelayMeasure d p) φ) t⟩

/-! ### Non-vacuity witness on a two-point discrete delay distribution -/

/-- Intended-domain non-vacuity witness: a non-degenerate two-point discrete delay law with
strictly positive distinct delays $d = (1, 2)$ and strictly positive weights $p = (1/3, 2/3)$
carries a non-constant i.i.d. sample sequence on its canonical product space for which sample
proportions, empirical solution means (even for the unbounded continuous history $\phi(s) = s$),
and empirical right-hand-side delay operators simultaneously converge almost surely. -/
theorem exists_twoPoint_discrete_iidSample_convergence :
    ∃ (d p : Fin 2 → ℝ) (P : Measure (ℕ → ℝ)),
      Function.Injective d ∧ (∀ k : Fin 2, 0 < d k) ∧
      (∀ k : Fin 2, 0 < p k) ∧ ∑ k : Fin 2, p k = 1 ∧
      IsProbabilityMeasure (discreteDelayMeasure d p) ∧
      IsProbabilityMeasure P ∧
      canonicalDelaySample 0 ≠ canonicalDelaySample 1 ∧
      IsIIDSample canonicalDelaySample (discreteDelayMeasure d p) P ∧
      (∀ᵐ ω ∂P, ∀ k : Fin 2,
        Tendsto (fun M : ℕ ↦ (sampleCount canonicalDelaySample d k M ω : ℝ) / (M : ℝ))
          atTop (𝓝 (p k))) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ,
        Tendsto (fun M : ℕ ↦ sampledMeanSol 1 (fun s : ℝ ↦ s) canonicalDelaySample M ω t)
          atTop (𝓝 (sampledLimitDiscrete 1 d p (fun s : ℝ ↦ s) t))) ∧
      (∀ᵐ ω ∂P, ∀ (w : ℝ → ℝ) (t : ℝ),
        Tendsto (fun M : ℕ ↦ sampledDelayOp 1 canonicalDelaySample M ω w t) atTop
          (𝓝 (((∑ k : Fin 2, p k • pointDelayOp 1 (d k)) w) t))) := by
  let d : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 else 2
  let p : Fin 2 → ℝ := fun k ↦ if k = 0 then 1 / 3 else 2 / 3
  have hd_inj : Function.Injective d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [d] at hij ⊢
  have hd_pos : ∀ k : Fin 2, 0 < d k := fun k ↦ by fin_cases k <;> norm_num [d]
  have hp_pos : ∀ k : Fin 2, 0 < p k := fun k ↦ by fin_cases k <;> norm_num [p]
  have hp_nonneg : ∀ k : Fin 2, 0 ≤ p k := fun k ↦ (hp_pos k).le
  have hp_sum : ∑ k : Fin 2, p k = 1 := by
    rw [Fin.sum_univ_two]
    norm_num [p]
  have _ : IsProbabilityMeasure (discreteDelayMeasure d p) :=
    isProbabilityMeasure_discreteDelayMeasure d hp_nonneg hp_sum
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (Function.const ℕ (discreteDelayMeasure d p))
  have hiid : IsIIDSample canonicalDelaySample (discreteDelayMeasure d p) P :=
    isIIDSample_canonicalDelaySample (discreteDelayMeasure d p)
  have _ : IsProbabilityMeasure P := hiid.isProbabilityMeasure_left
  have hne : canonicalDelaySample 0 ≠ canonicalDelaySample 1 := by
    rw [canonicalDelaySample_def]
    exact eval_ne_eval_of_ne Nat.zero_ne_one
  refine ⟨d, p, P, hd_inj, hd_pos, hp_pos, hp_sum, inferInstance, inferInstance,
    hne, hiid,
    tendsto_sampleCount_div_ae hd_inj hp_nonneg hiid,
    tendsto_sampledMeanSol_discrete_ae 1 hd_inj hp_nonneg (fun s : ℝ ↦ s) hiid,
    tendsto_sampledDelayOp_forall_ae 1 hd_inj hp_nonneg hiid⟩

end Papers.arxiv_2106_11413
