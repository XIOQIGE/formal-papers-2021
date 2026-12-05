module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Karanasos, A. Paraskevopoulos,
   T. Magdalinos, and A. Canepa, "A unified theory for ARMA models with varying coefficients:
   One solution fits all", arXiv:2110.06168 (v1), https://arxiv.org/abs/2110.06168. Original
   paper copyright (c) 2021 M. Karanasos, A. Paraskevopoulos, T. Magdalinos, and A. Canepa,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/


public import Papers.arxiv_2110_06168.Invertibility
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Optimal Linear Forecasts and Forward Asymptotic Efficiency

Formalizes Subsections 6.2 and 6.3 ("Optimal Forecasts" and "Forward Asymptotic Efficiency") of
arXiv:2110.06168v1: $L^2$-optimal linear forecasts via orthogonal projections
(`Submodule.starProjection`) onto the infinite-history closed subspace $\mathcal{M}_s$ and
finite-history closed subspace $\mathcal{K}_s$, remote-past convergence to the unconditional mean
and variance, Hallin's MSE asymmetry across equal horizons, and forward asymptotic efficiency
(boundedness, oscillation dichotomy, and uniform boundedness of $\mathbb{MSE}_{t, s}$).

## Main declarations (in `Papers.arxiv_2110_06168`)

- Subsection 6.2 (Optimal Linear Forecasts & Hallin's MSE Asymmetry): `pastObsSubspace`,
  `finiteObsSubspace`, `forecastErrorLp`, `forecastMSE`, `optimalPredInfLp`, `optimalPredFinLp`,
  `toLpOrZero_eps_mem_pastObsSubspace`, `prop_forecast_infinite`, `prop_forecast_finite`,
  `starProjection_finiteObsSubspace_eq_pastObsSubspace`, `tendsto_forecastMSE_atBot`,
  `tendsto_starProjection_finiteObsSubspace_atBot`, `tendsto_starProjection_pastObsSubspace_atBot`,
  `forecastMSE_eq_sum_range`, `forecastMSE_const_eq`, `exists_forecastMSE_ne_same_horizon`.
- Subsection 6.3 (Forward Asymptotic Efficiency): `forwardGreenSum`, `mseOscillation`,
  `forecastMSE_le_of_forwardGreenSum_le`, `prop_forward_asymptotic_efficiency`,
  `cor_forward_asymptotic_uniform_boundedness`, `altARMA11_forecasting_witness`.

## Source correspondence & errata

Corresponds to `TimeVarying_Sept21.tex` (arXiv:2110.06168v1),
Subsection 6.2 (`SUBPREDICTOR1`, `Forecasting infinite observations`, `optimal linear predictor`,
`FE and MSE1`, `ProOptPred`, `FE and MSE2`, lines 865–936) and Subsection 6.3 (`FORWASYMPTEFFIC`,
`prop.FAE`, `cor.FAE`, lines 937–965). Source discrepancies: None.
-/

@[expose] public section

namespace Papers.arxiv_2110_06168

open MeasureTheory Filter ProbabilityTheory
open scoped BigOperators Topology ProbabilityTheory InnerProductSpace

section SharedHelpers

private lemma tendsto_atBot_iff_tendsto_nat_sub {α : Type*} [TopologicalSpace α]
    (f : ℤ → α) (t : ℤ) (L : α) :
    Tendsto f atBot (nhds L) ↔ Tendsto (fun n : ℕ ↦ f (t - (n : ℤ))) atTop (nhds L) := by
  refine ⟨fun h ↦ h.comp (tendsto_atBot.mpr fun b ↦
      eventually_atTop.mpr ⟨(t - b).toNat, fun n hn ↦ by omega⟩), fun h ↦ ?_⟩
  have hc : Tendsto (fun s : ℤ ↦ f (t - ((t - s).toNat : ℤ))) atBot (nhds L) :=
    h.comp (tendsto_atTop.mpr fun N ↦ eventually_atBot.mpr ⟨t - (N : ℤ), fun s hs ↦ by omega⟩)
  exact hc.congr' (by filter_upwards [eventually_le_atBot t] with s hs; congr 1; omega)

private lemma finset_sum_Icc_eq_range {α : Type*} [AddCommMonoid α] (t : ℤ) (N : ℕ) (f : ℤ → α) :
    (∑ r ∈ Finset.Icc (t - (N : ℤ) + 1) t, f r) = ∑ n ∈ Finset.range N, f (t - (n : ℤ)) :=
  Finset.sum_nbij' (fun r ↦ (t - r).toNat) (fun n ↦ t - (n : ℤ))
    (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
    (fun n hn ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hn; omega, by omega⟩)
    (fun r hr ↦ by have := Finset.mem_Icc.mp hr; omega) (fun n _ ↦ by omega)
    (fun r hr ↦ by have := Finset.mem_Icc.mp hr; congr 1; omega)

private lemma finset_sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) : ∑ i ∈ s, (f i) ^ 2 ≤ (∑ i ∈ s, f i) ^ 2 := by
  calc ∑ i ∈ s, (f i) ^ 2
    _ ≤ ∑ i ∈ s, (∑ j ∈ s, f j) * f i := Finset.sum_le_sum fun i hi ↦ by
        rw [sq]; exact mul_le_mul_of_nonneg_right (Finset.single_le_sum hf hi) (hf i hi)
    _ = (∑ i ∈ s, f i) ^ 2 := by rw [← Finset.mul_sum, sq]

private lemma coeFn_finset_sum_Lp {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℝ 2 μ) : Ω → ℝ) =ᵐ[μ] fun ω ↦ ∑ i ∈ s, (f i : Ω → ℝ) ω := by
  classical
  induction s using Finset.induction with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℝ 2 μ] with ω hω
    simpa only [Finset.sum_empty, Pi.zero_apply] using hω
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with ω hadd hsum
    rw [hadd, Pi.add_apply, hsum, Finset.sum_insert ha]

private lemma toLpOrZero_add' {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    toLpOrZero μ (fun ω ↦ f ω + g ω) = toLpOrZero μ f + toLpOrZero μ g := by
  have hfg : MemLp (fun ω ↦ f ω + g ω) 2 μ := hf.add hg
  apply Lp.ext
  filter_upwards [coeFn_toLpOrZero_of_memLp hfg, Lp.coeFn_add (toLpOrZero μ f) (toLpOrZero μ g),
    coeFn_toLpOrZero_of_memLp hf, coeFn_toLpOrZero_of_memLp hg] with ω h1 ha hf' hg'
  rw [h1, ha, Pi.add_apply, hf', hg']

private lemma toLpOrZero_sum_smul {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    (s : Finset ι) (c : ι → ℝ) (f : ι → Ω → ℝ) (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, c i * f i ω) 2 μ ∧
      ∑ i ∈ s, c i • toLpOrZero μ (f i) = toLpOrZero μ (fun ω ↦ ∑ i ∈ s, c i * f i ω) := by
  classical
  have hmem : MemLp (fun ω ↦ ∑ i ∈ s, c i * f i ω) 2 μ := by
    have h := memLp_finsetSum' s fun i hi ↦ (hf i hi).const_mul (c i)
    convert h using 1; ext ω; simp only [Finset.sum_apply]
  refine ⟨hmem, Lp.ext ?_⟩
  have hall : ∀ᵐ ω ∂μ, ∀ i ∈ s, (c i • toLpOrZero μ (f i) : Lp ℝ 2 μ) ω = c i * f i ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun i hi ↦ by
      filter_upwards [Lp.coeFn_smul (c i) (toLpOrZero μ (f i)),
        coeFn_toLpOrZero_of_memLp (hf i hi)] with ω hsm hf'
      rw [hsm, Pi.smul_apply, smul_eq_mul, hf']
  filter_upwards [coeFn_finset_sum_Lp s (fun i ↦ c i • toLpOrZero μ (f i)),
    coeFn_toLpOrZero_of_memLp hmem, hall] with ω hs hm ha
  rw [hs, hm]; exact Finset.sum_congr rfl fun i hi ↦ ha i hi

private lemma mem_orthogonal_closure_span {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {S : Set E} {v : E} :
    v ∈ (Submodule.topologicalClosure (Submodule.span ℝ S))ᗮ ↔ ∀ u ∈ S, ⟪u, v⟫_ℝ = 0 := by
  rw [Submodule.orthogonal_closure, Submodule.mem_orthogonal]
  refine ⟨fun h u hu ↦ h u (Submodule.subset_span hu), fun h u hu ↦ ?_⟩
  exact Submodule.span_induction (fun w hw ↦ h w hw) (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
    (fun _ _ _ ha ↦ by rw [inner_smul_left, conj_trivial, ha, mul_zero]) hu


end SharedHelpers

/-! ### 2. Section 6.2: Optimal Linear Forecasts and Hallin's MSE Asymmetry -/

section OptimalForecasts

section Subspaces

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The closed linear subspace $\mathcal{M}_s \subseteq L^2(\mu)$ generated by the constant
function $1$ and all past-and-present observations $\{y_r : r \le s\}$. -/
noncomputable def pastObsSubspace (y : ℤ → Lp ℝ 2 μ) (s : ℤ) : Submodule ℝ (Lp ℝ 2 μ) :=
  Submodule.topologicalClosure
    (Submodule.span ℝ (Set.insert (constOneLp μ) {v | ∃ r : ℤ, r ≤ s ∧ v = y r}))

theorem pastObsSubspace_def (y : ℤ → Lp ℝ 2 μ) (s : ℤ) :
    pastObsSubspace y s = Submodule.topologicalClosure
      (Submodule.span ℝ (Set.insert (constOneLp μ) {v | ∃ r : ℤ, r ≤ s ∧ v = y r})) := rfl

theorem isClosed_pastObsSubspace (y : ℤ → Lp ℝ 2 μ) (s : ℤ) :
    IsClosed (pastObsSubspace y s : Set (Lp ℝ 2 μ)) := Submodule.isClosed_topologicalClosure _

instance completeSpace_pastObsSubspace (y : ℤ → Lp ℝ 2 μ) (s : ℤ) :
    CompleteSpace (pastObsSubspace y s) := (isClosed_pastObsSubspace y s).completeSpace_coe

theorem constOneLp_mem_pastObsSubspace (y : ℤ → Lp ℝ 2 μ) (s : ℤ) :
    constOneLp μ ∈ pastObsSubspace y s :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_insert _ _))

theorem obs_mem_pastObsSubspace (y : ℤ → Lp ℝ 2 μ) {s r : ℤ} (hr : r ≤ s) :
    y r ∈ pastObsSubspace y s :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨r, hr, rfl⟩))

theorem mem_pastObsSubspace_of_tsum (y : ℤ → Lp ℝ 2 μ) (s : ℤ) {f : ℕ → Lp ℝ 2 μ} (hf : Summable f)
    (hmem : ∀ n : ℕ, f n ∈ pastObsSubspace y s) : ∑' n : ℕ, f n ∈ pastObsSubspace y s :=
  (isClosed_pastObsSubspace y s).mem_of_tendsto hf.hasSum.tendsto_sum_nat
    (Eventually.of_forall fun _ ↦ Submodule.sum_mem _ fun n _ ↦ hmem n)

theorem mem_orthogonal_pastObsSubspace_iff (y : ℤ → Lp ℝ 2 μ) (s : ℤ) {v : Lp ℝ 2 μ} :
    v ∈ (pastObsSubspace y s)ᗮ ↔
      ⟪constOneLp μ, v⟫_ℝ = 0 ∧ ∀ r : ℤ, r ≤ s → ⟪y r, v⟫_ℝ = 0 := by
  rw [pastObsSubspace_def, mem_orthogonal_closure_span]
  refine ⟨fun h ↦ ⟨h _ (Set.mem_insert _ _), fun r hr ↦ h _ (Set.mem_insert_of_mem _ ⟨r, hr, rfl⟩)⟩,
    fun ⟨h1, hy⟩ u hu ↦ ?_⟩
  rcases Set.mem_insert_iff.mp hu with rfl | ⟨r, hr, rfl⟩
  · exact h1
  · exact hy r hr

/-- The closed linear subspace $\mathcal{K}_s \subseteq L^2(\mu)$ generated by the constant
function $1$, the $p$ most recent observations $\{y_{s+1-p}, \dots, y_s\}$, and the $q$ most
recent innovations $\{\varepsilon_{s+1-q}, \dots, \varepsilon_s\}$. -/
noncomputable def finiteObsSubspace (p q : ℕ) (y ε : ℤ → Lp ℝ 2 μ) (s : ℤ) :
    Submodule ℝ (Lp ℝ 2 μ) :=
  Submodule.topologicalClosure
    (Submodule.span ℝ (Set.insert (constOneLp μ)
      ({v | ∃ r : ℤ, s + 1 - (p : ℤ) ≤ r ∧ r ≤ s ∧ v = y r} ∪
        {v | ∃ r : ℤ, s + 1 - (q : ℤ) ≤ r ∧ r ≤ s ∧ v = ε r})))

theorem finiteObsSubspace_def (p q : ℕ) (y ε : ℤ → Lp ℝ 2 μ) (s : ℤ) :
    finiteObsSubspace p q y ε s = Submodule.topologicalClosure
      (Submodule.span ℝ (Set.insert (constOneLp μ)
        ({v | ∃ r : ℤ, s + 1 - (p : ℤ) ≤ r ∧ r ≤ s ∧ v = y r} ∪
          {v | ∃ r : ℤ, s + 1 - (q : ℤ) ≤ r ∧ r ≤ s ∧ v = ε r}))) := rfl

theorem isClosed_finiteObsSubspace (p q : ℕ) (y ε : ℤ → Lp ℝ 2 μ) (s : ℤ) :
    IsClosed (finiteObsSubspace p q y ε s : Set (Lp ℝ 2 μ)) :=
  Submodule.isClosed_topologicalClosure _

instance completeSpace_finiteObsSubspace (p q : ℕ) (y ε : ℤ → Lp ℝ 2 μ) (s : ℤ) :
    CompleteSpace (finiteObsSubspace p q y ε s) :=
  (isClosed_finiteObsSubspace p q y ε s).completeSpace_coe

theorem constOneLp_mem_finiteObsSubspace (p q : ℕ) (y ε : ℤ → Lp ℝ 2 μ) (s : ℤ) :
    constOneLp μ ∈ finiteObsSubspace p q y ε s :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_insert _ _))

theorem obs_mem_finiteObsSubspace (p q : ℕ) (y ε : ℤ → Lp ℝ 2 μ) {s r : ℤ}
    (hr1 : s + 1 - (p : ℤ) ≤ r) (hr2 : r ≤ s) : y r ∈ finiteObsSubspace p q y ε s :=
  Submodule.le_topologicalClosure _
    (Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl ⟨r, hr1, hr2, rfl⟩)))

theorem eps_mem_finiteObsSubspace (p q : ℕ) (y ε : ℤ → Lp ℝ 2 μ) {s r : ℤ}
    (hr1 : s + 1 - (q : ℤ) ≤ r) (hr2 : r ≤ s) : ε r ∈ finiteObsSubspace p q y ε s :=
  Submodule.le_topologicalClosure _
    (Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inr ⟨r, hr1, hr2, rfl⟩)))

theorem mem_orthogonal_finiteObsSubspace_iff (p q : ℕ) (y ε : ℤ → Lp ℝ 2 μ) (s : ℤ)
    {v : Lp ℝ 2 μ} :
    v ∈ (finiteObsSubspace p q y ε s)ᗮ ↔
      ⟪constOneLp μ, v⟫_ℝ = 0 ∧
        (∀ r : ℤ, s + 1 - (p : ℤ) ≤ r → r ≤ s → ⟪y r, v⟫_ℝ = 0) ∧
        (∀ r : ℤ, s + 1 - (q : ℤ) ≤ r → r ≤ s → ⟪ε r, v⟫_ℝ = 0) := by
  rw [finiteObsSubspace_def, mem_orthogonal_closure_span]
  refine ⟨fun h ↦ ⟨h _ (Set.mem_insert _ _),
      fun r hr1 hr2 ↦ h _ (Set.mem_insert_of_mem _ (Or.inl ⟨r, hr1, hr2, rfl⟩)),
      fun r hr1 hr2 ↦ h _ (Set.mem_insert_of_mem _ (Or.inr ⟨r, hr1, hr2, rfl⟩))⟩,
    fun ⟨h1, hy, hε⟩ u hu ↦ ?_⟩
  rcases Set.mem_insert_iff.mp hu with rfl | (⟨r, hr1, hr2, rfl⟩ | ⟨r, hr1, hr2, rfl⟩)
  · exact h1
  · exact hy r hr1 hr2
  · exact hε r hr1 hr2

end Subspaces

section PredictorsAndError

/-- The $k$-step-ahead forecast error $\mathbb{FE}_{t, s} = \sum_{r=s+1}^t \xi_q(t, r)\,
\varepsilon_r$ in `Lp ℝ 2 μ`. -/
noncomputable def forecastErrorLp {Ω : Type*} {mΩ : MeasurableSpace Ω} (p q : ℕ)
    (φ θ : ℕ → ℤ → ℝ) (ε : ℤ → Ω → ℝ) (μ : Measure Ω) (t s : ℤ) : Lp ℝ 2 μ :=
  ∑ r ∈ Finset.Icc (s + 1) t, maHessenbergCoeff p q φ θ t r • toLpOrZero μ (ε r)

theorem forecastErrorLp_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (p q : ℕ) (φ θ : ℕ → ℤ → ℝ)
    (ε : ℤ → Ω → ℝ) (μ : Measure Ω) (t s : ℤ) : forecastErrorLp p q φ θ ε μ t s =
      ∑ r ∈ Finset.Icc (s + 1) t, maHessenbergCoeff p q φ θ t r • toLpOrZero μ (ε r) := rfl

/-- The $k$-step-ahead mean square forecast error
$\mathbb{MSE}_{t, s} = \sum_{r=s+1}^t \xi_q(t, r)^2\,\sigma^2(r)$. -/
noncomputable def forecastMSE (p q : ℕ) (φ θ : ℕ → ℤ → ℝ) (σSq : ℤ → ℝ) (t s : ℤ) : ℝ :=
  ∑ r ∈ Finset.Icc (s + 1) t, (maHessenbergCoeff p q φ θ t r) ^ 2 * σSq r

theorem forecastMSE_def (p q : ℕ) (φ θ : ℕ → ℤ → ℝ) (σSq : ℤ → ℝ) (t s : ℤ) :
    forecastMSE p q φ θ σSq t s =
      ∑ r ∈ Finset.Icc (s + 1) t, (maHessenbergCoeff p q φ θ t r) ^ 2 * σSq r := rfl

theorem forecastMSE_nonneg {p q : ℕ} {φ θ : ℕ → ℤ → ℝ} {σSq : ℤ → ℝ}
    (hσ : ∀ r : ℤ, 0 ≤ σSq r) (t s : ℤ) : 0 ≤ forecastMSE p q φ θ σSq t s :=
  Finset.sum_nonneg fun r _ ↦ mul_nonneg (sq_nonneg _) (hσ r)

@[simp, grind =]
theorem forecastMSE_of_le (p q : ℕ) (φ θ : ℕ → ℤ → ℝ) (σSq : ℤ → ℝ) {t s : ℤ} (h : t ≤ s) :
    forecastMSE p q φ θ σSq t s = 0 := by
  rw [forecastMSE_def, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Infinite-history $k$-step-ahead optimal linear predictor in `Lp ℝ 2 μ`:
$\sum_{n=0}^\infty \xi(t, t - n)\,\varphi(t - n) +
\sum_{n=0}^\infty \xi_q(t, s - n)\,\varepsilon_{s - n}$. -/
noncomputable def optimalPredInfLp {Ω : Type*} {mΩ : MeasurableSpace Ω} (p q : ℕ)
    (φ θ : ℕ → ℤ → ℝ) (drift : ℤ → ℝ) (ε : ℤ → Ω → ℝ) (μ : Measure Ω) [IsFiniteMeasure μ]
    (t s : ℤ) : Lp ℝ 2 μ :=
  (∑' n : ℕ, principalDet p φ t (t - (n : ℤ)) * drift (t - (n : ℤ))) • constOneLp μ +
    ∑' n : ℕ, maHessenbergCoeff p q φ θ t (s - (n : ℤ)) • toLpOrZero μ (ε (s - (n : ℤ)))

theorem optimalPredInfLp_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (p q : ℕ) (φ θ : ℕ → ℤ → ℝ)
    (drift : ℤ → ℝ) (ε : ℤ → Ω → ℝ) (μ : Measure Ω) [IsFiniteMeasure μ] (t s : ℤ) :
    optimalPredInfLp p q φ θ drift ε μ t s =
      (∑' n : ℕ, principalDet p φ t (t - (n : ℤ)) * drift (t - (n : ℤ))) • constOneLp μ +
        ∑' n : ℕ, maHessenbergCoeff p q φ θ t (s - (n : ℤ)) • toLpOrZero μ (ε (s - (n : ℤ))) :=
  rfl

/-- Finite-history $k$-step-ahead optimal linear predictor based on $\mathcal{K}_s$ in `Lp ℝ 2 μ`:
$\sum_{m=1}^p \xi^{(m)}(t, s)\, y_{s+1-m} + \sum_{r=s+1}^t \xi(t, r)\,\varphi(r) +
\sum_{r=s+1-q}^s \xi_{s, q}(t, r)\,\varepsilon_r$. -/
noncomputable def optimalPredFinLp {Ω : Type*} {mΩ : MeasurableSpace Ω} (p q : ℕ)
    (φ θ : ℕ → ℤ → ℝ) (drift : ℤ → ℝ) (ε : ℤ → Ω → ℝ) (μ : Measure Ω) [IsFiniteMeasure μ]
    (y : ℤ → Lp ℝ 2 μ) (t s : ℤ) : Lp ℝ 2 μ :=
  (∑ m ∈ Finset.Icc 1 p, fundamentalSol p φ m t s • y (s + 1 - (m : ℤ))) +
    (∑ r ∈ Finset.Icc (s + 1) t, principalDet p φ t r * drift r) • constOneLp μ +
    ∑ r ∈ Finset.Icc (s + 1 - (q : ℤ)) s, obsMaHessenbergCoeff p q φ θ s t r • toLpOrZero μ (ε r)

theorem optimalPredFinLp_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (p q : ℕ) (φ θ : ℕ → ℤ → ℝ)
    (drift : ℤ → ℝ) (ε : ℤ → Ω → ℝ) (μ : Measure Ω) [IsFiniteMeasure μ] (y : ℤ → Lp ℝ 2 μ)
    (t s : ℤ) :
    optimalPredFinLp p q φ θ drift ε μ y t s =
      (∑ m ∈ Finset.Icc 1 p, fundamentalSol p φ m t s • y (s + 1 - (m : ℤ))) +
        (∑ r ∈ Finset.Icc (s + 1) t, principalDet p φ t r * drift r) • constOneLp μ +
        ∑ r ∈ Finset.Icc (s + 1 - (q : ℤ)) s,
          obsMaHessenbergCoeff p q φ θ s t r • toLpOrZero μ (ε r) := rfl

/-- Unbiasedness of `forecastErrorLp`: $\mathbb{E}[\mathbb{FE}_{t, s}] = 0$. -/
theorem integral_forecastErrorLp_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p q : ℕ} {φ θ : ℕ → ℤ → ℝ} {ε : ℤ → Ω → ℝ} {σSq : ℤ → ℝ}
    (hε : IsInnovationProcess ε σSq μ) (t s : ℤ) :
    ∫ ω, (forecastErrorLp p q φ θ ε μ t s : Ω → ℝ) ω ∂μ = 0 := by
  rw [← inner_constOneLp, forecastErrorLp_def, inner_sum]
  exact Finset.sum_eq_zero fun r _ ↦ by
    rw [inner_smul_right, inner_constOneLp,
      integral_congr_ae (coeFn_toLpOrZero_of_memLp (hε.memLp r)), hε.integral_eq_zero r, mul_zero]

/-- Squared $L^2$ norm of `forecastErrorLp` equals `forecastMSE`. -/
theorem norm_sq_forecastErrorLp {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p q : ℕ} {φ θ : ℕ → ℤ → ℝ} {ε : ℤ → Ω → ℝ} {σSq : ℤ → ℝ}
    (hε : IsInnovationProcess ε σSq μ) (t s : ℤ) :
    ‖forecastErrorLp p q φ θ ε μ t s‖ ^ 2 = forecastMSE p q φ θ σSq t s := by
  rw [forecastErrorLp_def, forecastMSE_def, hε.norm_sq_finset_sum_toLp]

/-- Exact variance of `forecastErrorLp` equals `forecastMSE`. -/
theorem variance_forecastErrorLp {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p q : ℕ} {φ θ : ℕ → ℤ → ℝ} {ε : ℤ → Ω → ℝ} {σSq : ℤ → ℝ}
    (hε : IsInnovationProcess ε σSq μ) (t s : ℤ) :
    Var[(forecastErrorLp p q φ θ ε μ t s : Ω → ℝ); μ] = forecastMSE p q φ θ σSq t s := by
  rw [variance_eq_sub (Lp.memLp _), integral_forecastErrorLp_eq_zero hε t s,
    zero_pow (by norm_num : 2 ≠ 0), sub_zero]
  simpa only [Pi.pow_apply, ← norm_sq_Lp_eq_integral_sq] using norm_sq_forecastErrorLp hε t s

end PredictorsAndError

section ProjectionsAndLimits

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {p q : ℕ} {φ θ : ℕ → ℤ → ℝ} {drift : ℤ → ℝ} {ε : ℤ → Ω → ℝ} {σSq : ℤ → ℝ}

/-- Every causal Wold–Cramér variable $y_j$ is orthogonal to every strictly future innovation
$\varepsilon_r$ ($j < r$) in `Lp ℝ 2 μ`. -/
theorem inner_woldCramerLp_toLpOrZero_eps_eq_zero (habs : HasAbsSummableGreen p φ) {Bθ : ℝ}
    (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ) (hε : IsInnovationProcess ε σSq μ)
    {j r : ℤ} (hjr : j < r) :
    ⟪woldCramerLp p q φ θ drift ε μ j, toLpOrZero μ (ε r)⟫_ℝ = 0 := by
  have hrand_sum : Summable (fun n : ℕ ↦
      maHessenbergCoeff p q φ θ j (j - (n : ℤ)) • toLpOrZero μ (ε (j - (n : ℤ)))) :=
    (hε.summable_smul_toLp_iff (fun _ _ h ↦ by omega) _).mpr
      (summable_sq_maHessenbergCoeff_mul_sigmaSq habs hθ hε j)
  rw [woldCramerLp_def, inner_add_left, toLpOrZero_const_eq_smul, inner_smul_left, conj_trivial,
    inner_constOneLp, integral_congr_ae (coeFn_toLpOrZero_of_memLp (hε.memLp r)),
    hε.integral_eq_zero r, mul_zero, zero_add, woldCramerRandLp_def, real_inner_comm,
    ← innerSL_apply_apply (𝕜 := ℝ), (innerSL ℝ (toLpOrZero μ (ε r))).map_tsum hrand_sum]
  rw [tsum_congr fun n ↦ ?_, tsum_zero]
  have hne : r ≠ j - (n : ℤ) := by omega
  simp only [innerSL_apply_apply, inner_smul_right, hε.inner_toLp, hne, ↓reduceIte, mul_zero]

/-- The forecast error $\mathbb{FE}_{t, s}$ is orthogonal to the infinite-history subspace
$\mathcal{M}_s$. -/
theorem forecastErrorLp_mem_orthogonal_pastObsSubspace (habs : HasAbsSummableGreen p φ) {Bθ : ℝ}
    (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ) (hε : IsInnovationProcess ε σSq μ)
    (t s : ℤ) :
    forecastErrorLp p q φ θ ε μ t s ∈
      (pastObsSubspace (woldCramerLp p q φ θ drift ε μ) s)ᗮ := by
  rw [mem_orthogonal_pastObsSubspace_iff]
  refine ⟨by rw [inner_constOneLp, integral_forecastErrorLp_eq_zero hε t s], fun j hj ↦ ?_⟩
  rw [forecastErrorLp_def, inner_sum]
  exact Finset.sum_eq_zero fun r hr ↦ by
    have hsr : s < r := by have := (Finset.mem_Icc.mp hr).1; omega
    rw [inner_smul_right,
      inner_woldCramerLp_toLpOrZero_eps_eq_zero habs hθ hε (lt_of_le_of_lt hj hsr), mul_zero]

/-- The forecast error $\mathbb{FE}_{t, s}$ is orthogonal to the finite-history subspace
$\mathcal{K}_s$. -/
theorem forecastErrorLp_mem_orthogonal_finiteObsSubspace (habs : HasAbsSummableGreen p φ) {Bθ : ℝ}
    (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ) (hε : IsInnovationProcess ε σSq μ)
    (t s : ℤ) :
    forecastErrorLp p q φ θ ε μ t s ∈
      (finiteObsSubspace p q (woldCramerLp p q φ θ drift ε μ) (fun r ↦ toLpOrZero μ (ε r)) s)ᗮ := by
  rw [mem_orthogonal_finiteObsSubspace_iff]
  refine ⟨by rw [inner_constOneLp, integral_forecastErrorLp_eq_zero hε t s],
    fun j _ hj ↦ ?_, fun j _ hj ↦ ?_⟩
  · rw [forecastErrorLp_def, inner_sum]
    exact Finset.sum_eq_zero fun r hr ↦ by
      have hsr : s < r := by have := (Finset.mem_Icc.mp hr).1; omega
      rw [inner_smul_right,
        inner_woldCramerLp_toLpOrZero_eps_eq_zero habs hθ hε (lt_of_le_of_lt hj hsr), mul_zero]
  · rw [forecastErrorLp_def, inner_sum]
    exact Finset.sum_eq_zero fun r hr ↦ by
      have hne : j ≠ r := by have := (Finset.mem_Icc.mp hr).1; omega
      rw [inner_smul_right, hε.inner_toLp, ite_eq_right_iff.mpr fun h ↦ False.elim (hne h),
        mul_zero]

/-- Decomposition $y_t - \widehat{y}_{t|s}^{(\infty)} = \mathbb{FE}_{t, s}$ in `Lp ℝ 2 μ` for all
$s \le t$. -/
theorem woldCramerLp_sub_optimalPredInfLp (habs : HasAbsSummableGreen p φ) {Bθ : ℝ}
    (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ) (hε : IsInnovationProcess ε σSq μ)
    {t s : ℤ} (hst : s ≤ t) :
    woldCramerLp p q φ θ drift ε μ t - optimalPredInfLp p q φ θ drift ε μ t s =
      forecastErrorLp p q φ θ ε μ t s := by
  set k : ℕ := (t - s).toNat
  have hrand_sum : Summable (fun n : ℕ ↦
      maHessenbergCoeff p q φ θ t (t - (n : ℤ)) • toLpOrZero μ (ε (t - (n : ℤ)))) :=
    (hε.summable_smul_toLp_iff (fun _ _ h ↦ by omega) _).mpr
      (summable_sq_maHessenbergCoeff_mul_sigmaSq habs hθ hε t)
  have hsplit := hrand_sum.sum_add_tsum_nat_add k
  have hhead : ∑ n ∈ Finset.range k,
        maHessenbergCoeff p q φ θ t (t - (n : ℤ)) • toLpOrZero μ (ε (t - (n : ℤ))) =
      forecastErrorLp p q φ θ ε μ t s := by
    rw [forecastErrorLp_def, show s + 1 = t - (k : ℤ) + 1 by omega, finset_sum_Icc_eq_range t k]
  have htail : (∑' n : ℕ, maHessenbergCoeff p q φ θ t (t - ((n + k : ℕ) : ℤ)) •
        toLpOrZero μ (ε (t - ((n + k : ℕ) : ℤ)))) =
      ∑' n : ℕ, maHessenbergCoeff p q φ θ t (s - (n : ℤ)) • toLpOrZero μ (ε (s - (n : ℤ))) :=
    tsum_congr fun n ↦ by rw [show t - ((n + k : ℕ) : ℤ) = s - (n : ℤ) by omega]
  rw [hhead, htail] at hsplit
  rw [woldCramerLp_def, toLpOrZero_const_eq_smul, woldCramerDet_def, woldCramerRandLp_def,
    ← hsplit, optimalPredInfLp_def]
  abel

/-- Under invertibility, every past-and-present innovation $\varepsilon_r$ ($r \le s$) belongs to
the closed observation subspace $\mathcal{M}_s$. -/
theorem toLpOrZero_eps_mem_pastObsSubspace (habs : HasAbsSummableGreen p φ)
    (habsθ : HasAbsSummableMAGreen q θ) {Bd Bφ Bθ : ℝ} (hd : ∀ t : ℤ, |drift t| ≤ Bd)
    (hφ : ∀ m ∈ Finset.Icc 1 p, ∀ t : ℤ, |φ m t| ≤ Bφ)
    (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ) (hε : IsInnovationProcess ε σSq μ)
    (hyB : ∃ B : ℝ, ∀ t : ℤ, ∫ ω, (woldCramerProcess p q φ θ drift ε μ t ω) ^ 2 ∂μ ≤ B)
    {s r : ℤ} (hrs : r ≤ s) :
    toLpOrZero μ (ε r) ∈ pastObsSubspace (woldCramerLp p q φ θ drift ε μ) s := by
  have hinv := theorem_invertibility habs habsθ hd hφ hθ hε hyB r
  rw [hinv.2.2.2.1]
  refine Submodule.sub_mem _ ?_ (Submodule.smul_mem _ _ (constOneLp_mem_pastObsSubspace _ s))
  exact mem_pastObsSubspace_of_tsum _ s hinv.2.1 fun n ↦
    Submodule.smul_mem _ _ (obs_mem_pastObsSubspace _ (by omega))

/-- Under invertibility, the infinite-history predictor $\widehat{y}_{t|s}^{(\infty)}$ belongs to
$\mathcal{M}_s$ for all $s \le t$. -/
theorem optimalPredInfLp_mem_pastObsSubspace (habs : HasAbsSummableGreen p φ)
    (habsθ : HasAbsSummableMAGreen q θ) {Bd Bφ Bθ : ℝ} (hd : ∀ t : ℤ, |drift t| ≤ Bd)
    (hφ : ∀ m ∈ Finset.Icc 1 p, ∀ t : ℤ, |φ m t| ≤ Bφ)
    (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ) (hε : IsInnovationProcess ε σSq μ)
    (hyB : ∃ B : ℝ, ∀ t : ℤ, ∫ ω, (woldCramerProcess p q φ θ drift ε μ t ω) ^ 2 ∂μ ≤ B)
    {t s : ℤ} (hst : s ≤ t) :
    optimalPredInfLp p q φ θ drift ε μ t s ∈
      pastObsSubspace (woldCramerLp p q φ θ drift ε μ) s := by
  set k : ℕ := (t - s).toNat
  have hrand_sum : Summable (fun n : ℕ ↦
      maHessenbergCoeff p q φ θ t (t - (n : ℤ)) • toLpOrZero μ (ε (t - (n : ℤ)))) :=
    (hε.summable_smul_toLp_iff (fun _ _ h ↦ by omega) _).mpr
      (summable_sq_maHessenbergCoeff_mul_sigmaSq habs hθ hε t)
  have htail_sum : Summable (fun n : ℕ ↦
      maHessenbergCoeff p q φ θ t (s - (n : ℤ)) • toLpOrZero μ (ε (s - (n : ℤ)))) :=
    (hrand_sum.comp_injective (add_left_injective k)).congr fun n ↦ by
      simp only [Function.comp_apply, show t - ((n + k : ℕ) : ℤ) = s - (n : ℤ) by omega]
  rw [optimalPredInfLp_def]
  refine Submodule.add_mem _ (Submodule.smul_mem _ _ (constOneLp_mem_pastObsSubspace _ s)) ?_
  exact mem_pastObsSubspace_of_tsum _ s htail_sum fun n ↦ Submodule.smul_mem _ _
    (toLpOrZero_eps_mem_pastObsSubspace habs habsθ hd hφ hθ hε hyB (by omega))

/-- **Optimal linear forecast from infinite past observations**: under the invertibility hypotheses
of Theorem 5, for all $s \le t$, the orthogonal projection `Submodule.starProjection` of $y_t$ onto
$\mathcal{M}_s$ equals `optimalPredInfLp`, with forecast error `forecastErrorLp`, exact variance
`forecastMSE`, zero mean (unbiasedness), and orthogonality
$\langle \mathbb{FE}_{t, s}, \widehat{y}_{t|s}^{(\infty)} \rangle = 0$. -/
theorem prop_forecast_infinite (habs : HasAbsSummableGreen p φ)
    (habsθ : HasAbsSummableMAGreen q θ) {Bd Bφ Bθ : ℝ} (hd : ∀ t : ℤ, |drift t| ≤ Bd)
    (hφ : ∀ m ∈ Finset.Icc 1 p, ∀ t : ℤ, |φ m t| ≤ Bφ)
    (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ) (hε : IsInnovationProcess ε σSq μ)
    (hyB : ∃ B : ℝ, ∀ t : ℤ, ∫ ω, (woldCramerProcess p q φ θ drift ε μ t ω) ^ 2 ∂μ ≤ B)
    {t s : ℤ} (hst : s ≤ t) :
    (pastObsSubspace (woldCramerLp p q φ θ drift ε μ) s).starProjection
        (woldCramerLp p q φ θ drift ε μ t) =
      optimalPredInfLp p q φ θ drift ε μ t s ∧
    woldCramerLp p q φ θ drift ε μ t -
        (pastObsSubspace (woldCramerLp p q φ θ drift ε μ) s).starProjection
          (woldCramerLp p q φ θ drift ε μ t) =
      forecastErrorLp p q φ θ ε μ t s ∧
    Var[(forecastErrorLp p q φ θ ε μ t s : Ω → ℝ); μ] = forecastMSE p q φ θ σSq t s ∧
    ∫ ω, (forecastErrorLp p q φ θ ε μ t s : Ω → ℝ) ω ∂μ = 0 ∧
    ⟪forecastErrorLp p q φ θ ε μ t s, optimalPredInfLp p q φ θ drift ε μ t s⟫_ℝ = 0 := by
  have hmem := optimalPredInfLp_mem_pastObsSubspace habs habsθ hd hφ hθ hε hyB hst
  have hsub := woldCramerLp_sub_optimalPredInfLp (drift := drift) habs hθ hε hst
  have horth := forecastErrorLp_mem_orthogonal_pastObsSubspace (drift := drift) habs hθ hε t s
  have hproj := Submodule.eq_starProjection_of_mem_orthogonal hmem (hsub.symm ▸ horth)
  refine ⟨hproj, by rw [hproj, hsub], variance_forecastErrorLp hε t s,
    integral_forecastErrorLp_eq_zero hε t s, ?_⟩
  rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).mp horth _ hmem

/-- The finite-history predictor $\widehat{y}_{t|s}^{(\mathrm{fin})}$ belongs to $\mathcal{K}_s$. -/
theorem optimalPredFinLp_mem_finiteObsSubspace (y : ℤ → Lp ℝ 2 μ) (t s : ℤ) :
    optimalPredFinLp p q φ θ drift ε μ y t s ∈
      finiteObsSubspace p q y (fun r ↦ toLpOrZero μ (ε r)) s := by
  rw [optimalPredFinLp_def]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_
      (Submodule.smul_mem _ _ (constOneLp_mem_finiteObsSubspace p q y _ s))) ?_
  · refine Submodule.sum_mem _ fun m hm ↦ ?_
    obtain ⟨hm1, hmp⟩ := Finset.mem_Icc.mp hm
    exact Submodule.smul_mem _ _ (obs_mem_finiteObsSubspace p q y _ (by omega) (by omega))
  · refine Submodule.sum_mem _ fun r hr ↦ ?_
    obtain ⟨hr1, hr2⟩ := Finset.mem_Icc.mp hr
    exact Submodule.smul_mem _ _ (eps_mem_finiteObsSubspace p q y _ hr1 hr2)

/-- Decomposition $y_t - \widehat{y}_{t|s}^{(\mathrm{fin})} = \mathbb{FE}_{t, s}$ in `Lp ℝ 2 μ`
for all $s < t$ (under Theorem 3 hypotheses alone, without requiring invertibility). -/
theorem woldCramerLp_sub_optimalPredFinLp (habs : HasAbsSummableGreen p φ) {Bd Bθ : ℝ}
    (hd : ∀ t : ℤ, |drift t| ≤ Bd) (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ)
    (hε : IsInnovationProcess ε σSq μ) {t s : ℤ} (hst : s < t) :
    woldCramerLp p q φ θ drift ε μ t -
        optimalPredFinLp p q φ θ drift ε μ (woldCramerLp p q φ θ drift ε μ) t s =
      forecastErrorLp p q φ θ ε μ t s := by
  have hsol := solvesDTVARMA_woldCramerProcess habs hd hθ hε
  have hyL2 := memLp_woldCramerProcess p q φ θ drift ε μ
  have hrep := arma_explicit_rep_eventually (F := ae μ) (p := p) (q := q)
    (φ := fun m r _ ↦ φ m r) (θ := fun l r _ ↦ θ l r) (drift := fun r _ ↦ drift r)
    (y := woldCramerProcess p q φ θ drift ε μ) (ε := ε)
    (fun r _ ↦ by filter_upwards [hsol r] with ω hω; simpa only [maProcess_apply] using hω) hst
  obtain ⟨hm1, hs1⟩ := toLpOrZero_sum_smul (μ := μ) (Finset.Icc 1 p)
    (fun m ↦ fundamentalSol p φ m t s)
    (fun m ↦ woldCramerProcess p q φ θ drift ε μ (s + 1 - (m : ℤ))) fun m _ ↦ hyL2 _
  simp only [toLpOrZero_woldCramerProcess] at hs1
  have hm2 : MemLp (fun _ : Ω ↦ ∑ r ∈ Finset.Icc (s + 1) t, principalDet p φ t r * drift r) 2 μ :=
    memLp_const _
  obtain ⟨hm3, hs3⟩ := toLpOrZero_sum_smul (μ := μ) (Finset.Icc (s + 1) t)
    (fun r ↦ maHessenbergCoeff p q φ θ t r) ε fun r _ ↦ hε.memLp r
  obtain ⟨hm4, hs4⟩ := toLpOrZero_sum_smul (μ := μ) (Finset.Icc (s + 1 - (q : ℤ)) s)
    (fun r ↦ obsMaHessenbergCoeff p q φ θ s t r) ε fun r _ ↦ hε.memLp r
  have hm12 : MemLp (fun ω ↦ (∑ m ∈ Finset.Icc 1 p,
      fundamentalSol p φ m t s * woldCramerProcess p q φ θ drift ε μ (s + 1 - (m : ℤ)) ω) +
      ∑ r ∈ Finset.Icc (s + 1) t, principalDet p φ t r * drift r) 2 μ := hm1.add hm2
  have hm124 : MemLp (fun ω ↦ ((∑ m ∈ Finset.Icc 1 p,
      fundamentalSol p φ m t s * woldCramerProcess p q φ θ drift ε μ (s + 1 - (m : ℤ)) ω) +
      ∑ r ∈ Finset.Icc (s + 1) t, principalDet p φ t r * drift r) +
      ∑ r ∈ Finset.Icc (s + 1 - (q : ℤ)) s, obsMaHessenbergCoeff p q φ θ s t r * ε r ω) 2 μ :=
    hm12.add hm4
  have hm1243 : MemLp (fun ω ↦ (((∑ m ∈ Finset.Icc 1 p,
      fundamentalSol p φ m t s * woldCramerProcess p q φ θ drift ε μ (s + 1 - (m : ℤ)) ω) +
      ∑ r ∈ Finset.Icc (s + 1) t, principalDet p φ t r * drift r) +
      ∑ r ∈ Finset.Icc (s + 1 - (q : ℤ)) s, obsMaHessenbergCoeff p q φ θ s t r * ε r ω) +
      ∑ r ∈ Finset.Icc (s + 1) t, maHessenbergCoeff p q φ θ t r * ε r ω) 2 μ := hm124.add hm3
  have hyt : woldCramerLp p q φ θ drift ε μ t =
      optimalPredFinLp p q φ θ drift ε μ (woldCramerLp p q φ θ drift ε μ) t s +
        forecastErrorLp p q φ θ ε μ t s := by
    rw [optimalPredFinLp_def, forecastErrorLp_def, hs1, ← toLpOrZero_const_eq_smul, hs3, hs4,
      ← toLpOrZero_add' hm1 hm2, ← toLpOrZero_add' hm12 hm4, ← toLpOrZero_add' hm124 hm3,
      ← toLpOrZero_woldCramerProcess]
    apply Lp.ext
    filter_upwards [hrep, coeFn_toLpOrZero_of_memLp (hyL2 t),
      coeFn_toLpOrZero_of_memLp hm1243] with ω hr h1 h2
    rw [h1, h2]
    simp only [principalDet_eval, fundamentalSol_eval, maHessenbergCoeff_eval,
      obsMaHessenbergCoeff_eval] at hr
    linarith
  rw [hyt]; abel

/-- **Optimal linear forecast from finite past observations**: under Theorem 3 hypotheses (without
requiring invertibility), for $s < t$, the orthogonal projection `Submodule.starProjection` of
$y_t$ onto $\mathcal{K}_s$ equals `optimalPredFinLp`, yielding the exact same forecast error
`forecastErrorLp` and mean square error `forecastMSE`, zero mean (unbiasedness), and orthogonality
$\langle \mathbb{FE}_{t, s}, \widehat{y}_{t|s}^{(\mathrm{fin})} \rangle = 0$. -/
theorem prop_forecast_finite (habs : HasAbsSummableGreen p φ) {Bd Bθ : ℝ}
    (hd : ∀ t : ℤ, |drift t| ≤ Bd) (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ)
    (hε : IsInnovationProcess ε σSq μ) {t s : ℤ} (hst : s < t) :
    (finiteObsSubspace p q (woldCramerLp p q φ θ drift ε μ)
        (fun r ↦ toLpOrZero μ (ε r)) s).starProjection (woldCramerLp p q φ θ drift ε μ t) =
      optimalPredFinLp p q φ θ drift ε μ (woldCramerLp p q φ θ drift ε μ) t s ∧
    woldCramerLp p q φ θ drift ε μ t -
        (finiteObsSubspace p q (woldCramerLp p q φ θ drift ε μ)
          (fun r ↦ toLpOrZero μ (ε r)) s).starProjection (woldCramerLp p q φ θ drift ε μ t) =
      forecastErrorLp p q φ θ ε μ t s ∧
    Var[(forecastErrorLp p q φ θ ε μ t s : Ω → ℝ); μ] = forecastMSE p q φ θ σSq t s ∧
    ∫ ω, (forecastErrorLp p q φ θ ε μ t s : Ω → ℝ) ω ∂μ = 0 ∧
    ⟪forecastErrorLp p q φ θ ε μ t s,
      optimalPredFinLp p q φ θ drift ε μ (woldCramerLp p q φ θ drift ε μ) t s⟫_ℝ = 0 := by
  have hmem := optimalPredFinLp_mem_finiteObsSubspace (p := p) (q := q) (φ := φ) (θ := θ)
    (drift := drift) (ε := ε) (woldCramerLp p q φ θ drift ε μ) t s
  have hsub := woldCramerLp_sub_optimalPredFinLp habs hd hθ hε hst
  have horth := forecastErrorLp_mem_orthogonal_finiteObsSubspace (drift := drift) habs hθ hε t s
  have hproj := Submodule.eq_starProjection_of_mem_orthogonal hmem (hsub.symm ▸ horth)
  refine ⟨hproj, by rw [hproj, hsub], variance_forecastErrorLp hε t s,
    integral_forecastErrorLp_eq_zero hε t s, ?_⟩
  rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).mp horth _ hmem

/-- **Coincidence of finite- and infinite-history optimal predictors** under invertibility: for
$s < t$, $\mathrm{Proj}_{\mathcal{K}_s}(y_t) = \mathrm{Proj}_{\mathcal{M}_s}(y_t)$. -/
theorem starProjection_finiteObsSubspace_eq_pastObsSubspace (habs : HasAbsSummableGreen p φ)
    (habsθ : HasAbsSummableMAGreen q θ) {Bd Bφ Bθ : ℝ} (hd : ∀ t : ℤ, |drift t| ≤ Bd)
    (hφ : ∀ m ∈ Finset.Icc 1 p, ∀ t : ℤ, |φ m t| ≤ Bφ)
    (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ) (hε : IsInnovationProcess ε σSq μ)
    (hyB : ∃ B : ℝ, ∀ t : ℤ, ∫ ω, (woldCramerProcess p q φ θ drift ε μ t ω) ^ 2 ∂μ ≤ B)
    {t s : ℤ} (hst : s < t) :
    (finiteObsSubspace p q (woldCramerLp p q φ θ drift ε μ)
        (fun r ↦ toLpOrZero μ (ε r)) s).starProjection (woldCramerLp p q φ θ drift ε μ t) =
      (pastObsSubspace (woldCramerLp p q φ θ drift ε μ) s).starProjection
        (woldCramerLp p q φ θ drift ε μ t) :=
  sub_right_inj.mp ((prop_forecast_finite habs hd hθ hε hst).2.1.trans
    (prop_forecast_infinite habs habsθ hd hφ hθ hε hyB hst.le).2.1.symm)

/-- **Remote-past MSE limit**: $\lim_{s \to -\infty} \mathbb{MSE}_{t, s} = \mathrm{Var}(y_t)$. -/
theorem tendsto_forecastMSE_atBot (habs : HasAbsSummableGreen p φ) {Bθ : ℝ}
    (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ) (hε : IsInnovationProcess ε σSq μ)
    (t : ℤ) :
    Tendsto (fun s : ℤ ↦ forecastMSE p q φ θ σSq t s) atBot
      (nhds (Var[woldCramerProcess p q φ θ drift ε μ t; μ])) := by
  rw [tendsto_atBot_iff_tendsto_nat_sub _ t]
  simp_rw [forecastMSE_def, finset_sum_Icc_eq_range t]
  exact (hasSum_variance_woldCramerProcess habs hθ hε t).tendsto_sum_nat

/-- **Remote-past forecast limit onto $\mathcal{K}_s$**: as $s \to -\infty$, the optimal linear
predictor $\mathrm{Proj}_{\mathcal{K}_s}(y_t)$ converges in `Lp ℝ 2 μ` to
$\mathbb{E}[y_t] \cdot \mathbf{1}$. -/
theorem tendsto_starProjection_finiteObsSubspace_atBot (habs : HasAbsSummableGreen p φ)
    {Bd Bθ : ℝ} (hd : ∀ t : ℤ, |drift t| ≤ Bd)
    (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ) (hε : IsInnovationProcess ε σSq μ)
    (t : ℤ) :
    Tendsto (fun s : ℤ ↦
        (finiteObsSubspace p q (woldCramerLp p q φ θ drift ε μ)
          (fun r ↦ toLpOrZero μ (ε r)) s).starProjection (woldCramerLp p q φ θ drift ε μ t))
      atBot (nhds ((∫ ω, woldCramerProcess p q φ θ drift ε μ t ω ∂μ) • constOneLp μ)) := by
  have hfe_lim : Tendsto (fun s : ℤ ↦ forecastErrorLp p q φ θ ε μ t s) atBot
      (nhds (woldCramerRandLp p q φ θ ε μ t)) := by
    rw [tendsto_atBot_iff_tendsto_nat_sub _ t]
    simp_rw [forecastErrorLp_def, finset_sum_Icc_eq_range t, woldCramerRandLp_def]
    exact ((hε.summable_smul_toLp_iff (fun _ _ h ↦ by omega) _).mpr
      (summable_sq_maHessenbergCoeff_mul_sigmaSq habs hθ hε t)).hasSum.tendsto_sum_nat
  have htarget : woldCramerLp p q φ θ drift ε μ t - woldCramerRandLp p q φ θ ε μ t =
      (∫ ω, woldCramerProcess p q φ θ drift ε μ t ω ∂μ) • constOneLp μ := by
    rw [woldCramerLp_def, add_sub_cancel_right, toLpOrZero_const_eq_smul,
      integral_woldCramerProcess habs hθ hε t, woldCramerDet_def]
  rw [← htarget]
  refine (tendsto_const_nhds.sub hfe_lim).congr' ?_
  filter_upwards [eventually_lt_atBot t] with s hst
  rw [← (prop_forecast_finite habs hd hθ hε hst).2.1]; abel

/-- **Remote-past forecast limit onto $\mathcal{M}_s$**: under invertibility, as $s \to -\infty$,
the optimal linear predictor $\mathrm{Proj}_{\mathcal{M}_s}(y_t)$ converges in `Lp ℝ 2 μ` to
$\mathbb{E}[y_t] \cdot \mathbf{1}$. -/
theorem tendsto_starProjection_pastObsSubspace_atBot (habs : HasAbsSummableGreen p φ)
    (habsθ : HasAbsSummableMAGreen q θ) {Bd Bφ Bθ : ℝ} (hd : ∀ t : ℤ, |drift t| ≤ Bd)
    (hφ : ∀ m ∈ Finset.Icc 1 p, ∀ t : ℤ, |φ m t| ≤ Bφ)
    (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ t : ℤ, |θ l t| ≤ Bθ) (hε : IsInnovationProcess ε σSq μ)
    (hyB : ∃ B : ℝ, ∀ t : ℤ, ∫ ω, (woldCramerProcess p q φ θ drift ε μ t ω) ^ 2 ∂μ ≤ B)
    (t : ℤ) :
    Tendsto (fun s : ℤ ↦
        (pastObsSubspace (woldCramerLp p q φ θ drift ε μ) s).starProjection
          (woldCramerLp p q φ θ drift ε μ t))
      atBot (nhds ((∫ ω, woldCramerProcess p q φ θ drift ε μ t ω ∂μ) • constOneLp μ)) := by
  refine (tendsto_starProjection_finiteObsSubspace_atBot habs hd hθ hε t).congr' ?_
  filter_upwards [eventually_lt_atBot t] with s hst
  exact starProjection_finiteObsSubspace_eq_pastObsSubspace habs habsθ hd hφ hθ hε hyB hst

end ProjectionsAndLimits

/-! ### 2b. Hallin's MSE Asymmetry Across Equal Horizons -/

section HallinMSEAsymmetry

/-- Shifted-index representation of `forecastMSE` over `[0, t - s)` for $s \le t$. -/
theorem forecastMSE_eq_sum_range (p q : ℕ) (φ θ : ℕ → ℤ → ℝ) (σSq : ℤ → ℝ) {t s : ℤ}
    (hst : s ≤ t) :
    forecastMSE p q φ θ σSq t s =
      ∑ r ∈ Finset.range (t - s).toNat,
        (maHessenbergCoeff p q φ θ t (t - (r : ℤ))) ^ 2 * σSq (t - (r : ℤ)) := by
  rw [forecastMSE_def, show s + 1 = t - ((t - s).toNat : ℤ) + 1 by omega,
    finset_sum_Icc_eq_range t (t - s).toNat]

/-- Shift-invariance of `maHessenbergCoeff` for time-invariant coefficients. -/
theorem maHessenbergCoeff_const_eq (p q : ℕ) (c d : ℕ → ℝ) (t r : ℤ) :
    maHessenbergCoeff p q (fun m _ ↦ c m) (fun l _ ↦ d l) t (t - r) =
      maHessenbergCoeff p q (fun m _ ↦ c m) (fun l _ ↦ d l) r 0 := by
  rw [maHessenbergCoeff_def, maHessenbergCoeff_def]
  have h0 : principalDet p (fun m _ ↦ c m) t (t - r) = principalDet p (fun m _ ↦ c m) r 0 := by
    simpa only [sub_add_cancel] using principalDet_const_eq p c (t - r) r
  rw [h0]; congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hs := principalDet_shift p (fun m _ ↦ c m) r (0 + (l : ℤ)) (t - r)
  rw [show principalDet p (fun m _ ↦ c m) t (t - r + (l : ℤ)) =
    principalDet p (fun m _ ↦ c m) r (0 + (l : ℤ)) from by
    simpa only [zero_add, show r + (t - r) = t by ring,
      show (l : ℤ) + (t - r) = t - r + (l : ℤ) by ring] using hs.symm]

/-- Time-invariant MSE formula: when $\phi, \theta, \sigma^2$ are constant in time and $s \le t$,
$\mathbb{MSE}_{t, s} = \sigma^2 \sum_{r=0}^{t - s - 1} (\xi_r^{(q)})^2$. -/
theorem forecastMSE_const_formula (p q : ℕ) (c d : ℕ → ℝ) (σ2 : ℝ) {t s : ℤ} (hst : s ≤ t) :
    forecastMSE p q (fun m _ ↦ c m) (fun l _ ↦ d l) (fun _ ↦ σ2) t s =
      σ2 * ∑ r ∈ Finset.range (t - s).toNat,
        (maHessenbergCoeff p q (fun m _ ↦ c m) (fun l _ ↦ d l) (r : ℤ) 0) ^ 2 := by
  rw [forecastMSE_eq_sum_range _ _ _ _ _ hst, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [maHessenbergCoeff_const_eq, mul_comm]

/-- **Time-invariant MSE equality**: for constant coefficients and homoscedastic innovations, equal
forecast horizons $t_1 - s_1 = t_2 - s_2$ always yield equal forecast MSEs. -/
theorem forecastMSE_const_eq (p q : ℕ) (c d : ℕ → ℝ) (σ2 : ℝ) {t₁ s₁ t₂ s₂ : ℤ}
    (hhor : t₁ - s₁ = t₂ - s₂) :
    forecastMSE p q (fun m _ ↦ c m) (fun l _ ↦ d l) (fun _ ↦ σ2) t₁ s₁ =
      forecastMSE p q (fun m _ ↦ c m) (fun l _ ↦ d l) (fun _ ↦ σ2) t₂ s₂ := by
  rcases le_or_gt s₁ t₁ with hle | hlt
  · rw [forecastMSE_const_formula p q c d σ2 hle,
      forecastMSE_const_formula p q c d σ2 (by omega), hhor]
  · rw [forecastMSE_of_le p q _ _ _ hlt.le, forecastMSE_of_le p q _ _ _ (by omega)]

/-- **Hallin's MSE asymmetry witness**: for a genuinely time-varying uniformly causal DTV-AR(1)
model with homoscedastic variance $\sigma^2 \equiv 1$, two equal horizon-$2$ pairs
$(t_1, s_1) = (2, 0)$ and $(t_2, s_2) = (1, -1)$ produce strictly different forecast MSEs
($5/4 \ne 17/16$). -/
theorem exists_forecastMSE_ne_same_horizon :
    ∃ (φ : ℕ → ℤ → ℝ) (t₁ s₁ t₂ s₂ : ℤ),
      HasUniformAbsSummableGreen 1 φ ∧
      t₁ - s₁ = 2 ∧ t₂ - s₂ = 2 ∧
      forecastMSE 1 0 φ (fun _ _ ↦ 0) (fun _ ↦ 1) t₁ s₁ ≠
        forecastMSE 1 0 φ (fun _ _ ↦ 0) (fun _ ↦ 1) t₂ s₂ := by
  let φ : ℕ → ℤ → ℝ := fun m t ↦ if m = 1 then (if t % 2 = 0 then 1 / 2 else 1 / 4) else 0
  refine ⟨φ, 2, 0, 1, -1, altARMA11_woldCramer_witness.1, by norm_num, by norm_num, ?_⟩
  have hm1 : forecastMSE 1 0 φ (fun _ _ ↦ 0) (fun _ ↦ 1) 2 0 = 5 / 4 := by
    rw [forecastMSE_def, show Finset.Icc ((0 : ℤ) + 1) 2 = {1, 2} by decide,
      Finset.sum_pair (by norm_num : (1 : ℤ) ≠ 2), maHessenbergCoeff_zero_ma,
      maHessenbergCoeff_zero_ma, principalDet_self, principalDet_arOne φ (by omega),
      show Finset.Icc ((1 : ℤ) + 1) 2 = {2} by decide, Finset.prod_singleton]
    dsimp [φ]; norm_num
  have hm2 : forecastMSE 1 0 φ (fun _ _ ↦ 0) (fun _ ↦ 1) 1 (-1) = 17 / 16 := by
    rw [forecastMSE_def, show Finset.Icc ((-1 : ℤ) + 1) 1 = {0, 1} by decide,
      Finset.sum_pair (by norm_num : (0 : ℤ) ≠ 1), maHessenbergCoeff_zero_ma,
      maHessenbergCoeff_zero_ma, principalDet_self, principalDet_arOne φ (by omega),
      show Finset.Icc ((0 : ℤ) + 1) 1 = {1} by decide, Finset.prod_singleton]
    dsimp [φ]; norm_num
  rw [hm1, hm2]; norm_num

end HallinMSEAsymmetry

end OptimalForecasts

/-! ### 3. Section 6.3: Forward Asymptotic Efficiency -/

section ForwardAsymptoticEfficiency

/-- Forward Green-function partial sum $F(t, s) = \sum_{r=s+1}^t |\xi(t, r)|$. -/
noncomputable def forwardGreenSum (p : ℕ) (φ : ℕ → ℤ → ℝ) (t s : ℤ) : ℝ :=
  ∑ r ∈ Finset.Icc (s + 1) t, |principalDet p φ t r|

theorem forwardGreenSum_def (p : ℕ) (φ : ℕ → ℤ → ℝ) (t s : ℤ) :
    forwardGreenSum p φ t s = ∑ r ∈ Finset.Icc (s + 1) t, |principalDet p φ t r| := rfl

theorem forwardGreenSum_nonneg (p : ℕ) (φ : ℕ → ℤ → ℝ) (t s : ℤ) :
    0 ≤ forwardGreenSum p φ t s := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp, grind =]
theorem forwardGreenSum_of_le (p : ℕ) (φ : ℕ → ℤ → ℝ) {t s : ℤ} (h : t ≤ s) :
    forwardGreenSum p φ t s = 0 := by
  rw [forwardGreenSum_def, Finset.Icc_eq_empty (by omega), Finset.sum_empty]

/-- Forward asymptotic oscillation
$\Omega(s) = \inf_{n \in \mathbb{N}} \bigl(\sup_{k \ge 0} \mathbb{MSE}_{s + 1 + n + k, s} -
\inf_{k \ge 0} \mathbb{MSE}_{s + 1 + n + k, s}\bigr)$ of the forecast MSE sequence. -/
noncomputable def mseOscillation (p q : ℕ) (φ θ : ℕ → ℤ → ℝ) (σSq : ℤ → ℝ) (s : ℤ) : ℝ :=
  ⨅ n : ℕ, ((⨆ k : ℕ, forecastMSE p q φ θ σSq (s + 1 + (n : ℤ) + (k : ℤ)) s) -
    (⨅ k : ℕ, forecastMSE p q φ θ σSq (s + 1 + (n : ℤ) + (k : ℤ)) s))

theorem mseOscillation_def (p q : ℕ) (φ θ : ℕ → ℤ → ℝ) (σSq : ℤ → ℝ) (s : ℤ) :
    mseOscillation p q φ θ σSq s =
      ⨅ n : ℕ, ((⨆ k : ℕ, forecastMSE p q φ θ σSq (s + 1 + (n : ℤ) + (k : ℤ)) s) -
        (⨅ k : ℕ, forecastMSE p q φ θ σSq (s + 1 + (n : ℤ) + (k : ℤ)) s)) := rfl

/-- Explicit upper bound on `forecastMSE` in terms of `forwardGreenSum`:
$\mathbb{MSE}_{t, s} \le M (1 + q B_\theta)^2 F(t, s)^2$. -/
theorem forecastMSE_le_of_forwardGreenSum_le {p q : ℕ} {φ θ : ℕ → ℤ → ℝ} {σSq : ℤ → ℝ}
    {Bθ M B : ℝ} (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ r : ℤ, |θ l r| ≤ Bθ)
    (hσ : ∀ r : ℤ, 0 ≤ σSq r ∧ σSq r ≤ M) {t s : ℤ}
    (hF : forwardGreenSum p φ t s ≤ B) :
    forecastMSE p q φ θ σSq t s ≤ M * (1 + (q : ℝ) * Bθ) ^ 2 * B ^ 2 := by
  have hM0 : 0 ≤ M := (hσ 0).1.trans (hσ 0).2
  have hqB : (q : ℝ) * max 0 Bθ = (q : ℝ) * Bθ := by
    rcases eq_or_ne q 0 with rfl | hq
    · simp
    · rw [max_eq_right ((abs_nonneg (θ 1 0)).trans
        (hθ 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) 0))]
  have hsum_ma : ∑ r ∈ Finset.Icc (s + 1) t, |maHessenbergCoeff p q φ θ t r| ≤
      (1 + (q : ℝ) * Bθ) * forwardGreenSum p φ t s := by
    let Bθ' := max 0 Bθ
    have hstep : ∑ r ∈ Finset.Icc (s + 1) t, |maHessenbergCoeff p q φ θ t r| ≤
        forwardGreenSum p φ t s + Bθ' * ∑ l ∈ Finset.Icc 1 q,
          ∑ r ∈ Finset.Icc (s + 1) t, |principalDet p φ t (r + (l : ℤ))| := by
      rw [forwardGreenSum_def, Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      rw [maHessenbergCoeff_def]
      refine (abs_add_le _ _).trans (add_le_add_right ((Finset.abs_sum_le_sum_abs _ _).trans ?_) _)
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l hl ↦ ?_
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hθ l hl _).trans (le_max_right 0 Bθ)) (abs_nonneg _)
    have hshift : ∀ l ∈ Finset.Icc 1 q,
        ∑ r ∈ Finset.Icc (s + 1) t, |principalDet p φ t (r + (l : ℤ))| ≤
          forwardGreenSum p φ t s := fun l hl ↦ by
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
      have hbij : ∑ r ∈ Finset.Icc (s + 1) t, |principalDet p φ t (r + (l : ℤ))| =
          ∑ u ∈ Finset.Icc (s + 1 + (l : ℤ)) (t + (l : ℤ)), |principalDet p φ t u| :=
        Finset.sum_nbij' (fun r ↦ r + (l : ℤ)) (fun u ↦ u - (l : ℤ))
          (fun r hr ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hr; omega,
            by have := Finset.mem_Icc.mp hr; omega⟩)
          (fun u hu ↦ Finset.mem_Icc.mpr ⟨by have := Finset.mem_Icc.mp hu; omega,
            by have := Finset.mem_Icc.mp hu; omega⟩)
          (fun _ _ ↦ by ring) (fun _ _ ↦ by ring) (fun _ _ ↦ rfl)
      rw [hbij, forwardGreenSum_def]
      have hcut : ∑ u ∈ Finset.Icc (s + 1 + (l : ℤ)) (t + (l : ℤ)), |principalDet p φ t u| =
          ∑ u ∈ Finset.Icc (s + 1 + (l : ℤ)) t, |principalDet p φ t u| := by
        symm; refine Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega)) fun u hu hnot ↦ ?_
        simp only [Finset.mem_Icc, not_and, not_le] at hnot
        rw [principalDet_of_lt _ _ (hnot (Finset.mem_Icc.mp hu).1), abs_zero]
      rw [hcut]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by omega))
        (fun _ _ _ ↦ abs_nonneg _)
    calc _ ≤ forwardGreenSum p φ t s + Bθ' * ∑ _l ∈ Finset.Icc 1 q, forwardGreenSum p φ t s :=
          hstep.trans (add_le_add_right
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum hshift) (le_max_left 0 Bθ)) _)
      _ = (1 + (q : ℝ) * Bθ') * forwardGreenSum p φ t s := by
          rw [Finset.sum_const, Nat.card_Icc, show q + 1 - 1 = q by omega, nsmul_eq_mul]; ring
      _ = (1 + (q : ℝ) * Bθ) * forwardGreenSum p φ t s := by rw [hqB]
  have hfac0 : 0 ≤ 1 + (q : ℝ) * Bθ := by rw [← hqB]; positivity
  calc forecastMSE p q φ θ σSq t s
    _ ≤ M * ∑ r ∈ Finset.Icc (s + 1) t, |maHessenbergCoeff p q φ θ t r| ^ 2 := by
        rw [forecastMSE_def, Finset.mul_sum]; refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [sq_abs, mul_comm]; exact mul_le_mul_of_nonneg_right (hσ r).2 (sq_nonneg _)
    _ ≤ M * (∑ r ∈ Finset.Icc (s + 1) t, |maHessenbergCoeff p q φ θ t r|) ^ 2 :=
        mul_le_mul_of_nonneg_left (finset_sum_sq_le_sq_sum _ fun _ _ ↦ abs_nonneg _) hM0
    _ ≤ M * ((1 + (q : ℝ) * Bθ) * B) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
            (hsum_ma.trans (mul_le_mul_of_nonneg_left hF hfac0)) 2) hM0
    _ = M * (1 + (q : ℝ) * Bθ) ^ 2 * B ^ 2 := by ring

private lemma bounded_seq_oscillation {u : ℕ → ℝ} {K : ℝ}
    (hu : ∀ k : ℕ, 0 ≤ u k ∧ u k ≤ K) :
    let osc : ℝ := ⨅ n : ℕ, ((⨆ k : ℕ, u (n + k)) - (⨅ k : ℕ, u (n + k)))
    0 ≤ osc ∧ (osc = 0 ↔ ∃ L : ℝ, 0 ≤ L ∧ Tendsto u atTop (nhds L)) := by
  intro osc
  let S : ℕ → ℝ := fun n ↦ ⨆ k : ℕ, u (n + k)
  let I : ℕ → ℝ := fun n ↦ ⨅ k : ℕ, u (n + k)
  have hBddUp : ∀ n : ℕ, BddAbove (Set.range fun k : ℕ ↦ u (n + k)) := fun n ↦
    ⟨K, by rintro _ ⟨k, rfl⟩; exact (hu (n + k)).2⟩
  have hBddLo : ∀ n : ℕ, BddBelow (Set.range fun k : ℕ ↦ u (n + k)) := fun n ↦
    ⟨0, by rintro _ ⟨k, rfl⟩; exact (hu (n + k)).1⟩
  have hI_nonneg : ∀ n : ℕ, 0 ≤ I n := fun n ↦ le_ciInf fun k ↦ (hu (n + k)).1
  have hI_le_u : ∀ n : ℕ, I n ≤ u n := fun n ↦ by simpa only [add_zero] using ciInf_le (hBddLo n) 0
  have hu_le_S : ∀ n : ℕ, u n ≤ S n := fun n ↦ by simpa only [add_zero] using le_ciSup (hBddUp n) 0
  have hdiff_nonneg : ∀ n : ℕ, 0 ≤ S n - I n := fun n ↦
    sub_nonneg.mpr ((hI_le_u n).trans (hu_le_S n))
  have hosc_nonneg : 0 ≤ osc := le_ciInf hdiff_nonneg
  have hS_anti : Antitone S := fun n₁ n₂ hle ↦ ciSup_le fun k ↦ by
    have h := le_ciSup (hBddUp n₁) ((n₂ - n₁) + k)
    rwa [show n₁ + ((n₂ - n₁) + k) = n₂ + k by omega] at h
  have hI_mono : Monotone I := fun n₁ n₂ hle ↦ le_ciInf fun k ↦ by
    have h := ciInf_le (hBddLo n₁) ((n₂ - n₁) + k)
    rwa [show n₁ + ((n₂ - n₁) + k) = n₂ + k by omega] at h
  have hdiff_anti : Antitone (fun n ↦ S n - I n) := fun _ _ hle ↦
    sub_le_sub (hS_anti hle) (hI_mono hle)
  have hBddDiff : BddBelow (Set.range fun n : ℕ ↦ S n - I n) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact hdiff_nonneg n⟩
  have hBddI : BddAbove (Set.range I) := ⟨K, by rintro _ ⟨n, rfl⟩; exact (hI_le_u n).trans (hu n).2⟩
  have hBddS : BddBelow (Set.range S) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; exact (hI_nonneg n).trans ((hI_le_u n).trans (hu_le_S n))⟩
  refine ⟨hosc_nonneg, ⟨fun h0 ↦ ?_, fun ⟨L, _, hL⟩ ↦ ?_⟩⟩
  · have hI_lim : Tendsto I atTop (nhds (⨆ n : ℕ, I n)) := tendsto_atTop_ciSup hI_mono hBddI
    have hS_lim : Tendsto S atTop (nhds (⨅ n : ℕ, S n)) := tendsto_atTop_ciInf hS_anti hBddS
    have hEq : (⨅ n : ℕ, S n) = ⨆ n : ℕ, I n := sub_eq_zero.mp (tendsto_nhds_unique
      (hS_lim.sub hI_lim) (h0 ▸ tendsto_atTop_ciInf hdiff_anti hBddDiff))
    exact ⟨⨆ n : ℕ, I n, (hI_nonneg 0).trans (le_ciSup hBddI 0),
      tendsto_of_tendsto_of_tendsto_of_le_of_le hI_lim (hEq ▸ hS_lim) hI_le_u hu_le_S⟩
  · refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) hosc_nonneg
    rw [Metric.tendsto_atTop] at hL; obtain ⟨N, hN⟩ := hL (ε / 2) (half_pos hε)
    have hSN : S N ≤ L + ε / 2 := ciSup_le fun k ↦ by
      have hd := hN (N + k) (Nat.le_add_right N k); rw [Real.dist_eq, abs_lt] at hd; linarith
    have hIN : L - ε / 2 ≤ I N := le_ciInf fun k ↦ by
      have hd := hN (N + k) (Nat.le_add_right N k); rw [Real.dist_eq, abs_lt] at hd; linarith
    linarith [ciInf_le hBddDiff N]

/-- **Forward asymptotic efficiency**: for fixed $s \in \mathbb{Z}$, if $\theta$ and $\sigma^2$ are
bounded ($0 \le \sigma^2(r) \le M$) and the forward Green-function sums satisfy
$F(t, s) \le B$ for all $t > s$, then $\mathbb{MSE}_{t, s} \le M (1 + q B_\theta)^2 B^2$ for all
$t > s$, $0 \le \Omega(s)$, and $\Omega(s) = 0$ if and only if
$\lim_{k \to \infty} \mathbb{MSE}_{s + 1 + k, s}$ exists in $\mathbb{R}_{\ge 0}$. -/
theorem prop_forward_asymptotic_efficiency {p q : ℕ} {φ θ : ℕ → ℤ → ℝ} {σSq : ℤ → ℝ}
    {Bθ M B : ℝ} (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ r : ℤ, |θ l r| ≤ Bθ)
    (hσ : ∀ r : ℤ, 0 ≤ σSq r ∧ σSq r ≤ M) (s : ℤ)
    (hF : ∀ t : ℤ, s < t → forwardGreenSum p φ t s ≤ B) :
    (∀ t : ℤ, s < t → forecastMSE p q φ θ σSq t s ≤ M * (1 + (q : ℝ) * Bθ) ^ 2 * B ^ 2) ∧
    0 ≤ mseOscillation p q φ θ σSq s ∧
    (mseOscillation p q φ θ σSq s = 0 ↔
      ∃ L : ℝ, 0 ≤ L ∧
        Tendsto (fun k : ℕ ↦ forecastMSE p q φ θ σSq (s + 1 + (k : ℤ)) s) atTop (nhds L)) := by
  have hbound : ∀ t : ℤ, s < t →
      forecastMSE p q φ θ σSq t s ≤ M * (1 + (q : ℝ) * Bθ) ^ 2 * B ^ 2 := fun t hst ↦
    forecastMSE_le_of_forwardGreenSum_le hθ hσ (hF t hst)
  let u : ℕ → ℝ := fun k ↦ forecastMSE p q φ θ σSq (s + 1 + (k : ℤ)) s
  have hu : ∀ k : ℕ, 0 ≤ u k ∧ u k ≤ M * (1 + (q : ℝ) * Bθ) ^ 2 * B ^ 2 := fun k ↦
    ⟨forecastMSE_nonneg (fun r ↦ (hσ r).1) _ _, hbound _ (by omega)⟩
  have hosc_eq : mseOscillation p q φ θ σSq s =
      ⨅ n : ℕ, ((⨆ k : ℕ, u (n + k)) - (⨅ k : ℕ, u (n + k))) := by
    rw [mseOscillation_def]; congr 1; ext n
    have harg : (fun k : ℕ ↦ forecastMSE p q φ θ σSq (s + 1 + (n : ℤ) + (k : ℤ)) s) =
        fun k : ℕ ↦ u (n + k) := funext fun k ↦ by dsimp [u]; congr 1; omega
    rw [harg]
  have hosc := bounded_seq_oscillation hu
  rw [← hosc_eq] at hosc
  exact ⟨hbound, hosc.1, hosc.2⟩

/-- **Forward asymptotic uniform boundedness**: under `HasUniformAbsSummableGreen p φ`, bounded
$\theta$, and $0 \le \sigma^2(r) \le M$, $\mathbb{MSE}_{t, s}$ is uniformly bounded across all
$(t, s) \in \mathbb{Z}^2$. -/
theorem cor_forward_asymptotic_uniform_boundedness {p q : ℕ} {φ θ : ℕ → ℤ → ℝ} {σSq : ℤ → ℝ}
    (hunif : HasUniformAbsSummableGreen p φ) {Bθ M : ℝ}
    (hθ : ∀ l ∈ Finset.Icc 1 q, ∀ r : ℤ, |θ l r| ≤ Bθ)
    (hσ : ∀ r : ℤ, 0 ≤ σSq r ∧ σSq r ≤ M) :
    ∃ K : ℝ, ∀ t s : ℤ, forecastMSE p q φ θ σSq t s ≤ K := by
  obtain ⟨C, hC⟩ := hunif.2
  refine ⟨M * (1 + (q : ℝ) * Bθ) ^ 2 * C ^ 2, fun t s ↦
    forecastMSE_le_of_forwardGreenSum_le hθ hσ ?_⟩
  rcases le_or_gt t s with hle | hlt
  · rw [forwardGreenSum_of_le p φ hle]
    exact le_trans zero_le_one (hunif.1.one_le_bound hC)
  · rw [forwardGreenSum_def, show s + 1 = t - ((t - s).toNat : ℤ) + 1 by omega,
      finset_sum_Icc_eq_range t (t - s).toNat]
    exact ((hunif.1 t).sum_le_tsum (Finset.range (t - s).toNat) (fun _ _ ↦ abs_nonneg _)).trans
      (hC t)

/-- Joint non-vacuity witness on a genuinely time-varying ARMA($1, 1$) model on
$(\mathbb{Z} \to \mathrm{Bool})$ with alternating AR coefficient $\phi_1(t) \in \{1/2, 1/4\}$,
MA coefficient $\theta_1(t) = 1/3$, unit drift, and Rademacher innovations: simultaneously
verifies invertibility, coincidence of $\mathcal{M}_s$ and $\mathcal{K}_s$ optimal projections,
exact 1-step MSE $1$, and uniform forward asymptotic boundedness. -/
theorem altARMA11_forecasting_witness :
    let μ : Measure (ℤ → Bool) := Measure.infinitePi (Function.const ℤ fairCoinMeasure)
    let φ : ℕ → ℤ → ℝ := fun m t ↦ if m = 1 then (if t % 2 = 0 then 1 / 2 else 1 / 4) else 0
    let θ : ℕ → ℤ → ℝ := fun l _ ↦ if l = 1 then 1 / 3 else 0
    let drift : ℤ → ℝ := fun _ ↦ 1
    let yLp := woldCramerLp 1 1 φ θ drift rademacherCoordProcess μ
    HasUniformAbsSummableGreen 1 φ ∧
    HasAbsSummableMAGreen 1 θ ∧
    (pastObsSubspace yLp 0).starProjection (yLp 1) =
      (finiteObsSubspace 1 1 yLp (fun r ↦ toLpOrZero μ (rademacherCoordProcess r)) 0).starProjection
        (yLp 1) ∧
    forecastMSE 1 1 φ θ (fun _ ↦ 1) 1 0 = 1 ∧
    ∃ K : ℝ, ∀ t s : ℤ, forecastMSE 1 1 φ θ (fun _ ↦ 1) t s ≤ K := by
  intro μ φ θ drift yLp
  have hunif : HasUniformAbsSummableGreen 1 φ := altARMA11_woldCramer_witness.1
  have habsθ : HasAbsSummableMAGreen 1 θ := by
    intro t
    have hval : ∀ n : ℕ, |maPrincipalDet 1 θ t (t - (n : ℤ))| = (1 / 3 : ℝ) ^ n := fun n ↦ by
      rw [maPrincipalDet_def, principalDet_arOne _ (by omega)]
      have hcongr : ∏ r ∈ Finset.Icc (t - (n : ℤ) + 1) t, (-θ 1 r) =
          ∏ _r ∈ Finset.Icc (t - (n : ℤ) + 1) t, (-1 / 3 : ℝ) :=
        Finset.prod_congr rfl fun _ _ ↦ by dsimp [θ]; norm_num
      rw [hcongr, Finset.prod_const, Int.card_Icc,
        show (t + 1 - (t - (n : ℤ) + 1)).toNat = n by omega, abs_pow]; norm_num
    simp_rw [hval]; exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hd : ∀ t : ℤ, |drift t| ≤ (1 : ℝ) := fun _ ↦ by dsimp [drift]; norm_num
  have hθ : ∀ l ∈ Finset.Icc 1 1, ∀ t : ℤ, |θ l t| ≤ (1 / 3 : ℝ) := fun l hl _ ↦ by
    obtain rfl : l = 1 := by simp only [Finset.mem_Icc] at hl; omega
    dsimp [θ]; norm_num
  have hφ : ∀ m ∈ Finset.Icc 1 1, ∀ t : ℤ, |φ m t| ≤ (1 / 2 : ℝ) := fun m hm t ↦ by
    obtain rfl : m = 1 := by simp only [Finset.mem_Icc] at hm; omega
    dsimp [φ]; split_ifs <;> norm_num
  have hε := isInnovationProcess_rademacherCoordProcess
  have hproj := (starProjection_finiteObsSubspace_eq_pastObsSubspace hunif.1 habsθ hd hφ hθ hε
    (woldCramerProcess_L2_bounded hunif hd hθ hε) (by omega : (0 : ℤ) < 1)).symm
  have hmse1 : forecastMSE 1 1 φ θ (fun _ ↦ 1) 1 0 = 1 := by
    rw [forecastMSE_def, show (0 : ℤ) + 1 = 1 by norm_num, Finset.Icc_self, Finset.sum_singleton,
      maHessenbergCoeff_self]; norm_num
  exact ⟨hunif, habsθ, hproj, hmse1,
    cor_forward_asymptotic_uniform_boundedness hunif hθ fun _ ↦ ⟨zero_le_one, le_rfl⟩⟩

end ForwardAsymptoticEfficiency

end Papers.arxiv_2110_06168
