module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Lampros Flokas, Emmanouil-Vasileios Vlatakis-Gkaragkounis,
and Georgios Piliouras, "Solving Min-Max Optimization with Hidden Structure via
Gradient Descent Ascent", arXiv:2101.05248 (arXiv:2101.05248v1),
https://arxiv.org/abs/2101.05248. Original paper copyright (c) 2021 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2101_05248.Defs.Games

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.BoundedLipschitzFlow
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Complete Gradient Flows, Reparametrization Lemma, and Operator Ranges

Complete gradient-ascent flows (`HasCompleteGradFlow`, `gradFlow`), the
time-reparametrization lemma (`lemma_reparametrization` and
`lemma_reparametrization_local`), attainable operator ranges (`gradFlowRange`),
and reparametrization maps (`gradFlowTime`, `reparamMap`).

## Main declarations

* **Complete Gradient Flows**:
  `HasCompleteGradFlow`,
  `hasCompleteGradFlow_of_lipschitzGrad`,
  `hasCompleteGradFlow_of_boundedGrad`,
  `hasCompleteGradFlow_sigmoid`,
  `hasCompleteGradFlow_linear`,
  `gradFlow`, `gradFlow_zero`,
  `hasDerivAt_gradFlow`, `gradFlow_eq_of_hasDerivAt_on`,
  `gradFlow_eq_of_hasDerivAt`, `gradFlow_add`,
  `gradFlow_eq_const_of_stationary`,
  `gradient_gradFlow_ne_zero`, `contDiff_gradFlow`.
* **Time-Reparametrization Lemma**:
  `lemma_reparametrization_local`,
  `lemma_reparametrization`.
* **Operator Range & Reparametrization Map**:
  `gradFlowRange`, `isOpen_gradFlowRange`,
  `ordConnected_gradFlowRange`, `convex_gradFlowRange`,
  `gradFlowRange_eq_singleton_of_stationary`,
  `gradFlowRange_eq_Ioo_of_bdd`,
  `gradFlowRange_eq_Ioi_of_bddBelow`,
  `gradFlowRange_eq_Iio_of_bddAbove`,
  `gradFlowRange_eq_univ_of_not_bdd`,
  `gradFlowTime`, `hasDerivAt_gradFlowTime`,
  `contDiffOn_gradFlowTime`,
  `reparamMap`, `reparamMap_apply_eval`,
  `eval_reparamMap`, `contDiffOn_reparamMap`.

## Source correspondence

Anchored to `arXiv:2101.05248v1`:

* Lemma 1 (`contents/theorems/lemma_reparam.tex`):
  `lemma_reparametrization`,
  `lemma_reparametrization_local`.
* Range of gradient flow definition (`contents/preliminaries.tex`):
  `gradFlowRange`.
* Theorem 1 (`contents/theorems/th_reparam.tex`):
  `reparamMap`.

## Formalization notes

See `Papers/arxiv-2101.05248/README.md` (`## Formalization Notes`) for the omitted
gradient-flow completeness (`HasCompleteGradFlow`) hypothesis in Lemma 1
(`contents/theorems/lemma_reparam.tex`) and Theorem 1
(`contents/theorems/th_reparam.tex`), together with the machine-checked finite-time blowup
counterexamples in `Papers/arxiv-2101.05248/BlowupCounterexample.lean`
(`blowup_lemma_reparam_incomplete`, `blowup_gda_hidden_bilinear_incomplete`).
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace NNReal

namespace Papers.arxiv_2101_05248

/-! ### 1. Complete Gradient Flows -/

section CompleteGradFlow

/-- A function `k : E → ℝ` on a complete real inner product space has a **complete gradient flow**
if every initial point `x₀ : E` admits an integral curve `γ : ℝ → E` of `gradient k` defined on
all of `ℝ` with `γ 0 = x₀`. -/
def HasCompleteGradFlow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (k : E → ℝ) : Prop :=
  ∀ x₀ : E, ∃ γ : ℝ → E, γ 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt γ (gradient k (γ t)) t

/-- Defining equality for `HasCompleteGradFlow`. -/
theorem hasCompleteGradFlow_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (k : E → ℝ) :
    HasCompleteGradFlow k =
      (∀ x₀ : E, ∃ γ : ℝ → E, γ 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt γ (gradient k (γ t)) t) :=
  rfl

@[simp, grind =]
theorem hasCompleteGradFlow_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {k : E → ℝ} :
    HasCompleteGradFlow k ↔
      ∀ x₀ : E, ∃ γ : ℝ → E, γ 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt γ (gradient k (γ t)) t :=
  Iff.rfl

/-- Any function whose gradient is globally Lipschitz has a complete gradient flow. -/
theorem hasCompleteGradFlow_of_lipschitzGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {k : E → ℝ} {K : ℝ≥0}
    (hlip : LipschitzWith K (gradient k)) : HasCompleteGradFlow k := fun x₀ ↦
  ⟨ODE.globalSolution (gradient k) hlip x₀, ODE.globalSolution_zero _ _ _,
    ODE.hasDerivAt_globalSolution _ _ _⟩

/-- Any `C²` function with a uniformly bounded gradient has a complete gradient flow. -/
theorem hasCompleteGradFlow_of_boundedGrad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {k : E → ℝ}
    (hk : ContDiff ℝ 2 k) (hbdd : ∃ C : ℝ, ∀ x : E, ‖gradient k x‖ ≤ C) :
    HasCompleteGradFlow k := by
  have hv_lip : ∀ x : E, ∃ r > (0 : ℝ), ∃ L : ℝ≥0,
      LipschitzOnWith L (gradient k) (Metric.ball x r) := fun x ↦ by
    obtain ⟨L, s, hs, hL⟩ := (hk.gradient_right (m := 1) le_rfl).locallyLipschitz x
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hs
    exact ⟨r, hr, L, hL.mono hball⟩
  obtain ⟨C, hC⟩ := hbdd
  have hv_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : E, ‖gradient k x‖ ≤ M :=
    ⟨max C 0, le_max_right _ _, fun x ↦ (hC x).trans (le_max_left _ _)⟩
  intro x₀
  obtain ⟨γ, hγ, -⟩ := ODE.existsUnique_globalSolution_of_locallyLipschitz_bounded hv_lip hv_bdd x₀
  exact ⟨γ, hγ⟩

/-- `Real.sigmoid : ℝ → ℝ` has a complete gradient flow. -/
theorem hasCompleteGradFlow_sigmoid : HasCompleteGradFlow Real.sigmoid := by
  refine hasCompleteGradFlow_of_lipschitzGrad (K := 1 / 4) ?_
  have heq : gradient Real.sigmoid = sigmoidDeriv := by
    ext x
    rw [gradient_eq_deriv', deriv_sigmoid_eq]
  rw [heq]
  exact lipschitzWith_sigmoidDeriv

/-- Every continuous linear functional `x ↦ ⟪a, x⟫_ℝ` has a complete gradient flow. -/
theorem hasCompleteGradFlow_linear {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (a : E) : HasCompleteGradFlow (fun x : E ↦ ⟪a, x⟫_ℝ) := by
  refine hasCompleteGradFlow_of_lipschitzGrad (K := 0) ?_
  have heq : gradient (fun x : E ↦ ⟪a, x⟫_ℝ) = fun _ ↦ a := by
    ext x
    have hd : HasGradientAt (fun y : E ↦ ⟪a, y⟫_ℝ) a x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      have hdual : InnerProductSpace.toDual ℝ E a = innerSL ℝ a := by
        ext v
        simp [InnerProductSpace.toDual_apply_apply]
      rw [hdual]
      exact (innerSL ℝ a).hasFDerivAt
    exact hd.gradient
  rw [heq]
  exact LipschitzWith.const a

/-- Canonical global gradient-ascent trajectory `t ↦ gradFlow k hflow x₀ t` solving
`γ'(t) = ∇k(γ(t))` with `γ(0) = x₀`. -/
noncomputable def gradFlow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (k : E → ℝ) (hflow : HasCompleteGradFlow k) (x₀ : E) : ℝ → E :=
  (hflow x₀).choose

/-- Defining equality for `gradFlow`. -/
theorem gradFlow_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (k : E → ℝ) (hflow : HasCompleteGradFlow k) (x₀ : E) :
    gradFlow k hflow x₀ = (hflow x₀).choose :=
  rfl

@[simp, grind =]
theorem gradFlow_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (k : E → ℝ) (hflow : HasCompleteGradFlow k) (x₀ : E) :
    gradFlow k hflow x₀ 0 = x₀ :=
  (hflow x₀).choose_spec.1

/-- `gradFlow k hflow x₀` solves `γ'(t) = gradient k (γ(t))` at every `t : ℝ`. -/
theorem hasDerivAt_gradFlow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (k : E → ℝ) (hflow : HasCompleteGradFlow k) (x₀ : E) (t : ℝ) :
    HasDerivAt (gradFlow k hflow x₀) (gradient k (gradFlow k hflow x₀ t)) t :=
  (hflow x₀).choose_spec.2 t

/-- Continuity of `gradFlow k hflow x₀` on `ℝ`. -/
theorem continuous_gradFlow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (k : E → ℝ) (hflow : HasCompleteGradFlow k) (x₀ : E) :
    Continuous (gradFlow k hflow x₀) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_gradFlow k hflow x₀ t).continuousAt

/-- `gradFlow k hflow x₀` is `C¹` on `ℝ` whenever `k` is `C²`. -/
theorem contDiff_gradFlow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {k : E → ℝ} (hk : ContDiff ℝ 2 k) (hflow : HasCompleteGradFlow k)
    (x₀ : E) : ContDiff ℝ 1 (gradFlow k hflow x₀) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_gradFlow k hflow x₀ t).differentiableAt, ?_⟩
  have heq : deriv (gradFlow k hflow x₀) = fun t ↦ gradient k (gradFlow k hflow x₀ t) :=
    funext fun t ↦ (hasDerivAt_gradFlow k hflow x₀ t).deriv
  rw [heq]
  exact (hk.continuous_gradient (by decide)).comp (continuous_gradFlow k hflow x₀)

/-- Uniqueness of solutions to `γ' = gradient k ∘ γ` on any open interval `I ∋ 0`. -/
theorem gradFlow_eq_of_hasDerivAt_on {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {k : E → ℝ} (hk : ContDiff ℝ 2 k) (hflow : HasCompleteGradFlow k)
    {x₀ : E} {I : Set ℝ} (hI_open : IsOpen I) (hI_ord : I.OrdConnected) (h0I : (0 : ℝ) ∈ I)
    {γ : ℝ → E} (hγ0 : γ 0 = x₀) (hγ : ∀ t ∈ I, HasDerivAt γ (gradient k (γ t)) t) :
    Set.EqOn γ (gradFlow k hflow x₀) I := by
  obtain ⟨_, γ_max, -, -, -, -, -, huniq_open, -, -⟩ :=
    ODE.exists_maximalSolutionOn_open isOpen_univ (hk.gradient_right (m := 1) le_rfl).contDiffOn
      (mem_univ x₀)
  have h1 := (huniq_open I γ hI_open hI_ord h0I hγ0 fun t ht ↦ ⟨mem_univ _, hγ t ht⟩).2
  have h2 := (huniq_open Set.univ (gradFlow k hflow x₀) isOpen_univ ordConnected_univ (mem_univ 0)
    (gradFlow_zero k hflow x₀) fun t _ ↦ ⟨mem_univ _, hasDerivAt_gradFlow k hflow x₀ t⟩).2
  intro t ht
  exact (h1 ht).trans (h2 (mem_univ t)).symm

/-- Global uniqueness on `ℝ` of solutions to `γ' = gradient k ∘ γ` starting at `x₀`. -/
theorem gradFlow_eq_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {k : E → ℝ} (hk : ContDiff ℝ 2 k) (hflow : HasCompleteGradFlow k)
    {x₀ : E} {γ : ℝ → E} (hγ0 : γ 0 = x₀)
    (hγ : ∀ t : ℝ, HasDerivAt γ (gradient k (γ t)) t) :
    ∀ t : ℝ, γ t = gradFlow k hflow x₀ t := fun t ↦
  gradFlow_eq_of_hasDerivAt_on hk hflow isOpen_univ ordConnected_univ (mem_univ 0) hγ0
    (fun s _ ↦ hγ s) (mem_univ t)

/-- Group flow law for `gradFlow`:
`gradFlow k hflow x₀ (s + t) = gradFlow k hflow (gradFlow k hflow x₀ s) t`. -/
theorem gradFlow_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {k : E → ℝ} (hk : ContDiff ℝ 2 k) (hflow : HasCompleteGradFlow k)
    (x₀ : E) (s t : ℝ) :
    gradFlow k hflow x₀ (s + t) = gradFlow k hflow (gradFlow k hflow x₀ s) t := by
  refine gradFlow_eq_of_hasDerivAt hk hflow (γ := fun u ↦ gradFlow k hflow x₀ (s + u))
    (by simp) (fun u ↦ ?_) t
  simpa only [Function.comp_def, one_smul] using
    (hasDerivAt_gradFlow k hflow x₀ (s + u)).scomp u ((hasDerivAt_id' u).const_add s)

/-- A stationary point of `k` has a constant gradient flow trajectory. -/
theorem gradFlow_eq_const_of_stationary {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {k : E → ℝ} (hk : ContDiff ℝ 2 k) (hflow : HasCompleteGradFlow k)
    {x₀ : E} (hstat : gradient k x₀ = 0) (t : ℝ) :
    gradFlow k hflow x₀ t = x₀ :=
  (gradFlow_eq_of_hasDerivAt hk hflow (γ := fun _ ↦ x₀) rfl
    (fun s ↦ by simpa only [hstat] using hasDerivAt_const s x₀) t).symm

/-- Non-stationarity propagates along the entire complete gradient flow trajectory. -/
theorem gradient_gradFlow_ne_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {k : E → ℝ} (hk : ContDiff ℝ 2 k) (hflow : HasCompleteGradFlow k)
    {x₀ : E} (hne : gradient k x₀ ≠ 0) (t : ℝ) :
    gradient k (gradFlow k hflow x₀ t) ≠ 0 := by
  intro hzero
  have hrev := gradFlow_eq_const_of_stationary hk hflow hzero (-t)
  rw [← gradFlow_add hk hflow x₀ t (-t), add_neg_cancel, gradFlow_zero] at hrev
  rw [hrev] at hne
  exact hne hzero

end CompleteGradFlow

/-! ### 2. Time-Reparametrization Lemma (Lemma 1) -/

section ReparamLemma

private lemma hasDerivWithinAt_integral_of_ordConnected {h : ℝ → ℝ} {J : Set ℝ}
    (hJ : J.OrdConnected) (h0J : (0 : ℝ) ∈ J) (hh : ContinuousOn h J) {t : ℝ} (ht : t ∈ J) :
    HasDerivWithinAt (fun u ↦ ∫ s in (0 : ℝ)..u, h s) (h t) J t := by
  have hint : IntervalIntegrable h volume 0 t := by
    refine (hh.mono ?_).intervalIntegrable
    rcases le_total 0 t with h0t | ht0
    · rw [Set.uIcc_of_le h0t]
      exact hJ.out h0J ht
    · rw [Set.uIcc_of_ge ht0]
      exact hJ.out ht h0J
  by_cases hright : ∃ s ∈ J, t < s
  · obtain ⟨s, hs, hts⟩ := hright
    by_cases hleft : ∃ r ∈ J, r < t
    · obtain ⟨r, hr, hrt⟩ := hleft
      have hIoo : Set.Ioo r s ⊆ J := Ioo_subset_Icc_self.trans (hJ.out hr hs)
      have hnhds : Set.Ioo r s ∈ 𝓝 t := Ioo_mem_nhds hrt hts
      have hmeas : StronglyMeasurableAtFilter h (𝓝 t) := by
        have h1 := (hh.mono hIoo).stronglyMeasurableAtFilter_nhdsWithin (μ := volume)
          measurableSet_Ioo t
        rwa [nhdsWithin_eq_nhds.mpr hnhds] at h1
      have hcont : ContinuousAt h t :=
        ((hh.mono hIoo).continuousWithinAt ⟨hrt, hts⟩).continuousAt hnhds
      exact (intervalIntegral.integral_hasDerivAt_right hint hmeas hcont).hasDerivWithinAt
    · push Not at hleft
      have hJsub : J ⊆ Set.Ici t := fun x hx ↦ hleft x hx
      have hIoo : Set.Ioo t s ⊆ J := Ioo_subset_Icc_self.trans (hJ.out ht hs)
      have hIcc : Set.Icc t s ⊆ J := hJ.out ht hs
      have hmeas : StronglyMeasurableAtFilter h (𝓝[Set.Ioi t] t) := by
        rw [← nhdsWithin_Ioo_eq_nhdsGT hts]
        exact (hh.mono hIoo).stronglyMeasurableAtFilter_nhdsWithin (μ := volume)
          measurableSet_Ioo t
      have hcont : ContinuousWithinAt h (Set.Ioi t) t := by
        have h1 := (hh.mono hIcc).continuousWithinAt ⟨le_rfl, hts.le⟩
        rw [ContinuousWithinAt, nhdsWithin_Icc_eq_nhdsGE hts] at h1
        exact h1.mono_left (nhdsWithin_mono t Ioi_subset_Ici_self)
      exact (intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hcont).mono hJsub
  · push Not at hright
    by_cases hleft : ∃ r ∈ J, r < t
    · obtain ⟨r, hr, hrt⟩ := hleft
      have hJsub : J ⊆ Set.Iic t := fun x hx ↦ hright x hx
      have hIcc : Set.Icc r t ⊆ J := hJ.out hr ht
      have hnhds_le : 𝓝[Set.Iic t] t = 𝓝[Set.Icc r t] t := (nhdsWithin_Icc_eq_nhdsLE hrt).symm
      have hmeas : StronglyMeasurableAtFilter h (𝓝[Set.Iic t] t) := by
        rw [hnhds_le]
        exact (hh.mono hIcc).stronglyMeasurableAtFilter_nhdsWithin (μ := volume)
          measurableSet_Icc t
      have hcont : ContinuousWithinAt h (Set.Iic t) t := by
        rw [ContinuousWithinAt, hnhds_le]
        exact (hh.mono hIcc).continuousWithinAt ⟨hrt.le, le_rfl⟩
      exact (intervalIntegral.integral_hasDerivWithinAt_right hint hmeas hcont).mono hJsub
    · push Not at hleft
      have hJsub : J = {t} := Set.Subset.antisymm
        (fun x hx ↦ le_antisymm (hright x hx) (hleft x hx)) (Set.singleton_subset_iff.mpr ht)
      rw [hJsub, ← hasDerivWithinAt_sdiff_singleton, Set.sdiff_self]
      exact hasDerivWithinAt_iff_tendsto_slope.mpr (by simp)

private lemma eqOn_reparam_ode_of_ordConnected {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {k : E → ℝ} (hk : ContDiff ℝ 2 k) {h : ℝ → ℝ} {J : Set ℝ}
    (hJ : J.OrdConnected) (h0J : (0 : ℝ) ∈ J) (hh : ContinuousOn h J)
    {w₁ w₂ : ℝ → E} (h0 : w₁ 0 = w₂ 0)
    (hw₁ : ∀ s ∈ J, HasDerivWithinAt w₁ (h s • gradient k (w₁ s)) J s)
    (hw₂ : ∀ s ∈ J, HasDerivWithinAt w₂ (h s • gradient k (w₂ s)) J s) :
    Set.EqOn w₁ w₂ J := by
  have huniq_fwd : ∀ {T : ℝ} {α β : ℝ → E} {g : ℝ → ℝ}, 0 < T → α 0 = β 0 →
      ContinuousOn g (Set.Icc 0 T) →
      (∀ s ∈ Set.Icc 0 T, HasDerivWithinAt α (g s • gradient k (α s)) (Set.Icc 0 T) s) →
      (∀ s ∈ Set.Icc 0 T, HasDerivWithinAt β (g s • gradient k (β s)) (Set.Icc 0 T) s) →
      Set.EqOn α β (Set.Icc 0 T) := fun {T α β g} _ h0ab hg hα hβ ↦ by
    let K : Set E := (α '' Set.Icc 0 T) ∪ (β '' Set.Icc 0 T)
    have hK_comp : IsCompact K :=
      (isCompact_Icc.image_of_continuousOn fun s hs ↦ (hα s hs).continuousWithinAt).union
        (isCompact_Icc.image_of_continuousOn fun s hs ↦ (hβ s hs).continuousWithinAt)
    have hloc : LocallyLipschitzOn K (gradient k) :=
      (hk.gradient_right (m := 1) le_rfl).locallyLipschitz.locallyLipschitzOn
    obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact hK_comp
    obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
    let M : ℝ≥0 := ⟨max M₀ 0, le_max_right _ _⟩
    have hvf_lip : ∀ s ∈ Set.Ico 0 T,
        LipschitzOnWith (M * L) (fun y ↦ g s • gradient k y) K := by
      intro s hs
      refine LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, NNReal.coe_mul, mul_assoc]
      have hg_le : |g s| ≤ M := (hM₀ s (Ico_subset_Icc_self hs)).trans (le_max_left _ _)
      have hgrad_le : ‖gradient k y - gradient k z‖ ≤ L * dist y z := by
        simpa only [dist_eq_norm] using hL.dist_le_mul y hy z hz
      exact mul_le_mul hg_le hgrad_le (norm_nonneg _) (NNReal.coe_nonneg M)
    have hicc_nhds : ∀ s ∈ Set.Ico 0 T, Set.Icc 0 T ∈ 𝓝[Set.Ici s] s := fun s hs ↦
      mem_of_superset (inter_mem_nhdsWithin (Set.Ici s) (Iio_mem_nhds hs.2))
        fun _ hr ↦ ⟨hs.1.trans hr.1, hr.2.le⟩
    exact ODE_solution_unique_of_mem_Icc_right (v := fun s y ↦ g s • gradient k y)
      (s := fun _ ↦ K) hvf_lip
      (fun s hs ↦ (hα s hs).continuousWithinAt)
      (fun s hs ↦ ((hα s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (hicc_nhds s hs)))
      (fun s hs ↦ Or.inl ⟨s, Ico_subset_Icc_self hs, rfl⟩)
      (fun s hs ↦ (hβ s hs).continuousWithinAt)
      (fun s hs ↦ ((hβ s (Ico_subset_Icc_self hs)).mono_of_mem_nhdsWithin (hicc_nhds s hs)))
      (fun s hs ↦ Or.inr ⟨s, Ico_subset_Icc_self hs, rfl⟩) h0ab
  intro t ht
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hsub : Set.Icc t 0 ⊆ J := hJ.out ht h0J
    have hmaps : MapsTo (fun u : ℝ ↦ -u) (Set.Icc 0 (-t)) (Set.Icc t 0) :=
      fun _ hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hg_cont : ContinuousOn (fun u ↦ -h (-u)) (Set.Icc 0 (-t)) :=
      ((hh.mono hsub).comp continuousOn_neg hmaps).neg
    have hrev : ∀ {w : ℝ → E}, (∀ s ∈ J, HasDerivWithinAt w (h s • gradient k (w s)) J s) →
        ∀ s ∈ Set.Icc 0 (-t),
          HasDerivWithinAt (fun u ↦ w (-u)) ((-h (-s)) • gradient k (w (-s))) (Set.Icc 0 (-t)) s :=
      fun hw s hs ↦ by
        have hcomp := ((hw (-s) (hsub (hmaps hs))).mono hsub).scomp s
          (hasDerivAt_neg s).hasDerivWithinAt hmaps
        simpa only [Function.comp_def, neg_smul, one_smul] using hcomp
    have heq := huniq_fwd (neg_pos.mpr ht_neg) (by simp [h0]) hg_cont (hrev hw₁) (hrev hw₂)
      ⟨(neg_pos.mpr ht_neg).le, le_rfl⟩
    simpa only [neg_neg] using heq
  · exact h0
  · have hsub : Set.Icc 0 t ⊆ J := hJ.out h0J ht
    exact huniq_fwd ht_pos h0 (hh.mono hsub)
      (fun s hs ↦ (hw₁ s (hsub hs)).mono hsub)
      (fun s hs ↦ (hw₂ s (hsub hs)).mono hsub) ⟨ht_pos.le, le_rfl⟩

/-- **Time-reparametrization lemma (local interval version)**: if `k : E → ℝ` is `C²`, `x` solves
`x'(u) = ∇k(x(u))` on an open interval `I ∋ 0`, `h : ℝ → ℝ` is continuous on an interval `J ∋ 0`,
and `∫ s in 0..t, h s ∈ I` for all `t ∈ J`, then `z(t) = x (∫ s in 0..t, h s)` is the unique
solution on `J` to `z'(t) = h(t) • ∇k(z(t))`, `z(0) = x(0)`. -/
theorem lemma_reparametrization_local {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {k : E → ℝ} (hk : ContDiff ℝ 2 k) {h : ℝ → ℝ}
    {I J : Set ℝ} (hJ : J.OrdConnected) (h0J : (0 : ℝ) ∈ J)
    (hh : ContinuousOn h J) {x₀ : E} {x : ℝ → E} (hx0 : x 0 = x₀)
    (hx : ∀ u ∈ I, HasDerivAt x (gradient k (x u)) u)
    (hmaps : ∀ t ∈ J, (∫ s in (0 : ℝ)..t, h s) ∈ I) :
    let z : ℝ → E := fun t ↦ x (∫ s in (0 : ℝ)..t, h s)
    z 0 = x₀ ∧ (∀ t ∈ J, HasDerivWithinAt z (h t • gradient k (z t)) J t) ∧
      ∀ w : ℝ → E, w 0 = x₀ →
        (∀ t ∈ J, HasDerivWithinAt w (h t • gradient k (w t)) J t) → Set.EqOn w z J := by
  intro z
  have hz0 : z 0 = x₀ := by simp [z, hx0]
  have hzd : ∀ t ∈ J, HasDerivWithinAt z (h t • gradient k (z t)) J t := fun t ht ↦ by
    have hI := hasDerivWithinAt_integral_of_ordConnected hJ h0J hh ht
    have hx_at := hx (∫ s in (0 : ℝ)..t, h s) (hmaps t ht)
    simpa only [Function.comp_def, z] using hx_at.scomp_hasDerivWithinAt t hI
  refine ⟨hz0, hzd, fun w hw0 hw ↦ ?_⟩
  exact eqOn_reparam_ode_of_ordConnected hk hJ h0J hh (hw0.trans hz0.symm) hw hzd

/-- **Time-reparametrization lemma (Lemma 1)**: if `k : E → ℝ` is `C²`,
`h : ℝ → ℝ` is continuous, and `x : ℝ → E` solves `x'(u) = ∇k(x(u))` with `x(0) = x₀`, then
`z(t) = x (∫ s in 0..t, h s)` is the unique global solution on `ℝ` to
`z'(t) = h(t) • ∇k(z(t))`, `z(0) = x₀`. -/
theorem lemma_reparametrization {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {k : E → ℝ} (hk : ContDiff ℝ 2 k) {h : ℝ → ℝ} (hh : Continuous h)
    {x₀ : E} {x : ℝ → E} (hx0 : x 0 = x₀)
    (hx : ∀ u : ℝ, HasDerivAt x (gradient k (x u)) u) :
    let z : ℝ → E := fun t ↦ x (∫ s in (0 : ℝ)..t, h s)
    z 0 = x₀ ∧ (∀ t : ℝ, HasDerivAt z (h t • gradient k (z t)) t) ∧
      ∀ w : ℝ → E, w 0 = x₀ →
        (∀ t : ℝ, HasDerivAt w (h t • gradient k (w t)) t) → ∀ t : ℝ, w t = z t := by
  obtain ⟨hz0, hzd, huniq⟩ := lemma_reparametrization_local (I := Set.univ) (J := Set.univ)
    hk ordConnected_univ (mem_univ 0) hh.continuousOn hx0
    (fun u _ ↦ hx u) (fun _ _ ↦ mem_univ _)
  refine ⟨hz0, fun t ↦ (hzd t (mem_univ t)).hasDerivAt univ_mem, fun w hw0 hw t ↦ ?_⟩
  exact huniq w hw0 (fun s _ ↦ (hw s).hasDerivWithinAt) (mem_univ t)

end ReparamLemma

/-! ### 3. Operator Ranges and Reparametrization Maps (`gradFlowRange`) -/

section RangeAndReparamMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Attainable operator range `range(k, x₀) = {k (gradFlow k hflow x₀ t) | t ∈ ℝ}`
(`contents/preliminaries.tex`). -/
noncomputable def gradFlowRange (k : E → ℝ) (hflow : HasCompleteGradFlow k) (x₀ : E) : Set ℝ :=
  Set.range (fun t : ℝ ↦ k (gradFlow k hflow x₀ t))

/-- Defining equality for `gradFlowRange`. -/
theorem gradFlowRange_def (k : E → ℝ) (hflow : HasCompleteGradFlow k) (x₀ : E) :
    gradFlowRange k hflow x₀ = Set.range (fun t : ℝ ↦ k (gradFlow k hflow x₀ t)) :=
  rfl

@[simp, grind =]
theorem mem_gradFlowRange_iff {k : E → ℝ} {hflow : HasCompleteGradFlow k} {x₀ : E} {z : ℝ} :
    z ∈ gradFlowRange k hflow x₀ ↔ ∃ t : ℝ, k (gradFlow k hflow x₀ t) = z :=
  Iff.rfl

/-- `k x₀` always belongs to `gradFlowRange k hflow x₀`. -/
theorem mem_gradFlowRange_self (k : E → ℝ) (hflow : HasCompleteGradFlow k) (x₀ : E) :
    k x₀ ∈ gradFlowRange k hflow x₀ :=
  ⟨0, by simp⟩

/-- Derivative of `t ↦ k (gradFlow k hflow x₀ t)` equals
`‖gradient k (gradFlow k hflow x₀ t)‖ ^ 2`. -/
theorem hasDerivAt_eval_gradFlow {k : E → ℝ} (hk : ContDiff ℝ 2 k) (hflow : HasCompleteGradFlow k)
    (x₀ : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ k (gradFlow k hflow x₀ s))
      (‖gradient k (gradFlow k hflow x₀ t)‖ ^ 2) t := by
  have hk_diff : DifferentiableAt ℝ k (gradFlow k hflow x₀ t) :=
    hk.differentiable (by decide) (gradFlow k hflow x₀ t)
  have hd := hk_diff.hasGradientAt.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_gradFlow k hflow x₀ t)
  simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply,
    real_inner_self_eq_norm_sq] using hd

/-- When `x₀` is a stationary point of `k`, `gradFlowRange k hflow x₀ = {k x₀}`. -/
theorem gradFlowRange_eq_singleton_of_stationary {k : E → ℝ} (hk : ContDiff ℝ 2 k)
    (hflow : HasCompleteGradFlow k) {x₀ : E} (hstat : gradient k x₀ = 0) :
    gradFlowRange k hflow x₀ = {k x₀} := by
  ext z
  simp only [mem_gradFlowRange_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨t, ht⟩ ↦ ht ▸ congrArg k (gradFlow_eq_const_of_stationary hk hflow hstat t),
    fun hz ↦ ⟨0, hz ▸ congrArg k (gradFlow_zero k hflow x₀)⟩⟩

/-- When `x₀` is non-stationary for `k`, `t ↦ k (gradFlow k hflow x₀ t)` is strictly increasing. -/
theorem strictMono_eval_gradFlow {k : E → ℝ} (hk : ContDiff ℝ 2 k) (hflow : HasCompleteGradFlow k)
    {x₀ : E} (hne : gradient k x₀ ≠ 0) :
    StrictMono (fun t : ℝ ↦ k (gradFlow k hflow x₀ t)) := by
  refine strictMono_of_deriv_pos fun t ↦ ?_
  rw [(hasDerivAt_eval_gradFlow hk hflow x₀ t).deriv]
  exact sq_pos_of_pos (norm_pos_iff.mpr (gradient_gradFlow_ne_zero hk hflow hne t))

/-- When `x₀` is non-stationary for `k`, `gradFlowRange k hflow x₀` is an open subset of `ℝ`. -/
theorem isOpen_gradFlowRange {k : E → ℝ} (hk : ContDiff ℝ 2 k) (hflow : HasCompleteGradFlow k)
    {x₀ : E} (hne : gradient k x₀ ≠ 0) : IsOpen (gradFlowRange k hflow x₀) := by
  rw [Metric.isOpen_iff]
  rintro z ⟨t, rfl⟩
  let A : ℝ → ℝ := fun s ↦ k (gradFlow k hflow x₀ s)
  have hA_mono : StrictMono A := strictMono_eval_gradFlow hk hflow hne
  have hA_cont : Continuous A := hk.continuous.comp (continuous_gradFlow k hflow x₀)
  have hlt1 : A (t - 1) < A t := hA_mono (by linarith)
  have hlt2 : A t < A (t + 1) := hA_mono (by linarith)
  refine ⟨min (A t - A (t - 1)) (A (t + 1) - A t), lt_min (sub_pos.mpr hlt1) (sub_pos.mpr hlt2),
    fun y hy ↦ ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
  have hy_icc : y ∈ Set.Icc (A (t - 1)) (A (t + 1)) :=
    ⟨by linarith [hy.1, min_le_left (A t - A (t - 1)) (A (t + 1) - A t)],
      by linarith [hy.2, min_le_right (A t - A (t - 1)) (A (t + 1) - A t)]⟩
  obtain ⟨s, -, rfl⟩ := intermediate_value_Icc (by linarith : t - 1 ≤ t + 1)
    hA_cont.continuousOn hy_icc
  exact ⟨s, rfl⟩

/-- `gradFlowRange k hflow x₀` is always order-connected (`Set.OrdConnected`). -/
theorem ordConnected_gradFlowRange {k : E → ℝ} (hk : ContDiff ℝ 2 k)
    (hflow : HasCompleteGradFlow k) (x₀ : E) : (gradFlowRange k hflow x₀).OrdConnected := by
  have hcont : Continuous (fun t : ℝ ↦ k (gradFlow k hflow x₀ t)) :=
    hk.continuous.comp (continuous_gradFlow k hflow x₀)
  rw [gradFlowRange_def, ← Set.image_univ]
  exact (isPreconnected_univ.image _ hcont.continuousOn).ordConnected

/-- `gradFlowRange k hflow x₀` is always convex in `ℝ`. -/
theorem convex_gradFlowRange {k : E → ℝ} (hk : ContDiff ℝ 2 k)
    (hflow : HasCompleteGradFlow k) (x₀ : E) : Convex ℝ (gradFlowRange k hflow x₀) :=
  (ordConnected_gradFlowRange hk hflow x₀).convex

private lemma open_mem_lt_sSup {S : Set ℝ} (hopen : IsOpen S) (ha : BddAbove S) {z : ℝ}
    (hz : z ∈ S) : z < sSup S := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen z hz
  rw [Real.ball_eq_Ioo] at hball
  have hmem : z + ε / 2 ∈ S := hball ⟨by linarith, by linarith⟩
  exact lt_of_lt_of_le (by linarith) (le_csSup ha hmem)

private lemma open_sInf_lt_mem {S : Set ℝ} (hopen : IsOpen S) (hb : BddBelow S) {z : ℝ}
    (hz : z ∈ S) : sInf S < z := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen z hz
  rw [Real.ball_eq_Ioo] at hball
  have hmem : z - ε / 2 ∈ S := hball ⟨by linarith, by linarith⟩
  exact lt_of_le_of_lt (csInf_le hb hmem) (by linarith)

/-- When `x₀` is non-stationary and `gradFlowRange` is bounded above and below, it equals the open
interval `(sInf (gradFlowRange ...), sSup (gradFlowRange ...))`. -/
theorem gradFlowRange_eq_Ioo_of_bdd {k : E → ℝ} (hk : ContDiff ℝ 2 k)
    (hflow : HasCompleteGradFlow k) {x₀ : E} (hne : gradient k x₀ ≠ 0)
    (hb : BddBelow (gradFlowRange k hflow x₀)) (ha : BddAbove (gradFlowRange k hflow x₀)) :
    gradFlowRange k hflow x₀ =
      Set.Ioo (sInf (gradFlowRange k hflow x₀)) (sSup (gradFlowRange k hflow x₀)) := by
  have hopen := isOpen_gradFlowRange hk hflow hne
  have hord := ordConnected_gradFlowRange hk hflow x₀
  have hne_set : (gradFlowRange k hflow x₀).Nonempty := ⟨k x₀, mem_gradFlowRange_self k hflow x₀⟩
  ext z
  refine ⟨fun hz ↦ ⟨open_sInf_lt_mem hopen hb hz, open_mem_lt_sSup hopen ha hz⟩,
    fun ⟨hz1, hz2⟩ ↦ ?_⟩
  obtain ⟨x, hx, hxz⟩ := exists_lt_of_csInf_lt hne_set hz1
  obtain ⟨y, hy, hzy⟩ := exists_lt_of_lt_csSup hne_set hz2
  exact hord.out hx hy ⟨hxz.le, hzy.le⟩

/-- When `x₀` is non-stationary and `gradFlowRange` is bounded below only, it equals
`(sInf ..., ∞)`. -/
theorem gradFlowRange_eq_Ioi_of_bddBelow {k : E → ℝ} (hk : ContDiff ℝ 2 k)
    (hflow : HasCompleteGradFlow k) {x₀ : E} (hne : gradient k x₀ ≠ 0)
    (hb : BddBelow (gradFlowRange k hflow x₀)) (ha : ¬ BddAbove (gradFlowRange k hflow x₀)) :
    gradFlowRange k hflow x₀ = Set.Ioi (sInf (gradFlowRange k hflow x₀)) := by
  have hopen := isOpen_gradFlowRange hk hflow hne
  have hord := ordConnected_gradFlowRange hk hflow x₀
  have hne_set : (gradFlowRange k hflow x₀).Nonempty := ⟨k x₀, mem_gradFlowRange_self k hflow x₀⟩
  ext z
  refine ⟨fun hz ↦ open_sInf_lt_mem hopen hb hz, fun hz1 ↦ ?_⟩
  obtain ⟨x, hx, hxz⟩ := exists_lt_of_csInf_lt hne_set hz1
  obtain ⟨y, hy, hzy⟩ := not_bddAbove_iff.mp ha z
  exact hord.out hx hy ⟨hxz.le, hzy.le⟩

/-- When `x₀` is non-stationary and `gradFlowRange` is bounded above only, it equals
`(-∞, sSup ...)`. -/
theorem gradFlowRange_eq_Iio_of_bddAbove {k : E → ℝ} (hk : ContDiff ℝ 2 k)
    (hflow : HasCompleteGradFlow k) {x₀ : E} (hne : gradient k x₀ ≠ 0)
    (hb : ¬ BddBelow (gradFlowRange k hflow x₀)) (ha : BddAbove (gradFlowRange k hflow x₀)) :
    gradFlowRange k hflow x₀ = Set.Iio (sSup (gradFlowRange k hflow x₀)) := by
  have hopen := isOpen_gradFlowRange hk hflow hne
  have hord := ordConnected_gradFlowRange hk hflow x₀
  have hne_set : (gradFlowRange k hflow x₀).Nonempty := ⟨k x₀, mem_gradFlowRange_self k hflow x₀⟩
  ext z
  refine ⟨fun hz ↦ open_mem_lt_sSup hopen ha hz, fun hz2 ↦ ?_⟩
  obtain ⟨x, hx, hxz⟩ := not_bddBelow_iff.mp hb z
  obtain ⟨y, hy, hzy⟩ := exists_lt_of_lt_csSup hne_set hz2
  exact hord.out hx hy ⟨hxz.le, hzy.le⟩

/-- When `x₀` is non-stationary and `gradFlowRange` is unbounded both ways, it equals `Set.univ`. -/
theorem gradFlowRange_eq_univ_of_not_bdd {k : E → ℝ} (hk : ContDiff ℝ 2 k)
    (hflow : HasCompleteGradFlow k) {x₀ : E}
    (hb : ¬ BddBelow (gradFlowRange k hflow x₀)) (ha : ¬ BddAbove (gradFlowRange k hflow x₀)) :
    gradFlowRange k hflow x₀ = Set.univ := by
  have hord := ordConnected_gradFlowRange hk hflow x₀
  ext z
  refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
  obtain ⟨x, hx, hxz⟩ := not_bddBelow_iff.mp hb z
  obtain ⟨y, hy, hzy⟩ := not_bddAbove_iff.mp ha z
  exact hord.out hx hy ⟨hxz.le, hzy.le⟩

/-- Inverse flow-time map `A⁻¹(z)` sending `z ∈ gradFlowRange k hflow x₀` to the unique time `t`
with `k (gradFlow k hflow x₀ t) = z` (and `0` outside the range). -/
noncomputable def gradFlowTime (k : E → ℝ) (hflow : HasCompleteGradFlow k) (x₀ : E)
    (z : ℝ) : ℝ := by
  classical
  exact if hz : z ∈ gradFlowRange k hflow x₀ then hz.choose else 0

/-- Defining equality for `gradFlowTime`. -/
theorem gradFlowTime_def (k : E → ℝ) (hflow : HasCompleteGradFlow k) (x₀ : E) (z : ℝ) :
    gradFlowTime k hflow x₀ z =
      let _ := Classical.propDecidable (z ∈ gradFlowRange k hflow x₀)
      if hz : z ∈ gradFlowRange k hflow x₀ then hz.choose else 0 := by
  classical
  rfl

/-- On `gradFlowRange k hflow x₀`, `k (gradFlow k hflow x₀ (gradFlowTime k hflow x₀ z)) = z`. -/
theorem eval_gradFlowTime (k : E → ℝ) (hflow : HasCompleteGradFlow k) (x₀ : E) {z : ℝ}
    (hz : z ∈ gradFlowRange k hflow x₀) :
    k (gradFlow k hflow x₀ (gradFlowTime k hflow x₀ z)) = z := by
  classical
  simp only [gradFlowTime, hz, ↓reduceDIte]
  exact hz.choose_spec

/-- When `x₀` is non-stationary, `gradFlowTime k hflow x₀ (k (gradFlow k hflow x₀ t)) = t`. -/
theorem gradFlowTime_apply_eval {k : E → ℝ} (hk : ContDiff ℝ 2 k) (hflow : HasCompleteGradFlow k)
    {x₀ : E} (hne : gradient k x₀ ≠ 0) (t : ℝ) :
    gradFlowTime k hflow x₀ (k (gradFlow k hflow x₀ t)) = t :=
  (strictMono_eval_gradFlow hk hflow hne).injective
    (eval_gradFlowTime k hflow x₀ ⟨t, rfl⟩)

/-- When `x₀` is non-stationary, `gradFlowTime k hflow x₀` is continuous on `gradFlowRange`. -/
theorem continuousOn_gradFlowTime {k : E → ℝ} (hk : ContDiff ℝ 2 k)
    (hflow : HasCompleteGradFlow k) {x₀ : E} (hne : gradient k x₀ ≠ 0) :
    ContinuousOn (gradFlowTime k hflow x₀) (gradFlowRange k hflow x₀) := by
  rw [Metric.continuousOn_iff]
  intro z hz ε hε
  let t : ℝ := gradFlowTime k hflow x₀ z
  let A : ℝ → ℝ := fun s ↦ k (gradFlow k hflow x₀ s)
  have hA_mono : StrictMono A := strictMono_eval_gradFlow hk hflow hne
  have hAt : A t = z := eval_gradFlowTime k hflow x₀ hz
  refine ⟨min (A t - A (t - ε)) (A (t + ε) - A t),
    lt_min (sub_pos.mpr (hA_mono (by linarith))) (sub_pos.mpr (hA_mono (by linarith))),
    fun y hy hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist ⊢
  have h1 : A (t - ε) < A (gradFlowTime k hflow x₀ y) := by
    dsimp only [A]
    rw [eval_gradFlowTime k hflow x₀ hy]
    linarith [hdist.1, min_le_left (A t - A (t - ε)) (A (t + ε) - A t)]
  have h2 : A (gradFlowTime k hflow x₀ y) < A (t + ε) := by
    dsimp only [A]
    rw [eval_gradFlowTime k hflow x₀ hy]
    linarith [hdist.2, min_le_right (A t - A (t - ε)) (A (t + ε) - A t)]
  have hlt1 := hA_mono.lt_iff_lt.mp h1
  have hlt2 := hA_mono.lt_iff_lt.mp h2
  exact ⟨by linarith, by linarith⟩

/-- When `x₀` is non-stationary, `gradFlowTime` is strictly increasing on `gradFlowRange`. -/
theorem strictMonoOn_gradFlowTime {k : E → ℝ} (hk : ContDiff ℝ 2 k)
    (hflow : HasCompleteGradFlow k) {x₀ : E} (hne : gradient k x₀ ≠ 0) :
    StrictMonoOn (gradFlowTime k hflow x₀) (gradFlowRange k hflow x₀) := by
  intro a ha b hb hab
  by_contra hle
  have hmono := (strictMono_eval_gradFlow hk hflow hne).monotone (not_lt.mp hle)
  rw [eval_gradFlowTime k hflow x₀ ha, eval_gradFlowTime k hflow x₀ hb] at hmono
  exact not_le_of_gt hab hmono

/-- Reparametrization map `X_{x₀}(z) = gradFlow k hflow x₀ (gradFlowTime k hflow x₀ z)`
(Theorem 1). -/
noncomputable def reparamMap (k : E → ℝ) (hflow : HasCompleteGradFlow k) (x₀ : E)
    (z : ℝ) : E :=
  gradFlow k hflow x₀ (gradFlowTime k hflow x₀ z)

/-- Defining equality for `reparamMap`. -/
theorem reparamMap_def (k : E → ℝ) (hflow : HasCompleteGradFlow k) (x₀ : E) (z : ℝ) :
    reparamMap k hflow x₀ z = gradFlow k hflow x₀ (gradFlowTime k hflow x₀ z) :=
  rfl

/-- At a stationary point `x₀`, `reparamMap k hflow x₀` is identically `x₀`. -/
theorem reparamMap_eq_self_of_stationary {k : E → ℝ} (hk : ContDiff ℝ 2 k)
    (hflow : HasCompleteGradFlow k) {x₀ : E} (hstat : gradient k x₀ = 0) (z : ℝ) :
    reparamMap k hflow x₀ z = x₀ :=
  gradFlow_eq_const_of_stationary hk hflow hstat _

/-- On the gradient flow trajectory,
`reparamMap k hflow x₀ (k (gradFlow k hflow x₀ t)) = gradFlow k hflow x₀ t`. -/
theorem reparamMap_apply_eval {k : E → ℝ} (hk : ContDiff ℝ 2 k) (hflow : HasCompleteGradFlow k)
    (x₀ : E) (t : ℝ) :
    reparamMap k hflow x₀ (k (gradFlow k hflow x₀ t)) = gradFlow k hflow x₀ t := by
  by_cases hstat : gradient k x₀ = 0
  · rw [reparamMap_eq_self_of_stationary hk hflow hstat,
      gradFlow_eq_const_of_stationary hk hflow hstat]
  · rw [reparamMap_def, gradFlowTime_apply_eval hk hflow hstat t]

/-- On `gradFlowRange k hflow x₀`, `k (reparamMap k hflow x₀ z) = z`. -/
theorem eval_reparamMap (k : E → ℝ) (hflow : HasCompleteGradFlow k) (x₀ : E) {z : ℝ}
    (hz : z ∈ gradFlowRange k hflow x₀) :
    k (reparamMap k hflow x₀ z) = z :=
  eval_gradFlowTime k hflow x₀ hz

/-- Non-stationarity of `x₀` implies `gradient k (reparamMap k hflow x₀ z) ≠ 0` everywhere. -/
theorem gradient_reparamMap_ne_zero {k : E → ℝ} (hk : ContDiff ℝ 2 k)
    (hflow : HasCompleteGradFlow k) {x₀ : E} (hne : gradient k x₀ ≠ 0) (z : ℝ) :
    gradient k (reparamMap k hflow x₀ z) ≠ 0 :=
  gradient_gradFlow_ne_zero hk hflow hne _

/-- Derivative of `gradFlowTime` on `gradFlowRange`:
`(gradFlowTime)'(z) = (‖gradient k (reparamMap k hflow x₀ z)‖ ^ 2)⁻¹`. -/
theorem hasDerivAt_gradFlowTime {k : E → ℝ} (hk : ContDiff ℝ 2 k)
    (hflow : HasCompleteGradFlow k) {x₀ : E} (hne : gradient k x₀ ≠ 0) {z : ℝ}
    (hz : z ∈ gradFlowRange k hflow x₀) :
    HasDerivAt (gradFlowTime k hflow x₀)
      (‖gradient k (reparamMap k hflow x₀ z)‖ ^ 2)⁻¹ z := by
  have hopen := isOpen_gradFlowRange hk hflow hne
  have hcont : ContinuousAt (gradFlowTime k hflow x₀) z :=
    (continuousOn_gradFlowTime hk hflow hne).continuousAt (hopen.mem_nhds hz)
  have hderiv : HasDerivAt (fun t ↦ k (gradFlow k hflow x₀ t))
      (‖gradient k (reparamMap k hflow x₀ z)‖ ^ 2) (gradFlowTime k hflow x₀ z) :=
    hasDerivAt_eval_gradFlow hk hflow x₀ (gradFlowTime k hflow x₀ z)
  have hne_deriv : ‖gradient k (reparamMap k hflow x₀ z)‖ ^ 2 ≠ 0 :=
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (gradient_reparamMap_ne_zero hk hflow hne z))
  have hinv : ∀ᶠ y in 𝓝 z, k (gradFlow k hflow x₀ (gradFlowTime k hflow x₀ y)) = y :=
    Filter.mem_of_superset (hopen.mem_nhds hz) fun y hy ↦ eval_gradFlowTime k hflow x₀ hy
  exact hderiv.of_local_left_inverse hcont hne_deriv hinv

/-- `gradFlowTime k hflow x₀` is `C¹` on `gradFlowRange k hflow x₀` when `x₀` is non-stationary. -/
theorem contDiffOn_gradFlowTime {k : E → ℝ} (hk : ContDiff ℝ 2 k)
    (hflow : HasCompleteGradFlow k) {x₀ : E} (hne : gradient k x₀ ≠ 0) :
    ContDiffOn ℝ 1 (gradFlowTime k hflow x₀) (gradFlowRange k hflow x₀) := by
  have hopen := isOpen_gradFlowRange hk hflow hne
  rw [contDiffOn_one_iff_derivWithin hopen.uniqueDiffOn]
  have hdiff : DifferentiableOn ℝ (gradFlowTime k hflow x₀) (gradFlowRange k hflow x₀) :=
    fun z hz ↦ (hasDerivAt_gradFlowTime hk hflow hne hz).differentiableAt.differentiableWithinAt
  have hcont_reparam : ContinuousOn (reparamMap k hflow x₀) (gradFlowRange k hflow x₀) :=
    (continuous_gradFlow k hflow x₀).comp_continuousOn (continuousOn_gradFlowTime hk hflow hne)
  have hcont_den : ContinuousOn
      (fun z ↦ (‖gradient k (reparamMap k hflow x₀ z)‖ ^ 2)⁻¹) (gradFlowRange k hflow x₀) := by
    refine ContinuousOn.inv₀ ?_ fun z _ ↦
      pow_ne_zero 2 (norm_ne_zero_iff.mpr (gradient_reparamMap_ne_zero hk hflow hne z))
    exact (((hk.continuous_gradient (by decide)).comp_continuousOn hcont_reparam).norm).pow 2
  refine ⟨hdiff, hcont_den.congr fun z hz ↦ ?_⟩
  rw [derivWithin_of_isOpen hopen hz, (hasDerivAt_gradFlowTime hk hflow hne hz).deriv]

/-- Derivative of `reparamMap` on `gradFlowRange` when `x₀` is non-stationary. -/
theorem hasDerivAt_reparamMap {k : E → ℝ} (hk : ContDiff ℝ 2 k)
    (hflow : HasCompleteGradFlow k) {x₀ : E} (hne : gradient k x₀ ≠ 0) {z : ℝ}
    (hz : z ∈ gradFlowRange k hflow x₀) :
    HasDerivAt (reparamMap k hflow x₀)
      ((‖gradient k (reparamMap k hflow x₀ z)‖ ^ 2)⁻¹ •
        gradient k (reparamMap k hflow x₀ z)) z := by
  have hg := hasDerivAt_gradFlow k hflow x₀ (gradFlowTime k hflow x₀ z)
  have ht := hasDerivAt_gradFlowTime hk hflow hne hz
  exact hg.scomp z ht

/-- `reparamMap k hflow x₀` is always continuous on `gradFlowRange k hflow x₀`. -/
theorem continuousOn_reparamMap {k : E → ℝ} (hk : ContDiff ℝ 2 k)
    (hflow : HasCompleteGradFlow k) (x₀ : E) :
    ContinuousOn (reparamMap k hflow x₀) (gradFlowRange k hflow x₀) := by
  by_cases hstat : gradient k x₀ = 0
  · exact continuousOn_const.congr fun z _ ↦ reparamMap_eq_self_of_stationary hk hflow hstat z
  · exact (continuous_gradFlow k hflow x₀).comp_continuousOn
      (continuousOn_gradFlowTime hk hflow hstat)

/-- `reparamMap k hflow x₀` is always `C¹` on `gradFlowRange k hflow x₀`. -/
theorem contDiffOn_reparamMap {k : E → ℝ} (hk : ContDiff ℝ 2 k)
    (hflow : HasCompleteGradFlow k) (x₀ : E) :
    ContDiffOn ℝ 1 (reparamMap k hflow x₀) (gradFlowRange k hflow x₀) := by
  by_cases hstat : gradient k x₀ = 0
  · exact contDiffOn_const.congr fun z _ ↦ reparamMap_eq_self_of_stationary hk hflow hstat z
  · exact (contDiff_gradFlow hk hflow x₀).comp_contDiffOn (contDiffOn_gradFlowTime hk hflow hstat)

end RangeAndReparamMap

end Papers.arxiv_2101_05248
