module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vyacheslav Kungurtsev and Vladimir Shikhman, "Regularized quasi-monotone method for stochastic
optimization", arXiv:2107.03779 (v1), https://arxiv.org/abs/2107.03779. Original paper copyright
(c) 2021 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Probability.Independence.StoppingRenewal
public import Papers.arxiv_2107_03779.Stochastic

/-!
# Filtered Finite-Sample I.I.D. Realization of the Regularized Quasi-Monotone Method

This module constructs canonical filtered `Papers.arxiv_2107_03779.StochasticRun` realizations of
the
Regularized Quasi-Monotone (RQM) recursion from an independent identically distributed sample
stream `ProbabilityTheory.IsIIDSample ξ μΞ ℙ` over the step-history filtration
`Papers.arxiv_2107_03779.sampleFiltration ξ hξ.measurable` ($\mathcal{F}_k = \sigma(\xi_0, \dots,
\xi_k)$).

For any real Hilbert space `E` and finite discrete sample space `(Ξ, μΞ)` with an unbiased
stochastic subgradient oracle `∀ x ∈ P.D, ∫ z, P.w x z ∂μΞ = P.fBarSubgrad x`, the pathwise
recursion `mkTrajectory` forms a valid `StochasticRun` (`mkStochasticRunOfFiniteIID`) whose
Lyapunov process `V xStar` is strongly adapted and whose predictable compensator process
`condV xStar` is a `Supermartingale`. Moreover, any domain-level uniform second-moment bound
`∀ x ∈ P.D, ∫ z, (P.q (P.w x z)) ^ 2 ∂μΞ ≤ G ^ 2` transfers automatically to the trajectory
iterates (`sampleFiltration_q_w_sq_integral_le`).

## Main declarations

* `Papers.arxiv_2107_03779.sampleFiltration`,
  `Papers.arxiv_2107_03779.sampleFiltration_eq_comap_prefix`:
  natural filtration $\mathcal{F}_k = \sigma(\xi_0, \dots, \xi_k)$ via
  `ProbabilityTheory.strictPrefixFiltration`.
* `Papers.arxiv_2107_03779.mkStochasticRunOfFiniteIID`,
  `Papers.arxiv_2107_03779.stronglyAdapted_V_mkStochasticRunOfFiniteIID`,
  `Papers.arxiv_2107_03779.supermartingale_condV_mkStochasticRunOfFiniteIID`,
  `Papers.arxiv_2107_03779.sampleFiltration_q_w_sq_integral_le`:
  canonical `StochasticRun`, supermartingale property, and second-moment transfer for finite
  discrete sample spaces.

## Source correspondence

Corresponds to `rqm1.tex` (arXiv:2107.03779v1, Sections 2–3):
* Algorithm (RQM) Steps 0–4 over i.i.d. samples $\xi_k \sim \Xi$ and natural filtration
  $\{\mathcal{F}_k\}$: `sampleFiltration`, `sampleFiltration_eq_comap_prefix`,
  `sampleFiltration_xPlus_stronglyMeasurable`, `sampleFiltration_w_condExp_succ_ae_eq`,
  `sampleFiltration_w_zero_integral_eq`, `sampleFiltration_traj_step_integrable`,
  `mkStochasticRunOfFiniteIID`, `stronglyAdapted_V_mkStochasticRunOfFiniteIID`,
  `supermartingale_condV_mkStochasticRunOfFiniteIID`.
* Domain-to-trajectory second-moment transfer for `\label{eq:lip-sg}`:
  `sampleFiltration_q_w_sq_integral_le`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped BigOperators InnerProductSpace ENNReal

namespace Papers.arxiv_2107_03779

/-! ### 1. Natural sample filtration and trajectory prefix congruence -/

section SampleFiltration

/-- Filtration generated at step `k` by the first `k + 1` samples `(ξ 0, ..., ξ k)` via
`ProbabilityTheory.strictPrefixFiltration ξ hξ (k + 1)`. -/
def sampleFiltration {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    (ξ : ℕ → Ω → Ξ) (hξ : ∀ n, Measurable (ξ n)) : Filtration ℕ mΩ where
  seq k := ProbabilityTheory.strictPrefixFiltration ξ hξ (k + 1)
  mono' _ _ hjk :=
    (ProbabilityTheory.strictPrefixFiltration ξ hξ).mono (Nat.add_le_add_right hjk 1)
  le' k := (ProbabilityTheory.strictPrefixFiltration ξ hξ).le (k + 1)

/-- Definitional unfolding of `Papers.arxiv_2107_03779.sampleFiltration`. -/
theorem sampleFiltration_def {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    (ξ : ℕ → Ω → Ξ) (hξ : ∀ n, Measurable (ξ n)) :
    sampleFiltration ξ hξ =
      { seq := fun k ↦ ProbabilityTheory.strictPrefixFiltration ξ hξ (k + 1)
        mono' := fun _ _ hjk ↦
          (ProbabilityTheory.strictPrefixFiltration ξ hξ).mono (Nat.add_le_add_right hjk 1)
        le' := fun k ↦ (ProbabilityTheory.strictPrefixFiltration ξ hξ).le (k + 1) } := rfl

@[simp, grind =]
theorem sampleFiltration_apply {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace Ξ]
    (ξ : ℕ → Ω → Ξ) (hξ : ∀ n, Measurable (ξ n)) (k : ℕ) :
    sampleFiltration ξ hξ k = ProbabilityTheory.strictPrefixFiltration ξ hξ (k + 1) := rfl

/-- At step `k`, `sampleFiltration ξ hξ k` coincides with the pullback σ-algebra of the prefix map
`ω ↦ (i : Fin (k + 1) ↦ ξ i ω)`. -/
theorem sampleFiltration_eq_comap_prefix {Ω Ξ : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace Ξ] (ξ : ℕ → Ω → Ξ) (hξ : ∀ n, Measurable (ξ n)) (k : ℕ) :
    sampleFiltration ξ hξ k =
      MeasurableSpace.comap (fun ω (i : Fin (k + 1)) ↦ ξ i ω) MeasurableSpace.pi :=
  ProbabilityTheory.strictPrefixFiltration_eq_comap_prefix ξ hξ (k + 1)

end SampleFiltration

/-! ### 2. Canonical filtered `StochasticRun` on finite discrete sample spaces -/

section FiniteIIDRun

private lemma mkTrajectory_prefix_congr {E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {D : Set E} {g Ψ : E → ℝ} {a γ : ℕ → ℝ} (w : E → Ξ → E)
    (hex : ∀ k s, ∃ y ∈ D, IsMinOn (proxObjective g Ψ (cumWeight a k) (γ k) s) D y) :
    ∀ k : ℕ,
      (∀ {ζ₁ ζ₂ : ℕ → Ξ}, (∀ j < k, ζ₁ j = ζ₂ j) →
        (mkTrajectory w ζ₁ hex).x k = (mkTrajectory w ζ₂ hex).x k) ∧
      (∀ {ζ₁ ζ₂ : ℕ → Ξ}, (∀ j < k + 1, ζ₁ j = ζ₂ j) →
        (mkTrajectory w ζ₁ hex).s k = (mkTrajectory w ζ₂ hex).s k ∧
          (mkTrajectory w ζ₁ hex).xPlus k = (mkTrajectory w ζ₂ hex).xPlus k)
  | 0 =>
    ⟨fun _ ↦ by simp only [mkTrajectory_x_zero], fun {ζ₁ ζ₂} h ↦ by
      have h0 : ζ₁ 0 = ζ₂ 0 := h 0 Nat.zero_lt_one
      have hs0 : (mkTrajectory w ζ₁ hex).s 0 = (mkTrajectory w ζ₂ hex).s 0 := by
        simp only [mkTrajectory_s_zero, mkTrajectory_x_zero, h0]
      exact ⟨hs0, by simp only [mkTrajectory_xPlus, hs0]⟩⟩
  | k + 1 => by
    obtain ⟨ihx, ihs⟩ := mkTrajectory_prefix_congr w hex k
    have hx_succ : ∀ {ζ₁ ζ₂ : ℕ → Ξ}, (∀ j < k + 1, ζ₁ j = ζ₂ j) →
        (mkTrajectory w ζ₁ hex).x (k + 1) = (mkTrajectory w ζ₂ hex).x (k + 1) := fun h ↦ by
      simp only [mkTrajectory_x_succ, ihx fun j hj ↦ h j (Nat.lt_succ_of_lt hj), (ihs h).2]
    refine ⟨hx_succ, fun {ζ₁ ζ₂} h ↦ ?_⟩
    have hk1 := fun j hj ↦ h j (Nat.lt_succ_of_lt hj)
    have hs : (mkTrajectory w ζ₁ hex).s (k + 1) = (mkTrajectory w ζ₂ hex).s (k + 1) := by
      simp only [mkTrajectory_s_succ, (ihs hk1).1, hx_succ hk1,
        h (k + 1) (Nat.lt_succ_self (k + 1))]
    exact ⟨hs, by simp only [mkTrajectory_xPlus, hs]⟩

private lemma indicator_sum_eq_of_fintype {Ω α β : Type*} [Fintype α] [AddCommMonoid β]
    (φ : Ω → α) (H : α → β) (ω : Ω) :
    ∑ a : α, (φ ⁻¹' {a}).indicator (fun _ ↦ H a) ω = H (φ ω) := by
  rw [Finset.sum_eq_single (φ ω)]
  · exact indicator_of_mem rfl _
  · intro a _ hne
    exact indicator_of_notMem (fun h : φ ω = a ↦ hne h.symm) _
  · intro hmem
    exact (hmem (Finset.mem_univ (φ ω))).elim

private lemma stronglyMeasurable_comp_of_finite {Ω α β : Type*} {m : MeasurableSpace Ω}
    [MeasurableSpace α] [Finite α] [MeasurableSingletonClass α] [NormedAddCommGroup β]
    {φ : Ω → α} (hφ : Measurable[m] φ) (H : α → β) :
    StronglyMeasurable[m] (fun ω ↦ H (φ ω)) := by
  let _ : Fintype α := Fintype.ofFinite α
  have heq : (fun ω ↦ H (φ ω)) = fun ω ↦ ∑ a : α, (φ ⁻¹' {a}).indicator (fun _ ↦ H a) ω :=
    funext fun ω ↦ (indicator_sum_eq_of_fintype φ H ω).symm
  rw [heq]
  exact Finset.stronglyMeasurable_fun_sum Finset.univ fun a _ ↦
    stronglyMeasurable_const.indicator (hφ (measurableSet_singleton a))

private lemma integrable_comp_of_finite {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Finite α] [MeasurableSingletonClass α] [NormedAddCommGroup β]
    {ℙ : Measure Ω} [IsFiniteMeasure ℙ] {φ : Ω → α} (hφ : Measurable φ) (H : α → β) :
    Integrable (fun ω ↦ H (φ ω)) ℙ := by
  let _ : Fintype α := Fintype.ofFinite α
  have heq : (fun ω ↦ H (φ ω)) = fun ω ↦ ∑ a : α, (φ ⁻¹' {a}).indicator (fun _ ↦ H a) ω :=
    funext fun ω ↦ (indicator_sum_eq_of_fintype φ H ω).symm
  rw [heq]
  exact integrable_finsetSum Finset.univ fun a _ ↦
    (integrable_const (H a)).indicator (hφ (measurableSet_singleton a))

private lemma integral_comp_of_fintype {Ω α E : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure Ω) [IsFiniteMeasure μ] {φ : Ω → α} (hφ : Measurable φ) (H : α → E) :
    ∫ ω, H (φ ω) ∂μ = ∑ a : α, μ.real (φ ⁻¹' {a}) • H a := by
  have heq : (fun ω ↦ H (φ ω)) = fun ω ↦ ∑ a : α, (φ ⁻¹' {a}).indicator (fun _ ↦ H a) ω :=
    funext fun ω ↦ (indicator_sum_eq_of_fintype φ H ω).symm
  rw [heq, integral_finsetSum Finset.univ fun a _ ↦
    (integrable_const (H a)).indicator (hφ (measurableSet_singleton a))]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [integral_indicator (hφ (measurableSet_singleton a)), setIntegral_const]

private lemma condExp_indep_finite_ae_eq {Ω α Ξ E : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace α] [Finite α] [MeasurableSingletonClass α]
    [MeasurableSpace Ξ] [Finite Ξ] [MeasurableSingletonClass Ξ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℙ : Measure Ω} {μΞ : Measure Ξ} [IsProbabilityMeasure ℙ] [IsProbabilityMeasure μΞ]
    {φ : Ω → α} (hφ : Measurable φ) {Y : Ω → Ξ} (hY : Measurable Y)
    (hmap : ℙ.map Y = μΞ) (hind : ProbabilityTheory.IndepFun φ Y ℙ) (G : α → Ξ → E) :
    ℙ[fun ω ↦ G (φ ω) (Y ω) | MeasurableSpace.comap φ inferInstance] =ᵐ[ℙ]
      fun ω ↦ ∫ z, G (φ ω) z ∂μΞ := by
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype Ξ := Fintype.ofFinite Ξ
  have hm : MeasurableSpace.comap φ inferInstance ≤ mΩ := hφ.comap_le
  have : IsFiniteMeasure (ℙ.trim hm) := isFiniteMeasure_trim hm
  have hφ_m : Measurable[MeasurableSpace.comap φ inferInstance] φ := comap_measurable φ
  have hf_int : Integrable (fun ω ↦ G (φ ω) (Y ω)) ℙ :=
    integrable_comp_of_finite (hφ.prodMk hY) (fun p : α × Ξ ↦ G p.1 p.2)
  have hg_int : Integrable (fun ω ↦ ∫ z, G (φ ω) z ∂μΞ) ℙ :=
    integrable_comp_of_finite hφ (fun a ↦ ∫ z, G a z ∂μΞ)
  have hg_sm : StronglyMeasurable[MeasurableSpace.comap φ inferInstance]
      (fun ω ↦ ∫ z, G (φ ω) z ∂μΞ) :=
    stronglyMeasurable_comp_of_finite hφ_m (fun a ↦ ∫ z, G a z ∂μΞ)
  refine (ae_eq_condExp_of_forall_setIntegral_eq hm hf_int
    (fun _ _ _ ↦ hg_int.integrableOn) (fun s hs _ ↦ ?_) hg_sm.aestronglyMeasurable).symm
  rcases hs with ⟨A, hA, rfl⟩
  rw [integral_comp_of_fintype (ℙ.restrict (φ ⁻¹' A)) hφ (fun a ↦ ∫ z, G a z ∂μΞ),
    show (fun ω ↦ G (φ ω) (Y ω)) = (fun ω ↦ (fun p : α × Ξ ↦ G p.1 p.2) (φ ω, Y ω)) from rfl,
    integral_comp_of_fintype (ℙ.restrict (φ ⁻¹' A)) (hφ.prodMk hY) (fun p : α × Ξ ↦ G p.1 p.2),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hμΞ_sum : ∫ z, G a z ∂μΞ = ∑ z : Ξ, μΞ.real {z} • G a z :=
    integral_comp_of_fintype μΞ measurable_id (G a)
  rw [hμΞ_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hpre : (fun ω ↦ (φ ω, Y ω)) ⁻¹' {(a, z)} = φ ⁻¹' {a} ∩ Y ⁻¹' {z} := by
    ext ω; simp [Prod.ext_iff]
  have hmeas_inter : (ℙ.restrict (φ ⁻¹' A)) ((fun ω ↦ (φ ω, Y ω)) ⁻¹' {(a, z)}) =
      (ℙ.restrict (φ ⁻¹' A)) (φ ⁻¹' {a}) * μΞ {z} := by
    rw [hpre, Measure.restrict_apply
      ((hφ (measurableSet_singleton a)).inter (hY (measurableSet_singleton z))),
      Measure.restrict_apply (hφ (measurableSet_singleton a)),
      show (φ ⁻¹' {a} ∩ Y ⁻¹' {z}) ∩ φ ⁻¹' A = φ ⁻¹' ({a} ∩ A) ∩ Y ⁻¹' {z} by
        ext ω; simp; tauto,
      show φ ⁻¹' {a} ∩ φ ⁻¹' A = φ ⁻¹' ({a} ∩ A) from rfl,
      ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp hind ({a} ∩ A) {z}
        ((measurableSet_singleton a).inter hA) (measurableSet_singleton z),
      ← hmap, Measure.map_apply hY (measurableSet_singleton z)]
  simp only [smul_smul, measureReal_def, hmeas_inter, ENNReal.toReal_mul]

private lemma mkTrajectory_eq_extPref {E Ξ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {D : Set E} {g Ψ : E → ℝ} {a γ : ℕ → ℝ} (w : E → Ξ → E)
    (hex : ∀ k s, ∃ y ∈ D, IsMinOn (proxObjective g Ψ (cumWeight a k) (γ k) s) D y)
    (ζ : ℕ → Ξ) (z₀ : Ξ) (m k : ℕ) (hkm : k < m) :
    (mkTrajectory w ζ hex).x k =
      (mkTrajectory w (fun n ↦ if hn : n < m then ζ (⟨n, hn⟩ : Fin m).1 else z₀) hex).x k ∧
      (mkTrajectory w ζ hex).s k =
        (mkTrajectory w (fun n ↦ if hn : n < m then ζ (⟨n, hn⟩ : Fin m).1 else z₀) hex).s k ∧
      (mkTrajectory w ζ hex).xPlus k =
        (mkTrajectory w (fun n ↦ if hn : n < m then ζ (⟨n, hn⟩ : Fin m).1 else z₀) hex).xPlus k :=
  by
  have hagree : ∀ j < k + 1,
      ζ j = if hn : j < m then ζ (⟨j, hn⟩ : Fin m).1 else z₀ := fun j hj ↦
    if h : j < m then by simp [h] else absurd (hj.trans_le hkm) h
  exact ⟨(mkTrajectory_prefix_congr w hex k).1 fun j hj ↦ hagree j (Nat.lt_succ_of_lt hj),
    (mkTrajectory_prefix_congr w hex k).2 hagree⟩

/-- Along an `IsIIDSample` sequence on a finite discrete sample space `Ξ`, the `k`-th forecast
iterate of `mkTrajectory` is strongly measurable with respect to `sampleFiltration`. -/
theorem sampleFiltration_xPlus_stronglyMeasurable {E Ξ Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Ξ] [Finite Ξ] [MeasurableSingletonClass Ξ]
    {μΞ : Measure Ξ} (P : StochasticProblem E Ξ μΞ) [mΩ : MeasurableSpace Ω] {ℙ : Measure Ω}
    {ξ : ℕ → Ω → Ξ} (hξ : ProbabilityTheory.IsIIDSample ξ μΞ ℙ) (k : ℕ) :
    StronglyMeasurable[sampleFiltration ξ hξ.measurable k]
      (fun ω ↦ (mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).xPlus k) := by
  have : IsProbabilityMeasure μΞ := hξ.isProbabilityMeasure_right
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure μΞ
  rw [sampleFiltration_eq_comap_prefix]
  let extPref : (Fin (k + 1) → Ξ) → ℕ → Ξ := fun u n ↦ if hn : n < k + 1 then u ⟨n, hn⟩ else z₀
  let pref : Ω → Fin (k + 1) → Ξ := fun ω i ↦ ξ i ω
  have hxp : (fun ω ↦ (mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).xPlus k) =
      fun ω ↦ (mkTrajectory P.w (extPref (pref ω)) P.subproblem_has_min).xPlus k :=
    funext fun ω ↦
      (mkTrajectory_eq_extPref P.w P.subproblem_has_min (fun n ↦ ξ n ω) z₀ (k + 1) k
        (Nat.lt_succ_self k)).2.2
  rw [hxp]
  exact stronglyMeasurable_comp_of_finite (comap_measurable pref)
    (fun u ↦ (mkTrajectory P.w (extPref u) P.subproblem_has_min).xPlus k)

/-- Conditional unbiasedness of the stochastic subgradient oracle along `mkTrajectory` with respect
to `sampleFiltration` on a finite discrete sample space `Ξ`. -/
theorem sampleFiltration_w_condExp_succ_ae_eq {E Ξ Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace Ξ] [Finite Ξ]
    [MeasurableSingletonClass Ξ] {μΞ : Measure Ξ} (P : StochasticProblem E Ξ μΞ)
    [mΩ : MeasurableSpace Ω] {ℙ : Measure Ω} {ξ : ℕ → Ω → Ξ}
    (hξ : ProbabilityTheory.IsIIDSample ξ μΞ ℙ)
    (hw_unbiased : ∀ x ∈ P.D, ∫ z, P.w x z ∂μΞ = P.fBarSubgrad x) (k : ℕ) :
    ℙ[fun ω ↦ P.w ((mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x (k + 1))
        (ξ (k + 1) ω) | sampleFiltration ξ hξ.measurable k] =ᵐ[ℙ]
      fun ω ↦ P.fBarSubgrad
        ((mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x (k + 1)) := by
  have : IsProbabilityMeasure ℙ := hξ.isProbabilityMeasure_left
  have : IsProbabilityMeasure μΞ := hξ.isProbabilityMeasure_right
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure μΞ
  rw [sampleFiltration_eq_comap_prefix]
  let extPref : (Fin (k + 1) → Ξ) → ℕ → Ξ := fun u n ↦ if h : n < k + 1 then u ⟨n, h⟩ else z₀
  let pref : Ω → Fin (k + 1) → Ξ := fun ω i ↦ ξ i ω
  have hpref_meas : Measurable pref := Measurable.of_eval fun i ↦ hξ.measurable i
  let xDet : (Fin (k + 1) → Ξ) → E :=
    fun u ↦ (mkTrajectory P.w (extPref u) P.subproblem_has_min).x (k + 1)
  have hx_eq : ∀ ω : Ω,
      (mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x (k + 1) = xDet (pref ω) :=
    fun ω ↦ (mkTrajectory_prefix_congr P.w P.subproblem_has_min (k + 1)).1 fun j hj ↦ by
      dsimp only [extPref, pref]
      exact if h : j < k + 1 then by simp [h] else absurd hj h
  have hxDet_mem : ∀ u, xDet u ∈ P.D := fun u ↦
    (mkTrajectory P.w (extPref u) P.subproblem_has_min).x_mem P.D_convex P.a_pos (k + 1)
  have hind : ProbabilityTheory.IndepFun pref (ξ (k + 1)) ℙ :=
    (hξ.indepFun_prefix_shift (k + 1)).comp measurable_id (measurable_pi_apply (0 : ℕ))
  have hcond := condExp_indep_finite_ae_eq hpref_meas (hξ.measurable (k + 1))
    (hξ.map_eq (k + 1)) hind (fun u z ↦ P.w (xDet u) z)
  have hLHS : (fun ω ↦ P.w ((mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x (k + 1))
      (ξ (k + 1) ω)) = fun ω ↦ P.w (xDet (pref ω)) (ξ (k + 1) ω) :=
    funext fun ω ↦ by rw [hx_eq ω]
  rw [hLHS]; filter_upwards [hcond] with ω hω
  rw [hω, hw_unbiased _ (hxDet_mem (pref ω)), ← hx_eq ω]

/-- Unconditional unbiasedness at initialization `k = 0` along `mkTrajectory` for an `IsIIDSample`
sequence on a finite discrete sample space `Ξ`. -/
theorem sampleFiltration_w_zero_integral_eq {E Ξ Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace Ξ] [Finite Ξ]
    [MeasurableSingletonClass Ξ] {μΞ : Measure Ξ} (P : StochasticProblem E Ξ μΞ)
    [MeasurableSpace Ω] {ℙ : Measure Ω} {ξ : ℕ → Ω → Ξ}
    (hξ : ProbabilityTheory.IsIIDSample ξ μΞ ℙ)
    (hw_unbiased : ∀ x ∈ P.D, ∫ z, P.w x z ∂μΞ = P.fBarSubgrad x) :
    ∫ ω, P.w ((mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x 0) (ξ 0 ω) ∂ℙ =
      ∫ ω, P.fBarSubgrad ((mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x 0) ∂ℙ := by
  let _ : Fintype Ξ := Fintype.ofFinite Ξ
  have : IsProbabilityMeasure ℙ := hξ.isProbabilityMeasure_left
  have : IsProbabilityMeasure μΞ := hξ.isProbabilityMeasure_right
  let x0 : E := proxArgmin P.D P.g P.Ψ (cumWeight P.a 0) (P.γ 0) 0 (P.subproblem_has_min 0 0)
  have hx0_mem : x0 ∈ P.D := proxArgmin_mem (P.subproblem_has_min 0 0)
  simp only [mkTrajectory_x_zero]
  change (∫ ω, P.w x0 (ξ 0 ω) ∂ℙ) = ∫ _, P.fBarSubgrad x0 ∂ℙ
  have hμ : ∫ z, P.w x0 z ∂μΞ = ∑ z : Ξ, μΞ.real {z} • P.w x0 z :=
    integral_comp_of_fintype μΞ measurable_id (P.w x0)
  rw [integral_const, probReal_univ, one_smul, ← hw_unbiased x0 hx0_mem,
    integral_comp_of_fintype ℙ (hξ.measurable 0) (P.w x0), hμ]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [measureReal_def, ← Measure.map_apply (hξ.measurable 0) (measurableSet_singleton z),
    hξ.map_eq 0, ← measureReal_def]

/-- Bochner integrability of any functional of the step-`k` and step-`(k + 1)` iterates and samples
along `mkTrajectory` for an `IsIIDSample` sequence on a finite discrete sample space `Ξ`. -/
theorem sampleFiltration_traj_step_integrable {E Ξ Ω β : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace Ξ] [Finite Ξ] [MeasurableSingletonClass Ξ]
    [NormedAddCommGroup β] {μΞ : Measure Ξ} (P : StochasticProblem E Ξ μΞ)
    [MeasurableSpace Ω] {ℙ : Measure Ω} {ξ : ℕ → Ω → Ξ}
    (hξ : ProbabilityTheory.IsIIDSample ξ μΞ ℙ) (k : ℕ)
    (Φ : E → E → E → E → Ξ → Ξ → β) :
    Integrable (fun ω ↦
      let T := mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min
      Φ (T.x k) (T.x (k + 1)) (T.s k) (T.xPlus k) (ξ k ω) (ξ (k + 1) ω)) ℙ := by
  have : IsProbabilityMeasure ℙ := hξ.isProbabilityMeasure_left
  have : IsProbabilityMeasure μΞ := hξ.isProbabilityMeasure_right
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure μΞ
  let extPref : (Fin (k + 2) → Ξ) → ℕ → Ξ := fun u n ↦ if hn : n < k + 2 then u ⟨n, hn⟩ else z₀
  let pref : Ω → Fin (k + 2) → Ξ := fun ω i ↦ ξ i ω
  have hpref : Measurable pref := Measurable.of_eval fun i ↦ hξ.measurable i
  have heq : (fun ω ↦
      let T := mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min
      Φ (T.x k) (T.x (k + 1)) (T.s k) (T.xPlus k) (ξ k ω) (ξ (k + 1) ω)) =
      fun ω ↦
        let T := mkTrajectory P.w (extPref (pref ω)) P.subproblem_has_min
        Φ (T.x k) (T.x (k + 1)) (T.s k) (T.xPlus k)
          (pref ω ⟨k, by omega⟩) (pref ω ⟨k + 1, by omega⟩) := by
    ext ω
    have hxk := (mkTrajectory_eq_extPref P.w P.subproblem_has_min
      (fun n ↦ ξ n ω) z₀ (k + 2) k (by omega)).1
    have hxk1 := (mkTrajectory_eq_extPref P.w P.subproblem_has_min
      (fun n ↦ ξ n ω) z₀ (k + 2) (k + 1) (by omega)).1
    have hsxp := (mkTrajectory_eq_extPref P.w P.subproblem_has_min
      (fun n ↦ ξ n ω) z₀ (k + 2) k (by omega)).2
    dsimp only [extPref, pref] at hxk hxk1 hsxp ⊢
    rw [hxk, hxk1, hsxp.1, hsxp.2]
  rw [heq]
  exact integrable_comp_of_finite hpref fun u ↦
    let T := mkTrajectory P.w (extPref u) P.subproblem_has_min
    Φ (T.x k) (T.x (k + 1)) (T.s k) (T.xPlus k) (u ⟨k, by omega⟩) (u ⟨k + 1, by omega⟩)

/-- Canonical `StochasticRun` over `sampleFiltration ξ hξ.measurable` generated from an
`IsIIDSample` sequence `ξ` on a finite discrete sample space `Ξ` whenever the stochastic
subgradient oracle `P.w` is unbiased on `P.D`. -/
def mkStochasticRunOfFiniteIID {E Ξ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace Ξ] [Finite Ξ] [MeasurableSingletonClass Ξ]
    {μΞ : Measure Ξ} (P : StochasticProblem E Ξ μΞ) [mΩ : MeasurableSpace Ω] {ℙ : Measure Ω}
    {ξ : ℕ → Ω → Ξ} (hξ : ProbabilityTheory.IsIIDSample ξ μΞ ℙ)
    (hw_unbiased : ∀ x ∈ P.D, ∫ z, P.w x z ∂μΞ = P.fBarSubgrad x) :
    StochasticRun P (sampleFiltration ξ hξ.measurable) ℙ where
  ξ := ξ
  T ω := mkTrajectory P.w (fun k ↦ ξ k ω) P.subproblem_has_min
  xPlus_stronglyMeasurable := sampleFiltration_xPlus_stronglyMeasurable P hξ
  w_condExp_succ_ae_eq := sampleFiltration_w_condExp_succ_ae_eq P hξ hw_unbiased
  w_zero_integral_eq := sampleFiltration_w_zero_integral_eq P hξ hw_unbiased
  x_zero_const _ _ := rfl
  F_integrable k := sampleFiltration_traj_step_integrable P hξ k fun xk _ _ _ _ _ ↦ P.F xk
  proxConj_integrable k := sampleFiltration_traj_step_integrable P hξ k
    fun _ _ sk _ _ _ ↦ proxConj P.D P.g P.Ψ (cumWeight P.a k) (P.γ k) (-sk)
  s_integrable k := sampleFiltration_traj_step_integrable P hξ k fun _ _ sk _ _ _ ↦ sk
  w_integrable k := sampleFiltration_traj_step_integrable P hξ k fun xk _ _ _ zk _ ↦ P.w xk zk
  inner_w_succ_xPlus_integrable xStar k := sampleFiltration_traj_step_integrable P hξ k
    fun _ xk1 _ xpk _ zk1 ↦ ⟪P.w xk1 zk1, xStar - xpk⟫_ℝ
  inner_fBarSubgrad_succ_xPlus_integrable xStar k := sampleFiltration_traj_step_integrable P hξ k
    fun _ xk1 _ xpk _ _ ↦ ⟪P.fBarSubgrad xk1, xpk - xStar⟫_ℝ
  q_w_sq_integrable k := sampleFiltration_traj_step_integrable P hξ k
    fun xk _ _ _ zk _ ↦ (P.q (P.w xk zk)) ^ 2

@[simp, grind =]
theorem mkStochasticRunOfFiniteIID_ξ {E Ξ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace Ξ] [Finite Ξ] [MeasurableSingletonClass Ξ]
    {μΞ : Measure Ξ} (P : StochasticProblem E Ξ μΞ) [mΩ : MeasurableSpace Ω] {ℙ : Measure Ω}
    {ξ : ℕ → Ω → Ξ} (hξ : ProbabilityTheory.IsIIDSample ξ μΞ ℙ)
    (hw_unbiased : ∀ x ∈ P.D, ∫ z, P.w x z ∂μΞ = P.fBarSubgrad x) :
    (mkStochasticRunOfFiniteIID P hξ hw_unbiased).ξ = ξ := rfl

@[simp, grind =]
theorem mkStochasticRunOfFiniteIID_T {E Ξ Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace Ξ] [Finite Ξ] [MeasurableSingletonClass Ξ]
    {μΞ : Measure Ξ} (P : StochasticProblem E Ξ μΞ) [mΩ : MeasurableSpace Ω] {ℙ : Measure Ω}
    {ξ : ℕ → Ω → Ξ} (hξ : ProbabilityTheory.IsIIDSample ξ μΞ ℙ)
    (hw_unbiased : ∀ x ∈ P.D, ∫ z, P.w x z ∂μΞ = P.fBarSubgrad x) (ω : Ω) :
    (mkStochasticRunOfFiniteIID P hξ hw_unbiased).T ω =
      mkTrajectory P.w (fun k ↦ ξ k ω) P.subproblem_has_min := rfl

/-- For `mkStochasticRunOfFiniteIID`, the stochastic Lyapunov process `V xStar` is strongly adapted
to `sampleFiltration ξ hξ.measurable`. -/
theorem stronglyAdapted_V_mkStochasticRunOfFiniteIID {E Ξ Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace Ξ] [Finite Ξ]
    [MeasurableSingletonClass Ξ] {μΞ : Measure Ξ} (P : StochasticProblem E Ξ μΞ)
    [mΩ : MeasurableSpace Ω] {ℙ : Measure Ω} {ξ : ℕ → Ω → Ξ}
    (hξ : ProbabilityTheory.IsIIDSample ξ μΞ ℙ)
    (hw_unbiased : ∀ x ∈ P.D, ∫ z, P.w x z ∂μΞ = P.fBarSubgrad x) (xStar : E) :
    StronglyAdapted (sampleFiltration ξ hξ.measurable)
      ((mkStochasticRunOfFiniteIID P hξ hw_unbiased).V xStar) := by
  have : IsProbabilityMeasure μΞ := hξ.isProbabilityMeasure_right
  obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure μΞ
  intro k
  rw [sampleFiltration_eq_comap_prefix]
  let extPref : (Fin (k + 1) → Ξ) → ℕ → Ξ := fun u n ↦ if hn : n < k + 1 then u ⟨n, hn⟩ else z₀
  let pref : Ω → Fin (k + 1) → Ξ := fun ω i ↦ ξ i ω
  let R := mkStochasticRunOfFiniteIID P hξ hw_unbiased
  let HV : (Fin (k + 1) → Ξ) → ℝ := fun u ↦
    cumWeight P.a k *
        (P.F ((mkTrajectory P.w (extPref u) P.subproblem_has_min).x k) - P.F xStar) +
      proxConj P.D P.g P.Ψ (cumWeight P.a k) (P.γ k)
        (-(mkTrajectory P.w (extPref u) P.subproblem_has_min).s k) +
      ⟪(mkTrajectory P.w (extPref u) P.subproblem_has_min).s k, xStar⟫_ℝ +
      cumWeight P.a k * P.g xStar - R.B k
  have hV : R.V xStar k = fun ω ↦ HV (pref ω) := by
    ext ω
    have hxy := mkTrajectory_eq_extPref P.w P.subproblem_has_min
      (fun n ↦ ξ n ω) z₀ (k + 1) k (Nat.lt_succ_self k)
    change cumWeight P.a k *
          (P.F ((mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x k) - P.F xStar) +
        proxConj P.D P.g P.Ψ (cumWeight P.a k) (P.γ k)
          (-(mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).s k) +
        ⟪(mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).s k, xStar⟫_ℝ +
        cumWeight P.a k * P.g xStar - R.B k = HV (pref ω)
    dsimp only [HV, extPref, pref]; rw [hxy.1, hxy.2.1]
  change StronglyMeasurable[MeasurableSpace.comap pref MeasurableSpace.pi] (R.V xStar k)
  rw [hV]
  exact stronglyMeasurable_comp_of_finite (comap_measurable pref) HV

/-- For `mkStochasticRunOfFiniteIID`, `condV xStar` is a supermartingale under `sampleFiltration`.
-/
theorem supermartingale_condV_mkStochasticRunOfFiniteIID {E Ξ Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace Ξ] [Finite Ξ]
    [MeasurableSingletonClass Ξ] {μΞ : Measure Ξ} (P : StochasticProblem E Ξ μΞ)
    [mΩ : MeasurableSpace Ω] {ℙ : Measure Ω} {ξ : ℕ → Ω → Ξ}
    (hξ : ProbabilityTheory.IsIIDSample ξ μΞ ℙ)
    (hw_unbiased : ∀ x ∈ P.D, ∫ z, P.w x z ∂μΞ = P.fBarSubgrad x)
    {xStar : E} (hxStar : xStar ∈ P.D) :
    Supermartingale ((mkStochasticRunOfFiniteIID P hξ hw_unbiased).condV xStar)
      (sampleFiltration ξ hξ.measurable) ℙ := by
  have : IsProbabilityMeasure ℙ := hξ.isProbabilityMeasure_left
  exact (mkStochasticRunOfFiniteIID P hξ hw_unbiased).supermartingale_condV hxStar
    (stronglyAdapted_V_mkStochasticRunOfFiniteIID P hξ hw_unbiased xStar)

/-- Domain-to-trajectory second-moment transfer on finite discrete sample spaces: if the oracle
second moment is uniformly bounded by `G ^ 2` across all `x ∈ P.D`, then along
`mkStochasticRunOfFiniteIID` every iterate `l : ℕ` satisfies
`∫ ω, (P.q (P.w ((R.T ω).x l) (ξ l ω))) ^ 2 ∂ℙ ≤ G ^ 2`. -/
theorem sampleFiltration_q_w_sq_integral_le {E Ξ Ω : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace Ξ] [Finite Ξ]
    [MeasurableSingletonClass Ξ] {μΞ : Measure Ξ} (P : StochasticProblem E Ξ μΞ)
    [mΩ : MeasurableSpace Ω] {ℙ : Measure Ω} {ξ : ℕ → Ω → Ξ}
    (hξ : ProbabilityTheory.IsIIDSample ξ μΞ ℙ)
    (hw_unbiased : ∀ x ∈ P.D, ∫ z, P.w x z ∂μΞ = P.fBarSubgrad x) {G : ℝ}
    (hG : ∀ x ∈ P.D, ∫ z, (P.q (P.w x z)) ^ 2 ∂μΞ ≤ G ^ 2) (l : ℕ) :
    ∫ ω, (P.q (P.w (((mkStochasticRunOfFiniteIID P hξ hw_unbiased).T ω).x l) (ξ l ω))) ^ 2 ∂ℙ ≤
      G ^ 2 := by
  let _ : Fintype Ξ := Fintype.ofFinite Ξ
  have : IsProbabilityMeasure ℙ := hξ.isProbabilityMeasure_left
  have : IsProbabilityMeasure μΞ := hξ.isProbabilityMeasure_right
  cases l with
  | zero =>
    let x0 : E := proxArgmin P.D P.g P.Ψ (cumWeight P.a 0) (P.γ 0) 0 (P.subproblem_has_min 0 0)
    have hx0_mem : x0 ∈ P.D := proxArgmin_mem (P.subproblem_has_min 0 0)
    simp only [mkStochasticRunOfFiniteIID_T, mkTrajectory_x_zero]
    have heq : ∫ ω, (P.q (P.w x0 (ξ 0 ω))) ^ 2 ∂ℙ = ∫ z, (P.q (P.w x0 z)) ^ 2 ∂μΞ := by
      have hμ : ∫ z, (P.q (P.w x0 z)) ^ 2 ∂μΞ =
          ∑ z : Ξ, μΞ.real {z} • (P.q (P.w x0 z)) ^ 2 :=
        integral_comp_of_fintype μΞ measurable_id (fun z ↦ (P.q (P.w x0 z)) ^ 2)
      rw [integral_comp_of_fintype ℙ (hξ.measurable 0) (fun z ↦ (P.q (P.w x0 z)) ^ 2), hμ]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [measureReal_def, ← Measure.map_apply (hξ.measurable 0) (measurableSet_singleton z),
        hξ.map_eq 0, ← measureReal_def]
    rw [heq]
    exact hG x0 hx0_mem
  | succ k =>
    obtain ⟨z₀⟩ := nonempty_of_isProbabilityMeasure μΞ
    let extPref : (Fin (k + 1) → Ξ) → ℕ → Ξ := fun u n ↦ if h : n < k + 1 then u ⟨n, h⟩ else z₀
    let pref : Ω → Fin (k + 1) → Ξ := fun ω i ↦ ξ i ω
    have hpref_meas : Measurable pref := Measurable.of_eval fun i ↦ hξ.measurable i
    let xDet : (Fin (k + 1) → Ξ) → E :=
      fun u ↦ (mkTrajectory P.w (extPref u) P.subproblem_has_min).x (k + 1)
    have hx_eq : ∀ ω : Ω,
        (mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x (k + 1) = xDet (pref ω) :=
      fun ω ↦ (mkTrajectory_prefix_congr P.w P.subproblem_has_min (k + 1)).1 fun j hj ↦ by
        dsimp only [extPref, pref]
        exact if h : j < k + 1 then by simp [h] else absurd hj h
    have hxDet_mem : ∀ u, xDet u ∈ P.D := fun u ↦
      (mkTrajectory P.w (extPref u) P.subproblem_has_min).x_mem P.D_convex P.a_pos (k + 1)
    have hind : ProbabilityTheory.IndepFun pref (ξ (k + 1)) ℙ :=
      (hξ.indepFun_prefix_shift (k + 1)).comp measurable_id (measurable_pi_apply (0 : ℕ))
    have hcond := condExp_indep_finite_ae_eq hpref_meas (hξ.measurable (k + 1))
      (hξ.map_eq (k + 1)) hind (fun u z ↦ (P.q (P.w (xDet u) z)) ^ 2)
    simp only [mkStochasticRunOfFiniteIID_T]
    have hLHS : (fun ω ↦
        (P.q (P.w ((mkTrajectory P.w (fun n ↦ ξ n ω) P.subproblem_has_min).x (k + 1))
          (ξ (k + 1) ω))) ^ 2) =
        fun ω ↦ (P.q (P.w (xDet (pref ω)) (ξ (k + 1) ω))) ^ 2 :=
      funext fun ω ↦ by rw [hx_eq ω]
    rw [hLHS, ← integral_condExp hpref_meas.comap_le, integral_congr_ae hcond]
    have hint : Integrable (fun ω ↦ ∫ z, (P.q (P.w (xDet (pref ω)) z)) ^ 2 ∂μΞ) ℙ :=
      integrable_comp_of_finite hpref_meas (fun u ↦ ∫ z, (P.q (P.w (xDet u) z)) ^ 2 ∂μΞ)
    refine (integral_mono hint (integrable_const (G ^ 2)) fun ω ↦ ?_).trans ?_
    · exact hG (xDet (pref ω)) (hxDet_mem (pref ω))
    · rw [integral_const, probReal_univ, smul_eq_mul, one_mul]

end FiniteIIDRun

end Papers.arxiv_2107_03779
