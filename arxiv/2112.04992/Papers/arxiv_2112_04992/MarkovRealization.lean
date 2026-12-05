module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Jasińska, Yuri Kozitsky, "A Markov
   process for an infinite age-structured population", arXiv:2112.04992 (v1),
   https://arxiv.org/abs/2112.04992. Original paper copyright (c) 2021 Dominika Jasińska, Yuri
   Kozitsky, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.ConvergenceDetermining
public import Papers.arxiv_2112_04992.KolmogorovHilleYosida
public import Papers.arxiv_2112_04992.MarkovRealizationLaplace
public import Papers.arxiv_2112_04992.PoissonImmigrants

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Papers.arxiv_2112_04992.FokkerPlanck
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Markov Realization and Existence of Solutions to the Martingale Problem

Identifies the finite-dimensional distributions of the explicit right-continuous Poisson-immigrant
process `agePopProcess V σ m` under `agePopMeasure V σ χ μ₀` with `markovFinLaw` and
`markovFiniteDimLaw`, establishes its Markov conditioning property wrt `agePopFiltration V σ hm`,
and proves that `(agePopMeasure V σ χ μ₀, agePopFiltration V σ hm, agePopProcess V σ m)` solves
the martingale problem `IsAgeStructuredMartingaleProblemInitial` for `(L, 𝒟(L), μ₀)`
(`main.tex`, `arXiv:2112.04992v1`, Section 4.1–4.3, Theorem 4.3
`\label{1tm}`).

## Main declarations

- `Papers.arxiv_2112_04992.map_agePopProcess_zero`: initial distribution `μ₀` at `t = 0`.
- `Papers.arxiv_2112_04992.map_agePopProcess_eq_markovFinLaw`: exact ordered finite-dimensional
  marginals equal `markovFinLaw`.
- `Papers.arxiv_2112_04992.map_agePopProcess_eq_markovFiniteDimLaw`: unordered finite-dimensional
  marginals equal `markovFiniteDimLaw`.
- `Papers.arxiv_2112_04992.setIntegral_agePopProcess_eq_markovBorelOp`: Markov conditioning
  property wrt `agePopFiltration`.
- `Papers.arxiv_2112_04992.isAgeStructuredMartingaleProblemInitial_agePopProcess` and
  `Papers.arxiv_2112_04992.exists_isAgeStructuredMartingaleProblemInitial`: existence of a
  solution to the martingale problem for `(L, 𝒟(L), μ₀)` under standard Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2112_04992

noncomputable section

open Filter Function MeasureTheory Metric ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal Topology

section FiniteDimensionalIdentification

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

private def optionStar (a b : Option TestPotentialIdx) : Option TestPotentialIdx :=
  match a, b with
  | none, b => b
  | a, none => a
  | some θ₁, some θ₂ => some (θ₁.star θ₂)

omit [PolishSpace X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X] in
private lemma configObs_optionStar (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (a b : Option TestPotentialIdx) (γ : MarkedConfig V σ) :
    ((optionStar a b).elim 1 fun θ ↦ configObs V σ θ γ) =
      (a.elim 1 fun θ ↦ configObs V σ θ γ) * (b.elim 1 fun θ ↦ configObs V σ θ γ) := by
  cases a <;> cases b <;> simp [optionStar, configObs_star]

/-- At `t = 0`, `agePopProcess V σ m 0` pushes `agePopMeasure V σ χ μ₀` forward to `μ₀`. -/
theorem map_agePopProcess_zero (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (m : X → ℝ≥0 → ℝ) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    (μ₀ : Measure (MarkedConfig V σ)) :
    (agePopMeasure V σ χ μ₀).map (agePopProcess V σ m 0) = μ₀ := by
  have hfun : agePopProcess V σ m 0 = Prod.fst := funext (agePopProcess_zero V σ m)
  rw [hfun, agePopMeasure_def, Measure.map_fst_prod]
  have hprob : IsProbabilityMeasure
      (survivalSampleMeasure.prod (Measure.infinitePi (immBlockLaw χ))) := inferInstance
  simp

/-- Exact ordered finite-dimensional distributions of `agePopProcess V σ m` under
`agePopMeasure V σ χ μ₀` coincide with `markovFinLaw V σ hm χ t μ₀` for every monotone
`t : Fin n → ℝ≥0`. -/
theorem map_agePopProcess_eq_markovFinLaw (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    (μ₀ : Measure (MarkedConfig V σ)) [IsProbabilityMeasure μ₀]
    {n : ℕ} {t : Fin n → ℝ≥0} (ht : Monotone t) :
    (agePopMeasure V σ χ μ₀).map (fun ω i ↦ agePopProcess V σ m (t i) ω) =
      markovFinLaw V σ hm χ t μ₀ := by
  classical
  have hproc_meas : Measurable (fun ω : AgePopOmega V σ ↦ fun i : Fin n ↦
      agePopProcess V σ m (t i) ω) :=
    measurable_pi_iff.mpr fun i ↦ measurable_agePopProcess_eval V σ hm (t i)
  have : IsProbabilityMeasure
      ((agePopMeasure V σ χ μ₀).map (fun ω i ↦ agePopProcess V σ m (t i) ω)) :=
    (Measure.isProbabilityMeasure_map_iff hproc_meas.aemeasurable).mpr inferInstance
  let evalBCF : (Fin n → Option TestPotentialIdx) → ((Fin n → MarkedConfig V σ) →ᵇ ℝ) :=
    fun φ ↦ BoundedContinuousFunction.ofNormedAddCommGroup
      (fun y ↦ ∏ i : Fin n, (φ i).elim 1 fun θ ↦ configObs V σ θ (y i))
      (continuous_finsetProd Finset.univ fun i _ ↦ by
        cases hφ : φ i with
        | none => exact continuous_const
        | some θ => exact (continuous_configObs V σ θ).comp (continuous_apply i))
      1 fun y ↦ by
        have hpos : ∀ i : Fin n, 0 < (φ i).elim 1 fun θ ↦ configObs V σ θ (y i) := fun i ↦ by
          cases φ i with | none => exact zero_lt_one | some θ => exact configObs_pos V σ θ (y i)
        have hle1 : ∀ i : Fin n, ((φ i).elim 1 fun θ ↦ configObs V σ θ (y i)) ≤ 1 := fun i ↦ by
          cases φ i with | none => exact le_rfl | some θ => exact configObs_le_one V σ θ (y i)
        rw [Real.norm_eq_abs, abs_of_pos (Finset.prod_pos fun i _ ↦ hpos i)]
        exact Finset.prod_le_one₀ (fun i _ ↦ (hpos i).le) (fun i _ ↦ hle1 i)
  let ℱ : Set ((Fin n → MarkedConfig V σ) →ᵇ ℝ) := Set.range evalBCF
  have hℱ_sep : Set.SeparatesPoints
      ((fun f : (Fin n → MarkedConfig V σ) →ᵇ ℝ ↦ (f : _ → ℝ)) '' ℱ) := by
    intro y₁ y₂ hne
    have hcoord : ∃ i : Fin n, y₁ i ≠ y₂ i := by
      by_contra! h
      exact hne (funext h)
    obtain ⟨i, hi⟩ := hcoord
    obtain ⟨_, ⟨f, hf, rfl⟩, hfne⟩ := (isStronglySeparating_configObsFamily V σ).separatesPoints hi
    rcases (mem_configObsFamily_iff V σ).mp hf with ⟨θ, rfl⟩
    let φ : Fin n → Option TestPotentialIdx := fun j ↦ if j = i then some θ else none
    refine ⟨evalBCF φ, ⟨evalBCF φ, ⟨φ, rfl⟩, rfl⟩, fun heq ↦ hfne ?_⟩
    have hprod1 : (evalBCF φ : (Fin n → MarkedConfig V σ) → ℝ) y₁ = configObs V σ θ (y₁ i) := by
      change (∏ j : Fin n, (φ j).elim 1 fun θ' ↦ configObs V σ θ' (y₁ j)) = _
      rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [φ, hj]) (fun hi' ↦ absurd
        (Finset.mem_univ i) hi')]
      simp [φ]
    have hprod2 : (evalBCF φ : (Fin n → MarkedConfig V σ) → ℝ) y₂ = configObs V σ θ (y₂ i) := by
      change (∏ j : Fin n, (φ j).elim 1 fun θ' ↦ configObs V σ θ' (y₂ j)) = _
      rw [Finset.prod_eq_single i (fun j _ hj ↦ by simp [φ, hj]) (fun hi' ↦ absurd
        (Finset.mem_univ i) hi')]
      simp [φ]
    simpa [configObsBCF_apply, hprod1, hprod2] using heq
  have hℱ_mul : ∀ f ∈ ℱ, ∀ g ∈ ℱ, f * g ∈ ℱ := by
    rintro _ ⟨φ₁, rfl⟩ _ ⟨φ₂, rfl⟩
    refine ⟨fun i ↦ optionStar (φ₁ i) (φ₂ i), ?_⟩
    ext y
    change ∏ i : Fin n, ((optionStar (φ₁ i) (φ₂ i)).elim 1 fun θ ↦ configObs V σ θ (y i)) =
      (∏ i : Fin n, (φ₁ i).elim 1 fun θ ↦ configObs V σ θ (y i)) *
        (∏ i : Fin n, (φ₂ i).elim 1 fun θ ↦ configObs V σ θ (y i))
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ configObs_optionStar V σ (φ₁ i) (φ₂ i) (y i)
  have hsep : ProbabilityMeasure.IsSeparating ℱ :=
    ProbabilityMeasure.isSeparating_of_separatesPoints hℱ_sep hℱ_mul
  let P₁ : ProbabilityMeasure (Fin n → MarkedConfig V σ) :=
    ⟨(agePopMeasure V σ χ μ₀).map (fun ω i ↦ agePopProcess V σ m (t i) ω), inferInstance⟩
  let P₂ : ProbabilityMeasure (Fin n → MarkedConfig V σ) :=
    ⟨markovFinLaw V σ hm χ t μ₀, inferInstance⟩
  have hP_eq : P₁ = P₂ := ProbabilityMeasure.isSeparating_iff.mp hsep fun f hf ↦ by
    rcases hf with ⟨φ, rfl⟩
    let g : Fin n → X → ℝ≥0 → ℝ := fun i x α ↦
      (φ i).elim 0 fun θ ↦ testPotentialG V.toSpatialTestSeq σ θ x α
    have hg_meas : ∀ i : Fin n, Measurable (Function.uncurry (g i)) := fun i ↦ by
      cases hφ : φ i with
      | none => simp only [g, hφ, Option.elim_none]; exact measurable_const
      | some θ =>
        simp only [g, hφ, Option.elim_some]
        exact (continuous_testPotentialG_compactAge V.toSpatialTestSeq σ θ).measurable.comp
          (measurable_fst.prodMk (measurable_ofNNReal_compactAge.comp measurable_snd))
    have hg_nn : ∀ (i : Fin n) (x : X) (α : ℝ≥0), 0 ≤ g i x α := fun i x α ↦ by
      cases hφ : φ i with
      | none => simp [g, hφ]
      | some θ => simp [g, hφ, testPotentialG_nonneg]
    have hK_each : ∀ i : Fin n,
        ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, ∀ α, g i x α = 0 := fun i ↦ by
      cases hφ : φ i with
      | none => exact ⟨∅, isCompact_empty, fun _ _ _ ↦ by simp [g, hφ]⟩
      | some θ =>
        obtain ⟨K, hK, hsupp⟩ := exists_isCompact_support_testPotentialG V.toSpatialTestSeq σ θ
        exact ⟨K, hK, fun x hx α ↦ by simp [g, hφ, hsupp x hx α]⟩
    choose K_i hK_i hsupp_i using hK_each
    let K : Set X := ⋃ i : Fin n, K_i i
    have hK : IsCompact K := isCompact_iUnion hK_i
    have hg_supp : ∀ i : Fin n, ∀ x ∉ K, ∀ α, g i x α = 0 := fun i x hx α ↦
      hsupp_i i x (fun hmem ↦ hx (Set.mem_iUnion.mpr ⟨i, hmem⟩)) α
    have hfun_eq : ∀ y : Fin n → MarkedConfig V σ,
        evalBCF φ y = Real.exp (-∑ i : Fin n, markedSum (y i) (g i)) := fun y ↦ by
      change (∏ i : Fin n, (φ i).elim 1 fun θ ↦ configObs V σ θ (y i)) = _
      rw [← Finset.sum_neg_distrib, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      cases hφ : φ i with
      | none => simp [g, hφ]
      | some θ => simp [g, hφ, configObs_def]
    have hL : ∫ y, evalBCF φ y ∂(P₁ : Measure (Fin n → MarkedConfig V σ)) =
        ∫ ω, Real.exp (-∑ i : Fin n, markedSum (agePopProcess V σ m (t i) ω) (g i))
          ∂(agePopMeasure V σ χ μ₀) := by
      change ∫ y, evalBCF φ y
          ∂((agePopMeasure V σ χ μ₀).map (fun ω i ↦ agePopProcess V σ m (t i) ω)) = _
      rw [integral_map hproc_meas.aemeasurable
        (evalBCF φ).continuous.measurable.aestronglyMeasurable]
      exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ hfun_eq _)
    have hR : ∫ y, evalBCF φ y ∂(P₂ : Measure (Fin n → MarkedConfig V σ)) =
        ∫ y, Real.exp (-∑ i : Fin n, markedSum (y i) (g i)) ∂(markovFinLaw V σ hm χ t μ₀) :=
      integral_congr_ae (Filter.Eventually.of_forall hfun_eq)
    rw [hL, hR,
      integral_exp_neg_markedSum_agePopProcess V σ hm χ μ₀ t hg_meas hg_nn hK hg_supp,
      integral_exp_neg_markedSum_markovFinLaw V σ hm χ μ₀ ht hg_meas hg_nn hK hg_supp]
  exact congrArg ProbabilityMeasure.toMeasure hP_eq

/-- Unordered finite-dimensional distributions of `agePopProcess V σ m` under
`agePopMeasure V σ χ μ₀` coincide with `markovFiniteDimLaw V σ hm χ μ₀ J` for every
`J : Finset ℝ≥0`. -/
theorem map_agePopProcess_eq_markovFiniteDimLaw (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    (μ₀ : Measure (MarkedConfig V σ)) [IsProbabilityMeasure μ₀] (J : Finset ℝ≥0) :
    (agePopMeasure V σ χ μ₀).map (fun ω (j : J) ↦ agePopProcess V σ m j.1 ω) =
      markovFiniteDimLaw V σ hm χ μ₀ J := by
  let eJ : Fin J.card ≃o J := J.orderIsoOfFin rfl
  let t : Fin J.card → ℝ≥0 := fun i ↦ (eJ i : ℝ≥0)
  have ht : Monotone t := fun _ _ hij ↦ Subtype.coe_le_coe.mpr (eJ.monotone hij)
  have hmap_t : Measurable (fun ω (i : Fin J.card) ↦ agePopProcess V σ m (t i) ω) :=
    measurable_pi_iff.mpr fun i ↦ measurable_agePopProcess_eval V σ hm (t i)
  have hproj : Measurable (fun (x : Fin J.card → MarkedConfig V σ) (j : J) ↦ x (eJ.symm j)) :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_apply (eJ.symm j)
  have hcomp : (fun ω (j : J) ↦ agePopProcess V σ m j.1 ω) =
      (fun (x : Fin J.card → MarkedConfig V σ) (j : J) ↦ x (eJ.symm j)) ∘
        (fun ω i ↦ agePopProcess V σ m (t i) ω) := by
    ext ω j
    simp only [Function.comp_apply, t]
    rw [eJ.apply_symm_apply j]
  rw [markovFiniteDimLaw_def, ← map_agePopProcess_eq_markovFinLaw V σ hm χ μ₀ ht,
    Measure.map_map hproj hmap_t, hcomp]

end FiniteDimensionalIdentification

/-! ### Markov conditioning property and martingale problem solution -/

section MarkovPropertyAndMartingale

variable {X : Type*} [TopologicalSpace X] [PolishSpace X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

private lemma measurable_map_finCons {F E : Type*} [MeasurableSpace F] [MeasurableSpace E]
    {n : ℕ} {κ : F → Measure (Fin n → E)} (hκ : Measurable κ)
    (hκ_prob : ∀ x, IsProbabilityMeasure (κ x)) {g : F → E} (hg : Measurable g) :
    Measurable fun x : F ↦ (κ x).map (Fin.cons (α := fun _ ↦ E) (g x)) := by
  let K : Kernel F (Fin n → E) := ⟨κ, hκ⟩
  have : IsMarkovKernel K := ⟨hκ_prob⟩
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hsec : ∀ x : F, (K x).map (Fin.cons (α := fun _ ↦ E) (g x)) s =
      ∫⁻ y, s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Fin.cons (α := fun _ ↦ E) (g x) y) ∂K x :=
    fun x ↦ by
      have hm : Measurable (Fin.cons (α := fun _ ↦ E) (n := n) (g x)) :=
        measurable_pi_iff.mpr fun i ↦ Fin.cases measurable_const (fun j ↦ measurable_pi_apply j) i
      rw [Measure.map_apply hm hs, ← lintegral_indicator_one (hm hs)]
      rfl
  have hind : Measurable fun p : F × (Fin n → E) ↦
      s.indicator (fun _ ↦ (1 : ℝ≥0∞)) (Fin.cons (α := fun _ ↦ E) (g p.1) p.2) :=
    (measurable_one.indicator hs).comp (measurable_pi_iff.mpr fun i ↦
      Fin.cases (hg.comp measurable_fst) (fun j ↦ (measurable_pi_apply j).comp measurable_snd) i)
  have hmeas_int := hind.lintegral_kernel_prod_right' (κ := K)
  simp_rw [← hsec] at hmeas_int
  exact hmeas_int

private lemma measurable_pi_castSucc_forall {E : Type*} [MeasurableSpace E] {k : ℕ}
    {B : Fin (k + 1) → Set E} (hB : ∀ i, MeasurableSet (B i)) :
    MeasurableSet ({y : Fin (k + 2) → E | ∀ i : Fin (k + 1), y i.castSucc ∈ B i}) := by
  have heq : ({y : Fin (k + 2) → E | ∀ i : Fin (k + 1), y i.castSucc ∈ B i}) =
      ⋂ i : Fin (k + 1), (fun y : Fin (k + 2) → E ↦ y i.castSucc) ⁻¹' B i := by
    ext y; simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i.castSucc) (hB i)

private lemma measurable_pi_forall {E : Type*} [MeasurableSpace E] {n : ℕ}
    {B : Fin n → Set E} (hB : ∀ i, MeasurableSet (B i)) :
    MeasurableSet ({y : Fin n → E | ∀ i : Fin n, y i ∈ B i}) := by
  have heq : ({y : Fin n → E | ∀ i : Fin n, y i ∈ B i}) =
      ⋂ i : Fin n, (fun y : Fin n → E ↦ y i) ⁻¹' B i := by
    ext y; simp
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ (measurable_pi_apply i) (hB i)

private lemma monotone_snoc_of_le {n : ℕ} {u : Fin n → ℝ≥0} (hu : Monotone u) {s : ℝ≥0}
    (hus : ∀ i, u i ≤ s) : Monotone (Fin.snoc (α := fun _ ↦ ℝ≥0) u s) := by
  intro a b hab
  induction a using Fin.lastCases with
  | last => rw [Fin.last_le_iff.mp hab]
  | cast a' =>
    induction b using Fin.lastCases with
    | last => rw [Fin.snoc_castSucc, Fin.snoc_last]; exact hus a'
    | cast b' =>
      rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hu (Fin.castSucc_le_castSucc_iff.mp hab)

private lemma integral_markovStepMeasure_one (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X) [IsFiniteMeasureOnCompacts χ]
    (t₀ : ℝ≥0) (v : Fin 1 → ℝ≥0) (γ₁ : MarkedConfig V σ)
    {Φ : (Fin 1 → MarkedConfig V σ) → ℝ} (hΦ_m : Measurable Φ)
    {C : ℝ} (hΦ_bd : ∀ y, |Φ y| ≤ C) :
    ∫ y, Φ y ∂(markovStepMeasure V σ hm χ 1 t₀ v γ₁) =
      ∫ γ₂, Φ (Fin.cons γ₂ Fin.elim0) ∂transitionKernel V σ hm χ (v 0 - t₀, γ₁) := by
  have h_int : Integrable Φ (markovStepMeasure V σ hm χ 1 t₀ v γ₁) :=
    Integrable.of_bound hΦ_m.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun y ↦ by rw [Real.norm_eq_abs]; exact hΦ_bd y)
  have hstep : Measurable fun γ₂ : MarkedConfig V σ ↦
      (markovStepMeasure V σ hm χ 0 (v 0) (fun i ↦ v i.succ) γ₂).map
        (Fin.cons (α := fun _ ↦ MarkedConfig V σ) γ₂) :=
    measurable_map_finCons (measurable_markovStepMeasure V σ hm χ 0 (v 0) (fun i ↦ v i.succ))
      (fun _ ↦ inferInstance) measurable_id
  rw [markovStepMeasure_succ] at h_int ⊢
  rw [Measure.integral_bind hstep.aemeasurable h_int]
  refine integral_congr_ae (Filter.Eventually.of_forall fun γ₂ ↦ ?_)
  dsimp only
  have hcons : Measurable (Fin.cons (α := fun _ ↦ MarkedConfig V σ) (n := 0) γ₂) :=
    measurable_pi_iff.mpr fun i ↦ by fin_cases i; exact measurable_const
  rw [markovStepMeasure_zero, integral_map hcons.aemeasurable hΦ_m.aestronglyMeasurable,
    integral_dirac]

private lemma integral_indicator_markovStepMeasure_snoc (V : SpatialTestFamily X)
    (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X)
    [IsFiniteMeasureOnCompacts χ] (G : BoundedBorelMap (MarkedConfig V σ) ℝ) :
    ∀ (k : ℕ) (t₀ : ℝ≥0) (u : Fin (k + 1) → ℝ≥0) (r : ℝ≥0)
      {B : Fin (k + 1) → Set (MarkedConfig V σ)}, (∀ i, MeasurableSet (B i)) →
      ∀ (γ₀ : MarkedConfig V σ),
        ∫ y : Fin (k + 2) → MarkedConfig V σ,
            {y | ∀ i : Fin (k + 1), y i.castSucc ∈ B i}.indicator
              (fun y ↦ G (y (Fin.last (k + 1)))) y
            ∂(markovStepMeasure V σ hm χ (k + 2) t₀ (Fin.snoc u r) γ₀) =
          ∫ y : Fin (k + 1) → MarkedConfig V σ,
            {y | ∀ i : Fin (k + 1), y i ∈ B i}.indicator
              (fun y ↦ markovBorelOp V σ hm χ (r - u (Fin.last k)) G (y (Fin.last k))) y
            ∂(markovStepMeasure V σ hm χ (k + 1) t₀ u γ₀)
  | 0, t₀, u, r, B, hB, γ₀ => by
    let S₁ : Set (Fin 2 → MarkedConfig V σ) := {y | ∀ i : Fin 1, y i.castSucc ∈ B i}
    let S₀ : Set (Fin 1 → MarkedConfig V σ) := {y | ∀ i : Fin 1, y i ∈ B i}
    have hS₁ : MeasurableSet S₁ := measurable_pi_castSucc_forall hB
    have hS₀ : MeasurableSet S₀ := measurable_pi_forall hB
    let Φ₁ : (Fin 2 → MarkedConfig V σ) → ℝ := S₁.indicator (fun y ↦ G (y (Fin.last 1)))
    let Φ₀ : (Fin 1 → MarkedConfig V σ) → ℝ :=
      S₀.indicator (fun y ↦ markovBorelOp V σ hm χ (r - u (Fin.last 0)) G (y (Fin.last 0)))
    have hΦ₁_m : Measurable Φ₁ :=
      (G.measurable.comp (measurable_pi_apply (Fin.last 1))).indicator hS₁
    have hΦ₀_m : Measurable Φ₀ :=
      ((markovBorelOp V σ hm χ (r - u (Fin.last 0)) G).measurable.comp
        (measurable_pi_apply (Fin.last 0))).indicator hS₀
    have hΦ₁_bd : ∀ y, |Φ₁ y| ≤ ‖G‖ := fun y ↦ by
      dsimp only [Φ₁]; rw [← Real.norm_eq_abs]
      exact (norm_indicator_le_norm_self _ _).trans (G.norm_coe_le_norm _)
    have hΦ₀_bd : ∀ y, |Φ₀ y| ≤ ‖markovBorelOp V σ hm χ (r - u (Fin.last 0)) G‖ := fun y ↦ by
      dsimp only [Φ₀]; rw [← Real.norm_eq_abs]
      exact (norm_indicator_le_norm_self _ _).trans
        ((markovBorelOp V σ hm χ (r - u (Fin.last 0)) G).norm_coe_le_norm _)
    let w : Fin 2 → ℝ≥0 := Fin.snoc (α := fun _ ↦ ℝ≥0) u r
    have hL_int : Integrable Φ₁ (markovStepMeasure V σ hm χ 2 t₀ w γ₀) :=
      Integrable.of_bound hΦ₁_m.aestronglyMeasurable ‖G‖ (Filter.Eventually.of_forall hΦ₁_bd)
    have hstepL : Measurable fun γ₁ : MarkedConfig V σ ↦
        (markovStepMeasure V σ hm χ 1 (w 0) (fun i ↦ w i.succ) γ₁).map
          (Fin.cons (α := fun _ ↦ MarkedConfig V σ) γ₁) :=
      measurable_map_finCons (g := id)
        (measurable_markovStepMeasure V σ hm χ 1 (w 0) (fun i ↦ w i.succ))
        (fun _ ↦ inferInstance) measurable_id
    change (∫ y, Φ₁ y ∂(markovStepMeasure V σ hm χ 2 t₀ w γ₀)) =
      ∫ y, Φ₀ y ∂(markovStepMeasure V σ hm χ 1 t₀ u γ₀)
    rw [markovStepMeasure_succ] at hL_int
    rw [markovStepMeasure_succ, Measure.integral_bind hstepL.aemeasurable hL_int,
      integral_markovStepMeasure_one V σ hm χ t₀ u γ₀ hΦ₀_m hΦ₀_bd]
    have h0 : w 0 = u 0 := by
      dsimp only [w]
      rw [show (0 : Fin 2) = (0 : Fin 1).castSucc from rfl, Fin.snoc_castSucc]
    have h1 : w ((0 : Fin 1).succ) = r := by
      dsimp only [w]
      rw [show (0 : Fin 1).succ = Fin.last 1 from rfl, Fin.snoc_last]
    rw [h0]
    refine integral_congr_ae (Filter.Eventually.of_forall fun γ₁ ↦ ?_)
    have hcons1 : Measurable (Fin.cons (α := fun _ ↦ MarkedConfig V σ) (n := 1) γ₁) :=
      measurable_pi_iff.mpr fun i ↦ Fin.cases measurable_const (fun j ↦ measurable_pi_apply j) i
    dsimp only
    rw [integral_map hcons1.aemeasurable hΦ₁_m.aestronglyMeasurable]
    change (∫ x, (Φ₁ ∘ Fin.cons (α := fun _ ↦ MarkedConfig V σ) γ₁) x
        ∂markovStepMeasure V σ hm χ 1 (u 0) (fun i ↦ w i.succ) γ₁) = _
    rw [integral_markovStepMeasure_one V σ hm χ (u 0) (fun i ↦ w i.succ) γ₁
        (hΦ₁_m.comp hcons1) fun y ↦ hΦ₁_bd (Fin.cons γ₁ y)]
    dsimp only [Function.comp_apply]
    rw [h1]
    by_cases hγ₁ : γ₁ ∈ B 0
    · have hS₀_mem : Fin.cons (α := fun _ ↦ MarkedConfig V σ) γ₁ Fin.elim0 ∈ S₀ := fun i ↦ by
        fin_cases i; simpa using hγ₁
      have hS₁_mem : ∀ γ₂,
          Fin.cons (α := fun _ ↦ MarkedConfig V σ) γ₁ (Fin.cons γ₂ Fin.elim0) ∈ S₁ :=
        fun γ₂ i ↦ by fin_cases i; simpa using hγ₁
      dsimp only [Φ₁, Φ₀]
      simp_rw [Set.indicator_of_mem (hS₁_mem _)]
      rw [Set.indicator_of_mem hS₀_mem]
      change (∫ γ₂, G γ₂ ∂transitionKernel V σ hm χ (r - u 0, γ₁)) =
        markovBorelOp V σ hm χ (r - u (Fin.last 0)) G γ₁
      rw [markovBorelOp_apply]; rfl
    · have hS₀_not : Fin.cons (α := fun _ ↦ MarkedConfig V σ) γ₁ Fin.elim0 ∉ S₀ :=
        fun h ↦ hγ₁ (by simpa using h 0)
      have hS₁_not : ∀ γ₂,
          Fin.cons (α := fun _ ↦ MarkedConfig V σ) γ₁ (Fin.cons γ₂ Fin.elim0) ∉ S₁ :=
        fun γ₂ h ↦ hγ₁ (by simpa using h 0)
      dsimp only [Φ₁, Φ₀]
      simp_rw [Set.indicator_of_notMem (hS₁_not _)]
      rw [Set.indicator_of_notMem hS₀_not]
      simp
  | k + 1, t₀, u, r, B, hB, γ₀ => by
    let S₁ : Set (Fin (k + 3) → MarkedConfig V σ) := {y | ∀ i : Fin (k + 2), y i.castSucc ∈ B i}
    let S₀ : Set (Fin (k + 2) → MarkedConfig V σ) := {y | ∀ i : Fin (k + 2), y i ∈ B i}
    have hS₁ : MeasurableSet S₁ := measurable_pi_castSucc_forall hB
    have hS₀ : MeasurableSet S₀ := measurable_pi_forall hB
    let Φ₁ : (Fin (k + 3) → MarkedConfig V σ) → ℝ :=
      S₁.indicator (fun y ↦ G (y (Fin.last (k + 2))))
    let Φ₀ : (Fin (k + 2) → MarkedConfig V σ) → ℝ :=
      S₀.indicator (fun y ↦
        markovBorelOp V σ hm χ (r - u (Fin.last (k + 1))) G (y (Fin.last (k + 1))))
    have hΦ₁_m : Measurable Φ₁ :=
      (G.measurable.comp (measurable_pi_apply (Fin.last (k + 2)))).indicator hS₁
    have hΦ₀_m : Measurable Φ₀ :=
      ((markovBorelOp V σ hm χ (r - u (Fin.last (k + 1))) G).measurable.comp
        (measurable_pi_apply (Fin.last (k + 1)))).indicator hS₀
    let w : Fin (k + 3) → ℝ≥0 := Fin.snoc (α := fun _ ↦ ℝ≥0) u r
    have hL_int : Integrable Φ₁ (markovStepMeasure V σ hm χ (k + 3) t₀ w γ₀) :=
      Integrable.of_bound hΦ₁_m.aestronglyMeasurable ‖G‖ (Filter.Eventually.of_forall fun y ↦ by
        dsimp only [Φ₁]
        exact (norm_indicator_le_norm_self _ _).trans (G.norm_coe_le_norm _))
    have hR_int : Integrable Φ₀ (markovStepMeasure V σ hm χ (k + 2) t₀ u γ₀) :=
      Integrable.of_bound hΦ₀_m.aestronglyMeasurable
        ‖markovBorelOp V σ hm χ (r - u (Fin.last (k + 1))) G‖
        (Filter.Eventually.of_forall fun y ↦ by
          dsimp only [Φ₀]
          exact (norm_indicator_le_norm_self _ _).trans
            ((markovBorelOp V σ hm χ (r - u (Fin.last (k + 1))) G).norm_coe_le_norm _))
    have hstepL : Measurable fun γ₁ : MarkedConfig V σ ↦
        (markovStepMeasure V σ hm χ (k + 2) (w 0) (fun i ↦ w i.succ) γ₁).map
          (Fin.cons (α := fun _ ↦ MarkedConfig V σ) γ₁) :=
      measurable_map_finCons (g := id)
        (measurable_markovStepMeasure V σ hm χ (k + 2) (w 0) (fun i ↦ w i.succ))
        (fun _ ↦ inferInstance) measurable_id
    have hstepR : Measurable fun γ₁ : MarkedConfig V σ ↦
        (markovStepMeasure V σ hm χ (k + 1) (u 0) (fun i ↦ u i.succ) γ₁).map
          (Fin.cons (α := fun _ ↦ MarkedConfig V σ) γ₁) :=
      measurable_map_finCons (g := id)
        (measurable_markovStepMeasure V σ hm χ (k + 1) (u 0) (fun i ↦ u i.succ))
        (fun _ ↦ inferInstance) measurable_id
    change (∫ y, Φ₁ y ∂(markovStepMeasure V σ hm χ (k + 3) t₀ w γ₀)) =
      ∫ y, Φ₀ y ∂(markovStepMeasure V σ hm χ (k + 2) t₀ u γ₀)
    rw [markovStepMeasure_succ] at hL_int hR_int
    rw [markovStepMeasure_succ, Measure.integral_bind hstepL.aemeasurable hL_int,
      markovStepMeasure_succ, Measure.integral_bind hstepR.aemeasurable hR_int]
    have h0 : w 0 = u 0 := by
      dsimp only [w]
      rw [show (0 : Fin (k + 3)) = (0 : Fin (k + 2)).castSucc from rfl, Fin.snoc_castSucc]
    rw [h0]
    refine integral_congr_ae (Filter.Eventually.of_forall fun γ₁ ↦ ?_)
    dsimp only
    have hconsL : Measurable (Fin.cons (α := fun _ ↦ MarkedConfig V σ) (n := k + 2) γ₁) :=
      measurable_pi_iff.mpr fun i ↦ Fin.cases measurable_const (fun j ↦ measurable_pi_apply j) i
    have hconsR : Measurable (Fin.cons (α := fun _ ↦ MarkedConfig V σ) (n := k + 1) γ₁) :=
      measurable_pi_iff.mpr fun i ↦ Fin.cases measurable_const (fun j ↦ measurable_pi_apply j) i
    rw [integral_map hconsL.aemeasurable hΦ₁_m.aestronglyMeasurable,
      integral_map hconsR.aemeasurable hΦ₀_m.aestronglyMeasurable]
    have hsnoc_succ : (fun i : Fin (k + 2) ↦ (Fin.snoc (α := fun _ ↦ ℝ≥0) u r) i.succ) =
        Fin.snoc (fun j : Fin (k + 1) ↦ u j.succ) r := by
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
      · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
    rw [hsnoc_succ]
    by_cases hγ₁ : γ₁ ∈ B 0
    · let S₁' : Set (Fin (k + 2) → MarkedConfig V σ) :=
        {y | ∀ j : Fin (k + 1), y j.castSucc ∈ B j.succ}
      let S₀' : Set (Fin (k + 1) → MarkedConfig V σ) := {y | ∀ j : Fin (k + 1), y j ∈ B j.succ}
      have hL_rew : (fun y : Fin (k + 2) → MarkedConfig V σ ↦ Φ₁ (Fin.cons γ₁ y)) =
          S₁'.indicator (fun y ↦ G (y (Fin.last (k + 1)))) := funext fun y ↦ by
        have hiff : Fin.cons (α := fun _ ↦ MarkedConfig V σ) γ₁ y ∈ S₁ ↔ y ∈ S₁' := by
          simp only [S₁, S₁', Set.mem_ofPred_eq]
          constructor
          · intro h j; simpa [Fin.castSucc_succ] using h j.succ
          · intro h i
            refine Fin.cases (by simpa using hγ₁) (fun j ↦ ?_) i
            simpa [Fin.castSucc_succ] using h j
        dsimp only [Φ₁]
        by_cases hy : y ∈ S₁'
        · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hiff.mpr hy)]
          change G (Fin.cons (α := fun _ ↦ MarkedConfig V σ) γ₁ y (Fin.last (k + 1)).succ) = _
          rw [Fin.cons_succ]
        · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt hiff.mp hy)]
      have hR_rew : (fun y : Fin (k + 1) → MarkedConfig V σ ↦ Φ₀ (Fin.cons γ₁ y)) =
          S₀'.indicator (fun y ↦ markovBorelOp V σ hm χ
            (r - (fun j : Fin (k + 1) ↦ u j.succ) (Fin.last k)) G (y (Fin.last k))) :=
        funext fun y ↦ by
          have hiff : Fin.cons (α := fun _ ↦ MarkedConfig V σ) γ₁ y ∈ S₀ ↔ y ∈ S₀' := by
            simp only [S₀, S₀', Set.mem_ofPred_eq]
            exact ⟨fun h j ↦ by simpa using h j.succ,
              fun h i ↦ Fin.cases (by simpa using hγ₁) (fun j ↦ by simpa using h j) i⟩
          dsimp only [Φ₀]
          by_cases hy : y ∈ S₀'
          · rw [Set.indicator_of_mem hy, Set.indicator_of_mem (hiff.mpr hy)]
            change markovBorelOp V σ hm χ (r - u (Fin.last k).succ) G
              (Fin.cons (α := fun _ ↦ MarkedConfig V σ) γ₁ y (Fin.last k).succ) = _
            rw [Fin.cons_succ]
          · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (mt hiff.mp hy)]
      rw [hL_rew, hR_rew]
      exact integral_indicator_markovStepMeasure_snoc V σ hm χ G k (u 0)
        (fun j ↦ u j.succ) r (fun j ↦ hB j.succ) γ₁
    · have hL_zero : ∀ y : Fin (k + 2) → MarkedConfig V σ, Φ₁ (Fin.cons γ₁ y) = 0 := fun y ↦ by
        have hnot : Fin.cons (α := fun _ ↦ MarkedConfig V σ) γ₁ y ∉ S₁ :=
          fun h ↦ hγ₁ (by simpa using h 0)
        dsimp only [Φ₁]; rw [Set.indicator_of_notMem hnot]
      have hR_zero : ∀ y : Fin (k + 1) → MarkedConfig V σ, Φ₀ (Fin.cons γ₁ y) = 0 := fun y ↦ by
        have hnot : Fin.cons (α := fun _ ↦ MarkedConfig V σ) γ₁ y ∉ S₀ :=
          fun h ↦ hγ₁ (by simpa using h 0)
        dsimp only [Φ₀]; rw [Set.indicator_of_notMem hnot]
      simp [hL_zero, hR_zero]

private def agePopCylinders (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (m : X → ℝ≥0 → ℝ) (s : ℝ≥0) : Set (Set (AgePopOmega V σ)) :=
  {A | ∃ (n : ℕ) (u : Fin n → ℝ≥0), Monotone u ∧ (∀ i, u i ≤ s) ∧
    ∃ B : Fin n → Set (MarkedConfig V σ), (∀ i, MeasurableSet (B i)) ∧
      A = {ω | ∀ i, agePopProcess V σ m (u i) ω ∈ B i}}

private lemma isPiSystem_agePopCylinders (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    (m : X → ℝ≥0 → ℝ) (s : ℝ≥0) : IsPiSystem (agePopCylinders V σ m s) := by
  classical
  rintro A₁ ⟨n₁, u₁, _, hu₁_le, B₁, hB₁, rfl⟩ A₂ ⟨n₂, u₂, _, hu₂_le, B₂, hB₂, rfl⟩ _
  let J : Finset ℝ≥0 := Finset.image u₁ Finset.univ ∪ Finset.image u₂ Finset.univ
  let eJ : Fin J.card ≃o J := J.orderIsoOfFin rfl
  let u : Fin J.card → ℝ≥0 := fun k ↦ (eJ k : ℝ≥0)
  let B : Fin J.card → Set (MarkedConfig V σ) := fun k ↦
    (⋂ i : Fin n₁, if u₁ i = u k then B₁ i else Set.univ) ∩
    (⋂ j : Fin n₂, if u₂ j = u k then B₂ j else Set.univ)
  refine ⟨J.card, u, fun _ _ hij ↦ Subtype.coe_le_coe.mpr (eJ.monotone hij),
    fun k ↦ ?_, B, fun k ↦ ?_, ?_⟩
  · have hk : u k ∈ J := (eJ k).2
    rcases Finset.mem_union.mp hk with h | h <;>
      · rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
        rw [← hi]
        first | exact hu₁_le i | exact hu₂_le i
  · refine (MeasurableSet.iInter fun i ↦ ?_).inter (MeasurableSet.iInter fun j ↦ ?_)
    · split_ifs; exacts [hB₁ i, MeasurableSet.univ]
    · split_ifs; exacts [hB₂ j, MeasurableSet.univ]
  · ext ω
    dsimp only [B]
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩ k
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · split_ifs with hi
        · exact hi ▸ h1 i
        · exact Set.mem_univ _
      · split_ifs with hj
        · exact hj ▸ h2 j
        · exact Set.mem_univ _
    · intro h
      refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
      · have hiJ : u₁ i ∈ J :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
        let k : Fin J.card := eJ.symm ⟨u₁ i, hiJ⟩
        have huk : u₁ i = u k := by simp [u, k]
        simpa [huk] using (h k).1 i
      · have hjJ : u₂ j ∈ J :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
        let k : Fin J.card := eJ.symm ⟨u₂ j, hjJ⟩
        have huk : u₂ j = u k := by simp [u, k]
        simpa [huk] using (h k).2 j

private lemma agePopFiltration_eq_generateFrom_cylinders (V : SpatialTestFamily X)
    (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (s : ℝ≥0) :
    agePopFiltration V σ hm s = MeasurableSpace.generateFrom (agePopCylinders V σ m s) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · rw [agePopFiltration_def]
    refine iSup₂_le fun t (ht : t ≤ s) E hE ↦ ?_
    rcases hE with ⟨E', hE', rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom ⟨1, fun _ ↦ t, fun _ _ _ ↦ le_rfl,
      fun _ ↦ ht, fun _ ↦ E', fun _ ↦ hE', by ext ω; simp⟩
  · rintro _ ⟨n, u, _, hu_le, B, hB, rfl⟩
    have heq : {ω : AgePopOmega V σ | ∀ i, agePopProcess V σ m (u i) ω ∈ B i} =
        ⋂ i : Fin n, (agePopProcess V σ m (u i)) ⁻¹' B i := by ext ω; simp
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      (adapted_agePopProcess V σ hm (u i)).mono
        ((agePopFiltration V σ hm).mono (hu_le i)) le_rfl (hB i)

/-- Markov conditioning property of `agePopProcess V σ m` wrt `agePopFiltration V σ hm`:
for all `s ≤ r`, `A ∈ agePopFiltration V σ hm s`, and `G ∈ B_b(MarkedConfig V σ)`,
$\int_A G(\mathcal{X}(r))\, dP = \int_A (P_{r - s} G)(\mathcal{X}(s))\, dP$. -/
theorem setIntegral_agePopProcess_eq_markovBorelOp (V : SpatialTestFamily X)
    (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X)
    [IsFiniteMeasureOnCompacts χ] (μ₀ : Measure (MarkedConfig V σ)) [IsProbabilityMeasure μ₀]
    {s r : ℝ≥0} (hsr : s ≤ r) {A : Set (AgePopOmega V σ)}
    (hA : MeasurableSet[agePopFiltration V σ hm s] A)
    (G : BoundedBorelMap (MarkedConfig V σ) ℝ) :
    ∫ ω in A, G (agePopProcess V σ m r ω) ∂(agePopMeasure V σ χ μ₀) =
      ∫ ω in A, markovBorelOp V σ hm χ (r - s) G (agePopProcess V σ m s ω)
        ∂(agePopMeasure V σ χ μ₀) := by
  let P := agePopMeasure V σ χ μ₀
  let 𝒳 := agePopProcess V σ m
  let ℱ := agePopFiltration V σ hm
  let ΦL : AgePopOmega V σ → ℝ := fun ω ↦ G (𝒳 r ω)
  let ΦR : AgePopOmega V σ → ℝ := fun ω ↦ markovBorelOp V σ hm χ (r - s) G (𝒳 s ω)
  have hΦL_m : Measurable ΦL := G.measurable.comp (measurable_agePopProcess_eval V σ hm r)
  have hΦR_m : Measurable ΦR :=
    (markovBorelOp V σ hm χ (r - s) G).measurable.comp (measurable_agePopProcess_eval V σ hm s)
  have hΦL_int : Integrable ΦL P :=
    Integrable.of_bound hΦL_m.aestronglyMeasurable ‖G‖
      (Filter.Eventually.of_forall fun ω ↦ G.norm_coe_le_norm (𝒳 r ω))
  have hΦR_int : Integrable ΦR P :=
    Integrable.of_bound hΦR_m.aestronglyMeasurable ‖markovBorelOp V σ hm χ (r - s) G‖
      (Filter.Eventually.of_forall fun ω ↦
        (markovBorelOp V σ hm χ (r - s) G).norm_coe_le_norm (𝒳 s ω))
  have h_cyl : ∀ C ∈ agePopCylinders V σ m s,
      ∫ ω in C, ΦL ω ∂P = ∫ ω in C, ΦR ω ∂P := by
    rintro C ⟨n, u, hu, hu_le, B, hB, rfl⟩
    let u₁ : Fin (n + 1) → ℝ≥0 := Fin.snoc u s
    let B₁ : Fin (n + 1) → Set (MarkedConfig V σ) := Fin.snoc B Set.univ
    have hu₁ : Monotone u₁ := monotone_snoc_of_le hu hu_le
    have hB₁ : ∀ j : Fin (n + 1), MeasurableSet (B₁ j) := fun j ↦
      Fin.lastCases (by simp [B₁])
        (fun i ↦ by simpa [B₁] using hB i) j
    let u₂ : Fin (n + 2) → ℝ≥0 := Fin.snoc u₁ r
    have hu₂ : Monotone u₂ := monotone_snoc_of_le hu₁ fun j ↦
      Fin.lastCases (by simpa [u₁] using hsr)
        (fun i ↦ by simpa [u₁] using (hu_le i).trans hsr) j
    have hC_eq : {ω : AgePopOmega V σ | ∀ i, 𝒳 (u i) ω ∈ B i} =
        {ω : AgePopOmega V σ | ∀ j, 𝒳 (u₁ j) ω ∈ B₁ j} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      exact ⟨fun h j ↦ Fin.lastCases (by simp [B₁]) (fun i ↦ by simpa [u₁, B₁] using h i) j,
        fun h i ↦ by simpa [u₁, B₁] using h i.castSucc⟩
    have hC_meas : MeasurableSet {ω : AgePopOmega V σ | ∀ j, 𝒳 (u₁ j) ω ∈ B₁ j} := by
      have heq : {ω : AgePopOmega V σ | ∀ j, 𝒳 (u₁ j) ω ∈ B₁ j} =
          ⋂ j : Fin (n + 1), (𝒳 (u₁ j)) ⁻¹' B₁ j := by ext ω; simp
      rw [heq]
      exact MeasurableSet.iInter fun j ↦ (measurable_agePopProcess_eval V σ hm (u₁ j)) (hB₁ j)
    let S₁ : Set (Fin (n + 2) → MarkedConfig V σ) :=
      {y | ∀ j : Fin (n + 1), y j.castSucc ∈ B₁ j}
    let S₀ : Set (Fin (n + 1) → MarkedConfig V σ) := {y | ∀ j : Fin (n + 1), y j ∈ B₁ j}
    have hS₁ : MeasurableSet S₁ := measurable_pi_castSucc_forall hB₁
    have hS₀ : MeasurableSet S₀ := measurable_pi_forall hB₁
    have hmap2 : Measurable (fun ω (k : Fin (n + 2)) ↦ 𝒳 (u₂ k) ω) :=
      measurable_pi_iff.mpr fun k ↦ measurable_agePopProcess_eval V σ hm (u₂ k)
    have hmap1 : Measurable (fun ω (j : Fin (n + 1)) ↦ 𝒳 (u₁ j) ω) :=
      measurable_pi_iff.mpr fun j ↦ measurable_agePopProcess_eval V σ hm (u₁ j)
    have hL_ind : ∫ ω in {ω | ∀ i, 𝒳 (u i) ω ∈ B i}, ΦL ω ∂P =
        ∫ y : Fin (n + 2) → MarkedConfig V σ,
          S₁.indicator (fun y ↦ G (y (Fin.last (n + 1)))) y
          ∂(P.map fun ω k ↦ 𝒳 (u₂ k) ω) := by
      have hmS₁ : AEStronglyMeasurable
          (S₁.indicator fun y : Fin (n + 2) → MarkedConfig V σ ↦ G (y (Fin.last (n + 1))))
          (P.map fun ω k ↦ 𝒳 (u₂ k) ω) :=
        ((G.measurable.comp (measurable_pi_apply (Fin.last (n + 1)))).indicator
          hS₁).aestronglyMeasurable
      rw [hC_eq, ← integral_indicator hC_meas, integral_map hmap2.aemeasurable hmS₁]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      have hiff : (∀ j : Fin (n + 1), 𝒳 (u₁ j) ω ∈ B₁ j) ↔
          (fun k : Fin (n + 2) ↦ 𝒳 (u₂ k) ω) ∈ S₁ := by
        simp [S₁, u₂]
      by_cases hω : ∀ j : Fin (n + 1), 𝒳 (u₁ j) ω ∈ B₁ j
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hiff.mp hω)]
        simp [ΦL, u₂]
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (mt hiff.mpr hω)]
    have hR_ind : ∫ ω in {ω | ∀ i, 𝒳 (u i) ω ∈ B i}, ΦR ω ∂P =
        ∫ y : Fin (n + 1) → MarkedConfig V σ,
          S₀.indicator (fun y ↦
            markovBorelOp V σ hm χ (r - u₁ (Fin.last n)) G (y (Fin.last n))) y
          ∂(P.map fun ω j ↦ 𝒳 (u₁ j) ω) := by
      have hmS₀ : AEStronglyMeasurable
          (S₀.indicator fun y : Fin (n + 1) → MarkedConfig V σ ↦
            markovBorelOp V σ hm χ (r - u₁ (Fin.last n)) G (y (Fin.last n)))
          (P.map fun ω j ↦ 𝒳 (u₁ j) ω) :=
        (((markovBorelOp V σ hm χ (r - u₁ (Fin.last n)) G).measurable.comp
          (measurable_pi_apply (Fin.last n))).indicator hS₀).aestronglyMeasurable
      rw [hC_eq, ← integral_indicator hC_meas, integral_map hmap1.aemeasurable hmS₀]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      have hiff : (∀ j : Fin (n + 1), 𝒳 (u₁ j) ω ∈ B₁ j) ↔
          (fun j : Fin (n + 1) ↦ 𝒳 (u₁ j) ω) ∈ S₀ := Iff.rfl
      by_cases hω : ∀ j : Fin (n + 1), 𝒳 (u₁ j) ω ∈ B₁ j
      · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hiff.mp hω)]
        simp [ΦR, u₁]
      · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (mt hiff.mpr hω)]
    rw [hL_ind, hR_ind, map_agePopProcess_eq_markovFinLaw V σ hm χ μ₀ hu₂,
      map_agePopProcess_eq_markovFinLaw V σ hm χ μ₀ hu₁]
    have hprob2 : IsProbabilityMeasure
        (μ₀.bind fun γ₀ ↦ markovStepMeasure V σ hm χ (n + 2) 0 u₂ γ₀) := by
      rw [← markovFinLaw_def]; infer_instance
    have hprob1 : IsProbabilityMeasure
        (μ₀.bind fun γ₀ ↦ markovStepMeasure V σ hm χ (n + 1) 0 u₁ γ₀) := by
      rw [← markovFinLaw_def]; infer_instance
    rw [markovFinLaw_def, markovFinLaw_def]
    have h_int2 : Integrable (S₁.indicator fun y ↦ G (y (Fin.last (n + 1))))
        (μ₀.bind fun γ₀ ↦ markovStepMeasure V σ hm χ (n + 2) 0 u₂ γ₀) :=
      Integrable.of_bound
        ((G.measurable.comp (measurable_pi_apply (Fin.last (n + 1)))).indicator
          hS₁).aestronglyMeasurable ‖G‖
        (Filter.Eventually.of_forall fun y ↦
          (norm_indicator_le_norm_self _ _).trans (G.norm_coe_le_norm _))
    have h_int1 : Integrable (S₀.indicator fun y ↦
          markovBorelOp V σ hm χ (r - u₁ (Fin.last n)) G (y (Fin.last n)))
        (μ₀.bind fun γ₀ ↦ markovStepMeasure V σ hm χ (n + 1) 0 u₁ γ₀) :=
      Integrable.of_bound
        (((markovBorelOp V σ hm χ (r - u₁ (Fin.last n)) G).measurable.comp
          (measurable_pi_apply (Fin.last n))).indicator hS₀).aestronglyMeasurable
        ‖markovBorelOp V σ hm χ (r - u₁ (Fin.last n)) G‖
        (Filter.Eventually.of_forall fun y ↦
          (norm_indicator_le_norm_self _ _).trans
            ((markovBorelOp V σ hm χ (r - u₁ (Fin.last n)) G).norm_coe_le_norm _))
    rw [Measure.integral_bind (measurable_markovStepMeasure V σ hm χ (n + 2) 0 u₂).aemeasurable
        h_int2,
      Measure.integral_bind (measurable_markovStepMeasure V σ hm χ (n + 1) 0 u₁).aemeasurable
        h_int1]
    refine integral_congr_ae (Filter.Eventually.of_forall fun γ₀ ↦ ?_)
    exact integral_indicator_markovStepMeasure_snoc V σ hm χ G n 0 u₁ r hB₁ γ₀
  have h_univ : ∫ ω, ΦL ω ∂P = ∫ ω, ΦR ω ∂P := by
    have huniv_cyl : Set.univ ∈ agePopCylinders V σ m s :=
      ⟨0, Fin.elim0, fun a ↦ Fin.elim0 a, fun i ↦ Fin.elim0 i, Fin.elim0, fun i ↦ Fin.elim0 i,
        by ext ω; simp⟩
    simpa [Measure.restrict_univ] using h_cyl Set.univ huniv_cyl
  refine MeasurableSpace.induction_on_inter
    (C := fun t _ ↦ ∫ ω in t, ΦL ω ∂P = ∫ ω in t, ΦR ω ∂P)
    (agePopFiltration_eq_generateFrom_cylinders V σ hm s)
    (isPiSystem_agePopCylinders V σ m s) (by simp) h_cyl
    (fun t htm ih ↦ ?_) (fun f hdisj hfm ih ↦ ?_) A hA
  · have htm' : MeasurableSet t := ℱ.le s t htm
    rw [setIntegral_compl htm' hΦL_int, setIntegral_compl htm' hΦR_int, h_univ, ih]
  · have hfm' : ∀ i, MeasurableSet (f i) := fun i ↦ ℱ.le s (f i) (hfm i)
    rw [integral_iUnion hfm' hdisj hΦL_int.integrableOn,
      integral_iUnion hfm' hdisj hΦR_int.integrableOn]
    simp_rw [ih]

private lemma intervalIntegral_shift_eq_sub_agePop (V : SpatialTestFamily X) (σ : AgeExponentSeq)
    {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (G : BoundedBorelMap (MarkedConfig V σ) ℝ)
    (s : ℝ≥0) {t : ℝ≥0} (hst : s ≤ t) (ω : AgePopOmega V σ) :
    (∫ r in (0 : ℝ)..(t : ℝ), G (agePopProcess V σ m (Real.toNNReal r) ω)) -
        ∫ r in (0 : ℝ)..(s : ℝ), G (agePopProcess V σ m (Real.toNNReal r) ω) =
      ∫ u in (0 : ℝ)..((t - s : ℝ≥0) : ℝ),
        G (agePopProcess V σ m (s + Real.toNNReal u) ω) := by
  let φ : ℝ → ℝ := fun r ↦ G (agePopProcess V σ m (Real.toNNReal r) ω)
  have hφ_meas : Measurable φ :=
    G.measurable.comp ((measurable_uncurry_agePopProcess V σ hm).comp
      (continuous_real_toNNReal.measurable.prodMk measurable_const))
  have hφ_int : ∀ a b : ℝ, IntervalIntegrable φ volume a b := fun a b ↦
    (intervalIntegrable_const (c := ‖G‖)).mono_fun' hφ_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun r ↦ by
        simpa [Real.norm_eq_abs, φ] using
          G.norm_coe_le_norm (agePopProcess V σ m (Real.toNNReal r) ω))
  have hcongr : ∫ u in (0 : ℝ)..((t - s : ℝ≥0) : ℝ),
        G (agePopProcess V σ m (s + Real.toNNReal u) ω) =
      ∫ u in (0 : ℝ)..((t - s : ℝ≥0) : ℝ), φ ((s : ℝ) + u) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (t - s).coe_nonneg] at hu
    have hnn : s + Real.toNNReal u = Real.toNNReal ((s : ℝ) + u) :=
      NNReal.eq (by simp [NNReal.coe_add, Real.coe_toNNReal u hu.1, add_nonneg s.coe_nonneg hu.1])
    dsimp only [φ]
    rw [hnn]
  have hs_add : (s : ℝ) + ((t - s : ℝ≥0) : ℝ) = (t : ℝ) := by
    rw [← NNReal.coe_add, add_tsub_cancel_of_le hst]
  rw [hcongr, intervalIntegral.integral_comp_add_left φ (s : ℝ), add_zero, hs_add]
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hφ_int 0 (s : ℝ)) (hφ_int (s : ℝ) (t : ℝ))
  linarith

/-- Explicit Markov realization `(agePopMeasure V σ χ μ₀, agePopFiltration V σ hm,
agePopProcess V σ m)` solves the martingale problem `IsAgeStructuredMartingaleProblemInitial` for
`(L, 𝒟(L), μ₀)` (`arXiv:2112.04992v1`, Theorem 4.3 `\label{1tm}`). -/
theorem isAgeStructuredMartingaleProblemInitial_agePopProcess (V : SpatialTestFamily X)
    (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m) (χ : Measure X)
    [IsFiniteMeasureOnCompacts χ] (μ₀ : Measure (MarkedConfig V σ)) [IsProbabilityMeasure μ₀] :
    IsAgeStructuredMartingaleProblemInitial V σ hm χ μ₀
      (agePopFiltration V σ hm) (agePopProcess V σ m) (agePopMeasure V σ χ μ₀) := by
  rw [isAgeStructuredMartingaleProblemInitial_def,
    isAgeStructuredMartingaleSolution_iff_martingale_sub]
  refine ⟨⟨inferInstance, measurable_uncurry_agePopProcess V σ hm,
      adapted_agePopProcess V σ hm, measurable_integral_agePopProcess V σ hm, fun F ↦ ?_⟩,
    map_agePopProcess_zero V σ m χ μ₀⟩
  let P := agePopMeasure V σ χ μ₀
  let 𝒳 := agePopProcess V σ m
  let ℱ := agePopFiltration V σ hm
  let Fb : BoundedBorelMap (MarkedConfig V σ) ℝ :=
    (F : ↥(kolmogorovBanachSpace V σ hm χ))
  let LFb : BoundedBorelMap (MarkedConfig V σ) ℝ :=
    (kolmogorovOpPMap V σ hm χ F : ↥(kolmogorovBanachSpace V σ hm χ))
  let M : ℝ≥0 → AgePopOmega V σ → ℝ := fun t ω ↦
    Fb (𝒳 t ω) - ∫ u in (0 : ℝ)..(t : ℝ), LFb (𝒳 (Real.toNNReal u) ω)
  have hM_adp : StronglyAdapted ℱ M := fun t ↦
    ((Fb.measurable.comp (adapted_agePopProcess V σ hm t)).stronglyMeasurable).sub
      (measurable_integral_agePopProcess V σ hm t LFb).stronglyMeasurable
  have hM_bd : ∀ (t : ℝ≥0) (ω : AgePopOmega V σ), ‖M t ω‖ ≤ ‖Fb‖ + (t : ℝ) * ‖LFb‖ := fun t ω ↦ by
    dsimp only [M]
    rw [Real.norm_eq_abs]
    have h1 : |Fb (𝒳 t ω)| ≤ ‖Fb‖ := by
      simpa [Real.norm_eq_abs] using Fb.norm_coe_le_norm (𝒳 t ω)
    have h2 : |∫ u in (0 : ℝ)..(t : ℝ), LFb (𝒳 (Real.toNNReal u) ω)| ≤ (t : ℝ) * ‖LFb‖ := by
      have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (t : ℝ))
        (C := ‖LFb‖) fun u _ ↦ LFb.norm_coe_le_norm (𝒳 (Real.toNNReal u) ω)
      simpa [Real.norm_eq_abs, sub_zero, abs_of_nonneg t.coe_nonneg, mul_comm] using hle
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  have hM_int : ∀ t : ℝ≥0, Integrable (M t) P := fun t ↦
    Integrable.of_bound ((hM_adp t).mono (ℱ.le t)).aestronglyMeasurable
      (‖Fb‖ + (t : ℝ) * ‖LFb‖) (Filter.Eventually.of_forall (hM_bd t))
  refine ⟨hM_adp, fun s t hst ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le s) (hM_int t)
    (fun A _ _ ↦ (hM_int s).integrableOn) (fun A hA _ ↦ ?_)
    (hM_adp s).aestronglyMeasurable).symm
  have hFb_int : ∀ r : ℝ≥0, Integrable (fun ω ↦ Fb (𝒳 r ω)) (P.restrict A) := fun r ↦
    (Integrable.of_bound
      (Fb.measurable.comp (measurable_agePopProcess_eval V σ hm r)).aestronglyMeasurable
      ‖Fb‖ (Filter.Eventually.of_forall fun ω ↦ Fb.norm_coe_le_norm (𝒳 r ω))).integrableOn
  have hInt_int : ∀ r : ℝ≥0,
      Integrable (fun ω ↦ ∫ u in (0 : ℝ)..(r : ℝ), LFb (𝒳 (Real.toNNReal u) ω))
        (P.restrict A) := fun r ↦
    (Integrable.of_bound
      ((measurable_integral_agePopProcess V σ hm r LFb).mono
        (ℱ.le r) le_rfl).aestronglyMeasurable
      ((r : ℝ) * ‖LFb‖) (Filter.Eventually.of_forall fun ω ↦ by
        have hle := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (0 : ℝ)) (b := (r : ℝ)) (C := ‖LFb‖) fun u _ ↦
            LFb.norm_coe_le_norm (𝒳 (Real.toNNReal u) ω)
        simpa [sub_zero, abs_of_nonneg r.coe_nonneg, mul_comm] using hle)).integrableOn
  let Φlin : ↥(kolmogorovBanachSpace V σ hm χ) →ₗ[ℝ] ℝ :=
    { toFun := fun G ↦ ∫ ω in A, (G : BoundedBorelMap (MarkedConfig V σ) ℝ) (𝒳 s ω) ∂P
      map_add' := fun G₁ G₂ ↦ by
        have hi : ∀ G : ↥(kolmogorovBanachSpace V σ hm χ),
            Integrable (fun ω ↦ (G : BoundedBorelMap (MarkedConfig V σ) ℝ) (𝒳 s ω))
              (P.restrict A) := fun G ↦
          (Integrable.of_bound
            ((G : BoundedBorelMap (MarkedConfig V σ) ℝ).measurable.comp
              (measurable_agePopProcess_eval V σ hm s)).aestronglyMeasurable ‖G‖
            (Filter.Eventually.of_forall fun ω ↦
              (G : BoundedBorelMap (MarkedConfig V σ) ℝ).norm_coe_le_norm (𝒳 s ω))).integrableOn
        exact integral_add (hi G₁) (hi G₂)
      map_smul' := fun c G ↦ by
        change ∫ ω in A, c * (G : BoundedBorelMap (MarkedConfig V σ) ℝ) (𝒳 s ω) ∂P =
          c * ∫ ω in A, (G : BoundedBorelMap (MarkedConfig V σ) ℝ) (𝒳 s ω) ∂P
        exact integral_const_mul c _ }
  have hΦlin_bd : ∀ G : ↥(kolmogorovBanachSpace V σ hm χ), ‖Φlin G‖ ≤ 1 * ‖G‖ := fun G ↦ by
    change ‖∫ ω in A, (G : BoundedBorelMap (MarkedConfig V σ) ℝ) (𝒳 s ω) ∂P‖ ≤ 1 * ‖G‖
    rw [one_mul]
    have h_le : ‖∫ ω in A, (G : BoundedBorelMap (MarkedConfig V σ) ℝ) (𝒳 s ω) ∂P‖ ≤
        ∫ _ in A, ‖G‖ ∂P :=
      (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (integrable_const ‖G‖).integrableOn (Filter.Eventually.of_forall fun ω ↦
          (G : BoundedBorelMap (MarkedConfig V σ) ℝ).norm_coe_le_norm (𝒳 s ω)))
    refine h_le.trans ?_
    rw [setIntegral_const, smul_eq_mul]
    exact mul_le_of_le_one_left (norm_nonneg G) <| by
      simpa [measureReal_def] using ENNReal.toReal_le_of_le_ofReal zero_le_one
        (by simpa using (prob_le_one (μ := P) (s := A)))
  let Φ_A : ↥(kolmogorovBanachSpace V σ hm χ) →L[ℝ] ℝ :=
    { toLinearMap := Φlin
      cont := AddMonoidHomClass.continuous_of_bound Φlin 1 hΦlin_bd }
  have hc : Continuous fun u : ℝ ↦
      markovObsSemigroup V σ hm χ (Real.toNNReal u) (kolmogorovOpPMap V σ hm χ F) :=
    ((markovObsSemigroup V σ hm χ).toStronglyContinuousSemigroup.continuous_realOperator_apply
      (kolmogorovOpPMap V σ hm χ F)).congr fun u ↦ by
        rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]; rfl
  have hcomm := Φ_A.intervalIntegral_comp_comm
    (hc.intervalIntegrable (μ := volume) 0 ((t - s : ℝ≥0) : ℝ))
  have hsub_Φ := congrArg Φ_A (markovObsSemigroup_sub_eq_intervalIntegral V σ hm χ F (t - s))
  rw [map_sub, ← hcomm] at hsub_Φ
  have hΦ_apply : ∀ G : ↥(kolmogorovBanachSpace V σ hm χ),
      Φ_A G = ∫ ω in A, (G : BoundedBorelMap (MarkedConfig V σ) ℝ) (𝒳 s ω) ∂P := fun _ ↦ rfl
  have hL_sem : ∫ ω in A, Fb (𝒳 t ω) ∂P - ∫ ω in A, Fb (𝒳 s ω) ∂P =
      ∫ u in (0 : ℝ)..((t - s : ℝ≥0) : ℝ),
        ∫ ω in A, markovBorelOp V σ hm χ (Real.toNNReal u) LFb (𝒳 s ω) ∂P := by
    rw [setIntegral_agePopProcess_eq_markovBorelOp V σ hm χ μ₀ hst hA Fb]
    have hL_eq : Φ_A (markovObsSemigroup V σ hm χ (t - s)
          (F : ↥(kolmogorovBanachSpace V σ hm χ))) =
        ∫ ω in A, markovBorelOp V σ hm χ (t - s) Fb (𝒳 s ω) ∂P := by
      rw [hΦ_apply, markovObsSemigroup_apply]
    have hF_eq : Φ_A (F : ↥(kolmogorovBanachSpace V σ hm χ)) = ∫ ω in A, Fb (𝒳 s ω) ∂P := rfl
    rw [← hL_eq, ← hF_eq, hsub_Φ]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [hΦ_apply, markovObsSemigroup_apply]
  let μI : Measure ℝ := volume.restrict (Set.Ioc 0 ((t - s : ℝ≥0) : ℝ))
  have hfin_I : IsFiniteMeasure μI :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let Ψ : AgePopOmega V σ → ℝ → ℝ := fun ω u ↦ LFb (𝒳 (s + Real.toNNReal u) ω)
  have hΨ_meas : Measurable (Function.uncurry Ψ) :=
    LFb.measurable.comp ((measurable_uncurry_agePopProcess V σ hm).comp
      ((measurable_const.add (continuous_real_toNNReal.measurable.comp measurable_snd)).prodMk
        measurable_fst))
  have hΨ_int : Integrable (Function.uncurry Ψ) ((P.restrict A).prod μI) :=
    Integrable.of_bound hΨ_meas.aestronglyMeasurable ‖LFb‖
      (Filter.Eventually.of_forall fun p ↦ LFb.norm_coe_le_norm _)
  have hswap := integral_integral_swap hΨ_int
  have hR_sem : (∫ ω in A, (∫ u in (0 : ℝ)..(t : ℝ), LFb (𝒳 (Real.toNNReal u) ω)) ∂P) -
      (∫ ω in A, (∫ u in (0 : ℝ)..(s : ℝ), LFb (𝒳 (Real.toNNReal u) ω)) ∂P) =
      ∫ u in (0 : ℝ)..((t - s : ℝ≥0) : ℝ),
        ∫ ω in A, markovBorelOp V σ hm χ (Real.toNNReal u) LFb (𝒳 s ω) ∂P := by
    rw [← integral_sub (hInt_int t) (hInt_int s)]
    have hrew : (fun ω : AgePopOmega V σ ↦
          (∫ u in (0 : ℝ)..(t : ℝ), LFb (𝒳 (Real.toNNReal u) ω)) -
            ∫ u in (0 : ℝ)..(s : ℝ), LFb (𝒳 (Real.toNNReal u) ω)) =
        fun ω ↦ ∫ u in (0 : ℝ)..((t - s : ℝ≥0) : ℝ), Ψ ω u := funext fun ω ↦
      intervalIntegral_shift_eq_sub_agePop V σ hm LFb s hst ω
    rw [hrew]
    have hL_sw : (∫ ω in A, (∫ u in (0 : ℝ)..((t - s : ℝ≥0) : ℝ), Ψ ω u) ∂P) =
        ∫ ω, ∫ u, Ψ ω u ∂μI ∂(P.restrict A) :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω ↦
        intervalIntegral.integral_of_le (t - s).coe_nonneg)
    have hR_sw : (∫ u, ∫ ω, Ψ ω u ∂(P.restrict A) ∂μI) =
        ∫ u in (0 : ℝ)..((t - s : ℝ≥0) : ℝ),
          ∫ ω in A, markovBorelOp V σ hm χ (Real.toNNReal u) LFb (𝒳 s ω) ∂P := by
      dsimp only [μI]
      rw [← intervalIntegral.integral_of_le (t - s).coe_nonneg]
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have heq_sub : (s + Real.toNNReal u) - s = Real.toNNReal u := add_tsub_cancel_left s _
      simpa [Ψ, heq_sub] using setIntegral_agePopProcess_eq_markovBorelOp V σ hm χ μ₀
        (le_self_add : s ≤ s + Real.toNNReal u) hA LFb
    exact hL_sw.trans (hswap.trans hR_sw)
  dsimp only [M]
  rw [integral_sub (hFb_int t) (hInt_int t), integral_sub (hFb_int s) (hInt_int s)]
  have hdiff := hL_sem.trans hR_sem.symm
  linarith

end MarkovPropertyAndMartingale

section Existence

universe u

/-- Existence of a solution to the martingale problem for `(L, 𝒟(L), μ₀)` (`\label{Jundf}`,
Theorem 4.3 `\label{1tm}`). -/
theorem exists_isAgeStructuredMartingaleProblemInitial {X : Type u} [TopologicalSpace X]
    [PolishSpace X] [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (V : SpatialTestFamily X) (σ : AgeExponentSeq) {m : X → ℝ≥0 → ℝ} (hm : IsDepartureRate m)
    (χ : Measure X) [IsFiniteMeasureOnCompacts χ] (μ₀ : Measure (MarkedConfig V σ))
    [IsProbabilityMeasure μ₀] :
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (ℱ : Filtration ℝ≥0 ‹_›)
      (𝒳 : ℝ≥0 → Ω → MarkedConfig V σ) (P : Measure Ω),
      IsAgeStructuredMartingaleProblemInitial V σ hm χ μ₀ ℱ 𝒳 P :=
  ⟨AgePopOmega V σ, inferInstance, agePopFiltration V σ hm, agePopProcess V σ m,
    agePopMeasure V σ χ μ₀, isAgeStructuredMartingaleProblemInitial_agePopProcess V σ hm χ μ₀⟩

end Existence

end

end Papers.arxiv_2112_04992
