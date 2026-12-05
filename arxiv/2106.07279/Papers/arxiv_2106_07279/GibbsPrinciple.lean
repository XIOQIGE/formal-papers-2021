module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicola Kistler, Giulia Sebastiani, "On a
   nonhierarchical generalization of the Perceptron GREM", arXiv:2106.07279,
   https://arxiv.org/abs/2106.07279, DOI: https://doi.org/10.1016/j.spa.2023.05.008. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07279.GibbsCounting

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.EReal.Operations
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Boltzmann-Gibbs Variational Principles for Nonhierarchical and Chain Models

Almost-sure convergence of the finite-volume free energies `freeEnergy X M φ` and
`chainFreeEnergy T Y M φ` to the Boltzmann-Gibbs variational values `gibbsValue n μ φ`
(Theorem 2.1, `teor_Gibbs`) and `chainGibbsValue n μ T φ` (Bolthausen-Kistler 2012,
Theorem 2.3), together with their `EReal` representations in terms of the quenched rate functions
`quenchedRate` and `chainQuenchedRate`.

## Main declarations

- `gibbsValue_eq_iSup_quenchedRate`, `chainGibbsValue_eq_iSup_chainQuenchedRate`:
  equivalence between the real-valued `sSup` over feasible sets and the `EReal` supremum over
  all probability measures with the quenched rate penalty.
- `ae_tendsto_freeEnergy_succ`, `ae_tendsto_freeEnergy`:
  Theorem 2.1, almost-sure convergence `F_N(\phi) \to f(\phi)`.
- `ae_tendsto_chainFreeEnergy_succ`, `ae_tendsto_chainFreeEnergy`:
  Bolthausen-Kistler 2012 Theorem 2.3, almost-sure convergence `F^T_N(\phi) \to f^T(\phi)`.

## Source correspondence

`main.tex` (`arXiv:2106.07279v1`):
- Section 2: Theorem `\label{teor_Gibbs}`, eqs. `\label{quenched_limit}`, `\label{def_J_T}`.
- Section 3: Proof of Theorem `\label{teor_Gibbs}` via Propositions `\label{prop_1_G}`,
  compactness of `C_I`, and Borel-Cantelli.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory BoundedContinuousFunction

namespace Papers.arxiv_2106_07279

/-! ### 1. Quenched rate variational representations -/

section VariationalFormulas

private theorem gibbsValueGen_eq_iSup_rate {n : ℕ} {S : Type*} [TopologicalSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (μ : PSet n → ProbabilityMeasure S) (φ : (PSet n → S) →ᵇ ℝ)
    (Fset : Set (ProbabilityMeasure (PSet n → S)))
    (hF_ne : Fset.Nonempty)
    (hF_fin : ∀ ν ∈ Fset,
      klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)) ≠ ∞) :
    ((sSup (gibbsObjective μ φ '' Fset) : ℝ) : EReal) =
      ⨆ ν : ProbabilityMeasure (PSet n → S),
        ((∫ x, φ x ∂(ν : Measure (PSet n → S)) : ℝ) : EReal) -
          ((let _ := Classical.decPred (fun ρ : ProbabilityMeasure (PSet n → S) ↦ ρ ∈ Fset)
            if ν ∈ Fset then
              klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S))
            else ∞ : ℝ≥0∞) : EReal) := by
  classical
  let rate : ProbabilityMeasure (PSet n → S) → ℝ≥0∞ := fun ν ↦
    if ν ∈ Fset then
      klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S))
    else ∞
  let R : EReal := ⨆ ν : ProbabilityMeasure (PSet n → S),
    ((∫ x, φ x ∂(ν : Measure (PSet n → S)) : ℝ) : EReal) - (rate ν : EReal)
  let val : ℝ := sSup (gibbsObjective μ φ '' Fset)
  have hne_im : (gibbsObjective μ φ '' Fset).Nonempty := by
    obtain ⟨ν₀, hν₀⟩ := hF_ne
    exact ⟨gibbsObjective μ φ ν₀, ν₀, hν₀, rfl⟩
  have hbdd : BddAbove (gibbsObjective μ φ '' Fset) := gibbsObjective_bddAbove_on μ φ Fset
  have hterm_of_mem {ν : ProbabilityMeasure (PSet n → S)} (hν : ν ∈ Fset) :
      ((∫ x, φ x ∂(ν : Measure (PSet n → S)) : ℝ) : EReal) - (rate ν : EReal) =
        ((gibbsObjective μ φ ν : ℝ) : EReal) := by
    have hfin := hF_fin ν hν
    have hrate : (rate ν : EReal) =
        (((klDiv (ν : Measure (PSet n → S))
          (productPSet μ : Measure (PSet n → S))).toReal : ℝ) : EReal) := by
      dsimp only [rate]
      split_ifs
      exact (EReal.coe_ennreal_toReal hfin).symm
    rw [hrate, ← EReal.coe_sub, gibbsObjective_def]
  have h_le : R ≤ (val : EReal) := by
    refine iSup_le fun ν ↦ ?_
    by_cases hν : ν ∈ Fset
    · rw [hterm_of_mem hν, EReal.coe_le_coe_iff]
      exact le_csSup hbdd ⟨ν, hν, rfl⟩
    · dsimp only [rate]
      split_ifs
      simp only [EReal.coe_ennreal_top, EReal.sub_top]
      exact bot_le
  have hmem_le {ν : ProbabilityMeasure (PSet n → S)} (hν : ν ∈ Fset) :
      ((gibbsObjective μ φ ν : ℝ) : EReal) ≤ R := by
    rw [← hterm_of_mem hν]
    exact le_iSup (fun ρ : ProbabilityMeasure (PSet n → S) ↦
      ((∫ x, φ x ∂(ρ : Measure (PSet n → S)) : ℝ) : EReal) - (rate ρ : EReal)) ν
  have h_ge : (val : EReal) ≤ R := by
    cases hR : R using EReal.rec with
    | bot =>
      obtain ⟨ν₀, hν₀⟩ := hF_ne
      have hbot := (hmem_le hν₀).trans_eq hR
      exact absurd hbot (by simp)
    | top => exact le_top
    | coe r =>
      rw [EReal.coe_le_coe_iff]
      by_contra hlt
      obtain ⟨_, ⟨ν, hν, rfl⟩, hν_lt⟩ := exists_lt_of_lt_csSup hne_im (not_le.1 hlt)
      have hle := (hmem_le hν).trans_eq hR
      rw [EReal.coe_le_coe_iff] at hle
      linarith
  exact le_antisymm h_ge h_le

/-- Variational equivalence `\label{quenched_limit}` (`gibbsValue`) in terms of `quenchedRate`. -/
theorem gibbsValue_eq_iSup_quenchedRate {n : ℕ} {S : Type*} [TopologicalSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (μ : PSet n → ProbabilityMeasure S) (φ : (PSet n → S) →ᵇ ℝ) :
    ((gibbsValue n μ φ : ℝ) : EReal) =
      ⨆ ν : ProbabilityMeasure (PSet n → S),
        ((∫ x, φ x ∂(ν : Measure (PSet n → S)) : ℝ) : EReal) - (quenchedRate n μ ν : EReal) := by
  classical
  rw [gibbsValue_def]
  convert gibbsValueGen_eq_iSup_rate μ φ (feasibleSet n μ)
    ⟨productPSet μ, productPSet_mem_feasibleSet n μ⟩
    (fun _ hν ↦ klDiv_ne_top_of_mem_feasibleSet hν) using 2
  ext ν
  by_cases hν : ν ∈ feasibleSet n μ
  · simp [quenchedRate_of_mem hν, hν]
  · simp [quenchedRate_of_not_mem hν, hν]

/-- Variational equivalence `\label{free_en_T}` (`chainGibbsValue`) in terms of
`chainQuenchedRate`. -/
theorem chainGibbsValue_eq_iSup_chainQuenchedRate {n : ℕ} {S : Type*} [TopologicalSpace S]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (μ : PSet n → ProbabilityMeasure S) (T : Chain n) (φ : (PSet n → S) →ᵇ ℝ) :
    ((chainGibbsValue n μ T φ : ℝ) : EReal) =
      ⨆ ν : ProbabilityMeasure (PSet n → S),
        ((∫ x, φ x ∂(ν : Measure (PSet n → S)) : ℝ) : EReal) -
          (chainQuenchedRate n μ T ν : EReal) := by
  classical
  rw [chainGibbsValue_def]
  convert gibbsValueGen_eq_iSup_rate μ φ (chainFeasibleSet n μ T)
    ⟨productPSet μ, productPSet_mem_chainFeasibleSet n μ T⟩
    (fun _ hν ↦ klDiv_ne_top_of_mem_chainFeasibleSet hν) using 2
  ext ν
  by_cases hν : ν ∈ chainFeasibleSet n μ T
  · simp [chainQuenchedRate_of_mem hν, hν]
  · simp [chainQuenchedRate_of_not_mem hν, hν]

end VariationalFormulas

/-! ### 2. Borel-Cantelli convergence engine -/

section ConvergenceEngine

private theorem ae_eventually_notMem_of_exp_bound {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) {E : ℕ → Set Ω}
    (hbound : ∀ᶠ M : ℕ in atTop,
      P (E M) ≤ ENNReal.ofReal (Real.exp (-(δ * (n * (M + 1) : ℝ))))) :
    ∀ᵐ ω ∂P, ∀ᶠ M : ℕ in atTop, ω ∉ E M := by
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.1 hbound
  let E' (M : ℕ) : Set Ω := if M₀ ≤ M then E M else ∅
  let c : ℝ := δ * (n : ℝ)
  have hc : 0 < c := mul_pos hδ (Nat.cast_pos.2 hn)
  have hE' (M : ℕ) : P (E' M) ≤ ENNReal.ofReal ((Real.exp (-c)) ^ M) := by
    dsimp only [E']
    split_ifs with hM
    · refine (hM₀ M hM).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.2 ?_
      dsimp only [c]
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      nlinarith
    · rw [measure_empty]
      exact bot_le
  have hsumm : Summable (fun M : ℕ ↦ (Real.exp (-c)) ^ M) :=
    summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hc))
  have htsum_ne : (∑' M : ℕ, P (E' M)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hE')
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ pow_nonneg (Real.exp_pos _).le _) hsumm]
    exact ENNReal.ofReal_ne_top
  filter_upwards [MeasureTheory.ae_eventually_notMem htsum_ne] with ω hω
  filter_upwards [hω, eventually_ge_atTop M₀] with M hM hM_ge
  simpa [E', hM_ge] using hM

private theorem two_zpow_neg_eq_exp {n : ℕ} (M : ℕ) :
    (2 : ℝ) ^ (-(n * (M + 1) : ℤ)) = Real.exp (-((n * (M + 1) : ℝ) * Real.log 2)) := by
  rw [show -(n * (M + 1) : ℤ) = -((n * (M + 1) : ℕ) : ℤ) by push_cast; rfl,
    zpow_neg, zpow_natCast, Real.exp_neg, inv_inj]
  rw [show (n * (M + 1) : ℝ) * Real.log 2 = ((n * (M + 1) : ℕ) : ℝ) * Real.log 2 by
      push_cast; rfl,
    Real.exp_nat_mul, Real.exp_log (by norm_num)]

private theorem card_config_eq_exp_mul {n : ℕ} (M : ℕ) :
    (Fintype.card (Config n (M + 1)) : ℝ) = Real.exp ((n * (M + 1) : ℝ) * Real.log 2) := by
  rw [card_config,
    show (n * (M + 1) : ℝ) * Real.log 2 = ((n * (M + 1) : ℕ) : ℝ) * Real.log 2 by
      push_cast; rfl,
    Real.exp_nat_mul, Real.exp_log (by norm_num)]
  push_cast; rfl

private theorem eventually_exp_ge_real {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∀ᶠ M : ℕ in atTop, C ≤ Real.exp ((n * (M + 1) : ℝ) * c) := by
  have htend : Tendsto (fun M : ℕ ↦ Real.exp ((n * (M + 1) : ℝ) * c)) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
        (Nat.cast_pos.2 hn)).atTop_mul_const hc)
  exact htend.eventually_ge_atTop C

private theorem ae_tendsto_freeEnergyGen {n : ℕ} {S Ω : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hn : 0 < n)
    (μ : PSet n → ProbabilityMeasure S) (φ : (PSet n → S) →ᵇ ℝ)
    (val : ℝ) (Fset : Set (ProbabilityMeasure (PSet n → S)))
    (L : ∀ M : ℕ, Config n (M + 1) → Ω → ProbabilityMeasure (PSet n → S))
    (countFn : ℕ → Set (ProbabilityMeasure (PSet n → S)) → Ω → ℕ)
    (hcount_eq : ∀ M U ω, countFn M U ω =
      (let _ := Classical.decPred (fun α : Config n (M + 1) ↦ L M α ω ∈ U)
       (Finset.univ.filter fun α : Config n (M + 1) ↦ L M α ω ∈ U).card))
    (hL_aem : ∀ M α, AEMeasurable (L M α) P)
    (hident : ∀ M α, IdentDistrib (L M α) (L M (fun _ ↦ 0)) P P)
    (hldp : TauCeti.Probability.HasLDP atTop (fun M : ℕ ↦ ((n * (M + 1) : ℝ≥0))⁻¹)
      (fun M : ℕ ↦ P.map (L M (fun _ ↦ 0))) (TauCeti.Probability.sanovRate (productPSet μ)))
    (hF_bd : ∀ ν ∈ Fset, gibbsObjective μ φ ν ≤ val)
    (h_lower : ∀ (ε : ℝ), 0 < ε →
      ∃ ν : ProbabilityMeasure (PSet n → S),
        klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)) ≠ ∞ ∧
        val - ε ≤ gibbsObjective μ φ ν ∧
        ∀ (V : Set (ProbabilityMeasure (PSet n → S))), IsOpen V → ν ∈ V →
          ∃ U, IsOpen U ∧ ν ∈ U ∧ U ⊆ V ∧ ∃ δ : ℝ, 0 < δ ∧
            ∀ᶠ M : ℕ in atTop,
              P { ω | (countFn M U ω : ℝ) ≤ Real.exp ((n * (M + 1) : ℝ) * (Real.log 2 -
                  (klDiv (ν : Measure (PSet n → S))
                    (productPSet μ : Measure (PSet n → S))).toReal - ε)) } ≤
                ENNReal.ofReal (Real.exp (-(δ * (n * (M + 1) : ℝ)))))
    (h_upper : ∀ (ν : ProbabilityMeasure (PSet n → S)), ν ∈ Fset →
      ∀ (V : Set (ProbabilityMeasure (PSet n → S))), IsOpen V → ν ∈ V →
        ∀ (ε : ℝ), 0 < ε →
          ∃ U, IsOpen U ∧ ν ∈ U ∧ U ⊆ V ∧ ∃ δ : ℝ, 0 < δ ∧
            ∀ᶠ M : ℕ in atTop,
              P { ω | Real.exp ((n * (M + 1) : ℝ) * (Real.log 2 -
                  (klDiv (ν : Measure (PSet n → S))
                    (productPSet μ : Measure (PSet n → S))).toReal + ε)) ≤
                (countFn M U ω : ℝ) } ≤
                ENNReal.ofReal (Real.exp (-(δ * (n * (M + 1) : ℝ)))))
    (h_excl : ∀ (ν : ProbabilityMeasure (PSet n → S)),
      ν ∈ constraintSet n μ Finset.univ → ν ∉ Fset →
        ∀ (V : Set (ProbabilityMeasure (PSet n → S))), IsOpen V → ν ∈ V →
          ∃ U, IsOpen U ∧ ν ∈ U ∧ U ⊆ V ∧ ∃ δ : ℝ, 0 < δ ∧
            ∀ᶠ M : ℕ in atTop,
              P { ω | countFn M U ω ≠ 0 } ≤
                ENNReal.ofReal (Real.exp (-(δ * (n * (M + 1) : ℝ))))) :
    ∀ᵐ ω ∂P, Tendsto (fun M : ℕ ↦ ((n * (M + 1) : ℝ)⁻¹) * Real.log
      ((2 : ℝ) ^ (-(n * (M + 1) : ℤ)) *
        ∑ α : Config n (M + 1), Real.exp ((n * (M + 1) : ℝ) *
          ∫ x, φ x ∂(L M α ω : Measure (PSet n → S))))) atTop (𝓝 val) := by
  classical
  have : SecondCountableTopology (ProbabilityMeasure (PSet n → S)) :=
    ProbabilityMeasure.instSecondCountableTopology
  have : BorelSpace (ProbabilityMeasure (PSet n → S)) :=
    TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace
  let partFn (M : ℕ) (ω : Ω) : ℝ := (2 : ℝ) ^ (-(n * (M + 1) : ℤ)) *
    ∑ α : Config n (M + 1), Real.exp ((n * (M + 1) : ℝ) *
      ∫ x, φ x ∂(L M α ω : Measure (PSet n → S)))
  have hpart_pos (M : ℕ) (ω : Ω) : 0 < partFn M ω :=
    mul_pos (zpow_pos (by norm_num) _)
      (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty)
  let Vball (ν : ProbabilityMeasure (PSet n → S)) (r : ℝ) :
      Set (ProbabilityMeasure (PSet n → S)) :=
    (fun ρ : ProbabilityMeasure (PSet n → S) ↦ ∫ x, φ x ∂(ρ : Measure (PSet n → S))) ⁻¹'
      Metric.ball (∫ x, φ x ∂(ν : Measure (PSet n → S))) r
  have hVball_open (ν : ProbabilityMeasure (PSet n → S)) (r : ℝ) : IsOpen (Vball ν r) :=
    Metric.isOpen_ball.preimage (ProbabilityMeasure.continuous_integral_boundedContinuousFunction φ)
  have hVball_mem (ν : ProbabilityMeasure (PSet n → S)) {r : ℝ} (hr : 0 < r) : ν ∈ Vball ν r :=
    Metric.mem_ball_self hr
  have hVball_dist {ν ρ : ProbabilityMeasure (PSet n → S)} {r : ℝ} (hρ : ρ ∈ Vball ν r) :
      |∫ x, φ x ∂(ρ : Measure (PSet n → S)) - ∫ x, φ x ∂(ν : Measure (PSet n → S))| < r := by
    simpa [Vball, Real.dist_eq] using hρ
  have hlower_eps (ε : ℝ) (hε : 0 < ε) :
      ∀ᵐ ω ∂P, ∀ᶠ M : ℕ in atTop,
        val - ε ≤ ((n * (M + 1) : ℝ)⁻¹) * Real.log (partFn M ω) := by
    obtain ⟨ν, _, hν_val, hν_cnt⟩ := h_lower (ε / 3) (by positivity)
    obtain ⟨U, _, _, hUV, δ, hδ_pos, hbound⟩ :=
      hν_cnt (Vball ν (ε / 3)) (hVball_open ν (ε / 3)) (hVball_mem ν (by positivity))
    filter_upwards [ae_eventually_notMem_of_exp_bound hn hδ_pos hbound] with ω hω
    filter_upwards [hω] with M hM
    let N : ℝ := (n * (M + 1) : ℝ)
    have hN_pos : 0 < N := by dsimp [N]; positivity
    have hcnt_gt : Real.exp (N * (Real.log 2 -
        (klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S))).toReal -
          ε / 3)) < (countFn M U ω : ℝ) := lt_of_not_ge hM
    let sU : Finset (Config n (M + 1)) := Finset.univ.filter fun α ↦ L M α ω ∈ U
    have hsU_card : (sU.card : ℝ) = (countFn M U ω : ℝ) := by
      rw [hcount_eq M U ω]
    have hsum_ge : Real.exp (N * (Real.log 2 + gibbsObjective μ φ ν - 2 * ε / 3)) ≤
        ∑ α : Config n (M + 1), Real.exp (N * ∫ x, φ x ∂(L M α ω : Measure (PSet n → S))) := by
      have hsub : sU ⊆ Finset.univ := Finset.filter_subset _ _
      have h1 : ∑ α ∈ sU, Real.exp (N * (∫ x, φ x ∂(ν : Measure (PSet n → S)) - ε / 3)) ≤
          ∑ α ∈ sU, Real.exp (N * ∫ x, φ x ∂(L M α ω : Measure (PSet n → S))) := by
        refine Finset.sum_le_sum fun α hα ↦ Real.exp_le_exp.2 ?_
        have hdist := hVball_dist (hUV (Finset.mem_filter.1 hα).2)
        have hint : ∫ x, φ x ∂(ν : Measure (PSet n → S)) - ε / 3 ≤
            ∫ x, φ x ∂(L M α ω : Measure (PSet n → S)) := by
          linarith [(abs_lt.1 hdist).1]
        exact mul_le_mul_of_nonneg_left hint hN_pos.le
      have h2 : ∑ α ∈ sU, Real.exp (N * ∫ x, φ x ∂(L M α ω : Measure (PSet n → S))) ≤
          ∑ α : Config n (M + 1),
            Real.exp (N * ∫ x, φ x ∂(L M α ω : Measure (PSet n → S))) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ (Real.exp_pos _).le
      have h3 : (sU.card : ℝ) * Real.exp (N * (∫ x, φ x ∂(ν : Measure (PSet n → S)) - ε / 3)) =
          ∑ α ∈ sU, Real.exp (N * (∫ x, φ x ∂(ν : Measure (PSet n → S)) - ε / 3)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      have h4 : Real.exp (N * (Real.log 2 + gibbsObjective μ φ ν - 2 * ε / 3)) ≤
          (sU.card : ℝ) * Real.exp (N * (∫ x, φ x ∂(ν : Measure (PSet n → S)) - ε / 3)) := by
        rw [hsU_card]
        calc Real.exp (N * (Real.log 2 + gibbsObjective μ φ ν - 2 * ε / 3))
            = Real.exp (N * (Real.log 2 -
                (klDiv (ν : Measure (PSet n → S))
                  (productPSet μ : Measure (PSet n → S))).toReal - ε / 3)) *
                Real.exp (N * (∫ x, φ x ∂(ν : Measure (PSet n → S)) - ε / 3)) := by
              rw [← Real.exp_add, gibbsObjective_def]; congr 1; ring
          _ ≤ (countFn M U ω : ℝ) *
                Real.exp (N * (∫ x, φ x ∂(ν : Measure (PSet n → S)) - ε / 3)) :=
              mul_le_mul_of_nonneg_right hcnt_gt.le (Real.exp_pos _).le
      exact h4.trans (h3.trans_le (h1.trans h2))
    have hpart_ge : Real.exp (N * (val - ε)) ≤ partFn M ω := by
      calc Real.exp (N * (val - ε))
          ≤ Real.exp (N * (gibbsObjective μ φ ν - 2 * ε / 3)) :=
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hN_pos.le)
        _ = Real.exp (-(N * Real.log 2)) *
              Real.exp (N * (Real.log 2 + gibbsObjective μ φ ν - 2 * ε / 3)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ partFn M ω := by
            dsimp only [partFn]; rw [two_zpow_neg_eq_exp M]
            exact mul_le_mul_of_nonneg_left hsum_ge (Real.exp_pos _).le
    have hlog := (Real.le_log_iff_exp_le (hpart_pos M ω)).2 hpart_ge
    calc val - ε = N⁻¹ * (N * (val - ε)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
      _ ≤ N⁻¹ * Real.log (partFn M ω) := mul_le_mul_of_nonneg_left hlog (inv_nonneg.2 hN_pos.le)
  have hupper_eps (ε : ℝ) (hε : 0 < ε) :
      ∀ᵐ ω ∂P, ∀ᶠ M : ℕ in atTop,
        ((n * (M + 1) : ℝ)⁻¹) * Real.log (partFn M ω) ≤ val + ε := by
    let K : Set (ProbabilityMeasure (PSet n → S)) := constraintSet n μ Finset.univ
    have hK_cpt : IsCompact K := isCompact_constraintSet_univ n μ
    have hex_i (i : K) : ∃ (U : Set (ProbabilityMeasure (PSet n → S))) (δ : ℝ),
        IsOpen U ∧ i.1 ∈ U ∧ U ⊆ Vball i.1 (ε / 4) ∧ 0 < δ ∧
          (∀ᶠ M : ℕ in atTop,
            (if i.1 ∈ Fset then
              P { ω | Real.exp ((n * (M + 1) : ℝ) * (Real.log 2 -
                  (klDiv (i.1 : Measure (PSet n → S))
                    (productPSet μ : Measure (PSet n → S))).toReal + ε / 4)) ≤
                (countFn M U ω : ℝ) }
            else P { ω | countFn M U ω ≠ 0 }) ≤
              ENNReal.ofReal (Real.exp (-(δ * (n * (M + 1) : ℝ))))) := by
      by_cases hi : i.1 ∈ Fset
      · obtain ⟨U, hU, hiU, hUV, δ, hδ, hbd⟩ := h_upper i.1 hi (Vball i.1 (ε / 4))
          (hVball_open i.1 (ε / 4)) (hVball_mem i.1 (by positivity)) (ε / 4) (by positivity)
        refine ⟨U, δ, hU, hiU, hUV, hδ, ?_⟩
        filter_upwards [hbd] with M hM; simpa [hi] using hM
      · obtain ⟨U, hU, hiU, hUV, δ, hδ, hbd⟩ := h_excl i.1 i.2 hi (Vball i.1 (ε / 4))
          (hVball_open i.1 (ε / 4)) (hVball_mem i.1 (by positivity))
        refine ⟨U, δ, hU, hiU, hUV, hδ, ?_⟩
        filter_upwards [hbd] with M hM; simpa [hi] using hM
    let U (i : K) : Set (ProbabilityMeasure (PSet n → S)) := (hex_i i).choose
    let δ (i : K) : ℝ := (hex_i i).choose_spec.choose
    have hU_open (i : K) : IsOpen (U i) := (hex_i i).choose_spec.choose_spec.1
    have hU_mem (i : K) : i.1 ∈ U i := (hex_i i).choose_spec.choose_spec.2.1
    have hU_sub (i : K) : U i ⊆ Vball i.1 (ε / 4) := (hex_i i).choose_spec.choose_spec.2.2.1
    have hδ_pos (i : K) : 0 < δ i := (hex_i i).choose_spec.choose_spec.2.2.2.1
    have hbd_i (i : K) : ∀ᶠ M : ℕ in atTop,
        (if i.1 ∈ Fset then
          P { ω | Real.exp ((n * (M + 1) : ℝ) * (Real.log 2 -
              (klDiv (i.1 : Measure (PSet n → S))
                (productPSet μ : Measure (PSet n → S))).toReal + ε / 4)) ≤
            (countFn M (U i) ω : ℝ) }
        else P { ω | countFn M (U i) ω ≠ 0 }) ≤
          ENNReal.ofReal (Real.exp (-(δ i * (n * (M + 1) : ℝ)))) :=
      (hex_i i).choose_spec.choose_spec.2.2.2.2
    obtain ⟨t, ht_cov⟩ := hK_cpt.elim_finite_subcover U hU_open fun ν hν ↦
      Set.mem_iUnion.2 ⟨⟨ν, hν⟩, hU_mem ⟨ν, hν⟩⟩
    let F : Set (ProbabilityMeasure (PSet n → S)) := (⋃ i ∈ t, U i)ᶜ
    have hF_closed : IsClosed F := (isOpen_biUnion fun i _ ↦ hU_open i).isClosed_compl
    have hK_iff (ρ : ProbabilityMeasure (PSet n → S)) :
        ρ ∈ K ↔ TauCeti.Probability.sanovRate (productPSet μ) ρ ≤ ENNReal.ofReal (Real.log 2) := by
      rw [TauCeti.Probability.sanovRate_def, ← klDiv_psetMarginal_univ ρ (productPSet μ)]
      change ρ ∈ constraintSet n μ Finset.univ ↔ _
      rw [mem_constraintSet, Finset.card_univ, Fintype.card_fin,
        div_self (Nat.cast_ne_zero.2 hn.ne'), one_mul]
    have hF_gt : ∀ ρ ∈ F, ENNReal.ofReal (Real.log 2) <
        TauCeti.Probability.sanovRate (productPSet μ) ρ := fun ρ hρF ↦ by
      rw [← not_le, ← hK_iff]
      intro hρK
      exact hρF (ht_cov hρK)
    let S₁ : Set (ProbabilityMeasure (PSet n → S)) :=
      { ρ | TauCeti.Probability.sanovRate (productPSet μ) ρ ≤ ENNReal.ofReal (Real.log 2 + 1) } ∩ F
    have hgap_ext : ∃ δ_ext : ℝ, 0 < δ_ext ∧ ∀ ρ ∈ F,
        ENNReal.ofReal (Real.log 2 + δ_ext) ≤ TauCeti.Probability.sanovRate (productPSet μ) ρ := by
      by_cases hS₁ : S₁.Nonempty
      · have hsub_cpt : IsCompact
            { ρ : ProbabilityMeasure (PSet n → S) |
              TauCeti.Probability.sanovRate (productPSet μ) ρ ≤
                ENNReal.ofReal (Real.log 2 + 1) } :=
          (TauCeti.Probability.isGoodRateFunction_sanovRate_polish
            (productPSet μ)).isCompact_sublevel (ENNReal.ofReal (Real.log 2 + 1))
            ENNReal.ofReal_ne_top
        have hS₁_cpt : IsCompact S₁ := hsub_cpt.inter_right hF_closed
        have hS₁_lsc : LowerSemicontinuousOn
            (TauCeti.Probability.sanovRate (productPSet μ)) S₁ :=
          (TauCeti.Probability.isGoodRateFunction_sanovRate_polish
            (productPSet μ)).lowerSemicontinuous.lowerSemicontinuousOn S₁
        obtain ⟨ρ₀, hρ₀, hρ₀_min⟩ := hS₁_lsc.exists_isMinOn hS₁ hS₁_cpt
        have hfin₀ : TauCeti.Probability.sanovRate (productPSet μ) ρ₀ ≠ ∞ :=
          ne_top_of_le_ne_top ENNReal.ofReal_ne_top hρ₀.1
        have hlog2_lt : Real.log 2 < (TauCeti.Probability.sanovRate (productPSet μ) ρ₀).toReal := by
          have hlt := hF_gt ρ₀ hρ₀.2
          rwa [← ENNReal.ofReal_toReal hfin₀,
            ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos
              (fun h0 ↦ by simp [h0] at hlt) hfin₀)] at hlt
        let δ_ext : ℝ := min 1 (((TauCeti.Probability.sanovRate (productPSet μ) ρ₀).toReal -
          Real.log 2) / 2)
        refine ⟨δ_ext, lt_min one_pos (by linarith), fun ρ hρF ↦ ?_⟩
        by_cases hρS₁ : ρ ∈ S₁
        · have hle : ENNReal.ofReal (Real.log 2 + δ_ext) ≤
              TauCeti.Probability.sanovRate (productPSet μ) ρ₀ := by
            rw [← ENNReal.ofReal_toReal hfin₀]
            have hmin : δ_ext ≤
                ((TauCeti.Probability.sanovRate (productPSet μ) ρ₀).toReal - Real.log 2) / 2 :=
              min_le_right _ _
            exact ENNReal.ofReal_le_ofReal (by linarith)
          exact hle.trans (hρ₀_min hρS₁)
        · have hnot : ¬ TauCeti.Probability.sanovRate (productPSet μ) ρ ≤
              ENNReal.ofReal (Real.log 2 + 1) := fun hle ↦ hρS₁ ⟨hle, hρF⟩
          have hmin : δ_ext ≤ 1 := min_le_left _ _
          exact (ENNReal.ofReal_le_ofReal (by linarith)).trans (lt_of_not_ge hnot).le
      · refine ⟨1, one_pos, fun ρ hρF ↦ ?_⟩
        have hnot : ¬ TauCeti.Probability.sanovRate (productPSet μ) ρ ≤
            ENNReal.ofReal (Real.log 2 + 1) := fun hle ↦ hS₁ ⟨ρ, hle, hρF⟩
        exact (lt_of_not_ge hnot).le
    obtain ⟨δ_ext, hδ_ext_pos, hF_rate⟩ := hgap_ext
    let E_ext (M : ℕ) : Set Ω := { ω | ∃ α : Config n (M + 1), L M α ω ∈ F }
    have htail_ext := eventually_measure_le_exp_of_hasLDP hn (fun M ↦ hL_aem M (fun _ ↦ 0)) hldp
      hF_closed hF_rate (half_pos hδ_ext_pos)
    have hE_ext_bd : ∀ᶠ M : ℕ in atTop, P (E_ext M) ≤
        ENNReal.ofReal (Real.exp (-((δ_ext / 2) * (n * (M + 1) : ℝ)))) := by
      filter_upwards [htail_ext] with M hM
      have hsub : E_ext M ⊆ ⋃ α : Config n (M + 1), L M α ⁻¹' F := fun ω ⟨α, hα⟩ ↦
        Set.mem_iUnion.2 ⟨α, hα⟩
      have hterm (α : Config n (M + 1)) : P (L M α ⁻¹' F) = P (L M (fun _ ↦ 0) ⁻¹' F) := by
        rw [← Measure.map_apply_of_aemeasurable (hL_aem M α) hF_closed.measurableSet,
          ← Measure.map_apply_of_aemeasurable (hL_aem M (fun _ ↦ 0)) hF_closed.measurableSet,
          (hident M α).map_eq]
      calc P (E_ext M)
          ≤ ∑ α : Config n (M + 1), P (L M α ⁻¹' F) :=
            (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
        _ = (Fintype.card (Config n (M + 1)) : ℝ≥0∞) * P (L M (fun _ ↦ 0) ⁻¹' F) := by
            simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ENNReal.ofReal (Real.exp ((n * (M + 1) : ℝ) * Real.log 2)) *
              ENNReal.ofReal (Real.exp (-((n * (M + 1) : ℝ) *
                (Real.log 2 + δ_ext - δ_ext / 2)))) := by
            rw [← ENNReal.ofReal_natCast, card_config_eq_exp_mul M]
            exact mul_le_mul_of_nonneg_left hM bot_le
        _ = ENNReal.ofReal (Real.exp (-((δ_ext / 2) * (n * (M + 1) : ℝ)))) := by
            rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
            congr 1; congr 1; ring
    have hae_ext := ae_eventually_notMem_of_exp_bound hn (half_pos hδ_ext_pos) hE_ext_bd
    have hae_i (i : t) : ∀ᵐ ω ∂P, ∀ᶠ M : ℕ in atTop,
        if i.1.1 ∈ Fset then
          ¬ (Real.exp ((n * (M + 1) : ℝ) * (Real.log 2 -
              (klDiv (i.1.1 : Measure (PSet n → S))
                (productPSet μ : Measure (PSet n → S))).toReal + ε / 4)) ≤
            (countFn M (U i.1) ω : ℝ))
        else ¬ (countFn M (U i.1) ω ≠ 0) := by
      by_cases hi : i.1.1 ∈ Fset
      · have h1 := ae_eventually_notMem_of_exp_bound hn (hδ_pos i.1)
          (by filter_upwards [hbd_i i.1] with M hM; simpa only [hi, ↓reduceIte] using hM)
        filter_upwards [h1] with ω hω
        filter_upwards [hω] with M hM
        simpa only [hi, ↓reduceIte, Set.mem_ofPred_eq] using hM
      · have h1 := ae_eventually_notMem_of_exp_bound hn (hδ_pos i.1)
          (by filter_upwards [hbd_i i.1] with M hM; simpa only [hi, ↓reduceIte] using hM)
        filter_upwards [h1] with ω hω
        filter_upwards [hω] with M hM
        simpa only [hi, ↓reduceIte, Set.mem_ofPred_eq] using hM
    have hae_all : ∀ᵐ ω ∂P, ∀ i : t, ∀ᶠ M : ℕ in atTop,
        if i.1.1 ∈ Fset then
          ¬ (Real.exp ((n * (M + 1) : ℝ) * (Real.log 2 -
              (klDiv (i.1.1 : Measure (PSet n → S))
                (productPSet μ : Measure (PSet n → S))).toReal + ε / 4)) ≤
            (countFn M (U i.1) ω : ℝ))
        else ¬ (countFn M (U i.1) ω ≠ 0) :=
      ae_all_iff.2 hae_i
    filter_upwards [hae_ext, hae_all] with ω hω_ext hω_all
    have hω_fin : ∀ᶠ M : ℕ in atTop, ∀ i ∈ t,
        if i.1 ∈ Fset then
          ¬ (Real.exp ((n * (M + 1) : ℝ) * (Real.log 2 -
              (klDiv (i.1 : Measure (PSet n → S))
                (productPSet μ : Measure (PSet n → S))).toReal + ε / 4)) ≤
            (countFn M (U i) ω : ℝ))
        else ¬ (countFn M (U i) ω ≠ 0) :=
      (t.eventually_all).2 fun i hi ↦ hω_all ⟨i, hi⟩
    have hcard_bd := eventually_exp_ge_real hn (by positivity : 0 < ε / 4) ((t.card : ℝ) + 1)
    filter_upwards [hω_ext, hω_fin, hcard_bd] with M hM_ext hM_fin hM_card
    let N : ℝ := (n * (M + 1) : ℝ)
    have hN_pos : 0 < N := by dsimp [N]; positivity
    let t_feas : Finset K := t.filter fun i ↦ i.1 ∈ Fset
    have hcov_α (α : Config n (M + 1)) : ∃ i ∈ t_feas, L M α ω ∈ U i := by
      have hnotF : L M α ω ∉ F := fun hF ↦ hM_ext ⟨α, hF⟩
      dsimp only [F] at hnotF
      rw [Set.notMem_compl_iff, Set.mem_iUnion₂] at hnotF
      obtain ⟨i, hit, hiU⟩ := hnotF
      by_cases hi : i.1 ∈ Fset
      · exact ⟨i, Finset.mem_filter.2 ⟨hit, hi⟩, hiU⟩
      · have hzero : countFn M (U i) ω = 0 := by
          have := hM_fin i hit
          simpa only [hi, ↓reduceIte, not_ne_iff] using this
        have hpos_card : 0 < (Finset.univ.filter fun β : Config n (M + 1) ↦
            L M β ω ∈ U i).card :=
          Finset.card_pos.2 ⟨α, Finset.mem_filter.2 ⟨Finset.mem_univ _, hiU⟩⟩
        rw [hcount_eq M (U i) ω] at hzero
        exact absurd hzero hpos_card.ne'
    have hsum_part :
        ∑ α : Config n (M + 1), Real.exp (N * ∫ x, φ x ∂(L M α ω : Measure (PSet n → S))) ≤
          ∑ i ∈ t_feas, ∑ α ∈ Finset.univ.filter (fun β : Config n (M + 1) ↦ L M β ω ∈ U i),
            Real.exp (N * ∫ x, φ x ∂(L M α ω : Measure (PSet n → S))) := by
      have h1 (α : Config n (M + 1)) :
          Real.exp (N * ∫ x, φ x ∂(L M α ω : Measure (PSet n → S))) ≤
            ∑ i ∈ t_feas, if L M α ω ∈ U i then
              Real.exp (N * ∫ x, φ x ∂(L M α ω : Measure (PSet n → S))) else 0 := by
        obtain ⟨i, hi, hiU⟩ := hcov_α α
        calc Real.exp (N * ∫ x, φ x ∂(L M α ω : Measure (PSet n → S)))
            = (if L M α ω ∈ U i then
                Real.exp (N * ∫ x, φ x ∂(L M α ω : Measure (PSet n → S))) else 0) := by
              split_ifs; rfl
          _ ≤ ∑ j ∈ t_feas, if L M α ω ∈ U j then
                Real.exp (N * ∫ x, φ x ∂(L M α ω : Measure (PSet n → S))) else 0 :=
              Finset.single_le_sum
                (f := fun j ↦ if L M α ω ∈ U j then
                  Real.exp (N * ∫ x, φ x ∂(L M α ω : Measure (PSet n → S))) else 0)
                (fun j _ ↦ by split_ifs; exacts [(Real.exp_pos _).le, le_rfl]) hi
      calc ∑ α : Config n (M + 1), Real.exp (N * ∫ x, φ x ∂(L M α ω : Measure (PSet n → S)))
          ≤ ∑ α : Config n (M + 1), ∑ i ∈ t_feas, if L M α ω ∈ U i then
              Real.exp (N * ∫ x, φ x ∂(L M α ω : Measure (PSet n → S))) else 0 :=
            Finset.sum_le_sum fun α _ ↦ h1 α
        _ = ∑ i ∈ t_feas, ∑ α : Config n (M + 1), if L M α ω ∈ U i then
              Real.exp (N * ∫ x, φ x ∂(L M α ω : Measure (PSet n → S))) else 0 :=
            Finset.sum_comm
        _ = ∑ i ∈ t_feas, ∑ α ∈ Finset.univ.filter (fun β : Config n (M + 1) ↦ L M β ω ∈ U i),
              Real.exp (N * ∫ x, φ x ∂(L M α ω : Measure (PSet n → S))) :=
            Finset.sum_congr rfl fun i _ ↦ (Finset.sum_filter _ _).symm
    have hterm_bd (i : K) (hi : i ∈ t_feas) :
        ∑ α ∈ Finset.univ.filter (fun β : Config n (M + 1) ↦ L M β ω ∈ U i),
          Real.exp (N * ∫ x, φ x ∂(L M α ω : Measure (PSet n → S))) ≤
          Real.exp (N * (Real.log 2 + val + ε / 2)) := by
      have hiF : i.1 ∈ Fset := (Finset.mem_filter.1 hi).2
      have hit : i ∈ t := (Finset.mem_filter.1 hi).1
      have hcnt_lt : (countFn M (U i) ω : ℝ) < Real.exp (N * (Real.log 2 -
          (klDiv (i.1 : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S))).toReal +
            ε / 4)) := by
        have := hM_fin i hit
        simpa only [hiF, ↓reduceIte, not_le] using this
      have hsum1 :
          ∑ α ∈ Finset.univ.filter (fun β : Config n (M + 1) ↦ L M β ω ∈ U i),
            Real.exp (N * ∫ x, φ x ∂(L M α ω : Measure (PSet n → S))) ≤
            ∑ _α ∈ Finset.univ.filter (fun β : Config n (M + 1) ↦ L M β ω ∈ U i),
              Real.exp (N * (∫ x, φ x ∂(i.1 : Measure (PSet n → S)) + ε / 4)) := by
        refine Finset.sum_le_sum fun α hα ↦ Real.exp_le_exp.2 ?_
        have hdist := hVball_dist (hU_sub i (Finset.mem_filter.1 hα).2)
        have hint : ∫ x, φ x ∂(L M α ω : Measure (PSet n → S)) ≤
            ∫ x, φ x ∂(i.1 : Measure (PSet n → S)) + ε / 4 := by
          linarith [(abs_lt.1 hdist).2]
        exact mul_le_mul_of_nonneg_left hint hN_pos.le
      have hcard_eq : ((Finset.univ.filter fun β : Config n (M + 1) ↦ L M β ω ∈ U i).card : ℝ) =
          (countFn M (U i) ω : ℝ) := by
        rw [hcount_eq M (U i) ω]
      calc ∑ α ∈ Finset.univ.filter (fun β : Config n (M + 1) ↦ L M β ω ∈ U i),
            Real.exp (N * ∫ x, φ x ∂(L M α ω : Measure (PSet n → S)))
          ≤ (countFn M (U i) ω : ℝ) *
              Real.exp (N * (∫ x, φ x ∂(i.1 : Measure (PSet n → S)) + ε / 4)) := by
            refine hsum1.trans_eq ?_; rw [Finset.sum_const, nsmul_eq_mul, hcard_eq]
        _ ≤ Real.exp (N * (Real.log 2 -
              (klDiv (i.1 : Measure (PSet n → S))
                (productPSet μ : Measure (PSet n → S))).toReal + ε / 4)) *
              Real.exp (N * (∫ x, φ x ∂(i.1 : Measure (PSet n → S)) + ε / 4)) :=
            mul_le_mul_of_nonneg_right hcnt_lt.le (Real.exp_pos _).le
        _ = Real.exp (N * (Real.log 2 + gibbsObjective μ φ i.1 + ε / 2)) := by
            rw [← Real.exp_add, gibbsObjective_def]; congr 1; ring
        _ ≤ Real.exp (N * (Real.log 2 + val + ε / 2)) :=
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith [hF_bd i.1 hiF]) hN_pos.le)
    have hpart_le : partFn M ω ≤ Real.exp (N * (val + ε)) := by
      have hsum_le :
          ∑ α : Config n (M + 1), Real.exp (N * ∫ x, φ x ∂(L M α ω : Measure (PSet n → S))) ≤
            (t.card : ℝ) * Real.exp (N * (Real.log 2 + val + ε / 2)) := by
        calc ∑ α : Config n (M + 1), Real.exp (N * ∫ x, φ x ∂(L M α ω : Measure (PSet n → S)))
            ≤ ∑ _i ∈ t_feas, Real.exp (N * (Real.log 2 + val + ε / 2)) :=
              hsum_part.trans (Finset.sum_le_sum hterm_bd)
          _ = (t_feas.card : ℝ) * Real.exp (N * (Real.log 2 + val + ε / 2)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (t.card : ℝ) * Real.exp (N * (Real.log 2 + val + ε / 2)) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_filter_le _ _))
                (Real.exp_pos _).le
      calc partFn M ω
          = Real.exp (-(N * Real.log 2)) *
              ∑ α : Config n (M + 1),
                Real.exp (N * ∫ x, φ x ∂(L M α ω : Measure (PSet n → S))) := by
            dsimp only [partFn]; rw [two_zpow_neg_eq_exp M]
        _ ≤ Real.exp (-(N * Real.log 2)) *
              ((t.card : ℝ) * Real.exp (N * (Real.log 2 + val + ε / 2))) :=
            mul_le_mul_of_nonneg_left hsum_le (Real.exp_pos _).le
        _ ≤ Real.exp (-(N * Real.log 2)) *
              (Real.exp (N * (ε / 4)) * Real.exp (N * (Real.log 2 + val + ε / 2))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = Real.exp (N * (val + 3 * ε / 4)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (N * (val + ε)) :=
            Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hN_pos.le)
    have hlog := (Real.log_le_iff_le_exp (hpart_pos M ω)).2 hpart_le
    calc N⁻¹ * Real.log (partFn M ω)
        ≤ N⁻¹ * (N * (val + ε)) := mul_le_mul_of_nonneg_left hlog (inv_nonneg.2 hN_pos.le)
      _ = val + ε := by rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
  have hae_both : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ M : ℕ in atTop,
      |((n * (M + 1) : ℝ)⁻¹) * Real.log (partFn M ω) - val| ≤ 1 / ((k : ℝ) + 1) := by
    intro k
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    filter_upwards [hlower_eps _ hk_pos, hupper_eps _ hk_pos] with ω hlo hhi
    filter_upwards [hlo, hhi] with M hMlo hMhi
    exact abs_le.2 ⟨by linarith, by linarith⟩
  filter_upwards [ae_all_iff.2 hae_both] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.1 (hω k)
  refine ⟨M₀, fun M hM ↦ ?_⟩
  rw [Real.dist_eq]
  exact (hM₀ M hM).trans_lt hk

end ConvergenceEngine

/-! ### 3. Main Boltzmann-Gibbs variational theorems -/

section MainTheorems

/-- **Theorem 2.1 (`teor_Gibbs`, shifted volume index `M + 1`)**: Almost-sure convergence of the
nonhierarchical free energy `freeEnergy X (M + 1) φ` to `gibbsValue n μ φ` as `M → ∞`. -/
theorem ae_tendsto_freeEnergy_succ {n : ℕ} {S Ω : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} (hn : 0 < n) {μ : PSet n → ProbabilityMeasure S}
    {X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S} (hX : IsDisorderLaw P μ X)
    (φ : (PSet n → S) →ᵇ ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun M : ℕ ↦ freeEnergy X (M + 1) φ ω) atTop (𝓝 (gibbsValue n μ φ)) := by
  have := hX.isProbabilityMeasure
  have hrewrite :
      (fun ω (M : ℕ) ↦ freeEnergy X (M + 1) φ ω) =
        fun ω (M : ℕ) ↦ ((n * (M + 1) : ℝ)⁻¹) * Real.log ((2 : ℝ) ^ (-(n * (M + 1) : ℤ)) *
          ∑ α : Config n (M + 1), Real.exp ((n * (M + 1) : ℝ) *
            ∫ x, φ x ∂(empMeasure X (M + 1) α ω : Measure (PSet n → S)))) := by
    ext ω M
    simp only [freeEnergy_def, partitionFunction_def,
      hamiltonian_eq_mul_integral X hn (Nat.succ_pos M) φ]
    push_cast; rfl
  rw [show (fun ω ↦ Tendsto (fun M : ℕ ↦ freeEnergy X (M + 1) φ ω) atTop
      (𝓝 (gibbsValue n μ φ))) =
      fun ω ↦ Tendsto (fun M : ℕ ↦ ((n * (M + 1) : ℝ)⁻¹) * Real.log
        ((2 : ℝ) ^ (-(n * (M + 1) : ℤ)) *
          ∑ α : Config n (M + 1), Real.exp ((n * (M + 1) : ℝ) *
            ∫ x, φ x ∂(empMeasure X (M + 1) α ω : Measure (PSet n → S))))) atTop
        (𝓝 (gibbsValue n μ φ)) from by ext ω; rw [congrFun hrewrite ω]]
  refine ae_tendsto_freeEnergyGen hn μ φ (gibbsValue n μ φ) (feasibleSet n μ)
    (fun M α ω ↦ empMeasure X (M + 1) α ω)
    (fun M U ω ↦ countEmpirical X (M + 1) U ω)
    (fun M U ω ↦ countEmpirical_def X (M + 1) U ω)
    (fun M α ↦ (hasLaw_empMeasure hX (M + 1) α).aemeasurable)
    (fun M α ↦ identDistrib_empMeasure hX (M + 1) α (fun _ ↦ 0))
    (hasLDP_empMeasure hn hX (fun _ _ ↦ 0))
    (fun ν hν ↦ by
      rw [gibbsValue_def]
      exact le_csSup (gibbsObjective_bddAbove_on_feasibleSet μ φ) ⟨ν, hν, rfl⟩)
    (fun ε hε ↦ by
      obtain ⟨ν, hstrict, hval⟩ := exists_strict_near_gibbsValue μ φ hε
      rw [Set.mem_iInter] at hstrict
      have hfin : klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)) ≠ ∞ :=
        klDiv_ne_top_of_mem_feasibleSet (iInter_strictConstraintSet_subset_feasibleSet n μ
          (Set.mem_iInter.2 hstrict))
      exact ⟨ν, hfin, hval, fun V hV hνV ↦
        exists_open_nhds_countEmpirical_lower hn hX hstrict hV hνV hε⟩)
    (fun ν hν V hV hνV ε hε ↦ exists_open_nhds_countEmpirical_upper hn hX
      (klDiv_ne_top_of_mem_feasibleSet hν) hV hνV hε)
    (fun ν _ hν V hV hνV ↦ exists_open_nhds_countEmpirical_eq_zero_of_not_mem_feasibleSet
      hn hX hν hV hνV)

/-- **Theorem 2.1 (`teor_Gibbs`)**: Almost-sure convergence of the nonhierarchical finite-volume
free energy `freeEnergy X M φ` to the Boltzmann-Gibbs variational value `gibbsValue n μ φ`. -/
theorem ae_tendsto_freeEnergy {n : ℕ} {S Ω : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} (hn : 0 < n) {μ : PSet n → ProbabilityMeasure S}
    {X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S} (hX : IsDisorderLaw P μ X)
    (φ : (PSet n → S) →ᵇ ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun M : ℕ ↦ freeEnergy X M φ ω) atTop (𝓝 (gibbsValue n μ φ)) := by
  filter_upwards [ae_tendsto_freeEnergy_succ hn hX φ] with ω hω
  exact (tendsto_add_atTop_iff_nat 1).1 hω

/-- **Bolthausen-Kistler (2012) Theorem 2.3 (shifted volume index `M + 1`)**: Almost-sure
convergence of the coarse-grained chain free energy `chainFreeEnergy T Y (M + 1) φ` to
`chainGibbsValue n μ T φ`. -/
theorem ae_tendsto_chainFreeEnergy_succ {n : ℕ} {S Ω : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} (hn : 0 < n) {μ : PSet n → ProbabilityMeasure S} (T : Chain n)
    {Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S}
    (hY : IsChainDisorderLaw P μ T Y) (φ : (PSet n → S) →ᵇ ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun M : ℕ ↦ chainFreeEnergy T Y (M + 1) φ ω) atTop
      (𝓝 (chainGibbsValue n μ T φ)) := by
  have := hY.isProbabilityMeasure
  have hrewrite :
      (fun ω (M : ℕ) ↦ chainFreeEnergy T Y (M + 1) φ ω) =
        fun ω (M : ℕ) ↦ ((n * (M + 1) : ℝ)⁻¹) * Real.log ((2 : ℝ) ^ (-(n * (M + 1) : ℤ)) *
          ∑ α : Config n (M + 1), Real.exp ((n * (M + 1) : ℝ) *
            ∫ x, φ x ∂(chainEmpMeasure T Y (M + 1) α ω : Measure (PSet n → S)))) := by
    ext ω M
    simp only [chainFreeEnergy_def, chainPartitionFunction_def,
      chainHamiltonian_eq_mul_integral T Y hn (Nat.succ_pos M) φ]
    push_cast; rfl
  rw [show (fun ω ↦ Tendsto (fun M : ℕ ↦ chainFreeEnergy T Y (M + 1) φ ω) atTop
      (𝓝 (chainGibbsValue n μ T φ))) =
      fun ω ↦ Tendsto (fun M : ℕ ↦ ((n * (M + 1) : ℝ)⁻¹) * Real.log
        ((2 : ℝ) ^ (-(n * (M + 1) : ℤ)) *
          ∑ α : Config n (M + 1), Real.exp ((n * (M + 1) : ℝ) *
            ∫ x, φ x ∂(chainEmpMeasure T Y (M + 1) α ω : Measure (PSet n → S))))) atTop
        (𝓝 (chainGibbsValue n μ T φ)) from by ext ω; rw [congrFun hrewrite ω]]
  refine ae_tendsto_freeEnergyGen hn μ φ (chainGibbsValue n μ T φ) (chainFeasibleSet n μ T)
    (fun M α ω ↦ chainEmpMeasure T Y (M + 1) α ω)
    (fun M U ω ↦ chainCountEmpirical T Y (M + 1) U ω)
    (fun M U ω ↦ chainCountEmpirical_def T Y (M + 1) U ω)
    (fun M α ↦ (hasLaw_chainEmpMeasure hY (M + 1) α).aemeasurable)
    (fun M α ↦ identDistrib_chainEmpMeasure hY (M + 1) α (fun _ ↦ 0))
    (hasLDP_chainEmpMeasure hn hY (fun _ _ ↦ 0))
    (fun ν hν ↦ by
      rw [chainGibbsValue_def]
      exact le_csSup (gibbsObjective_bddAbove_on_chainFeasibleSet μ T φ) ⟨ν, hν, rfl⟩)
    (fun ε hε ↦ by
      obtain ⟨ν, hstrict, hval⟩ := exists_strict_near_chainGibbsValue μ T φ hε
      rw [Set.mem_iInter] at hstrict
      have hfin : klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)) ≠ ∞ :=
        klDiv_ne_top_of_mem_chainFeasibleSet
          (iInter_strictConstraintSet_subset_chainFeasibleSet n μ T (Set.mem_iInter.2 hstrict))
      exact ⟨ν, hfin, hval, fun V hV hνV ↦
        exists_open_nhds_chainCountEmpirical_lower hn T hY hstrict hV hνV hε⟩)
    (fun ν hν V hV hνV ε hε ↦ exists_open_nhds_chainCountEmpirical_upper hn T hY
      (klDiv_ne_top_of_mem_chainFeasibleSet hν) hV hνV hε)
    (fun ν _ hν V hV hνV ↦ exists_open_nhds_chainCountEmpirical_eq_zero_of_not_mem_chainFeasibleSet
      hn T hY hν hV hνV)

/-- **Bolthausen-Kistler (2012) Theorem 2.3**: Almost-sure convergence of the coarse-grained
chain free energy `chainFreeEnergy T Y M φ` to `chainGibbsValue n μ T φ`. -/
theorem ae_tendsto_chainFreeEnergy {n : ℕ} {S Ω : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} (hn : 0 < n) {μ : PSet n → ProbabilityMeasure S} (T : Chain n)
    {Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S}
    (hY : IsChainDisorderLaw P μ T Y) (φ : (PSet n → S) →ᵇ ℝ) :
    ∀ᵐ ω ∂P, Tendsto (fun M : ℕ ↦ chainFreeEnergy T Y M φ ω) atTop
      (𝓝 (chainGibbsValue n μ T φ)) := by
  filter_upwards [ae_tendsto_chainFreeEnergy_succ hn T hY φ] with ω hω
  exact (tendsto_add_atTop_iff_nat 1).1 hω

end MainTheorems

end Papers.arxiv_2106_07279
