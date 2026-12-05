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

public import Papers.arxiv_2106_07279.EmpiricalLDP

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Separation.Regular
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable

/-!
# Gibbs Counting Estimates for Nonhierarchical and Coarse-Grained Models

Upper-tail Markov/Sanov counting bounds (Proposition 3.4, `prop_1_G`), infeasible-region exclusion
(Proposition 3.5, `prop_2_G`), and second-moment Chebyshev lower-tail estimates on the strictly
feasible locus (Proposition 3.6, `relevant_prop`) for both the nonhierarchical counting variables
`countEmpirical` and the coarse-grained chain counting variables `chainCountEmpirical`.

## Main declarations

- `chainCountEmpirical`: counting random variable `M^T_N(U)` for `chainEmpMeasure`.
- `eventually_measure_le_exp_of_hasLDP`, `eventually_exp_le_measure_of_hasLDP`:
  asymptotic exponential probability bounds extracted from `HasLDP`.
- `exists_open_nhds_countEmpirical_upper`, `exists_open_nhds_chainCountEmpirical_upper`:
  Proposition 3.4 and its chain counterpart.
- `exists_open_nhds_countEmpirical_eq_zero_of_not_mem_constraintSet`,
  `exists_open_nhds_countEmpirical_eq_zero_of_not_mem_feasibleSet`,
  `exists_open_nhds_chainCountEmpirical_eq_zero_of_not_mem_constraintSet`,
  `exists_open_nhds_chainCountEmpirical_eq_zero_of_not_mem_chainFeasibleSet`:
  Proposition 3.5 and its chain counterpart.
- `exists_open_nhds_countEmpirical_lower`, `exists_open_nhds_chainCountEmpirical_lower`:
  Proposition 3.6 and its chain counterpart.

## Source correspondence

`main.tex` (`arXiv:2106.07279v1`):
- Section 3: Propositions `\label{prop_1_G}`, and `\label{relevant_prop}`
  (via Lemma `\label{relative_Sanov}`, Lemma `\label{semicont}`, and Lemma
  `\label{relen_basic_prop}`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2106_07279

/-! ### 1. Chain counting random variable and LDP exponential helpers -/

section Helpers

/-- Coarse-grained counting variable `M^T_N(U) = \# \{ \alpha : L^T_{N, \alpha} \in U \}`. -/
def chainCountEmpirical {n : ℕ} {S Ω : Type*} [MeasurableSpace S] (T : Chain n)
    (Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S)
    (M : ℕ) (U : Set (ProbabilityMeasure (PSet n → S))) (ω : Ω) : ℕ := by
  classical
  exact (Finset.univ.filter fun α : Config n M ↦ chainEmpMeasure T Y M α ω ∈ U).card

theorem chainCountEmpirical_def {n : ℕ} {S Ω : Type*} [MeasurableSpace S] (T : Chain n)
    (Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S)
    (M : ℕ) (U : Set (ProbabilityMeasure (PSet n → S))) (ω : Ω) :
    chainCountEmpirical T Y M U ω =
      (let _ := Classical.decPred (fun α : Config n M ↦ chainEmpMeasure T Y M α ω ∈ U)
       (Finset.univ.filter fun α : Config n M ↦ chainEmpMeasure T Y M α ω ∈ U).card) := by
  classical
  rfl

/-- Asymptotic closed-set upper bound `P(Y_M ∈ F) ≤ exp(-N (b - δ))` extracted from `HasLDP`. -/
theorem eventually_measure_le_exp_of_hasLDP {X Ω : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {Y : ℕ → Ω → X} (hY : ∀ M : ℕ, AEMeasurable (Y M) P) {I : X → ℝ≥0∞}
    (hldp : TauCeti.Probability.HasLDP atTop (fun M : ℕ ↦ ((n * (M + 1) : ℝ≥0))⁻¹)
      (fun M : ℕ ↦ P.map (Y M)) I)
    {F : Set X} (hF : IsClosed F) {b : ℝ} (hb : ∀ x ∈ F, ENNReal.ofReal b ≤ I x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ M : ℕ in atTop,
      P (Y M ⁻¹' F) ≤ ENNReal.ofReal (Real.exp (-((n * (M + 1) : ℝ) * (b - δ)))) := by
  have hinf : ENNReal.ofReal b ≤ ⨅ x ∈ F, I x := le_iInf₂ hb
  have hub_lt : limsup (fun M : ℕ ↦ ((((n * (M + 1) : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) *
      ENNReal.log ((P.map (Y M)) F)) atTop < (-((b - δ) : ℝ) : EReal) := by
    refine (hldp.upper_bound F hF).trans_lt ?_
    have h1 : -((⨅ x ∈ F, I x : ℝ≥0∞) : EReal) ≤ -(b : EReal) :=
      EReal.neg_le_neg_iff.2 (EReal.coe_le_coe_ennreal_of_ofReal_le hinf)
    refine h1.trans_lt ?_
    rw [← EReal.coe_neg, ← EReal.coe_neg, EReal.coe_lt_coe_iff]
    linarith
  filter_upwards [eventually_lt_of_limsup_lt hub_lt] with M hM
  rw [Measure.map_apply_of_aemeasurable (hY M) hF.measurableSet] at hM
  rcases eq_or_ne (P (Y M ⁻¹' F)) 0 with hp0 | hp0
  · simp [hp0]
  · have hptop : P (Y M ⁻¹' F) ≠ ∞ := measure_ne_top P _
    have hp_pos : 0 < (P (Y M ⁻¹' F)).toReal := ENNReal.toReal_pos hp0 hptop
    rw [ENNReal.log_pos_real hp0 hptop, NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast,
      NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, ← EReal.coe_mul, ← EReal.coe_neg,
      EReal.coe_lt_coe_iff] at hM
    have hN_pos : (0 : ℝ) < (n * (M + 1) : ℝ) := by positivity
    have hlog : Real.log (P (Y M ⁻¹' F)).toReal < -((n * (M + 1) : ℝ) * (b - δ)) := by
      have hmul := mul_lt_mul_of_pos_left hM hN_pos
      have hN_ne : (n * (M + 1) : ℝ) ≠ 0 := hN_pos.ne'
      rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul] at hmul
      linarith
    have hexp : (P (Y M ⁻¹' F)).toReal ≤ Real.exp (-((n * (M + 1) : ℝ) * (b - δ))) :=
      (Real.exp_log hp_pos).symm.trans_le (Real.exp_le_exp.2 hlog.le)
    rw [← ENNReal.ofReal_toReal hptop]
    exact ENNReal.ofReal_le_ofReal hexp

/-- Asymptotic open-set lower bound `exp(-N (I(x₀) + δ)) ≤ P(Y_M ∈ G)` extracted from `HasLDP`. -/
theorem eventually_exp_le_measure_of_hasLDP {X Ω : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (hn : 0 < n) {Y : ℕ → Ω → X} (hY : ∀ M : ℕ, AEMeasurable (Y M) P) {I : X → ℝ≥0∞}
    (hldp : TauCeti.Probability.HasLDP atTop (fun M : ℕ ↦ ((n * (M + 1) : ℝ≥0))⁻¹)
      (fun M : ℕ ↦ P.map (Y M)) I)
    {G : Set X} (hG : IsOpen G) {x₀ : X} (hx₀ : x₀ ∈ G) (hfin : I x₀ ≠ ∞)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ M : ℕ in atTop,
      ENNReal.ofReal (Real.exp (-((n * (M + 1) : ℝ) * ((I x₀).toReal + δ)))) ≤ P (Y M ⁻¹' G) := by
  have hlb_lt : (-(((I x₀).toReal + δ) : ℝ) : EReal) <
      liminf (fun M : ℕ ↦ ((((n * (M + 1) : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) *
        ENNReal.log ((P.map (Y M)) G)) atTop := by
    have h1 : (-(((I x₀).toReal + δ) : ℝ) : EReal) < -((I x₀ : ℝ≥0∞) : EReal) := by
      rw [← EReal.coe_ennreal_toReal hfin, ← EReal.coe_neg, ← EReal.coe_neg, EReal.coe_lt_coe_iff]
      linarith
    have h2 : -((I x₀ : ℝ≥0∞) : EReal) ≤ -((⨅ x ∈ G, I x : ℝ≥0∞) : EReal) :=
      EReal.neg_le_neg_iff.2 (EReal.coe_ennreal_le_coe_ennreal_iff.2 (biInf_le I hx₀))
    exact h1.trans_le (h2.trans (hldp.lower_bound G hG))
  filter_upwards [eventually_lt_of_lt_liminf hlb_lt] with M hM
  rw [Measure.map_apply_of_aemeasurable (hY M) hG.measurableSet] at hM
  have hp0 : P (Y M ⁻¹' G) ≠ 0 := by
    intro h0
    have hN_pos : (0 : ℝ) < (((n * (M + 1) : ℝ≥0))⁻¹ : ℝ≥0) := inv_pos.2 (by positivity)
    rw [h0, ENNReal.log_zero, EReal.mul_bot_of_pos (EReal.coe_pos.2 hN_pos)] at hM
    exact not_lt_of_ge bot_le hM
  have hptop : P (Y M ⁻¹' G) ≠ ∞ := measure_ne_top P _
  have hp_pos : 0 < (P (Y M ⁻¹' G)).toReal := ENNReal.toReal_pos hp0 hptop
  rw [ENNReal.log_pos_real hp0 hptop, NNReal.coe_inv, NNReal.coe_mul, NNReal.coe_natCast,
    NNReal.coe_add, NNReal.coe_natCast, NNReal.coe_one, ← EReal.coe_mul, ← EReal.coe_neg,
    EReal.coe_lt_coe_iff] at hM
  have hN_pos : (0 : ℝ) < (n * (M + 1) : ℝ) := by positivity
  have hlog : -((n * (M + 1) : ℝ) * ((I x₀).toReal + δ)) < Real.log (P (Y M ⁻¹' G)).toReal := by
    have hmul := mul_lt_mul_of_pos_left hM hN_pos
    have hN_ne : (n * (M + 1) : ℝ) ≠ 0 := hN_pos.ne'
    rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul] at hmul
    linarith
  have hexp : Real.exp (-((n * (M + 1) : ℝ) * ((I x₀).toReal + δ))) ≤ (P (Y M ⁻¹' G)).toReal :=
    (Real.exp_le_exp.2 hlog.le).trans_eq (Real.exp_log hp_pos)
  rw [← ENNReal.ofReal_toReal hptop]
  exact ENNReal.ofReal_le_ofReal hexp

/-- Regularity helper: given a lower semicontinuous function `I` on a regular space with
`b ≤ 0 ∨ ENNReal.ofReal b < I ν`, any open neighborhood `V` of `ν` contains an open neighborhood
`U` whose closure satisfies `ENNReal.ofReal b ≤ I` pointwise. -/
private theorem exists_open_nhds_closure_le_rate {X : Type*} [TopologicalSpace X] [RegularSpace X]
    {I : X → ℝ≥0∞} (hI : LowerSemicontinuous I) {ν : X}
    {V : Set X} (hV : IsOpen V) (hνV : ν ∈ V) {b : ℝ} (hb : b ≤ 0 ∨ ENNReal.ofReal b < I ν) :
    ∃ U, IsOpen U ∧ ν ∈ U ∧ U ⊆ V ∧ ∀ ρ ∈ closure U, ENNReal.ofReal b ≤ I ρ := by
  let G : Set X := if b ≤ 0 then Set.univ else { ρ | ENNReal.ofReal b < I ρ }
  have hG_open : IsOpen G := by
    dsimp only [G]
    split_ifs
    · exact isOpen_univ
    · exact hI.isOpen_preimage (ENNReal.ofReal b)
  have hνG : ν ∈ G := by
    dsimp only [G]
    split_ifs with h
    · trivial
    · exact hb.resolve_left h
  obtain ⟨C, ⟨hC_nhds, hC_closed⟩, hC_sub⟩ :=
    (closed_nhds_basis ν).mem_iff.1 ((hV.inter hG_open).mem_nhds ⟨hνV, hνG⟩)
  refine ⟨interior C, isOpen_interior, mem_interior_iff_mem_nhds.2 hC_nhds,
    interior_subset.trans (hC_sub.trans Set.inter_subset_left), fun ρ hρ ↦ ?_⟩
  have hρG : ρ ∈ G := (hC_sub (hC_closed.closure_subset (closure_mono interior_subset hρ))).2
  dsimp only [G] at hρG
  split_ifs at hρG with h
  · rw [ENNReal.ofReal_eq_zero.2 h]; exact bot_le
  · exact hρG.le

private theorem exp_mul_log_two_eq_two_pow {n : ℕ} (M : ℕ) :
    Real.exp ((n * (M + 1) : ℝ) * Real.log 2) = ((2 ^ (n * (M + 1)) : ℕ) : ℝ) := by
  rw [show (n * (M + 1) : ℝ) * Real.log 2 = ((n * (M + 1) : ℕ) : ℝ) * Real.log 2 by
      push_cast; rfl,
    Real.exp_nat_mul, Real.exp_log (by norm_num)]
  push_cast; rfl

private theorem card_config_cast_eq_exp {n : ℕ} (M : ℕ) :
    (Fintype.card (Config n (M + 1)) : ℝ) = Real.exp ((n * (M + 1) : ℝ) * Real.log 2) := by
  rw [card_config, exp_mul_log_two_eq_two_pow M]

private theorem two_pow_mul_eq_exp {n : ℕ} (hn : 0 < n) (m M : ℕ) :
    ((2 ^ (m * (M + 1)) : ℕ) : ℝ) =
      Real.exp ((n * (M + 1) : ℝ) * ((m : ℝ) / (n : ℝ) * Real.log 2)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [show (n * (M + 1) : ℝ) * ((m : ℝ) / (n : ℝ) * Real.log 2) =
      ((m * (M + 1) : ℕ) : ℝ) * Real.log 2 by push_cast; field_simp]
  rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  push_cast; rfl

private def countGen {n : ℕ} {S Ω : Type*} [MeasurableSpace S]
    (L : ∀ M : ℕ, Config n (M + 1) → Ω → ProbabilityMeasure (PSet n → S))
    (M : ℕ) (U : Set (ProbabilityMeasure (PSet n → S))) (ω : Ω) : ℕ := by
  classical
  exact (Finset.univ.filter fun α : Config n (M + 1) ↦ L M α ω ∈ U).card

private theorem countGen_eq_sum {n : ℕ} {S Ω : Type*} [MeasurableSpace S]
    (L : ∀ M : ℕ, Config n (M + 1) → Ω → ProbabilityMeasure (PSet n → S))
    (M : ℕ) (U : Set (ProbabilityMeasure (PSet n → S))) (ω : Ω) :
    (countGen L M U ω : ℝ≥0∞) =
      ∑ α : Config n (M + 1), U.indicator (fun _ ↦ (1 : ℝ≥0∞)) (L M α ω) := by
  classical
  rw [countGen, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases h : L M α ω ∈ U <;> simp [h]

private theorem countGen_real_eq_sum {n : ℕ} {S Ω : Type*} [MeasurableSpace S]
    (L : ∀ M : ℕ, Config n (M + 1) → Ω → ProbabilityMeasure (PSet n → S))
    (M : ℕ) (U : Set (ProbabilityMeasure (PSet n → S))) (ω : Ω) :
    (countGen L M U ω : ℝ) =
      ∑ α : Config n (M + 1), U.indicator (fun _ ↦ (1 : ℝ)) (L M α ω) := by
  classical
  rw [countGen, Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  by_cases h : L M α ω ∈ U <;> simp [h]

private theorem exists_mem_of_countGen_ne_zero {n : ℕ} {S Ω : Type*} [MeasurableSpace S]
    {L : ∀ M : ℕ, Config n (M + 1) → Ω → ProbabilityMeasure (PSet n → S)}
    {M : ℕ} {U : Set (ProbabilityMeasure (PSet n → S))} {ω : Ω}
    (hω : countGen L M U ω ≠ 0) : ∃ α : Config n (M + 1), L M α ω ∈ U := by
  classical
  have hcard : 0 < (Finset.univ.filter fun α : Config n (M + 1) ↦ L M α ω ∈ U).card :=
    Nat.pos_of_ne_zero (by simpa only [countGen] using hω)
  obtain ⟨α, hα⟩ := Finset.card_pos.1 hcard
  exact ⟨α, (Finset.mem_filter.1 hα).2⟩

private theorem borelSpace_probMeasure_pi {ι S : Type*} [Finite ι] [TopologicalSpace S]
    [PolishSpace S] [MeasurableSpace S] [BorelSpace S] :
    BorelSpace (ProbabilityMeasure (ι → S)) := by
  have : SecondCountableTopology (ProbabilityMeasure (ι → S)) :=
    ProbabilityMeasure.instSecondCountableTopology
  exact TauCeti.MeasureTheory.ProbabilityMeasure.borelSpace

private theorem eventually_exp_mul_ge_const {n : ℕ} (hn : 0 < n) {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∀ᶠ M : ℕ in atTop, C ≤ Real.exp ((n * (M + 1) : ℝ) * c) := by
  have htend : Tendsto (fun M : ℕ ↦ Real.exp ((n * (M + 1) : ℝ) * c)) atTop atTop := by
    refine Real.tendsto_exp_atTop.comp ?_
    exact ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
      (Nat.cast_pos.2 hn)).atTop_mul_const hc
  exact htend.eventually_ge_atTop C

private theorem exists_open_nhds_countGen_upper {n : ℕ} {S Ω : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hn : 0 < n)
    (μ : PSet n → ProbabilityMeasure S)
    {ν : ProbabilityMeasure (PSet n → S)}
    (hfin : klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)) ≠ ∞)
    {V : Set (ProbabilityMeasure (PSet n → S))} (hV : IsOpen V) (hνV : ν ∈ V)
    {ε : ℝ} (hε : 0 < ε)
    (L : ∀ M : ℕ, Config n (M + 1) → Ω → ProbabilityMeasure (PSet n → S))
    (hL_aem : ∀ M α, AEMeasurable (L M α) P)
    (hident : ∀ M α, IdentDistrib (L M α) (L M (fun _ ↦ 0)) P P)
    (hldp : TauCeti.Probability.HasLDP atTop (fun M : ℕ ↦ ((n * (M + 1) : ℝ≥0))⁻¹)
      (fun M : ℕ ↦ P.map (L M (fun _ ↦ 0))) (TauCeti.Probability.sanovRate (productPSet μ))) :
    ∃ U, IsOpen U ∧ ν ∈ U ∧ U ⊆ V ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ M : ℕ in atTop,
        P { ω | Real.exp ((n * (M + 1) : ℝ) * (Real.log 2 -
            (klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S))).toReal + ε)) ≤
          (countGen L M U ω : ℝ) } ≤ ENNReal.ofReal (Real.exp (-(δ * (n * (M + 1) : ℝ)))) := by
  have : BorelSpace (ProbabilityMeasure (PSet n → S)) := borelSpace_probMeasure_pi
  let H : ℝ := (klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S))).toReal
  let b : ℝ := H - ε / 4
  have hb_cond : b ≤ 0 ∨ ENNReal.ofReal b < TauCeti.Probability.sanovRate (productPSet μ) ν := by
    by_cases hb0 : b ≤ 0
    · exact Or.inl hb0
    · refine Or.inr ?_
      rw [TauCeti.Probability.sanovRate_def, ← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff
        (lt_of_lt_of_le (not_le.1 hb0) (by dsimp [b]; linarith))).2 (by dsimp [b, H]; linarith)
  obtain ⟨U, hU_open, hνU, hUV, hU_rate⟩ := exists_open_nhds_closure_le_rate
    (TauCeti.Probability.isGoodRateFunction_sanovRate_polish (productPSet μ)).lowerSemicontinuous
    hV hνV hb_cond
  refine ⟨U, hU_open, hνU, hUV, ε / 4, by positivity, ?_⟩
  have htail := eventually_measure_le_exp_of_hasLDP hn (fun M ↦ hL_aem M (fun _ ↦ 0)) hldp
    isClosed_closure hU_rate (by positivity : 0 < ε / 4)
  filter_upwards [htail] with M hM
  let c : ℝ := Real.exp ((n * (M + 1) : ℝ) * (Real.log 2 - H + ε))
  have hc_pos : 0 < c := Real.exp_pos _
  have hae_sum : AEMeasurable (fun ω ↦ (countGen L M U ω : ℝ≥0∞)) P := by
    have : (fun ω ↦ (countGen L M U ω : ℝ≥0∞)) =
        fun ω ↦ ∑ α : Config n (M + 1), U.indicator (fun _ ↦ (1 : ℝ≥0∞)) (L M α ω) :=
      funext fun ω ↦ countGen_eq_sum L M U ω
    rw [this]
    refine Finset.aemeasurable_fun_sum _ fun α _ ↦ ?_
    exact (measurable_one.indicator hU_open.measurableSet).comp_aemeasurable (hL_aem M α)
  have hmarkov := mul_meas_ge_le_lintegral₀ hae_sum (ENNReal.ofReal c)
  have hset_sub : { ω | c ≤ (countGen L M U ω : ℝ) } ⊆
      { ω | ENNReal.ofReal c ≤ (countGen L M U ω : ℝ≥0∞) } := fun ω hω ↦ by
    simpa only [Set.mem_ofPred_eq, ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hω
  have hexp_cnt : ∫⁻ ω, (countGen L M U ω : ℝ≥0∞) ∂P =
      (Fintype.card (Config n (M + 1)) : ℝ≥0∞) * P (L M (fun _ ↦ 0) ⁻¹' U) := by
    simp_rw [countGen_eq_sum L M U]
    rw [lintegral_finsetSum' (Finset.univ)
        (f := fun α ω ↦ U.indicator (fun _ ↦ (1 : ℝ≥0∞)) (L M α ω)) fun α _ ↦
        (measurable_one.indicator hU_open.measurableSet).comp_aemeasurable (hL_aem M α)]
    have hterm (α : Config n (M + 1)) :
        ∫⁻ ω, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) (L M α ω) ∂P = P (L M (fun _ ↦ 0) ⁻¹' U) := by
      have h1 := (lintegral_map' (measurable_one.indicator hU_open.measurableSet).aemeasurable
        (hL_aem M α)).symm
      change ∫⁻ ω, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) (L M α ω) ∂P =
        ∫⁻ ρ, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) ρ ∂(P.map (L M α)) at h1
      rw [h1, (hident M α).map_eq, lintegral_indicator hU_open.measurableSet,
        setLIntegral_const, one_mul,
        Measure.map_apply_of_aemeasurable (hL_aem M (fun _ ↦ 0)) hU_open.measurableSet]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hU_le : P (L M (fun _ ↦ 0) ⁻¹' U) ≤
      ENNReal.ofReal (Real.exp (-((n * (M + 1) : ℝ) * (H - ε / 2)))) := by
    refine (measure_mono (Set.preimage_mono subset_closure)).trans ?_
    simpa only [b, show H - ε / 4 - ε / 4 = H - ε / 2 by ring] using hM
  have hmul_le : ENNReal.ofReal c * P { ω | c ≤ (countGen L M U ω : ℝ) } ≤
      ENNReal.ofReal c * ENNReal.ofReal (Real.exp (-(ε / 4 * (n * (M + 1) : ℝ)))) := by
    refine (mul_le_mul_of_nonneg_left (measure_mono hset_sub) bot_le).trans (hmarkov.trans ?_)
    rw [hexp_cnt]
    refine (mul_le_mul_of_nonneg_left hU_le bot_le).trans ?_
    dsimp only [c]
    rw [← ENNReal.ofReal_natCast, card_config_cast_eq_exp M,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have hpos : (0 : ℝ) ≤ (n * (M + 1) : ℝ) * ε := by positivity
    linarith
  have hdiv := mul_le_mul_of_nonneg_left hmul_le (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal c⁻¹)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hc_pos.le), inv_mul_cancel₀ hc_pos.ne',
    ENNReal.ofReal_one, one_mul, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.2 hc_pos.le),
    inv_mul_cancel₀ hc_pos.ne', ENNReal.ofReal_one, one_mul] at hdiv
  exact hdiv

private theorem exists_open_nhds_countGen_eq_zero_of_not_mem {n : ℕ} {S Ω : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hn : 0 < n)
    (μ : PSet n → ProbabilityMeasure S) {B : Finset (Fin n)}
    {ν : ProbabilityMeasure (PSet n → S)}
    (hν : ENNReal.ofReal ((B.card : ℝ) / (n : ℝ) * Real.log 2) <
      klDiv (psetMarginal ν B : Measure (subPSet B → S))
        (psetMarginal (productPSet μ) B : Measure (subPSet B → S)))
    {V : Set (ProbabilityMeasure (PSet n → S))} (hV : IsOpen V) (hνV : ν ∈ V)
    (L : ∀ M : ℕ, Config n (M + 1) → Ω → ProbabilityMeasure (PSet n → S))
    (hL_aem : ∀ M α, AEMeasurable (L M α) P)
    (hagree : ∀ M (α α' : Config n (M + 1)), (∀ j ∈ B, α j = α' j) →
      ∀ ω, psetMarginal (L M α ω) B = psetMarginal (L M α' ω) B)
    (hident : ∀ M (α α' : Config n (M + 1)),
      IdentDistrib (fun ω ↦ psetMarginal (L M α ω) B)
        (fun ω ↦ psetMarginal (L M α' ω) B) P P)
    (hldp : TauCeti.Probability.HasLDP atTop (fun M : ℕ ↦ ((n * (M + 1) : ℝ≥0))⁻¹)
      (fun M : ℕ ↦ P.map (fun ω ↦ psetMarginal (L M (fun _ ↦ 0) ω) B))
      (TauCeti.Probability.sanovRate (psetMarginal (productPSet μ) B))) :
    ∃ U, IsOpen U ∧ ν ∈ U ∧ U ⊆ V ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ M : ℕ in atTop, P { ω | countGen L M U ω ≠ 0 } ≤
        ENNReal.ofReal (Real.exp (-(δ * (n * (M + 1) : ℝ)))) := by
  classical
  have : SecondCountableTopology (ProbabilityMeasure (PSet n → S)) :=
    ProbabilityMeasure.instSecondCountableTopology
  have : BorelSpace (ProbabilityMeasure (PSet n → S)) := borelSpace_probMeasure_pi
  have : SecondCountableTopology (ProbabilityMeasure (subPSet B → S)) :=
    ProbabilityMeasure.instSecondCountableTopology
  have : BorelSpace (ProbabilityMeasure (subPSet B → S)) := borelSpace_probMeasure_pi
  let b0 : ℝ := (B.card : ℝ) / (n : ℝ) * Real.log 2
  have hlt_real : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal (b0 + 3 * δ) <
      TauCeti.Probability.sanovRate (psetMarginal (productPSet μ) B) (psetMarginal ν B) := by
    rw [TauCeti.Probability.sanovRate_def]
    by_cases htop : klDiv (psetMarginal ν B : Measure (subPSet B → S))
        (psetMarginal (productPSet μ) B : Measure (subPSet B → S)) = ∞
    · refine ⟨1, one_pos, ?_⟩; rw [htop]; exact ENNReal.ofReal_lt_top
    · have hb0_lt : b0 < (klDiv (psetMarginal ν B : Measure (subPSet B → S))
          (psetMarginal (productPSet μ) B : Measure (subPSet B → S))).toReal := by
        rw [← ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos (fun h0 ↦ by
            rw [h0] at hν; exact not_lt_of_ge bot_le hν) htop), ENNReal.ofReal_toReal htop]
        exact hν
      have hkl_pos : 0 < (klDiv (psetMarginal ν B : Measure (subPSet B → S))
          (psetMarginal (productPSet μ) B : Measure (subPSet B → S))).toReal :=
        lt_of_le_of_lt (by positivity) hb0_lt
      refine ⟨((klDiv (psetMarginal ν B : Measure (subPSet B → S))
        (psetMarginal (productPSet μ) B : Measure (subPSet B → S))).toReal - b0) / 4,
        by linarith, ?_⟩
      conv_rhs => rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff hkl_pos).2 (by linarith)
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := hlt_real
  obtain ⟨W, hW_open, hνW, _, hW_rate⟩ := exists_open_nhds_closure_le_rate
    (TauCeti.Probability.isGoodRateFunction_sanovRate_polish
      (psetMarginal (productPSet μ) B)).lowerSemicontinuous
    isOpen_univ trivial (Or.inr hδ_lt)
  have hmarg_cont : Continuous (fun ρ : ProbabilityMeasure (PSet n → S) ↦ psetMarginal ρ B) := by
    simpa only [psetMarginal_def] using continuous_marginal (S := S) (subPSet B)
  let U : Set (ProbabilityMeasure (PSet n → S)) := V ∩ (fun ρ ↦ psetMarginal ρ B) ⁻¹' W
  refine ⟨U, hV.inter (hW_open.preimage hmarg_cont), ⟨hνV, hνW⟩, Set.inter_subset_left,
    δ, hδ_pos, ?_⟩
  have hae_marg (M : ℕ) (α : Config n (M + 1)) :
      AEMeasurable (fun ω ↦ psetMarginal (L M α ω) B) P :=
    hmarg_cont.measurable.comp_aemeasurable (hL_aem M α)
  have htail := eventually_measure_le_exp_of_hasLDP hn (fun M ↦ hae_marg M (fun _ ↦ 0)) hldp
    isClosed_closure hW_rate (by positivity : 0 < δ)
  filter_upwards [htail] with M hM
  let extCfg (β : B → Fin (2 ^ (M + 1))) : Config n (M + 1) :=
    fun j ↦ if hj : j ∈ B then β ⟨j, hj⟩ else 0
  have hsub : { ω | countGen L M U ω ≠ 0 } ⊆
      ⋃ β : B → Fin (2 ^ (M + 1)), { ω | psetMarginal (L M (extCfg β) ω) B ∈ closure W } := by
    intro ω hω
    obtain ⟨α, hα⟩ := exists_mem_of_countGen_ne_zero hω
    have hαU : psetMarginal (L M α ω) B ∈ W := hα.2
    let β : B → Fin (2 ^ (M + 1)) := fun j ↦ α j.1
    refine Set.mem_iUnion.2 ⟨β, subset_closure ?_⟩
    have hag : psetMarginal (L M (extCfg β) ω) B = psetMarginal (L M α ω) B :=
      hagree M (extCfg β) α (fun j hj ↦ by simp [extCfg, β, hj]) ω
    rwa [hag]
  have hident_term (β : B → Fin (2 ^ (M + 1))) :
      P { ω | psetMarginal (L M (extCfg β) ω) B ∈ closure W } =
        P { ω | psetMarginal (L M (fun _ ↦ 0) ω) B ∈ closure W } := by
    have h1 := Measure.map_apply_of_aemeasurable (hae_marg M (extCfg β))
      (isClosed_closure (s := W)).measurableSet
    have h2 := Measure.map_apply_of_aemeasurable (hae_marg M (fun _ ↦ 0))
      (isClosed_closure (s := W)).measurableSet
    change P ((fun ω ↦ psetMarginal (L M (extCfg β) ω) B) ⁻¹' closure W) =
      P ((fun ω ↦ psetMarginal (L M (fun _ ↦ 0) ω) B) ⁻¹' closure W)
    rw [← h1, ← h2, (hident M (extCfg β) (fun _ ↦ 0)).map_eq]
  have hcard_sub : (Fintype.card (B → Fin (2 ^ (M + 1))) : ℝ) =
      Real.exp ((n * (M + 1) : ℝ) * b0) := by
    rw [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, ← pow_mul, mul_comm (M + 1) B.card]
    exact two_pow_mul_eq_exp hn B.card M
  calc P { ω | countGen L M U ω ≠ 0 }
      ≤ ∑ β : B → Fin (2 ^ (M + 1)),
          P { ω | psetMarginal (L M (extCfg β) ω) B ∈ closure W } :=
        (measure_mono hsub).trans (measure_iUnion_fintype_le _ _)
    _ = (Fintype.card (B → Fin (2 ^ (M + 1))) : ℝ≥0∞) *
          P { ω | psetMarginal (L M (fun _ ↦ 0) ω) B ∈ closure W } := by
        simp_rw [hident_term, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (Real.exp ((n * (M + 1) : ℝ) * b0)) *
          ENNReal.ofReal (Real.exp (-((n * (M + 1) : ℝ) * (b0 + 3 * δ - δ)))) := by
        rw [← ENNReal.ofReal_natCast, hcard_sub]
        exact mul_le_mul_of_nonneg_left hM bot_le
    _ ≤ ENNReal.ofReal (Real.exp (-(δ * (n * (M + 1) : ℝ)))) := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have hpos : (0 : ℝ) < (n * (M + 1) : ℝ) * δ := by positivity
        linarith

private theorem exists_open_nhds_countGen_lower {n : ℕ} {S Ω : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hn : 0 < n)
    (μ : PSet n → ProbabilityMeasure S)
    {ν : ProbabilityMeasure (PSet n → S)}
    (hfin : klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)) ≠ ∞)
    {V : Set (ProbabilityMeasure (PSet n → S))} (hV : IsOpen V) (hνV : ν ∈ V)
    {ε : ℝ} (hε : 0 < ε)
    (L : ∀ M : ℕ, Config n (M + 1) → Ω → ProbabilityMeasure (PSet n → S))
    (hL_aem : ∀ M α, AEMeasurable (L M α) P)
    (hident_single : ∀ M α, IdentDistrib (L M α) (L M (fun _ ↦ 0)) P P)
    (hldp_single : TauCeti.Probability.HasLDP atTop (fun M : ℕ ↦ ((n * (M + 1) : ℝ≥0))⁻¹)
      (fun M : ℕ ↦ P.map (L M (fun _ ↦ 0))) (TauCeti.Probability.sanovRate (productPSet μ)))
    {ι : Type*} [Finite ι] [Nonempty ι] [DecidableEq ι] (B : ι → Finset (Fin n))
    (hstrict : ∀ i : ι, klDiv (psetMarginal ν (B i) : Measure (subPSet (B i) → S))
        (psetMarginal (productPSet μ) (B i) : Measure (subPSet (B i) → S)) <
      ENNReal.ofReal (((B i).card : ℝ) / (n : ℝ) * Real.log 2))
    (g : ι → ℕ → Ω → ProbabilityMeasure (PSet n → S) × ProbabilityMeasure (PSet n → S))
    (hg_aem : ∀ i M, AEMeasurable (g i M) P)
    (hg_ldp : ∀ i : ι, TauCeti.Probability.HasLDP atTop (fun M : ℕ ↦ ((n * (M + 1) : ℝ≥0))⁻¹)
      (fun M ↦ P.map (g i M)) (relSanovRateGen μ (subPSet (B i))))
    (pairClass : ∀ M : ℕ, Config n (M + 1) → Config n (M + 1) → Option ι)
    (hpair_none : ∀ M α α', pairClass M α α' = none → IndepFun (L M α) (L M α') P)
    (hpair_some : ∀ M α α' i, pairClass M α α' = some i →
      IdentDistrib (fun ω ↦ (L M α ω, L M α' ω)) (g i M) P P)
    (hpair_card : ∀ M i,
      (Finset.univ.filter fun p : Config n (M + 1) × Config n (M + 1) ↦
        pairClass M p.1 p.2 = some i).card ≤
      2 ^ (n * (M + 1)) * 2 ^ ((n - (B i).card) * (M + 1))) :
    ∃ U, IsOpen U ∧ ν ∈ U ∧ U ⊆ V ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ M : ℕ in atTop,
        P { ω | (countGen L M U ω : ℝ) ≤ Real.exp ((n * (M + 1) : ℝ) * (Real.log 2 -
            (klDiv (ν : Measure (PSet n → S))
              (productPSet μ : Measure (PSet n → S))).toReal - ε)) } ≤
          ENNReal.ofReal (Real.exp (-(δ * (n * (M + 1) : ℝ)))) := by
  obtain ⟨_⟩ := nonempty_fintype ι
  have : SecondCountableTopology (ProbabilityMeasure (PSet n → S)) :=
    ProbabilityMeasure.instSecondCountableTopology
  have : BorelSpace (ProbabilityMeasure (PSet n → S)) := borelSpace_probMeasure_pi
  let H : ℝ := (klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S))).toReal
  let b_i (i : ι) : ℝ := ((B i).card : ℝ) / (n : ℝ) * Real.log 2
  let hmarg_fin (i : ι) :
      klDiv (psetMarginal ν (B i) : Measure (subPSet (B i) → S))
        (psetMarginal (productPSet μ) (B i) : Measure (subPSet (B i) → S)) ≠ ∞ :=
    ne_of_lt ((hstrict i).trans ENNReal.ofReal_lt_top)
  let gap (i : ι) : ℝ := b_i i - (klDiv (psetMarginal ν (B i) : Measure (subPSet (B i) → S))
    (psetMarginal (productPSet μ) (B i) : Measure (subPSet (B i) → S))).toReal
  have hgap_pos (i : ι) : 0 < gap i := by
    have hnn : 0 ≤ b_i i := by positivity
    have hlt := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top (hstrict i)
    rw [ENNReal.toReal_ofReal hnn] at hlt
    exact sub_pos.2 hlt
  let η : ℝ := Finset.univ.inf' Finset.univ_nonempty gap
  have hη_pos : 0 < η := (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ hgap_pos i
  have hη_le (i : ι) :
      (klDiv (psetMarginal ν (B i) : Measure (subPSet (B i) → S))
        (psetMarginal (productPSet μ) (B i) : Measure (subPSet (B i) → S))).toReal ≤
      b_i i - η := by
    have hle := Finset.inf'_le gap (Finset.mem_univ i)
    dsimp only [η, gap] at hle ⊢; linarith
  let klM (i : ι) : ℝ :=
    (klDiv (ν : Measure (PSet n → S))
      (marginalProd ν (productPSet μ) (subPSet (B i)) : Measure (PSet n → S))).toReal
  have hchain (i : ι) :
      H = (klDiv (psetMarginal ν (B i) : Measure (subPSet (B i) → S))
          (psetMarginal (productPSet μ) (B i) : Measure (subPSet (B i) → S))).toReal + klM i := by
    simpa only [H, klM, psetMarginal_def, productPSet_def] using
      toReal_klDiv_eq_toReal_klDiv_marginal_add (subPSet (B i))
        (by simpa only [← productPSet_def] using hfin)
  let G₁ : Set (ProbabilityMeasure (PSet n → S)) :=
    if H - η / 4 ≤ 0 then Set.univ
    else { ρ | ENNReal.ofReal (H - η / 4) <
      klDiv (ρ : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)) }
  have hG₁_open : IsOpen G₁ := by
    dsimp only [G₁]; split_ifs
    · exact isOpen_univ
    · exact (lowerSemicontinuous_klDiv_left (productPSet μ)).isOpen_preimage _
  have hνG₁ : ν ∈ G₁ := by
    dsimp only [G₁]; split_ifs with h
    · trivial
    · rw [Set.mem_ofPred_eq, ← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le (not_le.1 h) (by linarith))).2
        (by linarith)
  let G₂ (i : ι) : Set (ProbabilityMeasure (PSet n → S)) :=
    if klM i - η / 4 ≤ 0 then Set.univ
    else { θ | ENNReal.ofReal (klM i - η / 4) <
      klDiv (θ : Measure (PSet n → S))
        (marginalProd θ (productPSet μ) (subPSet (B i)) : Measure (PSet n → S)) }
  have hG₂_open (i : ι) : IsOpen (G₂ i) := by
    dsimp only [G₂]; split_ifs
    · exact isOpen_univ
    · exact (lowerSemicontinuous_klDiv_marginalProd (productPSet μ)
        (subPSet (B i))).isOpen_preimage _
  have hνG₂ (i : ι) : ν ∈ G₂ i := by
    dsimp only [G₂]; split_ifs with h
    · trivial
    · have hfinM : klDiv (ν : Measure (PSet n → S))
          (marginalProd ν (productPSet μ) (subPSet (B i)) : Measure (PSet n → S)) ≠ ∞ := by
        refine ne_top_of_le_ne_top hfin ?_
        simpa only [productPSet_def] using klDiv_marginalProd_le ν μ (subPSet (B i))
      rw [Set.mem_ofPred_eq, ← ENNReal.ofReal_toReal hfinM]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_lt_of_le (not_le.1 h) (by linarith))).2
        (by dsimp only [klM]; linarith)
  let W : Set (ProbabilityMeasure (PSet n → S)) := V ∩ G₁ ∩ ⋂ i : ι, G₂ i
  have hW_open : IsOpen W := hV.inter hG₁_open |>.inter (isOpen_iInter_of_finite hG₂_open)
  have hνW : ν ∈ W := ⟨⟨hνV, hνG₁⟩, Set.mem_iInter.2 hνG₂⟩
  obtain ⟨C, ⟨hC_nhds, hC_closed⟩, hC_sub⟩ :=
    (closed_nhds_basis ν).mem_iff.1 (hW_open.mem_nhds hνW)
  let U : Set (ProbabilityMeasure (PSet n → S)) := interior C
  have hU_open : IsOpen U := isOpen_interior
  have hνU : ν ∈ U := mem_interior_iff_mem_nhds.2 hC_nhds
  have hUV : U ⊆ V := interior_subset.trans (hC_sub.trans Set.inter_subset_left |>.trans
    Set.inter_subset_left)
  have hcl_sub : closure U ⊆ W :=
    (closure_mono interior_subset).trans (hC_closed.closure_subset.trans hC_sub)
  refine ⟨U, hU_open, hνU, hUV, η / 16, by positivity, ?_⟩
  have hrate_pair (i : ι) :
      ∀ p ∈ closure U ×ˢ closure U,
        ENNReal.ofReal (2 * H - b_i i + η / 2) ≤ relSanovRateGen μ (subPSet (B i)) p := by
    rintro ⟨ρ, θ⟩ ⟨hρ, hθ⟩
    by_cases hmarg : marginal ρ (subPSet (B i)) = marginal θ (subPSet (B i))
    · rw [relSanovRateGen_eq_klDiv_add μ (subPSet (B i)) hmarg, ← productPSet_def]
      have hρW := hcl_sub hρ
      have hθW := hcl_sub hθ
      have h1 : ENNReal.ofReal (H - η / 4) ≤
          klDiv (ρ : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)) := by
        have hρG₁ : ρ ∈ G₁ := hρW.1.2
        dsimp only [G₁] at hρG₁
        split_ifs at hρG₁ with h
        · rw [ENNReal.ofReal_eq_zero.2 h]; exact bot_le
        · exact hρG₁.le
      have h2 : ENNReal.ofReal (klM i - η / 4) ≤
          klDiv (θ : Measure (PSet n → S))
            (marginalProd θ (productPSet μ) (subPSet (B i)) : Measure (PSet n → S)) := by
        have hθG₂ : θ ∈ G₂ i := (Set.mem_iInter.1 hθW.2) i
        dsimp only [G₂] at hθG₂
        split_ifs at hθG₂ with h
        · rw [ENNReal.ofReal_eq_zero.2 h]; exact bot_le
        · exact hθG₂.le
      exact (ENNReal.ofReal_le_ofReal (by linarith [hchain i, hη_le i] :
        2 * H - b_i i + η / 2 ≤ (H - η / 4) + (klM i - η / 4))).trans
        (ENNReal.ofReal_add_le.trans (add_le_add h1 h2))
    · rw [relSanovRateGen_of_ne μ (subPSet (B i)) hmarg]
      exact le_top
  have htail_pairs : ∀ᶠ M : ℕ in atTop, ∀ i : ι,
      P (g i M ⁻¹' (closure U ×ˢ closure U)) ≤
        ENNReal.ofReal (Real.exp (-((n * (M + 1) : ℝ) * (2 * H - b_i i + η / 4)))) := by
    rw [Filter.eventually_all]
    intro i
    have hldp_i := eventually_measure_le_exp_of_hasLDP hn (hg_aem i) (hg_ldp i)
      (isClosed_closure.prod isClosed_closure) (hrate_pair i) (by positivity : 0 < η / 4)
    filter_upwards [hldp_i] with M hM
    simpa only [show 2 * H - b_i i + η / 2 - η / 4 = 2 * H - b_i i + η / 4 by ring] using hM
  let ξ : ℝ := min (ε / 2) (η / 16)
  have hξ_pos : 0 < ξ := lt_min (half_pos hε) (by positivity)
  have hfin_sanov : TauCeti.Probability.sanovRate (productPSet μ) ν ≠ ∞ := by
    rw [TauCeti.Probability.sanovRate_def]; exact hfin
  have htail_single := eventually_exp_le_measure_of_hasLDP hn (fun M ↦ hL_aem M (fun _ ↦ 0))
    hldp_single hU_open hνU hfin_sanov hξ_pos
  have htail_card : ∀ᶠ M : ℕ in atTop,
      4 * (Fintype.card ι : ℝ) ≤ Real.exp ((n * (M + 1) : ℝ) * (η / 16)) :=
    eventually_exp_mul_ge_const hn (by positivity : 0 < η / 16) _
  have htail_eps : ∀ᶠ M : ℕ in atTop, (2 : ℝ) ≤ Real.exp ((n * (M + 1) : ℝ) * (ε / 2)) :=
    eventually_exp_mul_ge_const hn (half_pos hε) 2
  filter_upwards [htail_pairs, htail_single, htail_card, htail_eps] with M hpairs hsingle hcard heps
  let N : ℝ := (n * (M + 1) : ℝ)
  have hN_pos : 0 < N := by dsimp [N]; positivity
  let f (α : Config n (M + 1)) (ω : Ω) : ℝ := U.indicator (fun _ ↦ (1 : ℝ)) (L M α ω)
  have hf_int (α : Config n (M + 1)) : Integrable (f α) P := by
    have hae : AEMeasurable (f α) P :=
      ((measurable_const (a := (1 : ℝ))).indicator hU_open.measurableSet).comp_aemeasurable
        (hL_aem M α)
    refine Integrable.of_bound hae.aestronglyMeasurable 1 (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs]; by_cases h : L M α ω ∈ U <;> simp [f, h]
  have hint_f (α : Config n (M + 1)) :
      ∫ ω, f α ω ∂P = P.real (L M (fun _ ↦ 0) ⁻¹' U) := by
    let g₁ : ProbabilityMeasure (PSet n → S) → ℝ := U.indicator (fun _ ↦ (1 : ℝ))
    have hg₁_meas : AEStronglyMeasurable g₁ (P.map (L M α)) :=
      ((measurable_const (a := (1 : ℝ))).indicator hU_open.measurableSet).aestronglyMeasurable
    have hmap_int : ∫ ω, f α ω ∂P = ∫ ρ, g₁ ρ ∂(P.map (L M α)) :=
      (MeasureTheory.integral_map (hL_aem M α) hg₁_meas).symm
    rw [hmap_int, (hident_single M α).map_eq]
    dsimp only [g₁]
    rw [integral_indicator hU_open.measurableSet, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Measure.map_apply_of_aemeasurable (hL_aem M (fun _ ↦ 0)) hU_open.measurableSet]
    rfl
  let Z (ω : Ω) : ℝ := (countGen L M U ω : ℝ)
  have hZ_sum (ω : Ω) : Z ω = ∑ α : Config n (M + 1), f α ω := countGen_real_eq_sum L M U ω
  have hZ_int : Integrable Z P := by
    rw [show Z = fun ω ↦ ∑ α : Config n (M + 1), f α ω from funext hZ_sum]
    exact MeasureTheory.integrable_finsetSum _ fun α _ ↦ hf_int α
  have hZ_sq_int : Integrable (fun ω ↦ Z ω ^ 2) P := by
    have hZ_bd (ω : Ω) : ‖Z ω ^ 2‖ ≤ (Fintype.card (Config n (M + 1)) : ℝ) ^ 2 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hZ_sum]
      refine sq_le_sq' ?_ ?_
      · have h0 : 0 ≤ ∑ α : Config n (M + 1), f α ω :=
          Finset.sum_nonneg fun α _ ↦ by by_cases h : L M α ω ∈ U <;> simp [f, h]
        linarith [show (0 : ℝ) ≤ (Fintype.card (Config n (M + 1)) : ℝ) by positivity]
      · calc ∑ α : Config n (M + 1), f α ω
            ≤ ∑ _α : Config n (M + 1), (1 : ℝ) := Finset.sum_le_sum fun α _ ↦ by
              by_cases h : L M α ω ∈ U <;> simp [f, h]
          _ = (Fintype.card (Config n (M + 1)) : ℝ) := by simp
    exact Integrable.of_bound (hZ_int.aestronglyMeasurable.pow 2) _ (ae_of_all P hZ_bd)
  let m₁ : ℝ := (Fintype.card (Config n (M + 1)) : ℝ) * P.real (L M (fun _ ↦ 0) ⁻¹' U)
  have hm₁_eq : ∫ ω, Z ω ∂P = m₁ := by
    simp_rw [hZ_sum]
    rw [MeasureTheory.integral_finsetSum _ fun α _ ↦ hf_int α]
    simp_rw [hint_f, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
  have hp_single_ge : Real.exp (-((n * (M + 1) : ℝ) * ((klDiv (ν : Measure (PSet n → S))
      (productPSet μ : Measure (PSet n → S))).toReal + ξ))) ≤
      P.real (L M (fun _ ↦ 0) ⁻¹' U) := by
    have h1 := ENNReal.toReal_mono (measure_ne_top P _) hsingle
    rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le, TauCeti.Probability.sanovRate_def] at h1
  have hm₁_ge : Real.exp (N * (Real.log 2 - H - ξ)) ≤ m₁ := by
    calc Real.exp (N * (Real.log 2 - H - ξ))
        = Real.exp (N * Real.log 2) * Real.exp (-(N * (H + ξ))) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ (Fintype.card (Config n (M + 1)) : ℝ) * P.real (L M (fun _ ↦ 0) ⁻¹' U) := by
          rw [card_config_cast_eq_exp M]
          exact mul_le_mul_of_nonneg_left hp_single_ge (Real.exp_pos _).le
  have hm₁_pos : 0 < m₁ := (Real.exp_pos _).trans_le hm₁_ge
  have hm₁_sq_ge : Real.exp (2 * N * (Real.log 2 - H - ξ)) ≤ m₁ ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.exp_pos _).le hm₁_ge 2
    rwa [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (N * (Real.log 2 - H - ξ)) =
      2 * N * (Real.log 2 - H - ξ) by push_cast; ring] at hsq
  have hthr_le : Real.exp (N * (Real.log 2 - H - ε)) ≤ m₁ / 2 := by
    have hξ_le : ξ ≤ ε / 2 := min_le_left _ _
    have h1 : Real.exp (N * (Real.log 2 - H - ε)) ≤
        (Real.exp (N * (ε / 2)))⁻¹ * Real.exp (N * (Real.log 2 - H - ξ)) := by
      rw [← Real.exp_neg, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      nlinarith
    have h2 : (Real.exp (N * (ε / 2)))⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) heps
    calc Real.exp (N * (Real.log 2 - H - ε))
        ≤ (Real.exp (N * (ε / 2)))⁻¹ * Real.exp (N * (Real.log 2 - H - ξ)) := h1
      _ ≤ (1 / 2) * m₁ := mul_le_mul h2 hm₁_ge (Real.exp_pos _).le (by norm_num)
      _ = m₁ / 2 := by ring
  have hprod_int (p : Config n (M + 1) × Config n (M + 1)) :
      Integrable (fun ω ↦ f p.1 ω * f p.2 ω) P := by
    refine Integrable.of_bound ((hf_int p.1).aestronglyMeasurable.mul
      (hf_int p.2).aestronglyMeasurable) 1 (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    by_cases h1 : L M p.1 ω ∈ U <;> by_cases h2 : L M p.2 ω ∈ U <;> simp [f, h1, h2]
  have hint_prod (p : Config n (M + 1) × Config n (M + 1)) :
      ∫ ω, f p.1 ω * f p.2 ω ∂P = P.real (L M p.1 ⁻¹' U ∩ L M p.2 ⁻¹' U) := by
    let g₂ : ProbabilityMeasure (PSet n → S) × ProbabilityMeasure (PSet n → S) → ℝ :=
      (U ×ˢ U).indicator (fun _ ↦ (1 : ℝ))
    have hg₂_eq : (fun ω ↦ f p.1 ω * f p.2 ω) = fun ω ↦ g₂ (L M p.1 ω, L M p.2 ω) := by
      ext ω
      by_cases h1 : L M p.1 ω ∈ U <;> by_cases h2 : L M p.2 ω ∈ U <;>
        simp [f, g₂, Set.mem_prod, h1, h2]
    have hg₂_meas : AEStronglyMeasurable g₂ (P.map (fun ω ↦ (L M p.1 ω, L M p.2 ω))) :=
      ((measurable_const (a := (1 : ℝ))).indicator
        (hU_open.prod hU_open).measurableSet).aestronglyMeasurable
    have hmap_int : ∫ ω, f p.1 ω * f p.2 ω ∂P =
        ∫ z, g₂ z ∂(P.map (fun ω ↦ (L M p.1 ω, L M p.2 ω))) := by
      rw [hg₂_eq]
      exact (MeasureTheory.integral_map ((hL_aem M p.1).prodMk (hL_aem M p.2)) hg₂_meas).symm
    rw [hmap_int]
    dsimp only [g₂]
    rw [integral_indicator (hU_open.prod hU_open).measurableSet, setIntegral_const, smul_eq_mul,
      mul_one, Measure.real, Measure.map_apply_of_aemeasurable
        ((hL_aem M p.1).prodMk (hL_aem M p.2)) (hU_open.prod hU_open).measurableSet]
    rfl
  let m₂ : ℝ := ∫ ω, Z ω ^ 2 ∂P
  have hm₂_eq : m₂ = ∑ p : Config n (M + 1) × Config n (M + 1),
      P.real (L M p.1 ⁻¹' U ∩ L M p.2 ⁻¹' U) := by
    have hsq_eq : (fun ω ↦ Z ω ^ 2) =
        fun ω ↦ ∑ p : Config n (M + 1) × Config n (M + 1), f p.1 ω * f p.2 ω := by
      ext ω; rw [hZ_sum, sq, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    dsimp only [m₂]; rw [hsq_eq, MeasureTheory.integral_finsetSum _ fun p _ ↦ hprod_int p]
    exact Finset.sum_congr rfl fun p _ ↦ hint_prod p
  let sNone : Finset (Config n (M + 1) × Config n (M + 1)) :=
    Finset.univ.filter fun p ↦ pairClass M p.1 p.2 = none
  let sSome (i : ι) : Finset (Config n (M + 1) × Config n (M + 1)) :=
    Finset.univ.filter fun p ↦ pairClass M p.1 p.2 = some i
  have hpart : m₂ = (∑ p ∈ sNone, P.real (L M p.1 ⁻¹' U ∩ L M p.2 ⁻¹' U)) +
      ∑ i : ι, ∑ p ∈ sSome i, P.real (L M p.1 ⁻¹' U ∩ L M p.2 ⁻¹' U) := by
    have hpt (p : Config n (M + 1) × Config n (M + 1)) :
        P.real (L M p.1 ⁻¹' U ∩ L M p.2 ⁻¹' U) =
          (if pairClass M p.1 p.2 = none then P.real (L M p.1 ⁻¹' U ∩ L M p.2 ⁻¹' U) else 0) +
          ∑ i : ι, if pairClass M p.1 p.2 = some i then
            P.real (L M p.1 ⁻¹' U ∩ L M p.2 ⁻¹' U) else 0 := by
      cases pairClass M p.1 p.2 with
      | none => simp
      | some j => simp
    rw [hm₂_eq]; simp_rw [sNone, sSome, Finset.sum_filter]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ ↦ hpt p
  have hnone_le : ∑ p ∈ sNone, P.real (L M p.1 ⁻¹' U ∩ L M p.2 ⁻¹' U) ≤ m₁ ^ 2 := by
    have hterm (p : Config n (M + 1) × Config n (M + 1)) (hp : p ∈ sNone) :
        P.real (L M p.1 ⁻¹' U ∩ L M p.2 ⁻¹' U) = P.real (L M (fun _ ↦ 0) ⁻¹' U) ^ 2 := by
      have hind := hpair_none M p.1 p.2 (Finset.mem_filter.1 hp).2
      have hinter := hind.measure_inter_preimage_eq_mul U U
        hU_open.measurableSet hU_open.measurableSet
      have h1 := Measure.map_apply_of_aemeasurable (hL_aem M p.1) hU_open.measurableSet
      have h2 := Measure.map_apply_of_aemeasurable (hL_aem M p.2) hU_open.measurableSet
      have h0 := Measure.map_apply_of_aemeasurable (hL_aem M (fun _ ↦ 0)) hU_open.measurableSet
      rw [Measure.real, hinter, ENNReal.toReal_mul, ← h1, ← h2, (hident_single M p.1).map_eq,
        (hident_single M p.2).map_eq, h0, sq]; rfl
    calc ∑ p ∈ sNone, P.real (L M p.1 ⁻¹' U ∩ L M p.2 ⁻¹' U)
        = (sNone.card : ℝ) * P.real (L M (fun _ ↦ 0) ⁻¹' U) ^ 2 := by
          rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Fintype.card (Config n (M + 1) × Config n (M + 1)) : ℕ) : ℝ) *
            P.real (L M (fun _ ↦ 0) ⁻¹' U) ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          exact Nat.cast_le.2 (sNone.card_le_univ)
      _ = m₁ ^ 2 := by
          rw [Fintype.card_prod, Nat.cast_mul]; dsimp [m₁]; ring
  have hsome_le (i : ι) : ∑ p ∈ sSome i, P.real (L M p.1 ⁻¹' U ∩ L M p.2 ⁻¹' U) ≤
      Real.exp (N * (2 * Real.log 2 - 2 * H - η / 4)) := by
    have hterm (p : Config n (M + 1) × Config n (M + 1)) (hp : p ∈ sSome i) :
        P.real (L M p.1 ⁻¹' U ∩ L M p.2 ⁻¹' U) ≤
          Real.exp (-(N * (2 * H - b_i i + η / 4))) := by
      have hid := hpair_some M p.1 p.2 i (Finset.mem_filter.1 hp).2
      have hcl_open : MeasurableSet (closure U ×ˢ closure U) :=
        (isClosed_closure.prod isClosed_closure).measurableSet
      have hm_p := Measure.map_apply_of_aemeasurable
        ((hL_aem M p.1).prodMk (hL_aem M p.2)) hcl_open
      have hm_g := Measure.map_apply_of_aemeasurable (hg_aem i M) hcl_open
      have hle_enn : P (L M p.1 ⁻¹' U ∩ L M p.2 ⁻¹' U) ≤
          P (g i M ⁻¹' (closure U ×ˢ closure U)) := by
        calc P (L M p.1 ⁻¹' U ∩ L M p.2 ⁻¹' U)
            ≤ P ((fun ω ↦ (L M p.1 ω, L M p.2 ω)) ⁻¹' (closure U ×ˢ closure U)) :=
              measure_mono fun ω ⟨h1, h2⟩ ↦ ⟨subset_closure h1, subset_closure h2⟩
          _ = P (g i M ⁻¹' (closure U ×ˢ closure U)) := by
              rw [← hm_p, hid.map_eq, hm_g]
      have hle_real := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hle_enn.trans (hpairs i))
      rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at hle_real
    have hBi_le : (B i).card ≤ n := by simpa using Finset.card_le_univ (B i)
    have hcard_exp : ((sSome i).card : ℝ) ≤ Real.exp (N * (2 * Real.log 2 - b_i i)) := by
      have h1 : ((sSome i).card : ℝ) ≤
          ((2 ^ (n * (M + 1)) * 2 ^ ((n - (B i).card) * (M + 1)) : ℕ) : ℝ) :=
        Nat.cast_le.2 (hpair_card M i)
      refine h1.trans_eq ?_
      rw [Nat.cast_mul, ← exp_mul_log_two_eq_two_pow M, two_pow_mul_eq_exp hn (n - (B i).card) M,
        ← Real.exp_add]
      congr 1
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      rw [Nat.cast_sub hBi_le]
      dsimp only [N, b_i]; field_simp; ring
    calc ∑ p ∈ sSome i, P.real (L M p.1 ⁻¹' U ∩ L M p.2 ⁻¹' U)
        ≤ ∑ _p ∈ sSome i, Real.exp (-(N * (2 * H - b_i i + η / 4))) :=
          Finset.sum_le_sum hterm
      _ = ((sSome i).card : ℝ) * Real.exp (-(N * (2 * H - b_i i + η / 4))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ Real.exp (N * (2 * Real.log 2 - b_i i)) *
            Real.exp (-(N * (2 * H - b_i i + η / 4))) :=
          mul_le_mul_of_nonneg_right hcard_exp (Real.exp_pos _).le
      _ = Real.exp (N * (2 * Real.log 2 - 2 * H - η / 4)) := by
          rw [← Real.exp_add]; congr 1; ring
  have hvar_eq : ∫ ω, (Z ω - m₁) ^ 2 ∂P = m₂ - m₁ ^ 2 := by
    have h_exp : (fun ω ↦ (Z ω - m₁) ^ 2) = fun ω ↦ (Z ω ^ 2 - (2 * m₁) * Z ω) + m₁ ^ 2 := by
      ext ω; ring
    have hmul_int : Integrable (fun ω ↦ (2 * m₁) * Z ω) P := hZ_int.const_mul (2 * m₁)
    have h1 : Integrable (fun ω ↦ Z ω ^ 2 - (2 * m₁) * Z ω) P :=
      (hZ_sq_int.sub hmul_int).congr (Filter.Eventually.of_forall fun ω ↦ rfl)
    have h2 : ∫ ω, (Z ω ^ 2 - (2 * m₁) * Z ω) ∂P = m₂ - 2 * m₁ * m₁ := by
      rw [integral_sub hZ_sq_int hmul_int, integral_const_mul, hm₁_eq]
    rw [h_exp, integral_add h1 (integrable_const _), h2, integral_const, smul_eq_mul]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one]; ring
  have hvar_le : m₂ - m₁ ^ 2 ≤
      (Fintype.card ι : ℝ) * Real.exp (N * (2 * Real.log 2 - 2 * H - η / 4)) := by
    have hsum_some : ∑ i : ι, ∑ p ∈ sSome i, P.real (L M p.1 ⁻¹' U ∩ L M p.2 ⁻¹' U) ≤
        (Fintype.card ι : ℝ) * Real.exp (N * (2 * Real.log 2 - 2 * H - η / 4)) :=
      (Finset.sum_le_sum fun i _ ↦ hsome_le i).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])
    linarith
  have hcheb_sub : { ω | Z ω ≤ Real.exp (N * (Real.log 2 - H - ε)) } ⊆
      { ω | (m₁ / 2) ^ 2 ≤ (Z ω - m₁) ^ 2 } := fun ω hω ↦ by
    change Z ω ≤ Real.exp (N * (Real.log 2 - H - ε)) at hω
    have hle : m₁ / 2 ≤ m₁ - Z ω := by linarith [hω, hthr_le]
    have hsq := sq_le_sq' (by linarith [hm₁_pos]) hle
    simpa only [Set.mem_ofPred_eq, show (m₁ - Z ω) ^ 2 = (Z ω - m₁) ^ 2 by ring] using hsq
  have hvar_int : Integrable (fun ω ↦ (Z ω - m₁) ^ 2) P := by
    rw [show (fun ω ↦ (Z ω - m₁) ^ 2) = fun ω ↦ Z ω ^ 2 - 2 * m₁ * Z ω + m₁ ^ 2 from by
      ext ω; ring]
    exact (hZ_sq_int.sub (hZ_int.const_mul _)).add (integrable_const _)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω ↦ sq_nonneg _)
    hvar_int ((m₁ / 2) ^ 2)
  rw [hvar_eq] at hmarkov
  have hP_real : P.real { ω | Z ω ≤ Real.exp (N * (Real.log 2 - H - ε)) } ≤
      Real.exp (-(η / 16 * N)) := by
    have hm1_sq_pos : 0 < (m₁ / 2) ^ 2 := sq_pos_of_pos (half_pos hm₁_pos)
    have h1 : (m₁ / 2) ^ 2 * P.real { ω | Z ω ≤ Real.exp (N * (Real.log 2 - H - ε)) } ≤
        (Fintype.card ι : ℝ) * Real.exp (N * (2 * Real.log 2 - 2 * H - η / 4)) :=
      (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hcheb_sub))
        hm1_sq_pos.le).trans (hmarkov.trans hvar_le)
    have h2 : P.real { ω | Z ω ≤ Real.exp (N * (Real.log 2 - H - ε)) } ≤
        4 * (Fintype.card ι : ℝ) * Real.exp (N * (2 * Real.log 2 - 2 * H - η / 4)) / m₁ ^ 2 := by
      have hdiv := div_le_div_of_nonneg_right h1 hm1_sq_pos.le
      rw [mul_div_cancel_left₀ _ hm1_sq_pos.ne'] at hdiv
      refine hdiv.trans_eq ?_; field_simp; ring
    have h3 : 4 * (Fintype.card ι : ℝ) * Real.exp (N * (2 * Real.log 2 - 2 * H - η / 4)) /
        m₁ ^ 2 ≤ Real.exp (N * (η / 16)) *
        (Real.exp (N * (2 * Real.log 2 - 2 * H - η / 4)) /
          Real.exp (2 * N * (Real.log 2 - H - ξ))) := by
      have hnum : 4 * (Fintype.card ι : ℝ) * Real.exp (N * (2 * Real.log 2 - 2 * H - η / 4)) ≤
          Real.exp (N * (η / 16)) * Real.exp (N * (2 * Real.log 2 - 2 * H - η / 4)) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
      have hdiv_num := div_le_div_of_nonneg_right hnum (sq_nonneg m₁)
      have hden := div_le_div_of_nonneg_left
        (mul_nonneg (Real.exp_pos (N * (η / 16))).le
          (Real.exp_pos (N * (2 * Real.log 2 - 2 * H - η / 4))).le)
        (Real.exp_pos (2 * N * (Real.log 2 - H - ξ))) hm₁_sq_ge
      exact (hdiv_num.trans hden).trans_eq (by ring)
    have h4 : Real.exp (N * (η / 16)) *
        (Real.exp (N * (2 * Real.log 2 - 2 * H - η / 4)) /
          Real.exp (2 * N * (Real.log 2 - H - ξ))) ≤ Real.exp (-(η / 16 * N)) := by
      rw [mul_div_assoc', ← Real.exp_add, ← Real.exp_sub]
      refine Real.exp_le_exp.2 ?_
      have hξ_eta : ξ ≤ η / 16 := min_le_right _ _
      nlinarith
    exact h2.trans (h3.trans h4)
  rw [← ofReal_measureReal (measure_ne_top P _)]
  exact ENNReal.ofReal_le_ofReal hP_real

end Helpers

/-! ### 2. Nonhierarchical counting estimates (Propositions 3.4, 3.5, 3.6) -/

section NonhierarchicalCounting

private theorem countGen_empMeasure_eq {n : ℕ} {S Ω : Type*} [MeasurableSpace S]
    (X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S)
    (M : ℕ) (U : Set (ProbabilityMeasure (PSet n → S))) (ω : Ω) :
    countGen (fun M α ω ↦ empMeasure X (M + 1) α ω) M U ω = countEmpirical X (M + 1) U ω := by
  classical
  rw [countGen, countEmpirical_def]

private theorem countGen_chainEmpMeasure_eq {n : ℕ} {S Ω : Type*} [MeasurableSpace S]
    (T : Chain n) (Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S)
    (M : ℕ) (U : Set (ProbabilityMeasure (PSet n → S))) (ω : Ω) :
    countGen (fun M α ω ↦ chainEmpMeasure T Y (M + 1) α ω) M U ω =
      chainCountEmpirical T Y (M + 1) U ω := by
  classical
  rw [countGen, chainCountEmpirical_def]

/-- **Proposition 3.4 (`prop_1_G`)**: upper-tail Markov/Sanov bound for `countEmpirical`. -/
theorem exists_open_nhds_countEmpirical_upper {n : ℕ} {S Ω : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} (hn : 0 < n) {μ : PSet n → ProbabilityMeasure S}
    {X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S} (hX : IsDisorderLaw P μ X)
    {ν : ProbabilityMeasure (PSet n → S)}
    (hfin : klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)) ≠ ∞)
    {V : Set (ProbabilityMeasure (PSet n → S))} (hV : IsOpen V) (hνV : ν ∈ V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U, IsOpen U ∧ ν ∈ U ∧ U ⊆ V ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ M : ℕ in atTop,
        P { ω | Real.exp ((n * (M + 1) : ℝ) * (Real.log 2 -
            (klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S))).toReal + ε)) ≤
          (countEmpirical X (M + 1) U ω : ℝ) } ≤
          ENNReal.ofReal (Real.exp (-(δ * (n * (M + 1) : ℝ)))) := by
  have := hX.isProbabilityMeasure
  obtain ⟨U, hU, hνU, hUV, δ, hδ, h⟩ := exists_open_nhds_countGen_upper hn μ hfin hV hνV hε
    (fun M α ω ↦ empMeasure X (M + 1) α ω)
    (fun M α ↦ (hasLaw_empMeasure hX (M + 1) α).aemeasurable)
    (fun M α ↦ identDistrib_empMeasure hX (M + 1) α (fun _ ↦ 0))
    (hasLDP_empMeasure hn hX (fun _ _ ↦ 0))
  exact ⟨U, hU, hνU, hUV, δ, hδ, by simpa only [countGen_empMeasure_eq] using h⟩

/-- **Proposition 3.5 (`prop_2_G`, single violated constraint)**: if `ν ∉ constraintSet n μ J.1`,
there is an open neighborhood `U ⊆ V` of `ν` with exponentially small probability of
`countEmpirical X (M + 1) U ≠ 0`. -/
theorem exists_open_nhds_countEmpirical_eq_zero_of_not_mem_constraintSet {n : ℕ} {S Ω : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} (hn : 0 < n) {μ : PSet n → ProbabilityMeasure S}
    {X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S} (hX : IsDisorderLaw P μ X)
    {ν : ProbabilityMeasure (PSet n → S)} {J : PSet n}
    (hJ : ν ∉ constraintSet n μ J.1)
    {V : Set (ProbabilityMeasure (PSet n → S))} (hV : IsOpen V) (hνV : ν ∈ V) :
    ∃ U, IsOpen U ∧ ν ∈ U ∧ U ⊆ V ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ M : ℕ in atTop,
        P { ω | countEmpirical X (M + 1) U ω ≠ 0 } ≤
          ENNReal.ofReal (Real.exp (-(δ * (n * (M + 1) : ℝ)))) := by
  have := hX.isProbabilityMeasure
  obtain ⟨U, hU, hνU, hUV, δ, hδ, h⟩ := exists_open_nhds_countGen_eq_zero_of_not_mem hn μ
    (lt_of_not_ge fun hle ↦ hJ ((mem_constraintSet n μ J.1 ν).2 hle)) hV hνV
    (fun M α ω ↦ empMeasure X (M + 1) α ω)
    (fun M α ↦ (hasLaw_empMeasure hX (M + 1) α).aemeasurable)
    (fun M α α' h ↦ psetMarginal_empMeasure_eq_of_eq_on X h)
    (fun M α α' ↦ identDistrib_psetMarginal_empMeasure hX (M + 1) α α' J.1)
    (hasLDP_psetMarginal_empMeasure hn hX J.1 (fun _ _ ↦ 0))
  exact ⟨U, hU, hνU, hUV, δ, hδ, by simpa only [countGen_empMeasure_eq] using h⟩

/-- **Proposition 3.5 (`prop_2_G`, infeasible locus)**: if `ν ∉ feasibleSet n μ`, there is an open
neighborhood `U ⊆ V` of `ν` with exponentially small probability of `M_N(U) ≠ 0`. -/
theorem exists_open_nhds_countEmpirical_eq_zero_of_not_mem_feasibleSet {n : ℕ} {S Ω : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} (hn : 0 < n) {μ : PSet n → ProbabilityMeasure S}
    {X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S} (hX : IsDisorderLaw P μ X)
    {ν : ProbabilityMeasure (PSet n → S)} (hν : ν ∉ feasibleSet n μ)
    {V : Set (ProbabilityMeasure (PSet n → S))} (hV : IsOpen V) (hνV : ν ∈ V) :
    ∃ U, IsOpen U ∧ ν ∈ U ∧ U ⊆ V ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ M : ℕ in atTop,
        P { ω | countEmpirical X (M + 1) U ω ≠ 0 } ≤
          ENNReal.ofReal (Real.exp (-(δ * (n * (M + 1) : ℝ)))) := by
  rw [mem_feasibleSet] at hν
  push Not at hν
  obtain ⟨J, hJ⟩ := hν
  exact exists_open_nhds_countEmpirical_eq_zero_of_not_mem_constraintSet hn hX hJ hV hνV

/-- **Proposition 3.6 (`relevant_prop`)**: second-moment Chebyshev lower-tail estimate for
`countEmpirical` around any strictly feasible `ν`. -/
theorem exists_open_nhds_countEmpirical_lower {n : ℕ} {S Ω : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} (hn : 0 < n) {μ : PSet n → ProbabilityMeasure S}
    {X : (J : PSet n) → ((j : J.1) → ℕ) → ℕ → Ω → S} (hX : IsDisorderLaw P μ X)
    {ν : ProbabilityMeasure (PSet n → S)}
    (hstrict : ∀ J : PSet n, ν ∈ strictConstraintSet n μ J.1)
    {V : Set (ProbabilityMeasure (PSet n → S))} (hV : IsOpen V) (hνV : ν ∈ V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U, IsOpen U ∧ ν ∈ U ∧ U ⊆ V ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ M : ℕ in atTop,
        P { ω | (countEmpirical X (M + 1) U ω : ℝ) ≤ Real.exp ((n * (M + 1) : ℝ) * (Real.log 2 -
            (klDiv (ν : Measure (PSet n → S))
              (productPSet μ : Measure (PSet n → S))).toReal - ε)) } ≤
          ENNReal.ofReal (Real.exp (-(δ * (n * (M + 1) : ℝ)))) := by
  classical
  have := hX.isProbabilityMeasure
  have : Nonempty (PSet n) := ⟨⟨Finset.univ, ⟨⟨0, hn⟩, Finset.mem_univ _⟩⟩⟩
  let Juniv : PSet n := ⟨Finset.univ, ⟨⟨0, hn⟩, Finset.mem_univ _⟩⟩
  have hfin : klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)) ≠ ∞ := by
    rw [← klDiv_psetMarginal_univ ν (productPSet μ)]
    exact ne_of_lt ((mem_strictConstraintSet n μ _ ν).1 (hstrict Juniv) |>.trans
      ENNReal.ofReal_lt_top)
  let g (J : PSet n) (M : ℕ) (ω : Ω) :
      ProbabilityMeasure (PSet n → S) × ProbabilityMeasure (PSet n → S) :=
    (empMeasure X (M + 1) (fun _ ↦ 0) ω,
      empMeasure X (M + 1) (fun j ↦ if j ∈ J.1 then 0 else 1) ω)
  let pairClass (M : ℕ) (α α' : Config n (M + 1)) : Option (PSet n) :=
    let A := Finset.univ.filter fun j : Fin n ↦ α j = α' j
    if hA : A.Nonempty then some ⟨A, hA⟩ else none
  have h01 (M : ℕ) : (0 : Fin (2 ^ (M + 1))) ≠ 1 := by
    intro h
    have hpow : 1 < 2 ^ (M + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero M)
    have hval := congrArg Fin.val h
    change 0 = 1 % 2 ^ (M + 1) at hval
    rw [Nat.mod_eq_of_lt hpow] at hval
    exact Nat.zero_ne_one hval
  have hg_ldp (J : PSet n) :
      TauCeti.Probability.HasLDP atTop (fun M : ℕ ↦ ((n * (M + 1) : ℝ≥0))⁻¹)
        (fun M ↦ P.map (g J M)) (relSanovRateGen μ (subPSet J.1)) := by
    rw [show relSanovRateGen μ (subPSet J.1) = relSanovRate n μ J from
      funext fun p ↦ (relSanovRate_def n μ J p).symm]
    exact hasLDP_pair_empMeasure hn hX J
      (fun _ _ ↦ 0) (fun _ j ↦ if j ∈ J.1 then 0 else 1)
      (fun _ j hj ↦ by simp [hj]) (fun M j hj ↦ by simp [hj, h01 M])
  have hg_aem (J : PSet n) (M : ℕ) : AEMeasurable (g J M) P :=
    (hasLaw_pair_empMeasure hX (M + 1) J (fun j hj ↦ by simp [hj])
      (fun j hj ↦ by simp [hj, h01 M])).aemeasurable
  obtain ⟨U, hU, hνU, hUV, δ, hδ, h⟩ := exists_open_nhds_countGen_lower hn μ hfin hV hνV hε
    (fun M α ω ↦ empMeasure X (M + 1) α ω)
    (fun M α ↦ (hasLaw_empMeasure hX (M + 1) α).aemeasurable)
    (fun M α ↦ identDistrib_empMeasure hX (M + 1) α (fun _ ↦ 0))
    (hasLDP_empMeasure hn hX (fun _ _ ↦ 0)) (fun J : PSet n ↦ J.1)
    (fun J ↦ (mem_strictConstraintSet n μ J.1 ν).1 (hstrict J))
    g hg_aem hg_ldp pairClass
    (fun M α α' hnone ↦ by
      dsimp only [pairClass] at hnone
      by_cases hA : (Finset.univ.filter fun j : Fin n ↦ α j = α' j).Nonempty
      · rw [dite_eq_left hA] at hnone; cases hnone
      · refine indepFun_empMeasure_of_disjoint hX (M + 1) fun j heq ↦ hA ⟨j, ?_⟩
        simp [heq])
    (fun M α α' J hsome ↦ by
      dsimp only [pairClass] at hsome
      by_cases hA : (Finset.univ.filter fun j : Fin n ↦ α j = α' j).Nonempty
      · rw [dite_eq_left hA] at hsome
        obtain rfl := Option.some.inj hsome
        refine identDistrib_pair_empMeasure hX (M + 1) ⟨_, hA⟩
          (fun j hj ↦ (Finset.mem_filter.1 hj).2)
          (fun j hj ↦ by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hj)
          (fun j hj ↦ by simp [hj]) (fun j hj ↦ by simp [hj, h01 M])
      · rw [dite_eq_right hA] at hsome; cases hsome)
    (fun M J ↦ by
      let S := Finset.univ.filter fun p : Config n (M + 1) × Config n (M + 1) ↦
        pairClass M p.1 p.2 = some J
      let f : S → Config n (M + 1) × (↥(J.1ᶜ) → Fin (2 ^ (M + 1))) :=
        fun p ↦ (p.1.1, fun j ↦ p.1.2 j.1)
      have hf_inj : Function.Injective f := by
        rintro ⟨⟨α₁, α₁'⟩, h1⟩ ⟨⟨α₂, α₂'⟩, h2⟩ heq
        have ha : α₁ = α₂ := congrArg Prod.fst heq
        subst ha
        have hsub1 : ∀ j ∈ J.1, α₁ j = α₁' j := by
          have h1' := (Finset.mem_filter.1 h1).2
          dsimp only [pairClass] at h1'
          by_cases hA : (Finset.univ.filter fun j : Fin n ↦ α₁ j = α₁' j).Nonempty
          · rw [dite_eq_left hA] at h1'
            obtain rfl := Option.some.inj h1'; exact fun j hj ↦ (Finset.mem_filter.1 hj).2
          · rw [dite_eq_right hA] at h1'; cases h1'
        have hsub2 : ∀ j ∈ J.1, α₁ j = α₂' j := by
          have h2' := (Finset.mem_filter.1 h2).2
          dsimp only [pairClass] at h2'
          by_cases hA : (Finset.univ.filter fun j : Fin n ↦ α₁ j = α₂' j).Nonempty
          · rw [dite_eq_left hA] at h2'
            obtain rfl := Option.some.inj h2'; exact fun j hj ↦ (Finset.mem_filter.1 hj).2
          · rw [dite_eq_right hA] at h2'; cases h2'
        have hb : α₁' = α₂' := funext fun j ↦ by
          by_cases hj : j ∈ J.1
          · exact (hsub1 j hj).symm.trans (hsub2 j hj)
          · exact congrFun (congrArg Prod.snd heq) ⟨j, Finset.mem_compl.2 hj⟩
        subst hb; rfl
      have hcard := Fintype.card_le_of_injective f hf_inj
      rw [Fintype.card_coe, Fintype.card_prod, card_config, Fintype.card_fun,
        Fintype.card_coe, Fintype.card_fin, Finset.card_compl, Fintype.card_fin, ← pow_mul,
        mul_comm (M + 1)] at hcard
      exact hcard)
  exact ⟨U, hU, hνU, hUV, δ, hδ, by simpa only [countGen_empMeasure_eq] using h⟩

end NonhierarchicalCounting

/-! ### 3. Coarse-grained chain counting estimates (Bolthausen-Kistler 2012) -/

section ChainCounting

/-- Upper-tail Markov/Sanov bound (`prop_1_G`) for the coarse-grained `chainCountEmpirical`. -/
theorem exists_open_nhds_chainCountEmpirical_upper {n : ℕ} {S Ω : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} (hn : 0 < n) {μ : PSet n → ProbabilityMeasure S} (T : Chain n)
    {Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S}
    (hY : IsChainDisorderLaw P μ T Y) {ν : ProbabilityMeasure (PSet n → S)}
    (hfin : klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)) ≠ ∞)
    {V : Set (ProbabilityMeasure (PSet n → S))} (hV : IsOpen V) (hνV : ν ∈ V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U, IsOpen U ∧ ν ∈ U ∧ U ⊆ V ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ M : ℕ in atTop,
        P { ω | Real.exp ((n * (M + 1) : ℝ) * (Real.log 2 -
            (klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S))).toReal + ε)) ≤
          (chainCountEmpirical T Y (M + 1) U ω : ℝ) } ≤
          ENNReal.ofReal (Real.exp (-(δ * (n * (M + 1) : ℝ)))) := by
  have := hY.isProbabilityMeasure
  obtain ⟨U, hU, hνU, hUV, δ, hδ, h⟩ := exists_open_nhds_countGen_upper hn μ hfin hV hνV hε
    (fun M α ω ↦ chainEmpMeasure T Y (M + 1) α ω)
    (fun M α ↦ (hasLaw_chainEmpMeasure hY (M + 1) α).aemeasurable)
    (fun M α ↦ identDistrib_chainEmpMeasure hY (M + 1) α (fun _ ↦ 0))
    (hasLDP_chainEmpMeasure hn hY (fun _ _ ↦ 0))
  exact ⟨U, hU, hνU, hUV, δ, hδ, by simpa only [countGen_chainEmpMeasure_eq] using h⟩

/-- Infeasible-level exclusion (`prop_2_G`) for `chainCountEmpirical` at a violated chain level. -/
theorem exists_open_nhds_chainCountEmpirical_eq_zero_of_not_mem_constraintSet {n : ℕ} {S Ω : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} (hn : 0 < n) {μ : PSet n → ProbabilityMeasure S} (T : Chain n)
    {Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S}
    (hY : IsChainDisorderLaw P μ T Y) {ν : ProbabilityMeasure (PSet n → S)} {k : Fin n}
    (hk : ν ∉ constraintSet n μ (T.level k.succ))
    {V : Set (ProbabilityMeasure (PSet n → S))} (hV : IsOpen V) (hνV : ν ∈ V) :
    ∃ U, IsOpen U ∧ ν ∈ U ∧ U ⊆ V ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ M : ℕ in atTop,
        P { ω | chainCountEmpirical T Y (M + 1) U ω ≠ 0 } ≤
          ENNReal.ofReal (Real.exp (-(δ * (n * (M + 1) : ℝ)))) := by
  have := hY.isProbabilityMeasure
  obtain ⟨U, hU, hνU, hUV, δ, hδ, h⟩ := exists_open_nhds_countGen_eq_zero_of_not_mem hn μ
    (lt_of_not_ge fun hle ↦ hk ((mem_constraintSet n μ (T.level k.succ) ν).2 hle)) hV hνV
    (fun M α ω ↦ chainEmpMeasure T Y (M + 1) α ω)
    (fun M α ↦ (hasLaw_chainEmpMeasure hY (M + 1) α).aemeasurable)
    (fun _M _α _α' h ↦ marginal_chainEmpMeasure_eq_of_eq_on_level T Y h)
    (fun M α α' ↦ identDistrib_prefixMarginal_chainEmpMeasure hY (M + 1) α α' k.succ)
    (hasLDP_prefixMarginal_chainEmpMeasure hn hY k.succ (fun _ _ ↦ 0))
  exact ⟨U, hU, hνU, hUV, δ, hδ, by simpa only [countGen_chainEmpMeasure_eq] using h⟩

/-- Infeasible-locus exclusion (`prop_2_G`) for `chainCountEmpirical` outside `chainFeasibleSet`. -/
theorem exists_open_nhds_chainCountEmpirical_eq_zero_of_not_mem_chainFeasibleSet {n : ℕ}
    {S Ω : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    [MeasurableSpace Ω] {P : Measure Ω} (hn : 0 < n) {μ : PSet n → ProbabilityMeasure S}
    (T : Chain n) {Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S}
    (hY : IsChainDisorderLaw P μ T Y) {ν : ProbabilityMeasure (PSet n → S)}
    (hν : ν ∉ chainFeasibleSet n μ T)
    {V : Set (ProbabilityMeasure (PSet n → S))} (hV : IsOpen V) (hνV : ν ∈ V) :
    ∃ U, IsOpen U ∧ ν ∈ U ∧ U ⊆ V ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ M : ℕ in atTop,
        P { ω | chainCountEmpirical T Y (M + 1) U ω ≠ 0 } ≤
          ENNReal.ofReal (Real.exp (-(δ * (n * (M + 1) : ℝ)))) := by
  rw [mem_chainFeasibleSet] at hν
  push Not at hν
  obtain ⟨k, hk⟩ := hν
  exact exists_open_nhds_chainCountEmpirical_eq_zero_of_not_mem_constraintSet hn T hY hk hV hνV

/-- Second-moment Chebyshev lower-tail estimate (`relevant_prop`) for `chainCountEmpirical`
around any `ν` strictly satisfying all chain constraints. -/
theorem exists_open_nhds_chainCountEmpirical_lower {n : ℕ} {S Ω : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} (hn : 0 < n) {μ : PSet n → ProbabilityMeasure S} (T : Chain n)
    {Y : (J : PSet n) → ((k : T.level (levelIndex T J).succ) → ℕ) → ℕ → Ω → S}
    (hY : IsChainDisorderLaw P μ T Y) {ν : ProbabilityMeasure (PSet n → S)}
    (hstrict : ∀ k : Fin n, ν ∈ strictConstraintSet n μ (T.level k.succ))
    {V : Set (ProbabilityMeasure (PSet n → S))} (hV : IsOpen V) (hνV : ν ∈ V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ U, IsOpen U ∧ ν ∈ U ∧ U ⊆ V ∧ ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ M : ℕ in atTop,
        P { ω | (chainCountEmpirical T Y (M + 1) U ω : ℝ) ≤ Real.exp ((n * (M + 1) : ℝ) *
            (Real.log 2 - (klDiv (ν : Measure (PSet n → S))
              (productPSet μ : Measure (PSet n → S))).toReal - ε)) } ≤
          ENNReal.ofReal (Real.exp (-(δ * (n * (M + 1) : ℝ)))) := by
  classical
  have := hY.isProbabilityMeasure
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let klast : Fin n := ⟨n - 1, Nat.sub_lt hn one_pos⟩
  have hklast : T.level klast.succ = Finset.univ := by
    rw [show klast.succ = Fin.last n from Fin.ext (by simp [klast]; omega), T.level_last]
  have hfin : klDiv (ν : Measure (PSet n → S)) (productPSet μ : Measure (PSet n → S)) ≠ ∞ := by
    rw [← klDiv_psetMarginal_univ ν (productPSet μ), ← hklast]
    exact ne_of_lt ((mem_strictConstraintSet n μ _ ν).1 (hstrict klast) |>.trans
      ENNReal.ofReal_lt_top)
  let g (k : Fin n) (M : ℕ) (ω : Ω) :
      ProbabilityMeasure (PSet n → S) × ProbabilityMeasure (PSet n → S) :=
    (chainEmpMeasure T Y (M + 1) (fun _ ↦ 0) ω,
      chainEmpMeasure T Y (M + 1) (fun j ↦ if j ∈ T.level k.succ then 0 else 1) ω)
  let pairClass (M : ℕ) (α α' : Config n (M + 1)) : Option (Fin n) :=
    let s := Finset.univ.filter fun k : Fin n ↦ ∀ j ∈ T.level k.succ, α j = α' j
    if hs : s.Nonempty then some (s.max' hs) else none
  have h01 (M : ℕ) : (0 : Fin (2 ^ (M + 1))) ≠ 1 := by
    intro h
    have hpow : 1 < 2 ^ (M + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero M)
    have hval := congrArg Fin.val h
    change 0 = 1 % 2 ^ (M + 1) at hval
    rw [Nat.mod_eq_of_lt hpow] at hval
    exact Nat.zero_ne_one hval
  have hg_ldp (k : Fin n) :
      TauCeti.Probability.HasLDP atTop (fun M : ℕ ↦ ((n * (M + 1) : ℝ≥0))⁻¹)
        (fun M ↦ P.map (g k M)) (relSanovRateGen μ (subPSet (T.level k.succ))) := by
    rw [← prefixPSet_def]
    exact hasLDP_pair_chainEmpMeasure hn hY k (fun _ _ ↦ 0)
      (fun _ j ↦ if j ∈ T.level k.succ then 0 else 1)
      (fun _ j hj ↦ by simp [hj]) (fun M _ _ _ hj ↦ by simp [hj, h01 M])
  have hg_aem (k : Fin n) (M : ℕ) : AEMeasurable (g k M) P :=
    (hasLaw_pair_chainEmpMeasure hY (M + 1) k (fun j hj ↦ by simp [hj])
      (fun _ _ _ hj ↦ by simp [hj, h01 M])).aemeasurable
  obtain ⟨U, hU, hνU, hUV, δ, hδ, h⟩ := exists_open_nhds_countGen_lower hn μ hfin hV hνV hε
    (fun M α ω ↦ chainEmpMeasure T Y (M + 1) α ω)
    (fun M α ↦ (hasLaw_chainEmpMeasure hY (M + 1) α).aemeasurable)
    (fun M α ↦ identDistrib_chainEmpMeasure hY (M + 1) α (fun _ ↦ 0))
    (hasLDP_chainEmpMeasure hn hY (fun _ _ ↦ 0)) (fun k : Fin n ↦ T.level k.succ)
    (fun k ↦ (mem_strictConstraintSet n μ (T.level k.succ) ν).1 (hstrict k))
    g hg_aem hg_ldp pairClass
    (fun M α α' hnone ↦ by
      dsimp only [pairClass] at hnone
      by_cases hs : (Finset.univ.filter fun k : Fin n ↦ ∀ j ∈ T.level k.succ, α j = α' j).Nonempty
      · rw [dite_eq_left hs] at hnone; cases hnone
      · refine indepFun_chainEmpMeasure_of_disjoint_level_one hn hY (M + 1) fun j hj heq ↦ ?_
        have hcard1 : (T.level ⟨1, by omega⟩).card = 1 := T.card_level ⟨1, by omega⟩
        have hj0 : (⟨0, hn⟩ : Fin n) ∈ Finset.univ.filter fun k : Fin n ↦
            ∀ i ∈ T.level k.succ, α i = α' i := by
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩
          have h1 : (⟨0, hn⟩ : Fin n).succ = ⟨1, by omega⟩ := Fin.ext rfl
          rw [h1] at hi
          obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hcard1
          rw [hx, Finset.mem_singleton] at hi hj
          rw [hi.trans hj.symm]
          exact heq
        exact hs ⟨⟨0, hn⟩, hj0⟩)
    (fun M α α' k hsome ↦ by
      dsimp only [pairClass] at hsome
      let s := Finset.univ.filter fun i : Fin n ↦ ∀ j ∈ T.level i.succ, α j = α' j
      by_cases hs : s.Nonempty
      · rw [dite_eq_left hs] at hsome
        have hk_eq_val : s.max' hs = k := Option.some.inj hsome
        have hk_eq : ∀ j ∈ T.level k.succ, α j = α' j := fun j hj ↦
          (Finset.mem_filter.1 (Finset.max'_mem s hs)).2 j (hk_eq_val ▸ hj)
        have hk_ne : ∀ (hk : k.1 + 1 < n) (j : Fin n),
            j ∈ T.level ⟨k.1 + 2, by omega⟩ → j ∉ T.level k.succ → α j ≠ α' j := by
          intro hk j hj_next hj_not heq
          let k' : Fin n := ⟨k.1 + 1, hk⟩
          have hk'_not : k' ∉ s := fun hmem ↦
            (hk_eq_val ▸ Finset.le_max' s k' hmem).not_gt (Fin.lt_def.2 (by simp [k']))
          apply hk'_not
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun i hi ↦ ?_⟩
          by_cases hi_prev : i ∈ T.level k.succ
          · exact hk_eq i hi_prev
          · have hsub_s : T.level k.succ ⊆ T.level k'.succ :=
              T.strictMono.monotone (Fin.le_def.2 (by simp [k']))
            have hdiff_card : (T.level k'.succ \ T.level k.succ).card = 1 := by
              rw [Finset.card_sdiff_of_subset hsub_s, T.card_level, T.card_level]
              simp [k']
            obtain ⟨z, hz⟩ := Finset.card_eq_one.1 hdiff_card
            have hi_mem : i ∈ T.level k'.succ \ T.level k.succ := Finset.mem_sdiff.2 ⟨hi, hi_prev⟩
            have hj_mem : j ∈ T.level k'.succ \ T.level k.succ :=
              Finset.mem_sdiff.2 ⟨hj_next, hj_not⟩
            rw [hz, Finset.mem_singleton] at hi_mem hj_mem
            rw [hi_mem, ← hj_mem, heq]
        exact identDistrib_pair_chainEmpMeasure hY (M + 1) k hk_eq hk_ne
          (fun j hj ↦ by simp [hj]) (fun _ _ _ hj ↦ by simp [hj, h01 M])
      · rw [dite_eq_right hs] at hsome; cases hsome)
    (fun M k ↦ by
      let S := Finset.univ.filter fun p : Config n (M + 1) × Config n (M + 1) ↦
        pairClass M p.1 p.2 = some k
      let f : S → Config n (M + 1) × (↥(T.level k.succ)ᶜ → Fin (2 ^ (M + 1))) :=
        fun p ↦ (p.1.1, fun j ↦ p.1.2 j.1)
      have hf_inj : Function.Injective f := by
        rintro ⟨⟨α₁, α₁'⟩, h1⟩ ⟨⟨α₂, α₂'⟩, h2⟩ heq
        have ha : α₁ = α₂ := congrArg Prod.fst heq
        subst ha
        have hsub1 : ∀ j ∈ T.level k.succ, α₁ j = α₁' j := by
          have h1' := (Finset.mem_filter.1 h1).2
          dsimp only [pairClass] at h1'
          by_cases hs : (Finset.univ.filter fun k : Fin n ↦
              ∀ j ∈ T.level k.succ, α₁ j = α₁' j).Nonempty
          · rw [dite_eq_left hs] at h1'
            obtain rfl := Option.some.inj h1'
            exact (Finset.mem_filter.1 (Finset.max'_mem _ hs)).2
          · rw [dite_eq_right hs] at h1'; cases h1'
        have hsub2 : ∀ j ∈ T.level k.succ, α₁ j = α₂' j := by
          have h2' := (Finset.mem_filter.1 h2).2
          dsimp only [pairClass] at h2'
          by_cases hs : (Finset.univ.filter fun k : Fin n ↦
              ∀ j ∈ T.level k.succ, α₁ j = α₂' j).Nonempty
          · rw [dite_eq_left hs] at h2'
            obtain rfl := Option.some.inj h2'
            exact (Finset.mem_filter.1 (Finset.max'_mem _ hs)).2
          · rw [dite_eq_right hs] at h2'; cases h2'
        have hb : α₁' = α₂' := funext fun j ↦ by
          by_cases hj : j ∈ T.level k.succ
          · exact (hsub1 j hj).symm.trans (hsub2 j hj)
          · exact congrFun (congrArg Prod.snd heq) ⟨j, Finset.mem_compl.2 hj⟩
        subst hb; rfl
      have hcard := Fintype.card_le_of_injective f hf_inj
      rw [Fintype.card_coe, Fintype.card_prod, card_config, Fintype.card_fun,
        Fintype.card_coe, Fintype.card_fin, Finset.card_compl, Fintype.card_fin, ← pow_mul,
        mul_comm (M + 1)] at hcard
      exact hcard)
  exact ⟨U, hU, hνU, hUV, δ, hδ, by simpa only [countGen_chainEmpMeasure_eq] using h⟩

end ChainCounting

end Papers.arxiv_2106_07279
