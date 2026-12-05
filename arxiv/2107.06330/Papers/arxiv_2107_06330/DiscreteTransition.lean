module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang Lin, Yating Wang, Zecheng Zhang,
   "Multi-variance replica exchange stochastic gradient MCMC for inverse and forward Bayesian
   physics-informed neural network", arXiv:2107.06330v1, https://arxiv.org/abs/2107.06330v1.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2107_06330.Defs
public import Papers.arxiv_2107_06330.ReLDSpace
public import Papers.arxiv_2107_06330.DiscreteSwitching
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Renewal.Exponential.Independence
import TauCeti.Probability.Renewal.History
import TauCeti.Probability.Renewal.Restart.Exponential

/-!
# Exact Conditional Transition Rate for Discrete Replica-Exchange Switching (Subsection 4.1)

Formalizes the conditional switching probability matching identity
`condExp_discGridState_flip_ae_eq` on `ReLDSpace d` with `reLDGridFiltration d r η`, showing
that the discrete Euler chain flipping event has exact conditional expectation
`r * clippedSwapRate ... * η` matching eq. (16) of Lin–Wang–Zhang (`arXiv:2107.06330`), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2107_06330.condExp_discGridState_flip_ae_eq`.

## Source correspondence

* `main26.tex`:
  Subsection 4.1, eq. (16) (lines 356–363).
-/

namespace Papers.arxiv_2107_06330

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real TauCeti TauCeti.Probability
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

/-! ### 1. Exact Conditional Transition Rate (`condExp_discGridState_flip_ae_eq`) -/

section ConditionalTransitionRate

private lemma continuous_clippedSwapRate_twoChain {d : ℕ} (τ₁ τ₂ : ℝ) :
    Continuous (fun β : EuclideanSpace ℝ (Fin 2 × Fin d) ↦
      clippedSwapRate (harmonicEnergy d) τ₁ τ₂ (twoChainSplit₀ β) (twoChainSplit₁ β)) := by
  have hsplit₀ : Continuous (twoChainSplit₀ (d := d)) := by
    rw [show (twoChainSplit₀ (d := d)) =
        fun β ↦ WithLp.toLp 2 fun j ↦ β.ofLp (0, j) from funext twoChainSplit₀_def]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      (continuous_apply (0, j)).comp (PiLp.continuous_ofLp 2 _))
  have hsplit₁ : Continuous (twoChainSplit₁ (d := d)) := by
    rw [show (twoChainSplit₁ (d := d)) =
        fun β ↦ WithLp.toLp 2 fun j ↦ β.ofLp (1, j) from funext twoChainSplit₁_def]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
      (continuous_apply (1, j)).comp (PiLp.continuous_ofLp 2 _))
  have hU : Continuous (harmonicEnergy d) := by
    rw [show harmonicEnergy d = fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2 from funext (harmonicEnergy_def d)]
    fun_prop
  simp_rw [clippedSwapRate_def, swapRate_def]
  exact continuous_const.min (Real.continuous_exp.comp (continuous_const.mul
    ((hU.comp hsplit₀).sub (hU.comp hsplit₁))))

private lemma measurePreserving_prod_map {α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    {μ₁ : Measure α₁} {μ₂ : Measure α₂} {ν₁ : Measure β₁} {ν₂ : Measure β₂}
    [SFinite ν₁] {f : α₁ → α₂} {g : β₁ → β₂}
    (hf : MeasurePreserving f μ₁ μ₂) (hg : MeasurePreserving g ν₁ ν₂) :
    MeasurePreserving (Prod.map f g) (μ₁.prod ν₁) (μ₂.prod ν₂) :=
  ⟨hf.measurable.prodMap hg.measurable, by
    rw [← Measure.map_prod_map μ₁ ν₁ hf.measurable hg.measurable, hf.map_eq, hg.map_eq]⟩

private lemma measurePreserving_prodInterleave {α₁ α₂ β₁ β₂ : Type*}
    [MeasurableSpace α₁] [MeasurableSpace α₂] [MeasurableSpace β₁] [MeasurableSpace β₂]
    (μ₁ : Measure α₁) (ν₁ : Measure β₁) (μ₂ : Measure α₂) (ν₂ : Measure β₂)
    [SFinite ν₁] [SFinite μ₂] [SFinite ν₂] :
    MeasurePreserving
      (fun p : (α₁ × β₁) × (α₂ × β₂) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μ₁.prod ν₁).prod (μ₂.prod ν₂)) ((μ₁.prod μ₂).prod (ν₁.prod ν₂)) := by
  have h1 := measurePreserving_prodAssoc μ₁ ν₁ (μ₂.prod ν₂)
  have h2a := (measurePreserving_prodAssoc ν₁ μ₂ ν₂).symm
  have h2b := measurePreserving_prod_map (Measure.measurePreserving_swap (μ := ν₁) (ν := μ₂))
    (MeasurePreserving.id ν₂)
  have h2c := measurePreserving_prodAssoc μ₂ ν₁ ν₂
  have h2 : MeasurePreserving (fun q : β₁ × (α₂ × β₂) ↦ (q.2.1, (q.1, q.2.2)))
      (ν₁.prod (μ₂.prod ν₂)) (μ₂.prod (ν₁.prod ν₂)) :=
    (h2c.comp h2b).comp h2a
  have h3 := measurePreserving_prod_map (MeasurePreserving.id μ₁) h2
  have h4 := (measurePreserving_prodAssoc μ₁ μ₂ (ν₁.prod ν₂)).symm
  exact (h4.comp h3).comp h1

private lemma expSeq_ae_pos_and_tendsto :
    let _ : IsProbabilityMeasure (nnrealExpMeasure 1) :=
      isProbabilityMeasure_nnrealExpMeasure one_pos
    let μE : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1
    ∀ᵐ e ∂μE, (∀ j, 0 < e j) ∧
      Tendsto (fun m ↦ arrival (fun j (x : ℕ → ℝ≥0) ↦ x j) m e) atTop atTop := by
  intro _ μE
  have hind : iIndepFun (fun j (e : ℕ → ℝ≥0) ↦ e j) μE :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ≥0) ↦ x) fun _ ↦ measurable_id
  have hlaw (m : ℕ) :
      HasLaw (fun e : ℕ → ℝ≥0 ↦ (e m : ℝ)) (expMeasure ((1 : ℝ≥0) : ℝ)) μE := by
    have hmp : MeasurePreserving (fun e : ℕ → ℝ≥0 ↦ e m) μE (nnrealExpMeasure 1) :=
      measurePreserving_eval_infinitePi (fun _ : ℕ ↦ nnrealExpMeasure 1) m
    refine ⟨(NNReal.continuous_coe.measurable.comp hmp.measurable).aemeasurable, ?_⟩
    rw [show (fun e : ℕ → ℝ≥0 ↦ (e m : ℝ)) = ((↑) : ℝ≥0 → ℝ) ∘ (fun e : ℕ → ℝ≥0 ↦ e m) from rfl,
      ← Measure.map_map NNReal.continuous_coe.measurable hmp.measurable, hmp.map_eq,
      nnrealExpMeasure_def,
      Measure.map_map NNReal.continuous_coe.measurable measurable_real_toNNReal]
    have hae : ((↑) : ℝ≥0 → ℝ) ∘ Real.toNNReal =ᵐ[expMeasure 1] id := by
      filter_upwards [ae_pos_expMeasure 1] with x hx; exact Real.coe_toNNReal x hx.le
    simp only [NNReal.coe_one, Measure.map_congr hae, Measure.map_id]
  have hpos (m : ℕ) : ∀ᵐ e ∂μE, 0 < e m := by
    filter_upwards [ae_pos_of_hasLaw_expMeasure (hlaw m)] with e he
    exact NNReal.coe_pos.mp he
  have htend := ae_tendsto_arrival_atTop_of_expMeasure (r := (1 : ℝ≥0)) hind hlaw
  filter_upwards [ae_all_iff.mpr hpos, htend] with e h1 h2
  exact ⟨h1, h2⟩

private lemma inner_flip_integral_eq {r η pv : ℝ} (hr : 0 < r) (hη : 0 < η) (hrη : r * η ≤ 1)
    (hpv0 : 0 ≤ pv) (hpv1 : pv ≤ 1) :
    ∫ y : ℝ × ℝ × ℝ,
      (if (y.1 ≤ r * η ∧ y.2.1 ≤ pv) ∨ (r * η < y.1 ∧ y.2.2 ≤ discResRatio r η * pv)
        then (1 : ℝ) else 0)
      ∂((expMeasure 1).prod ((uniformMeasure 0 1).prod (uniformMeasure 0 1))) = r * pv * η := by
  let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  let μU : Measure ℝ := uniformMeasure 0 1
  let μN : Measure (ℝ × ℝ × ℝ) := (expMeasure 1).prod (μU.prod μU)
  let q := discResRatio r η
  have hq0 : 0 ≤ q := discResRatio_nonneg r η
  have hq1 : q ≤ 1 := discResRatio_le_one hrη
  have hqp0 : 0 ≤ q * pv := mul_nonneg hq0 hpv0
  have hqp1 : q * pv ≤ 1 :=
    (mul_le_mul_of_nonneg_right hq1 hpv0).trans (by simpa only [one_mul] using hpv1)
  have hcond_u1 : (μU.prod μU).real (Set.Iic pv ×ˢ Set.univ) = pv := by
    rw [Measure.real, Measure.prod_prod, measure_univ, mul_one, ← Measure.real,
      ← cdf_eq_real, cdf_uniformMeasure zero_lt_one pv]
    split_ifs with h1 h2
    · exact le_antisymm h1 hpv0 |>.symm
    · exact le_antisymm h2 hpv1
    · ring
  have hcond_u2 : (μU.prod μU).real (Set.univ ×ˢ Set.Iic (q * pv)) = q * pv := by
    rw [Measure.real, Measure.prod_prod, measure_univ, one_mul, ← Measure.real,
      ← cdf_eq_real, cdf_uniformMeasure zero_lt_one (q * pv)]
    split_ifs with h1 h2
    · exact le_antisymm h1 hqp0 |>.symm
    · exact le_antisymm h2 hqp1
    · ring
  have hsplit : (fun y : ℝ × ℝ × ℝ ↦
      if (y.1 ≤ r * η ∧ y.2.1 ≤ pv) ∨ (r * η < y.1 ∧ y.2.2 ≤ q * pv) then (1 : ℝ) else 0) =
      fun y ↦
        (Set.Iic (r * η) ×ˢ (Set.Iic pv ×ˢ Set.univ)).indicator (fun _ ↦ (1 : ℝ)) y +
        (Set.Ioi (r * η) ×ˢ (Set.univ ×ˢ Set.Iic (q * pv))).indicator (fun _ ↦ (1 : ℝ)) y := by
    ext ⟨e, u₁, u₂⟩
    by_cases he : e ≤ r * η
    · have hnot : ¬ (r * η < e) := not_lt.mpr he
      simp [Set.indicator, he, hnot]
    · have hlt : r * η < e := lt_of_not_ge he
      simp [Set.indicator, he, hlt]
  have hs1 : MeasurableSet (Set.Iic (r * η) ×ˢ (Set.Iic pv ×ˢ (Set.univ : Set ℝ))) :=
    measurableSet_Iic.prod (measurableSet_Iic.prod MeasurableSet.univ)
  have hs2 : MeasurableSet (Set.Ioi (r * η) ×ˢ ((Set.univ : Set ℝ) ×ˢ Set.Iic (q * pv))) :=
    measurableSet_Ioi.prod (MeasurableSet.univ.prod measurableSet_Iic)
  have hi1 : Integrable ((Set.Iic (r * η) ×ˢ (Set.Iic pv ×ˢ (Set.univ : Set ℝ))).indicator
      (fun _ ↦ (1 : ℝ))) μN := (integrable_const 1).indicator hs1
  have hi2 : Integrable ((Set.Ioi (r * η) ×ˢ ((Set.univ : Set ℝ) ×ˢ Set.Iic (q * pv))).indicator
      (fun _ ↦ (1 : ℝ))) μN := (integrable_const 1).indicator hs2
  change ∫ y : ℝ × ℝ × ℝ,
    (if (y.1 ≤ r * η ∧ y.2.1 ≤ pv) ∨ (r * η < y.1 ∧ y.2.2 ≤ q * pv) then (1 : ℝ) else 0) ∂μN =
    r * pv * η
  rw [hsplit, integral_add hi1 hi2, integral_indicator hs1, integral_indicator hs2,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one]
  have he_gt : (expMeasure (1 : ℝ)).real (Set.Ioi (r * η)) = Real.exp (-(r * η)) := by
    rw [measureReal_Ioi_expMeasure one_pos, ite_eq_left_iff.mpr fun h ↦ absurd (mul_pos hr hη).le h,
      one_mul]
  have he_le : (expMeasure (1 : ℝ)).real (Set.Iic (r * η)) = 1 - Real.exp (-(r * η)) := by
    rw [← Set.compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ, he_gt]
  have hm1 : μN.real (Set.Iic (r * η) ×ˢ (Set.Iic pv ×ˢ Set.univ)) =
      (1 - Real.exp (-(r * η))) * pv := by
    rw [Measure.real, show μN = (expMeasure 1).prod (μU.prod μU) from rfl, Measure.prod_prod,
      ENNReal.toReal_mul, ← Measure.real, ← Measure.real, he_le, hcond_u1]
  have hm2 : μN.real (Set.Ioi (r * η) ×ˢ (Set.univ ×ˢ Set.Iic (q * pv))) =
      Real.exp (-(r * η)) * (q * pv) := by
    rw [Measure.real, show μN = (expMeasure 1).prod (μU.prod μU) from rfl, Measure.prod_prod,
      ENNReal.toReal_mul, ← Measure.real, ← Measure.real, he_gt, hcond_u2]
  rw [hm1, hm2]
  have hrη_pos : 0 < r * η := mul_pos hr hη
  have hq_eq : q = (r * η - (1 - Real.exp (-(r * η)))) / Real.exp (-(r * η)) := by
    dsimp only [q]
    rw [discResRatio_def, ite_eq_left_iff.mpr fun h ↦ absurd hrη_pos h]
  rw [hq_eq]
  have hexp_ne : Real.exp (-(r * η)) ≠ 0 := (Real.exp_pos _).ne'
  field_simp [hexp_ne]
  ring

/-- Exact conditional transition rate (`eq. (12)`): conditional on the grid filtration at time
`gridTime η k`, the discrete switching flip indicator has conditional expectation
`r * clippedSwapRate ... * η` when `0 < η`, `0 < r`, and `r * η ≤ 1`. -/
theorem condExp_discGridState_flip_ae_eq {d : ℕ} {η : ℝ} (hη : 0 < η) (τ₁ τ₂ : ℝ)
    {r : ℝ} (hr : 0 < r) (hrη : r * η ≤ 1)
    (β₀ : EuclideanSpace ℝ (Fin 2 × Fin d)) (k : ℕ) :
    (reLDMeasure d)[Set.indicator {ω | discStepFlip η τ₁ τ₂ r β₀ k ω} (fun _ ↦ (1 : ℝ)) |
      reLDGridFiltration d r η (gridTime η k)] =ᵐ[reLDMeasure d]
      fun ω ↦
        r * clippedSwapRate (harmonicEnergy d) τ₁ τ₂
          (twoChainSplit₀ (discGridBeta η τ₁ τ₂ r β₀ k ω))
          (twoChainSplit₁ (discGridBeta η τ₁ τ₂ r β₀ k ω)) * η := by
  let P := reLDMeasure d
  let ℱ := reLDGridFiltration d r η
  let t₀ := gridTime η k
  let t₁ := gridTime η (k + 1)
  let F : Set (ReLDSpace d) := {ω | discStepFlip η τ₁ τ₂ r β₀ k ω}
  let f : ReLDSpace d → ℝ := F.indicator (fun _ ↦ (1 : ℝ))
  let p : ReLDSpace d → ℝ := fun ω ↦
    clippedSwapRate (harmonicEnergy d) τ₁ τ₂
      (twoChainSplit₀ (discGridBeta η τ₁ τ₂ r β₀ k ω))
      (twoChainSplit₁ (discGridBeta η τ₁ τ₂ r β₀ k ω))
  let g : ReLDSpace d → ℝ := fun ω ↦ r * p ω * η
  have hm : ℱ t₀ ≤ Prod.instMeasurableSpace := ℱ.le t₀
  have hF_meas : MeasurableSet F := by
    have hF_eq : F = {ω | discGridState η τ₁ τ₂ r β₀ (k + 1) ω ≠
        discGridState η τ₁ τ₂ r β₀ k ω} := by
      ext ω; exact (discGridState_succ_ne_iff η τ₁ τ₂ r β₀ k ω).symm
    rw [hF_eq]
    have hz1 := (measurable_discGridState hη τ₁ τ₂ hr β₀ (k + 1)).mono (ℱ.le t₁) le_rfl
    have hz0 := (measurable_discGridState hη τ₁ τ₂ hr β₀ k).mono hm le_rfl
    exact (measurableSet_eq_fun hz1 hz0).compl
  have hf_int : Integrable f P := (integrable_const (1 : ℝ)).indicator hF_meas
  have hp_meas : Measurable[ℱ t₀] p :=
    (continuous_clippedSwapRate_twoChain τ₁ τ₂).measurable.comp
      (measurable_discGridBeta hη τ₁ τ₂ hr β₀ k)
  have hg_meas : Measurable[ℱ t₀] g := (measurable_const.mul hp_meas).mul measurable_const
  have hg_int : Integrable g P := by
    refine Integrable.of_bound (hg_meas.mono hm le_rfl).aestronglyMeasurable 1
      (.of_forall fun ω ↦ ?_)
    have hp0 : 0 ≤ p ω := (clippedSwapRate_pos _ _ _ _ _).le
    have hp1 : p ω ≤ 1 := clippedSwapRate_le_one _ _ _ _ _
    have hg0 : 0 ≤ g ω := mul_nonneg (mul_nonneg hr.le hp0) hη.le
    have hg1 : g ω ≤ 1 := by
      calc g ω = (r * η) * p ω := by dsimp only [g]; ring
        _ ≤ 1 * 1 := mul_le_mul hrη hp1 hp0 zero_le_one
        _ = 1 := one_mul 1
    rw [Real.norm_of_nonneg hg0]; exact hg1
  suffices hset : ∀ A : Set (ReLDSpace d), MeasurableSet[ℱ t₀] A →
      ∫ ω in A, g ω ∂P = ∫ ω in A, f ω ∂P from
    (ae_eq_condExp_of_forall_setIntegral_eq hm hf_int (fun _ _ _ ↦ hg_int.integrableOn)
      (fun s hs _ ↦ hset s hs) hg_meas.stronglyMeasurable.aestronglyMeasurable).symm
  intro A hA
  let Tseq : ℕ → (ℕ → ℝ≥0) → ℝ≥0 := fun j e ↦ e j
  let u₀ : ℝ≥0 := r.toNNReal * t₀
  let Hgood : Set (ℕ → ℝ≥0) :=
    {e | (∀ j, 0 < e j) ∧ Tendsto (fun j ↦ arrival Tseq j e) atTop atTop}
  let Hexp (n : ℕ) : Set (ℕ → ℝ≥0) :=
    Hgood ∩ {e | arrival Tseq n e ≤ u₀ ∧ u₀ < arrival Tseq (n + 1) e}
  let H'exp (n : ℕ) : Set (ℕ → ℝ≥0) := {e | renewalCountNat Tseq u₀ e = n}
  let Rn (n : ℕ) : Set (ReLDSpace d) := {ω | ω.2.1 ∈ Hexp n}
  have hTseq_m (j : ℕ) : Measurable (Tseq j) := measurable_pi_apply j
  have hHgood_m : MeasurableSet Hgood := by
    have h1 : MeasurableSet {e : ℕ → ℝ≥0 | ∀ j, 0 < e j} := by
      rw [show {e : ℕ → ℝ≥0 | ∀ j, 0 < e j} = ⋂ j : ℕ, {e | 0 < e j} by ext e; simp]
      exact MeasurableSet.iInter fun j ↦ measurableSet_lt measurable_const (hTseq_m j)
    have h2 : MeasurableSet {e : ℕ → ℝ≥0 |
        Tendsto (fun j ↦ arrival Tseq j e) atTop atTop} := by
      have heq : {e : ℕ → ℝ≥0 | Tendsto (fun j ↦ arrival Tseq j e) atTop atTop} =
          ⋂ K : ℕ, ⋃ N : ℕ, {e : ℕ → ℝ≥0 | (K : ℝ≥0) ≤ arrival Tseq N e} := by
        ext e
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, tendsto_atTop]
        constructor
        · intro h K
          obtain ⟨N, hN⟩ := (h (K : ℝ≥0)).exists
          exact ⟨N, hN⟩
        · intro h b
          obtain ⟨K, hK⟩ := exists_nat_ge b
          obtain ⟨N, hN⟩ := h K
          exact eventually_atTop.mpr ⟨N, fun j hj ↦ hK.trans (hN.trans (monotone_arrival _ e hj))⟩
      rw [heq]
      exact MeasurableSet.iInter fun K ↦ MeasurableSet.iUnion fun N ↦
        measurableSet_le measurable_const (measurable_arrival hTseq_m N)
    exact h1.inter h2
  have hHexp_m (n : ℕ) : MeasurableSet (Hexp n) :=
    hHgood_m.inter ((measurableSet_le (measurable_arrival hTseq_m n) measurable_const).inter
      (measurableSet_lt measurable_const (measurable_arrival hTseq_m (n + 1))))
  have hRn_m (n : ℕ) : MeasurableSet (Rn n) :=
    (hHexp_m n).preimage (measurable_fst.comp measurable_snd)
  have hRn_disj : Pairwise fun a b ↦ Disjoint (Rn a) (Rn b) := by
    intro a b hab
    refine Set.disjoint_left.mpr fun ω ha hb ↦ ?_
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · have hle := monotone_arrival Tseq ω.2.1 (Nat.succ_le_of_lt hlt)
      exact absurd (ha.2.2.trans_le (hle.trans hb.2.1)) (lt_irrefl _)
    · have hle := monotone_arrival Tseq ω.2.1 (Nat.succ_le_of_lt hlt)
      exact absurd (hb.2.2.trans_le (hle.trans ha.2.1)) (lt_irrefl _)
  have hRn_ae : ⋃ n, Rn n =ᵐ[P] (Set.univ : Set (ReLDSpace d)) := by
    have huniv : ⋃ n, Rn n =
        {ω : ReLDSpace d | (∀ j, 0 < reLDExp j ω) ∧
          Tendsto (fun j ↦ arrival (fun i (x : ReLDSpace d) ↦ reLDExp i x) j ω) atTop atTop} := by
      ext ω
      simp only [Set.mem_iUnion, Rn, Hexp, Hgood, Set.mem_inter_iff, Set.mem_ofPred_eq,
        reLDExp_apply]
      have harr_eq : (fun j ↦ arrival (fun i (x : ReLDSpace d) ↦ x.2.1 i) j ω) =
          fun j ↦ arrival Tseq j ω.2.1 := by
        ext j; simp only [arrival_def, Tseq]
      rw [harr_eq]
      constructor
      · rintro ⟨n, h1, _⟩; exact h1
      · intro hgood
        refine ⟨renewalCountNat Tseq u₀ ω.2.1, hgood, ?_⟩
        exact (renewalCountNat_eq_iff hgood.2).mp rfl
    rw [huniv]
    filter_upwards [ae_pos_reLDExp_and_tendsto_arrival d] with ω hω
    exact ⟨fun _ ↦ trivial, fun _ ↦ by simpa [reLDExp_apply] using hω⟩
  have hA_ae : A =ᵐ[P] ⋃ n, A ∩ Rn n := by
    rw [← Set.inter_iUnion]
    filter_upwards [hRn_ae] with ω hω
    have hω' : (ω ∈ ⋃ n, Rn n) = (ω ∈ Set.univ) := propext hω
    simp [Set.mem_inter_iff, hω']
  have hstep (n : ℕ) : ∫ ω in A ∩ Rn n, g ω ∂P = ∫ ω in A ∩ Rn n, f ω ∂P := by
    classical
    let Base := MultiWienerSpace (Fin 2 × Fin d) × (Fin n → ℝ≥0) × (Fin n → ℝ) × (Fin k → ℝ)
    let φ : ReLDSpace d → Base := fun ω ↦
      (ω.1, (fun i : Fin n ↦ ω.2.1 i), (fun i : Fin n ↦ ω.2.2.1 i), (fun i : Fin k ↦ ω.2.2.2 i))
    let ψ : Base → ReLDSpace d := fun b ↦
      (b.1,
        (fun j : ℕ ↦ if h : j < n then b.2.1 ⟨j, h⟩ else u₀ + 1),
        (fun j : ℕ ↦ if h : j < n then b.2.2.1 ⟨j, h⟩ else 0),
        (fun j : ℕ ↦ if h : j < k then b.2.2.2 ⟨j, h⟩ else 0))
    have hψ_meas : Measurable ψ :=
      measurable_fst.prodMk
        ((measurable_pi_iff.mpr fun j ↦ by
          by_cases h : j < n
          · simp only [h, ↓reduceDIte]
            exact (measurable_pi_apply _).comp (measurable_fst.comp measurable_snd)
          · simp only [h, ↓reduceDIte]; exact measurable_const).prodMk
        ((measurable_pi_iff.mpr fun j ↦ by
          by_cases h : j < n
          · simp only [h, ↓reduceDIte]
            exact (measurable_pi_apply _).comp
              (measurable_fst.comp (measurable_snd.comp measurable_snd))
          · simp only [h, ↓reduceDIte]; exact measurable_const).prodMk
        (measurable_pi_iff.mpr fun j ↦ by
          by_cases h : j < k
          · simp only [h, ↓reduceDIte]
            exact (measurable_pi_apply _).comp
              (measurable_snd.comp (measurable_snd.comp measurable_snd))
          · simp only [h, ↓reduceDIte]; exact measurable_const)))
    have hφψ (b : Base) : φ (ψ b) = b := by
      rcases b with ⟨w, e, m', z⟩
      ext <;> simp [φ, ψ]
    have hψφ_mem {ω : ReLDSpace d} (hω : ω ∈ Rn n) : ψ (φ ω) ∈ Rn n := by
      have hpos : ∀ j, 0 < (ψ (φ ω)).2.1 j := by
        intro j
        by_cases hj : j < n
        · simp only [ψ, hj, ↓reduceDIte]; exact hω.1.1 j
        · simp only [ψ, hj, ↓reduceDIte]; positivity
      have harr_eq : ∀ j ≤ n, arrival Tseq j (ψ (φ ω)).2.1 = arrival Tseq j ω.2.1 := by
        intro j hj
        simp only [arrival_def, Tseq]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hin : i < n := lt_of_lt_of_le (Finset.mem_range.mp hi) hj
        simp only [ψ, φ, hin, ↓reduceDIte]
      have harr_ge : ∀ m : ℕ, (m : ℝ≥0) * (u₀ + 1) ≤ arrival Tseq (n + m) (ψ (φ ω)).2.1 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [← Nat.add_assoc, arrival_succ, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
          refine add_le_add ih ?_
          have hnot : ¬ (n + m < n) := by omega
          simp only [Tseq, ψ, φ, hnot, ↓reduceDIte, le_rfl]
      have htend : Tendsto (fun j ↦ arrival Tseq j (ψ (φ ω)).2.1) atTop atTop := by
        rw [tendsto_atTop]
        intro b
        obtain ⟨K, hK⟩ := exists_nat_ge b
        refine eventually_atTop.mpr ⟨n + K, fun j hj ↦ ?_⟩
        have h1 : b ≤ (K : ℝ≥0) * (u₀ + 1) := by
          calc b ≤ (K : ℝ≥0) := hK
            _ = (K : ℝ≥0) * 1 := (mul_one _).symm
            _ ≤ (K : ℝ≥0) * (u₀ + 1) := mul_le_mul_of_nonneg_left (le_add_self) bot_le
        exact h1.trans ((harr_ge K).trans (monotone_arrival _ _ hj))
      have hsucc : u₀ < arrival Tseq (n + 1) (ψ (φ ω)).2.1 := by
        rw [arrival_succ, harr_eq n le_rfl]
        have hnot : ¬ (n < n) := lt_irrefl n
        simp only [Tseq, ψ, φ, hnot, ↓reduceDIte]
        exact (lt_add_of_pos_right u₀ one_pos).trans_le le_add_self
      exact ⟨⟨hpos, htend⟩, by rw [harr_eq n le_rfl]; exact hω.2.1, hsucc⟩
    let 𝔖_sub : MeasurableSpace (Rn n) :=
      MeasurableSpace.comap (fun x : Rn n ↦ φ x.1) inferInstance
    have hm_le : ℱ t₀ ≤ 𝔖_sub.map (Subtype.val : Rn n → ReLDSpace d) := by
      change reLDGridFiltration d r η t₀ ≤ _
      rw [reLDGridFiltration_apply]
      refine sup_le ?_ ?_
      · rw [← MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.comap_comp]
        have hle1 := MeasurableSpace.comap_mono (g := Prod.fst ∘ (Subtype.val : Rn n → ReLDSpace d))
          ((multiWienerFiltration (Fin 2 × Fin d)).le t₀)
        refine hle1.trans ?_
        rw [show (Prod.fst ∘ (Subtype.val : Rn n → ReLDSpace d)) =
            Prod.fst ∘ (fun x : Rn n ↦ φ x.1) from rfl, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono measurable_fst.comap_le
      · rw [← MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.comap_comp]
        refine MeasurableSpace.comap_le_iff_le_map.mpr (sup_le ?_ ?_)
        · rw [clockFiltration_apply]
          refine iSup_le fun j ↦ iSup_le fun s ↦ ?_
          rw [← MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.comap_comp]
          refine (@measurable_iff_comap_le _ _ 𝔖_sub inferInstance _).mp ?_
          by_cases hjn : j < n
          · let gObs : Base → Bool × ℝ := fun b ↦
              (decide (((∑ i : Fin (j + 1), b.2.1 ⟨i.1, Nat.lt_of_lt_of_le i.2 hjn⟩ : ℝ≥0) : ℝ) ≤
                r * (s.1 : ℝ)),
                if ((∑ i : Fin (j + 1), b.2.1 ⟨i.1, Nat.lt_of_lt_of_le i.2 hjn⟩ : ℝ≥0) : ℝ) ≤
                    r * (s.1 : ℝ) then
                  b.2.2.1 ⟨j, hjn⟩
                else 0)
            have hgObs_m : Measurable gObs := by
              have hs_m : Measurable (fun b : Base ↦
                  ((∑ i : Fin (j + 1), b.2.1 ⟨i.1, Nat.lt_of_lt_of_le i.2 hjn⟩ : ℝ≥0) : ℝ)) := by
                fun_prop
              have hset_m : MeasurableSet {b : Base |
                  ((∑ i : Fin (j + 1), b.2.1 ⟨i.1, Nat.lt_of_lt_of_le i.2 hjn⟩ : ℝ≥0) : ℝ) ≤
                    r * (s.1 : ℝ)} := measurableSet_le hs_m measurable_const
              refine Measurable.prodMk ?_ ?_
              · rw [show (fun b : Base ↦ decide (((∑ i : Fin (j + 1),
                    b.2.1 ⟨i.1, Nat.lt_of_lt_of_le i.2 hjn⟩ : ℝ≥0) : ℝ) ≤ r * (s.1 : ℝ))) =
                    fun b ↦ if ((∑ i : Fin (j + 1),
                      b.2.1 ⟨i.1, Nat.lt_of_lt_of_le i.2 hjn⟩ : ℝ≥0) : ℝ) ≤ r * (s.1 : ℝ)
                    then true else false by ext b; simp]
                exact Measurable.ite hset_m measurable_const measurable_const
              · exact Measurable.ite hset_m (by fun_prop) measurable_const
            have heq : ((fun tv : ClockMarkSpace ↦
                (decide ((arrival (fun i (y : ClockMarkSpace) ↦ y.1 i) (j + 1) tv : ℝ) ≤
                    r * (s.1 : ℝ)),
                  if (arrival (fun i (y : ClockMarkSpace) ↦ y.1 i) (j + 1) tv : ℝ) ≤
                      r * (s.1 : ℝ) then tv.2.1 j else 0)) ∘
                Prod.snd ∘ (Subtype.val : Rn n → ReLDSpace d)) =
                fun x : Rn n ↦ gObs (φ x.1) := by
              funext x
              have harr : arrival (fun i (y : ClockMarkSpace) ↦ y.1 i) (j + 1) x.1.2 =
                  ∑ i : Fin (j + 1), (φ x.1).2.1 ⟨i.1, Nat.lt_of_lt_of_le i.2 hjn⟩ := by
                rw [arrival_def, ← Fin.sum_univ_eq_sum_range]
              simp only [Function.comp_apply, gObs, harr, φ]
            rw [heq]
            exact @Measurable.comp _ Base _ 𝔖_sub inferInstance inferInstance _ _ hgObs_m
              (comap_measurable (fun x : Rn n ↦ φ x.1))
          · have hnj : n + 1 ≤ j + 1 := Nat.add_le_add_right (not_lt.mp hjn) 1
            have heq : ((fun tv : ClockMarkSpace ↦
                (decide ((arrival (fun i (y : ClockMarkSpace) ↦ y.1 i) (j + 1) tv : ℝ) ≤
                    r * (s.1 : ℝ)),
                  if (arrival (fun i (y : ClockMarkSpace) ↦ y.1 i) (j + 1) tv : ℝ) ≤
                      r * (s.1 : ℝ) then tv.2.1 j else 0)) ∘
                Prod.snd ∘ (Subtype.val : Rn n → ReLDSpace d)) = fun _ ↦ (false, 0) := by
              funext x
              have hu : u₀ < arrival (fun i (y : ClockMarkSpace) ↦ y.1 i) (j + 1) x.1.2 := by
                have h1 : u₀ < arrival Tseq (n + 1) x.1.2.1 := x.2.2.2
                have h2 : arrival Tseq (n + 1) x.1.2.1 ≤
                    arrival (fun i (y : ClockMarkSpace) ↦ y.1 i) (j + 1) x.1.2 := by
                  rw [show arrival Tseq (n + 1) x.1.2.1 =
                      arrival (fun i (y : ClockMarkSpace) ↦ y.1 i) (n + 1) x.1.2 by
                    simp only [arrival_def]; rfl]
                  exact monotone_arrival _ x.1.2 hnj
                exact h1.trans_le h2
              have hrs : r * (s.1 : ℝ) ≤ (u₀ : ℝ) := by
                rw [show (u₀ : ℝ) = r * (t₀ : ℝ) by
                  simp only [u₀, NNReal.coe_mul, Real.coe_toNNReal r hr.le]]
                exact mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr s.2) hr.le
              have hnot : ¬ ((arrival (fun i (y : ClockMarkSpace) ↦ y.1 i) (j + 1) x.1.2 : ℝ) ≤
                  r * (s.1 : ℝ)) := not_le.mpr (hrs.trans_lt (NNReal.coe_lt_coe.mpr hu))
              simp [hnot]
            rw [heq]; exact measurable_const
        · rw [resMarkFiltration_apply]
          refine iSup_le fun j ↦ iSup_le fun hj ↦ ?_
          rw [← MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.comap_comp]
          refine (@measurable_iff_comap_le _ _ 𝔖_sub inferInstance _).mp ?_
          have hjk : j < k := by
            have hj' : ((j + 1 : ℕ) : ℝ) * η ≤ (k : ℝ) * η := by
              simpa only [t₀, gridTime_coe_of_nonneg hη.le] using hj
            have hle : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := le_of_mul_le_mul_right hj' hη
            exact_mod_cast hle
          rw [show ((fun tv : ClockMarkSpace ↦ tv.2.2 j) ∘
                Prod.snd ∘ (Subtype.val : Rn n → ReLDSpace d)) =
              fun x : Rn n ↦ (φ x.1).2.2.2 ⟨j, hjk⟩ from rfl]
          exact @Measurable.comp _ Base _ 𝔖_sub inferInstance inferInstance _ _
            ((measurable_pi_apply _).comp
              (measurable_snd.comp (measurable_snd.comp measurable_snd)))
            (comap_measurable (fun x : Rn n ↦ φ x.1))
    have hm_iff (E : Set (ReLDSpace d)) (hE : MeasurableSet[ℱ t₀] E) :
        ∃ B : Set Base, MeasurableSet B ∧ ∀ ω ∈ Rn n, (ω ∈ E ↔ φ ω ∈ B) := by
      have hsub : MeasurableSet[𝔖_sub] ((Subtype.val : Rn n → ReLDSpace d) ⁻¹' E) := hm_le E hE
      obtain ⟨B, hB, hBeq⟩ := MeasurableSpace.measurableSet_comap.mp hsub
      refine ⟨B, hB, fun ω hω ↦ ?_⟩
      have := Set.ext_iff.mp hBeq ⟨ω, hω⟩
      simpa only [Set.mem_preimage] using this.symm
    obtain ⟨B_A, hB_A, hA_mem⟩ := hm_iff A hA
    have hp_eq {ω : ReLDSpace d} (hω : ω ∈ Rn n) : p ω = p (ψ (φ ω)) := by
      have hEp : MeasurableSet[ℱ t₀] (p ⁻¹' {p ω}) := hp_meas (measurableSet_singleton _)
      obtain ⟨B, _, hB⟩ := hm_iff _ hEp
      have h1 : φ ω ∈ B := (hB ω hω).mp rfl
      have h2 : φ (ψ (φ ω)) ∈ B := by rw [hφψ (φ ω)]; exact h1
      exact ((hB (ψ (φ ω)) (hψφ_mem hω)).mpr h2).symm
    let pn : Base → ℝ := p ∘ ψ
    have hpn_m : Measurable pn := (hp_meas.mono hm le_rfl).comp hψ_meas
    let excClock : (ℕ → ℝ≥0) → ℝ := fun e ↦ (renewalExcess Tseq u₀ e : ℝ)
    let Φ : ReLDSpace d → Base × (ℝ × ℝ × ℝ) := fun ω ↦
      (φ ω, (excClock ω.2.1, ω.2.2.1 n, ω.2.2.2 k))
    have hΦ_m : Measurable Φ := by
      have hφ_m : Measurable φ :=
        measurable_fst.prodMk
          ((measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply _).comp
            (measurable_fst.comp measurable_snd)).prodMk
          ((measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply _).comp
            (measurable_fst.comp (measurable_snd.comp measurable_snd))).prodMk
          (measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply _).comp
            (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
      have hexc_m : Measurable (fun ω : ReLDSpace d ↦ excClock ω.2.1) :=
        ((measurable_renewalExcess hTseq_m u₀).coe_nnreal_real).comp
          (measurable_fst.comp measurable_snd)
      have hu1_m : Measurable (fun ω : ReLDSpace d ↦ ω.2.2.1 n) :=
        (measurable_pi_apply n).comp (measurable_fst.comp (measurable_snd.comp measurable_snd))
      have hu2_m : Measurable (fun ω : ReLDSpace d ↦ ω.2.2.2 k) :=
        (measurable_pi_apply k).comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
      exact hφ_m.prodMk (hexc_m.prodMk (hu1_m.prodMk hu2_m))
    let _ : IsProbabilityMeasure (nnrealExpMeasure 1) :=
      isProbabilityMeasure_nnrealExpMeasure one_pos
    let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
    let μW := multiWienerMeasure (Fin 2 × Fin d)
    let μE : Measure (ℕ → ℝ≥0) := Measure.infinitePi fun _ : ℕ ↦ nnrealExpMeasure 1
    let μM : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1
    let μR : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ uniformMeasure 0 1
    let μE_pref : Measure (Fin n → ℝ≥0) :=
      (μE.restrict (H'exp n)).map (fun e (i : Fin n) ↦ e i)
    let μM_pref : Measure (Fin n → ℝ) := μM.map (fun e (i : Fin n) ↦ e i)
    let μR_pref : Measure (Fin k → ℝ) := μR.map (fun e (i : Fin k) ↦ e i)
    let μ_base : Measure Base := μW.prod (μE_pref.prod (μM_pref.prod μR_pref))
    let μ_noise : Measure (ℝ × ℝ × ℝ) :=
      (expMeasure 1).prod ((uniformMeasure 0 1).prod (uniformMeasure 0 1))
    let _ : IsFiniteMeasure μE_pref := by dsimp [μE_pref]; infer_instance
    let _ : IsProbabilityMeasure μM_pref := by dsimp [μM_pref]; infer_instance
    let _ : IsProbabilityMeasure μR_pref := by dsimp [μR_pref]; infer_instance
    let _ : IsProbabilityMeasure μ_noise := by dsimp [μ_noise]; infer_instance
    have hP_rest : P.restrict (Rn n) =
        μW.prod ((μE.restrict (Hexp n)).prod (μM.prod μR)) := by
      have h1 : (μE.restrict (Hexp n)).prod (μM.prod μR) =
          clockMarkMeasure.restrict (Hexp n ×ˢ Set.univ) := by
        rw [clockMarkMeasure_def, Measure.restrict_prod_eq_prod_univ]
      rw [h1]
      have h2 : μW.prod (clockMarkMeasure.restrict (Hexp n ×ˢ Set.univ)) =
          (μW.prod clockMarkMeasure).restrict (Set.univ ×ˢ (Hexp n ×ˢ Set.univ)) := by
        rw [← Measure.prod_restrict Set.univ (Hexp n ×ˢ Set.univ), Measure.restrict_univ]
      rw [h2, ← reLDMeasure_def d]
      congr 1
      ext ω
      simp [Rn]
    have hE_ae_set : Hexp n =ᵐ[μE] H'exp n := by
      filter_upwards [expSeq_ae_pos_and_tendsto] with e he
      exact ⟨fun ⟨_, h2⟩ ↦ (renewalCountNat_eq_iff he.2).mpr h2,
        fun h ↦ ⟨he, (renewalCountNat_eq_iff he.2).mp h⟩⟩
    have hE_map : (μE.restrict (Hexp n)).map (fun e ↦ ((fun i : Fin n ↦ e i), excClock e)) =
        μE_pref.prod (expMeasure (1 : ℝ)) := by
      rw [Measure.restrict_congr_set hE_ae_set]
      have hexc_m : Measurable excClock := (measurable_renewalExcess hTseq_m u₀).coe_nnreal_real
      have hpref_m : Measurable (fun (e : ℕ → ℝ≥0) (i : Fin n) ↦ e i) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (i : ℕ)
      apply Measure.ext_prod
      intro B C hB hC
      rw [Measure.map_apply (hpref_m.prodMk hexc_m) (hB.prod hC),
        Measure.restrict_apply ((hpref_m.prodMk hexc_m) (hB.prod hC)), Measure.prod_prod,
        Measure.map_apply hpref_m hB, Measure.restrict_apply (hpref_m hB)]
      have hind_E : iIndepFun Tseq μE :=
        iIndepFun_infinitePi (X := fun _ (x : ℝ≥0) ↦ x) fun _ ↦ measurable_id
      have hlaw_E (j : ℕ) : HasLaw (fun e ↦ (Tseq j e : ℝ)) (expMeasure ((1 : ℝ≥0) : ℝ)) μE := by
        have hmp : MeasurePreserving (Tseq j) μE (nnrealExpMeasure 1) :=
          measurePreserving_eval_infinitePi (fun _ : ℕ ↦ nnrealExpMeasure 1) j
        refine ⟨(NNReal.continuous_coe.measurable.comp hmp.measurable).aemeasurable, ?_⟩
        rw [show (fun e ↦ (Tseq j e : ℝ)) = ((↑) : ℝ≥0 → ℝ) ∘ Tseq j from rfl,
          ← Measure.map_map NNReal.continuous_coe.measurable hmp.measurable, hmp.map_eq,
          nnrealExpMeasure_def, Measure.map_map NNReal.continuous_coe.measurable
            measurable_real_toNNReal]
        have hae : ((↑) : ℝ≥0 → ℝ) ∘ Real.toNNReal =ᵐ[expMeasure 1] id := by
          filter_upwards [ae_pos_expMeasure 1] with x hx; exact Real.coe_toNNReal x hx.le
        rw [Measure.map_congr hae, Measure.map_id, NNReal.coe_one]
      have hmem := map_renewalExcess_renewalUnusedTail_restrict_prefix_count_of_expMeasure
        hTseq_m hind_E hlaw_E n hB u₀
      have hmem' := congrArg (fun ν ↦ ν (C ×ˢ Set.univ)) hmem
      have hexp_m : Measurable (fun e ↦ ((excClock e), renewalUnusedTail Tseq u₀ e)) :=
        hexc_m.prodMk (measurable_renewalUnusedTail hTseq_m u₀)
      rw [Measure.map_apply hexp_m (hC.prod MeasurableSet.univ),
        Measure.restrict_apply (hexp_m (hC.prod MeasurableSet.univ)),
        smul_apply, smul_eq_mul, Measure.prod_prod, measure_univ, mul_one] at hmem'
      have hset1 : (fun e ↦ ((fun i : Fin n ↦ e i), excClock e)) ⁻¹' (B ×ˢ C) ∩ H'exp n =
          (fun e ↦ (excClock e, renewalUnusedTail Tseq u₀ e)) ⁻¹' (C ×ˢ Set.univ) ∩
            {e | (fun i : Fin n ↦ e i) ∈ B ∧ renewalCountNat Tseq u₀ e = n} := by
        ext e; simp [H'exp, and_comm, and_left_comm]
      have hset2 : (fun e (i : Fin n) ↦ e i) ⁻¹' B ∩ H'exp n =
          {e | (fun i : Fin n ↦ e i) ∈ B ∧ renewalCountNat Tseq u₀ e = n} := by
        ext e; simp [H'exp]
      rw [hset1, hmem', hset2, NNReal.coe_one]
    have hM_map : μM.map (fun e : ℕ → ℝ ↦ ((fun i : Fin n ↦ e i), e n)) =
        μM_pref.prod (uniformMeasure 0 1) := by
      have hind := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ uniformMeasure 0 1)
        (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id).indepFun_prefix
        (fun j ↦ measurable_pi_apply j) n
      rw [hind.map_prod_eq_prod_map_map
          (measurable_pi_iff.mpr fun (i : Fin n) ↦ measurable_pi_apply (i : ℕ)).aemeasurable
          (measurable_pi_apply n).aemeasurable,
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1) n).map_eq]
    have hR_map : μR.map (fun e : ℕ → ℝ ↦ ((fun i : Fin k ↦ e i), e k)) =
        μR_pref.prod (uniformMeasure 0 1) := by
      have hind := (iIndepFun_infinitePi (P := fun _ : ℕ ↦ uniformMeasure 0 1)
        (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id).indepFun_prefix
        (fun j ↦ measurable_pi_apply j) k
      rw [hind.map_prod_eq_prod_map_map
          (measurable_pi_iff.mpr fun (i : Fin k) ↦ measurable_pi_apply (i : ℕ)).aemeasurable
          (measurable_pi_apply k).aemeasurable,
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ uniformMeasure 0 1) k).map_eq]
    have hΦ_eq : (P.restrict (Rn n)).map Φ = μ_base.prod μ_noise := by
      let fE : (ℕ → ℝ≥0) → (Fin n → ℝ≥0) × ℝ := fun e ↦ ((fun i : Fin n ↦ e i), excClock e)
      let fM : (ℕ → ℝ) → (Fin n → ℝ) × ℝ := fun e ↦ ((fun i : Fin n ↦ e i), e n)
      let fR : (ℕ → ℝ) → (Fin k → ℝ) × ℝ := fun e ↦ ((fun i : Fin k ↦ e i), e k)
      have hfE_m : Measurable fE :=
        (measurable_pi_iff (g := fun (e : ℕ → ℝ≥0) (i : Fin n) ↦ e i).mpr
          fun (i : Fin n) ↦ measurable_pi_apply (i : ℕ)).prodMk
          ((measurable_renewalExcess hTseq_m u₀).coe_nnreal_real)
      have hfM_m : Measurable fM :=
        (measurable_pi_iff (g := fun (e : ℕ → ℝ) (i : Fin n) ↦ e i).mpr
          fun (i : Fin n) ↦ measurable_pi_apply (i : ℕ)).prodMk
          (measurable_pi_apply n)
      have hfR_m : Measurable fR :=
        (measurable_pi_iff (g := fun (e : ℕ → ℝ) (i : Fin k) ↦ e i).mpr
          fun (i : Fin k) ↦ measurable_pi_apply (i : ℕ)).prodMk
          (measurable_pi_apply k)
      let g₁ : ReLDSpace d →
          MultiWienerSpace (Fin 2 × Fin d) × ((Fin n → ℝ≥0) × ℝ) ×
            ((Fin n → ℝ) × ℝ) × ((Fin k → ℝ) × ℝ) :=
        Prod.map id (Prod.map fE (Prod.map fM fR))
      have hg₁_map : (P.restrict (Rn n)).map g₁ =
          μW.prod ((μE_pref.prod (expMeasure 1)).prod
            ((μM_pref.prod (uniformMeasure 0 1)).prod (μR_pref.prod (uniformMeasure 0 1)))) := by
        rw [hP_rest]
        simp only [g₁]
        rw [← Measure.map_prod_map μW _ measurable_id (hfE_m.prodMap (hfM_m.prodMap hfR_m)),
          Measure.map_id, ← Measure.map_prod_map (μE.restrict (Hexp n)) (μM.prod μR) hfE_m
            (hfM_m.prodMap hfR_m),
          ← Measure.map_prod_map μM μR hfM_m hfR_m, hE_map, hM_map, hR_map]
      have hint1 := measurePreserving_prodInterleave μM_pref (uniformMeasure 0 1) μR_pref
        (uniformMeasure 0 1)
      have hint2 := measurePreserving_prodInterleave μE_pref (expMeasure (1 : ℝ))
        (μM_pref.prod μR_pref) ((uniformMeasure 0 1).prod (uniformMeasure 0 1))
      have hint12 := (hint2.comp (measurePreserving_prod_map (MeasurePreserving.id _) hint1))
      have hassoc := (measurePreserving_prodAssoc μW
        (μE_pref.prod (μM_pref.prod μR_pref)) μ_noise).symm
      have htot := hassoc.comp (measurePreserving_prod_map (MeasurePreserving.id μW) hint12)
      rw [← hg₁_map] at htot
      have hΦ_comp : Φ =
          (MeasurableEquiv.prodAssoc.symm ∘
            Prod.map id
              ((fun p : ((Fin n → ℝ≥0) × ((Fin n → ℝ) × (Fin k → ℝ))) ×
                  (ℝ × (ℝ × ℝ)) ↦ p) ∘
                (fun p : ((Fin n → ℝ≥0) × ℝ) ×
                    ((Fin n → ℝ) × (Fin k → ℝ)) × (ℝ × ℝ) ↦
                  ((p.1.1, p.2.1), (p.1.2, p.2.2))) ∘
                Prod.map id
                  (fun p : ((Fin n → ℝ) × ℝ) × ((Fin k → ℝ) × ℝ) ↦
                    ((p.1.1, p.2.1), (p.1.2, p.2.2))))) ∘ g₁ := by
        funext ω; rfl
      rw [hΦ_comp, show ((fun p : ((Fin n → ℝ≥0) × ((Fin n → ℝ) × (Fin k → ℝ))) ×
          (ℝ × (ℝ × ℝ)) ↦ p) ∘
          (fun p : ((Fin n → ℝ≥0) × ℝ) ×
              ((Fin n → ℝ) × (Fin k → ℝ)) × (ℝ × ℝ) ↦
            ((p.1.1, p.2.1), (p.1.2, p.2.2))) ∘
          Prod.map id
            (fun p : ((Fin n → ℝ) × ℝ) × ((Fin k → ℝ) × ℝ) ↦
              ((p.1.1, p.2.1), (p.1.2, p.2.2)))) =
          ((fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) ∘
            Prod.map id (fun p ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2)))) from rfl,
        ← Measure.map_map htot.measurable (measurable_id.prodMap
          (hfE_m.prodMap (hfM_m.prodMap hfR_m))), htot.map_eq]
    let Fn : Base × (ℝ × ℝ × ℝ) → ℝ := fun q ↦
      if q.1 ∈ B_A then
        if (q.2.1 ≤ r * η ∧ q.2.2.1 ≤ pn q.1) ∨
            (r * η < q.2.1 ∧ q.2.2.2 ≤ discResRatio r η * pn q.1) then (1 : ℝ) else 0
      else 0
    let Gn : Base × (ℝ × ℝ × ℝ) → ℝ := fun q ↦
      if q.1 ∈ B_A then r * pn q.1 * η else 0
    have hFn_m : Measurable Fn := by
      have hB_m : MeasurableSet {q : Base × (ℝ × ℝ × ℝ) | q.1 ∈ B_A} := hB_A.preimage measurable_fst
      have hc_m : MeasurableSet {q : Base × (ℝ × ℝ × ℝ) |
          (q.2.1 ≤ r * η ∧ q.2.2.1 ≤ pn q.1) ∨
            (r * η < q.2.1 ∧ q.2.2.2 ≤ discResRatio r η * pn q.1)} :=
        ((measurableSet_le (measurable_fst.comp measurable_snd) measurable_const).inter
          (measurableSet_le (measurable_fst.comp (measurable_snd.comp measurable_snd))
            (hpn_m.comp measurable_fst))).union
          ((measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)).inter
            (measurableSet_le (measurable_snd.comp (measurable_snd.comp measurable_snd))
              ((hpn_m.comp measurable_fst).const_mul _)))
      exact Measurable.ite hB_m
        (Measurable.ite hc_m (measurable_const (a := (1 : ℝ))) (measurable_const (a := (0 : ℝ))))
        (measurable_const (a := (0 : ℝ)))
    have hGn_m : Measurable Gn :=
      Measurable.ite (hB_A.preimage measurable_fst)
        (((hpn_m.comp measurable_fst).const_mul r).mul_const η) (measurable_const (a := (0 : ℝ)))
    have hf_Rn : ∀ ω ∈ Rn n, A.indicator f ω = Fn (Φ ω) := by
      intro ω hω
      have hpω : p ω = pn (φ ω) := hp_eq hω
      have hcount_eq (u : ℝ≥0) :
          renewalCountNat (fun m (ω' : ReLDSpace d) ↦ reLDExp m ω') u ω =
            renewalCountNat Tseq u ω.2.1 := by
        let m₀ := renewalCountNat Tseq u ω.2.1
        exact (renewalCountNat_eq_iff
          (by simpa only [arrival_def, reLDExp_apply] using hω.1.2)).mpr
          (by simpa only [arrival_def, reLDExp_apply] using
            (renewalCountNat_eq_iff hω.1.2).mp (rfl : renewalCountNat Tseq u ω.2.1 = m₀))
      have hcount0 : causalCount r t₀ ω = n := by
        rw [causalCount_eq_renewalCountNat_of_tendsto hr t₀
          (by simpa only [arrival_def, reLDExp_apply] using hω.1.2),
          show r.toNNReal * t₀ = u₀ from rfl, hcount_eq u₀]
        exact (renewalCountNat_eq_iff hω.1.2).mpr hω.2
      have hu1 : (r.toNNReal * t₁ : ℝ) = (u₀ : ℝ) + r * η := by
        dsimp only [u₀, t₀, t₁]
        rw [gridTime_succ hη.le k]
        simp only [NNReal.coe_mul, Real.coe_toNNReal r hr.le]
        ring
      have hlt_iff : causalCount r t₀ ω < causalCount r t₁ ω ↔ excClock ω.2.1 ≤ r * η := by
        rw [hcount0, causalCount_eq_renewalCountNat_of_tendsto hr t₁
          (by simpa only [arrival_def, reLDExp_apply] using hω.1.2), hcount_eq (r.toNNReal * t₁),
          Nat.lt_iff_add_one_le, le_renewalCountNat_iff hω.1.2]
        have hexc_eq : (excClock ω.2.1 : ℝ) = (arrival Tseq (n + 1) ω.2.1 : ℝ) - (u₀ : ℝ) := by
          dsimp only [excClock]
          rw [renewalExcess_def, (renewalCountNat_eq_iff hω.1.2).mpr hω.2,
            NNReal.coe_sub hω.2.2.le]
        rw [← NNReal.coe_le_coe, NNReal.coe_mul, hexc_eq, hu1]
        constructor <;> intro h <;> linarith
      have heq_iff : causalCount r t₀ ω = causalCount r t₁ ω ↔ r * η < excClock ω.2.1 := by
        have hle : causalCount r t₀ ω ≤ causalCount r t₁ ω := by
          rw [hcount0, causalCount_eq_renewalCountNat_of_tendsto hr t₁
            (by simpa only [arrival_def, reLDExp_apply] using hω.1.2),
            hcount_eq (r.toNNReal * t₁), le_renewalCountNat_iff hω.1.2]
          exact hω.2.1.trans
            (mul_le_mul_of_nonneg_left (monotone_gridTime hη.le (Nat.le_succ k)) bot_le)
        exact ⟨fun h ↦ not_le.mp (hlt_iff.not.mp (by rw [h]; exact lt_irrefl _)),
          fun h ↦ le_antisymm hle (not_lt.mp (hlt_iff.not.mpr (not_le.mpr h)))⟩
      by_cases hωA : ω ∈ A
      · have hφB : φ ω ∈ B_A := (hA_mem ω hω).mp hωA
        rw [Set.indicator_of_mem hωA]
        dsimp only [f, F, Fn, Φ]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hφB h]
        by_cases hflip : discStepFlip η τ₁ τ₂ r β₀ k ω
        · rw [Set.indicator_of_mem hflip]
          rw [discStepFlip_def, discFlipCond_def] at hflip
          rcases hflip.2.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · suffices hcond : excClock ω.2.1 ≤ r * η ∧ ω.2.2.1 n ≤ pn (φ ω) by
              rw [ite_eq_left (Or.inl hcond)]
            refine ⟨hlt_iff.mp h1, ?_⟩
            change reLDMark (causalCount r (gridTime η k) ω) ω ≤ p ω at h2
            rw [hcount0, hpω, reLDMark_apply] at h2
            exact h2
          · suffices hcond : r * η < excClock ω.2.1 ∧ ω.2.2.2 k ≤ discResRatio r η * pn (φ ω) by
              rw [ite_eq_left (Or.inr hcond)]
            refine ⟨heq_iff.mp h1, ?_⟩
            change reLDResMark k ω ≤ discResRatio r η * p ω at h2
            rw [hpω, reLDResMark_apply] at h2
            exact h2
        · rw [Set.indicator_of_notMem hflip, ite_eq_right_iff.mpr]
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · refine False.elim (hflip ?_); rw [discStepFlip_def, discFlipCond_def]
            rw [← hpω] at h2
            refine ⟨hη, hr, Or.inl ⟨hlt_iff.mpr h1, ?_⟩⟩
            change reLDMark (causalCount r t₀ ω) ω ≤ p ω
            simpa only [hcount0, reLDMark_apply] using h2
          · refine False.elim (hflip ?_); rw [discStepFlip_def, discFlipCond_def]
            rw [← hpω] at h2
            refine ⟨hη, hr, Or.inr ⟨heq_iff.mpr h1, ?_⟩⟩
            change reLDResMark k ω ≤ discResRatio r η * p ω
            simpa only [reLDResMark_apply] using h2
      · have hφB : φ ω ∉ B_A := fun h ↦ hωA ((hA_mem ω hω).mpr h)
        rw [Set.indicator_of_notMem hωA]
        dsimp only [Fn, Φ]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h hφB).symm
    have hg_Rn : ∀ ω ∈ Rn n, A.indicator g ω = Gn (Φ ω) := by
      intro ω hω
      by_cases hωA : ω ∈ A
      · have hφB : φ ω ∈ B_A := (hA_mem ω hω).mp hωA
        rw [Set.indicator_of_mem hωA]
        dsimp only [g, Gn, Φ, pn]
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hφB h, hp_eq hω]; rfl
      · have hφB : φ ω ∉ B_A := fun h ↦ hωA ((hA_mem ω hω).mpr h)
        rw [Set.indicator_of_notMem hωA]
        dsimp only [Gn, Φ]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h hφB).symm
    have h_int_f : ∫ ω in A ∩ Rn n, f ω ∂P = ∫ q, Fn q ∂(μ_base.prod μ_noise) := by
      rw [Set.inter_comm, ← setIntegral_indicator (hm A hA)]
      have hcongr : ∫ ω in Rn n, A.indicator f ω ∂P = ∫ ω in Rn n, Fn (Φ ω) ∂P :=
        setIntegral_congr_fun (hRn_m n) hf_Rn
      rw [hcongr, ← hΦ_eq]
      have hFn_int : Integrable Fn ((P.restrict (Rn n)).map Φ) := by
        rw [hΦ_eq]
        refine Integrable.of_bound hFn_m.aestronglyMeasurable 1 (.of_forall fun q ↦ ?_)
        dsimp only [Fn]; split_ifs <;> norm_num
      exact (integral_map hΦ_m.aemeasurable hFn_int.aestronglyMeasurable).symm
    have h_int_g : ∫ ω in A ∩ Rn n, g ω ∂P = ∫ q, Gn q ∂(μ_base.prod μ_noise) := by
      rw [Set.inter_comm, ← setIntegral_indicator (hm A hA)]
      have hcongr : ∫ ω in Rn n, A.indicator g ω ∂P = ∫ ω in Rn n, Gn (Φ ω) ∂P :=
        setIntegral_congr_fun (hRn_m n) hg_Rn
      rw [hcongr, ← hΦ_eq]
      have hGn_int : Integrable Gn ((P.restrict (Rn n)).map Φ) := by
        rw [hΦ_eq]
        refine Integrable.of_bound hGn_m.aestronglyMeasurable 1 (.of_forall fun q ↦ ?_)
        dsimp only [Gn]
        split_ifs
        · have hp0 : 0 ≤ pn q.1 := (clippedSwapRate_pos _ _ _ _ _).le
          have hp1 : pn q.1 ≤ 1 := clippedSwapRate_le_one _ _ _ _ _
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hr.le hp0) hη.le)]
          calc r * pn q.1 * η = (r * η) * pn q.1 := by ring
            _ ≤ 1 * 1 := mul_le_mul hrη hp1 hp0 zero_le_one
            _ = 1 := one_mul 1
        · norm_num
      exact (integral_map hΦ_m.aemeasurable hGn_int.aestronglyMeasurable).symm
    let _ : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
    have hFn_int' : Integrable Fn (μ_base.prod μ_noise) := by
      refine Integrable.of_bound hFn_m.aestronglyMeasurable 1 (.of_forall fun q ↦ ?_)
      dsimp only [Fn]; split_ifs <;> norm_num
    have hGn_int' : Integrable Gn (μ_base.prod μ_noise) := by
      refine Integrable.of_bound hGn_m.aestronglyMeasurable 1 (.of_forall fun q ↦ ?_)
      dsimp only [Gn]
      split_ifs
      · have hp0 : 0 ≤ pn q.1 := (clippedSwapRate_pos _ _ _ _ _).le
        have hp1 : pn q.1 ≤ 1 := clippedSwapRate_le_one _ _ _ _ _
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hr.le hp0) hη.le)]
        calc r * pn q.1 * η = (r * η) * pn q.1 := by ring
          _ ≤ 1 * 1 := mul_le_mul hrη hp1 hp0 zero_le_one
          _ = 1 := one_mul 1
      · norm_num
    rw [h_int_g, h_int_f, integral_prod _ hGn_int', integral_prod _ hFn_int']
    refine integral_congr_ae (.of_forall fun b ↦ ?_)
    by_cases hb : b ∈ B_A
    · simp only [Gn, Fn, hb, ↓reduceIte]
      rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
      exact (inner_flip_integral_eq hr hη hrη
        (clippedSwapRate_pos _ _ _ _ _).le (clippedSwapRate_le_one _ _ _ _ _)).symm
    · simp [Gn, Fn, hb]
  have hdisjA : Pairwise (Function.onFun Disjoint fun n ↦ A ∩ Rn n) :=
    fun a b hab ↦ (hRn_disj hab).mono Set.inter_subset_right Set.inter_subset_right
  have hAm (n : ℕ) : MeasurableSet (A ∩ Rn n) := (hm A hA).inter (hRn_m n)
  rw [setIntegral_congr_set hA_ae, integral_iUnion hAm hdisjA hg_int.integrableOn,
    setIntegral_congr_set hA_ae, integral_iUnion hAm hdisjA hf_int.integrableOn]
  exact tsum_congr hstep

end ConditionalTransitionRate

end

end

end Papers.arxiv_2107_06330
