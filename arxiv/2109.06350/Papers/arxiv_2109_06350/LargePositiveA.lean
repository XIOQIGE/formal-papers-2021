module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacob Carruth, Maximilian F. Eggl, Charles
   Fefferman, Clarence W. Rowley, Melanie Weber, "Controlling unknown linear dynamics with
   bounded multiplicative regret", arXiv:2109.06350, https://arxiv.org/abs/2109.06350, DOI:
   https://doi.org/10.4171/rmi/1377. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_06350.EpochCostHelpers

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Large Positive Drift Regime (`1 ≤ a`)

Complete formalization of Section 4 (*"When $a$ is large and positive"*, ``) of
`arXiv:2109.06350` (Jacob Carruth, Maximilian F. Eggl, Charles Fefferman, Clarence W. Rowley,
Melanie Weber, *"Controlling Unknown Linear Dynamics with Bounded Multiplicative Regret"*):

1. **Control-regime sets and expected epoch cost decomposition (``)**:
   `overControlSet` ($A_o$), `properControlSet` ($A_p$), `underControlSet` ($A_u$),
   `overControlBin` ($A_o^\ell$), `epochExpectedCostENN_eq_setLIntegral_pos`, and
   `epochExpectedCostENN_decomp_pos`.
2. **Proper-control transition concentration (``)**:
   `prob_postExitTime_proper_or_ge`, `measure_inter_proper_or_not_occurs_ge`,
   `measure_inter_occurs_not_proper_le`, and `cond_proper_or_not_occurs_ge`.
3. **Per-regime expected epoch cost bounds (``)**:
   `prob_underControl_le`, `lemmaSnuPos_under`, `lemmaSnuPos_proper`, exact over-control
   dyadic decompositions (`overControl_cost_decomp`, `overControl_cost_decomp_one`),
   `lemmaSnuPos_over`, `lemmaSnuPos`, and `epochExpectedCostENN_succ_le_pos`.
4. **Linear-in-`a` total expected cost bound (`` (i))**:
   `lemmaMain2_large_pos`, proving $\mathbb{E}[S_*(a)] \le C(T)\,a$ for all $a \ge 1$ with a
   constant $C(T) > 0$ depending only on the horizon $T$.

## Main declarations

* `Papers.arxiv_2109_06350.overControlSet`, `Papers.arxiv_2109_06350.properControlSet`,
  `Papers.arxiv_2109_06350.underControlSet`, `Papers.arxiv_2109_06350.overControlBin`
* `Papers.arxiv_2109_06350.epochExpectedCostENN_eq_setLIntegral_pos`,
  `Papers.arxiv_2109_06350.epochExpectedCostENN_decomp_pos`
* `Papers.arxiv_2109_06350.prob_postExitTime_proper_or_ge`,
  `Papers.arxiv_2109_06350.measure_inter_proper_or_not_occurs_ge`,
  `Papers.arxiv_2109_06350.measure_inter_occurs_not_proper_le`,
  `Papers.arxiv_2109_06350.cond_proper_or_not_occurs_ge`
* `Papers.arxiv_2109_06350.prob_underControl_le`,
  `Papers.arxiv_2109_06350.lemmaSnuPos_under`,
  `Papers.arxiv_2109_06350.lemmaSnuPos_proper`,
  `Papers.arxiv_2109_06350.overControl_cost_decomp`,
  `Papers.arxiv_2109_06350.overControl_cost_decomp_one`,
  `Papers.arxiv_2109_06350.lemmaSnuPos_over`,
  `Papers.arxiv_2109_06350.lemmaSnuPos`,
  `Papers.arxiv_2109_06350.epochExpectedCostENN_succ_le_pos`
* `Papers.arxiv_2109_06350.lemmaMain2_large_pos`

## Source correspondence

* `bounded_regret.tex`:
  * Section 4 (``, ``): `overControlSet`,
    `properControlSet`, `underControlSet`, `overControlBin`, `epochExpectedCostENN_decomp_pos`.
  * Section 4 (``): `prob_postExitTime_proper_or_ge`,
    `measure_inter_proper_or_not_occurs_ge`, `measure_inter_occurs_not_proper_le`,
    `cond_proper_or_not_occurs_ge`.
  * Section 4.1 (``, `` (i)--(ii)):
    `prob_underControl_le`, `lemmaSnuPos_under`, `lemmaSnuPos_proper`.
  * Section 4.2 (``, ``,
    ``, `` (iii)):
    `overControl_cost_decomp`, `overControl_cost_decomp_one`, `lemmaSnuPos_over`, `lemmaSnuPos`.
  * Section 4 (``, `` (i)): `lemmaMain2_large_pos`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2109_06350

/-! ### 1. Control-Regime Sets and Expected Epoch Cost Decomposition -/

section ControlRegimes

/-- Over-control gain regime $A_o = [2^{\ell_\#} a, \infty)$ for positive drift $a$. -/
def overControlSet (a : ℝ) : Set ℝ := Ici ((2 : ℝ) ^ ellSharp * a)

/-- Proper-control gain regime $A_p = [a, 2^{\ell_\#} a)$ for positive drift $a$. -/
def properControlSet (a : ℝ) : Set ℝ := Ico a ((2 : ℝ) ^ ellSharp * a)

/-- Under-control gain regime $A_u = [0, a)$ for positive drift $a$. -/
def underControlSet (a : ℝ) : Set ℝ := Ico 0 a

/-- Dyadic over-control bin $A_o^\ell = [2^\ell a, 2^{\ell+1} a)$ at scale $\ell$. -/
def overControlBin (a : ℝ) (ℓ : ℕ) : Set ℝ := Ico ((2 : ℝ) ^ ℓ * a) ((2 : ℝ) ^ (ℓ + 1) * a)

/-- Definitional unfolding of `overControlSet`. -/
theorem overControlSet_def (a : ℝ) : overControlSet a = Ici ((2 : ℝ) ^ ellSharp * a) := by rfl

/-- Definitional unfolding of `properControlSet`. -/
theorem properControlSet_def (a : ℝ) : properControlSet a = Ico a ((2 : ℝ) ^ ellSharp * a) := by
  rfl

/-- Definitional unfolding of `underControlSet`. -/
theorem underControlSet_def (a : ℝ) : underControlSet a = Ico 0 a := by rfl

/-- Definitional unfolding of `overControlBin`. -/
theorem overControlBin_def (a : ℝ) (ℓ : ℕ) :
    overControlBin a ℓ = Ico ((2 : ℝ) ^ ℓ * a) ((2 : ℝ) ^ (ℓ + 1) * a) := by rfl

@[simp, grind =]
theorem mem_overControlSet_iff {a x : ℝ} :
    x ∈ overControlSet a ↔ (2 : ℝ) ^ ellSharp * a ≤ x := by rfl

@[simp, grind =]
theorem mem_properControlSet_iff {a x : ℝ} :
    x ∈ properControlSet a ↔ a ≤ x ∧ x < (2 : ℝ) ^ ellSharp * a := by rfl

@[simp, grind =]
theorem mem_underControlSet_iff {a x : ℝ} :
    x ∈ underControlSet a ↔ 0 ≤ x ∧ x < a := by rfl

@[simp, grind =]
theorem mem_overControlBin_iff {a x : ℝ} {ℓ : ℕ} :
    x ∈ overControlBin a ℓ ↔ (2 : ℝ) ^ ℓ * a ≤ x ∧ x < (2 : ℝ) ^ (ℓ + 1) * a := by rfl

/-- Borel measurability of `overControlSet a`. -/
theorem measurableSet_overControlSet (a : ℝ) : MeasurableSet (overControlSet a) :=
  measurableSet_Ici

/-- Borel measurability of `properControlSet a`. -/
theorem measurableSet_properControlSet (a : ℝ) : MeasurableSet (properControlSet a) :=
  measurableSet_Ico

/-- Borel measurability of `underControlSet a`. -/
theorem measurableSet_underControlSet (a : ℝ) : MeasurableSet (underControlSet a) :=
  measurableSet_Ico

/-- Borel measurability of `overControlBin a ℓ`. -/
theorem measurableSet_overControlBin (a : ℝ) (ℓ : ℕ) : MeasurableSet (overControlBin a ℓ) :=
  measurableSet_Ico

private lemma disjoint_over_proper (a : ℝ) :
    Disjoint (overControlSet a) (properControlSet a) := by
  rw [Set.disjoint_left]; intro _ hxo hxp; exact not_lt_of_ge hxo hxp.2

private lemma disjoint_over_under {a : ℝ} (ha : 0 < a) :
    Disjoint (overControlSet a) (underControlSet a) := by
  rw [Set.disjoint_left]; intro _ hxo hxu
  have h1 : a ≤ (2 : ℝ) ^ ellSharp * a := by rw [ellSharp_def]; linarith
  exact not_lt_of_ge (h1.trans hxo) hxu.2

private lemma disjoint_proper_under (a : ℝ) :
    Disjoint (properControlSet a) (underControlSet a) := by
  rw [Set.disjoint_left]; intro _ hxp hxu; exact not_lt_of_ge hxp.1 hxu.2

private lemma mem_controlRegimes_of_nonneg {a x : ℝ} (hx : 0 ≤ x) :
    x ∈ overControlSet a ∨ x ∈ properControlSet a ∨ x ∈ underControlSet a := by
  by_cases h1 : (2 : ℝ) ^ ellSharp * a ≤ x
  · exact Or.inl h1
  · by_cases h2 : a ≤ x
    · exact Or.inr (Or.inl ⟨h2, not_le.mp h1⟩)
    · exact Or.inr (Or.inr ⟨hx, not_le.mp h2⟩)

/-- Exact set-integral decomposition of `epochExpectedCostENN T a W (ν + 1) P` across
`overControlSet a`, `properControlSet a`, and `underControlSet a` for `0 < a`. -/
theorem epochExpectedCostENN_eq_setLIntegral_pos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    (hW_adp : Adapted ℱ W) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) {a : ℝ} (ha : 0 < a) (ν : ℕ) (P : Measure Ω) :
    epochExpectedCostENN T a W (ν + 1) P =
      (∫⁻ ω in epochGainEvent T a W ν (overControlSet a), epochCostENN T a W (ν + 1) ω ∂P) +
      (∫⁻ ω in epochGainEvent T a W ν (properControlSet a), epochCostENN T a W (ν + 1) ω ∂P) +
      (∫⁻ ω in epochGainEvent T a W ν (underControlSet a), epochCostENN T a W (ν + 1) ω ∂P) := by
  let Eo := epochGainEvent T a W ν (overControlSet a)
  let Ep := epochGainEvent T a W ν (properControlSet a)
  let Eu := epochGainEvent T a W ν (underControlSet a)
  let E := epochOccurs T a W (ν + 1)
  have hEp : MeasurableSet Ep :=
    measurableSet_epochGainEvent hW_adp hcont T a ν (measurableSet_properControlSet a)
  have hEu : MeasurableSet Eu :=
    measurableSet_epochGainEvent hW_adp hcont T a ν (measurableSet_underControlSet a)
  have hE : MeasurableSet E :=
    (isStoppingTime_epochBoundedStop hW_adp hcont T a (ν + 1)).measurableSpace_le _
      (measurableSet_epochOccurs_stopped hW_adp hcont T a (ν + 1))
  have hd_op : Disjoint Eo Ep := by
    dsimp only [Eo, Ep]; rw [epochGainEvent_def, epochGainEvent_def]
    exact ((disjoint_over_proper a).preimage _).mono inter_subset_right inter_subset_right
  have hd_ou : Disjoint Eo Eu := by
    dsimp only [Eo, Eu]; rw [epochGainEvent_def, epochGainEvent_def]
    exact ((disjoint_over_under ha).preimage _).mono inter_subset_right inter_subset_right
  have hd_pu : Disjoint Ep Eu := by
    dsimp only [Ep, Eu]; rw [epochGainEvent_def, epochGainEvent_def]
    exact ((disjoint_proper_under a).preimage _).mono inter_subset_right inter_subset_right
  have hE_eq : E = (Eo ∪ Ep) ∪ Eu := by
    ext ω
    simp only [Eo, Ep, Eu, E, mem_union, mem_epochGainEvent_iff]
    refine ⟨fun hocc ↦ ?_, fun h ↦ ?_⟩
    · rcases mem_controlRegimes_of_nonneg (a := a) (epochGainVar_nonneg a hcont (ν + 1) ω) with
        ho | hp | hu
      · exact Or.inl (Or.inl ⟨hocc, ho⟩)
      · exact Or.inl (Or.inr ⟨hocc, hp⟩)
      · exact Or.inr ⟨hocc, hu⟩
    · rcases h with (ho | hp) | hu
      · exact ho.1
      · exact hp.1
      · exact hu.1
  have hzero_compl : ∫⁻ ω in Eᶜ, epochCostENN T a W (ν + 1) ω ∂P = 0 := by
    refine setLIntegral_eq_zero hE.compl fun ω hω ↦ ?_
    apply epochCostENN_eq_zero_of_ge
    change ω ∉ epochOccurs T a W (ν + 1) at hω
    rw [epochOccurs_def, mem_ofPred_eq, not_lt] at hω
    exact hω
  rw [epochExpectedCostENN_def, ← setLIntegral_univ, ← union_compl_self E,
    Measure.restrict_union disjoint_compl_right hE.compl, lintegral_add_measure, hzero_compl,
    add_zero, hE_eq, Measure.restrict_union (hd_ou.union_left hd_pu) hEu, lintegral_add_measure,
    Measure.restrict_union hd_op hEp, lintegral_add_measure]

/-- Exact law-of-total-expectation decomposition of `epochExpectedCostENN T a W (ν + 1) P` across
the over-control, proper-control, and under-control adaptive-gain events for `0 < a`. -/
theorem epochExpectedCostENN_decomp_pos {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) {a : ℝ} (ha : 0 < a) (ν : ℕ) :
    epochExpectedCostENN T a W (ν + 1) P =
      (∫⁻ ω, epochCostENN T a W (ν + 1) ω
          ∂(P[|epochGainEvent T a W ν (overControlSet a)])) *
        P (epochGainEvent T a W ν (overControlSet a)) +
      (∫⁻ ω, epochCostENN T a W (ν + 1) ω
          ∂(P[|epochGainEvent T a W ν (properControlSet a)])) *
        P (epochGainEvent T a W ν (properControlSet a)) +
      (∫⁻ ω, epochCostENN T a W (ν + 1) ω
          ∂(P[|epochGainEvent T a W ν (underControlSet a)])) *
        P (epochGainEvent T a W ν (underControlSet a)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [lintegral_cond_mul_eq_setLIntegral, lintegral_cond_mul_eq_setLIntegral,
    lintegral_cond_mul_eq_setLIntegral]
  exact epochExpectedCostENN_eq_setLIntegral_pos hW.adapted hcont T ha ν P

end ControlRegimes

/-! ### 2. Proper-Control Concentration from Small Previous Gain -/

section ProperControlConcentration

private lemma one_quarter_lt_log_four_thirds : (1 / 4 : ℝ) < Real.log (4 / 3) := by
  have hlt := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
    (by norm_num : (3 / 4 : ℝ) ≠ 1)
  have hinv : Real.log (4 / 3 : ℝ) = -Real.log (3 / 4 : ℝ) := by
    rw [show (4 / 3 : ℝ) = (3 / 4 : ℝ)⁻¹ by norm_num, Real.log_inv]
  linarith

/-- Post-stopping Brownian kernel proper-control concentration: for `1 ≤ ν`, `0 < a`, `0 ≤ g`,
`g ≤ a / 4`, and `|y₀| = 2 ^ (ν - 1)`, with probability at least
`1 - 3 * exp (-(1 / 128) * 2 ^ (2 * ν) * a)` either `postExitTime ≥ rem` or `postEpochGain` lands
in `properControlSet a`. -/
theorem prob_postExitTime_proper_or_ge {μ : Measure C(ℝ≥0, ℝ)}
    (hB : IsBrownianReal (fun (t : ℝ≥0) (γ : C(ℝ≥0, ℝ)) ↦ γ t) μ)
    (rem : ℝ≥0) {a g y₀ : ℝ} {ν : ℕ} (hν : 1 ≤ ν) (ha : 0 < a)
    (hg0 : 0 ≤ g) (hg : g ≤ a / 4) (hy₀ : |y₀| = (2 : ℝ) ^ (ν - 1)) :
    ENNReal.ofReal (1 - 3 * Real.exp (-(1 / 128 : ℝ) * (2 : ℝ) ^ (2 * ν) * a)) ≤
      μ {γ | postExitTime a g y₀ ν γ < (rem : WithTop ℝ≥0) →
        postEpochGain a g y₀ ν γ ∈ properControlSet a} := by
  have hconc := prob_postExitTime_mem_Ioo_of_small_uc hB hν ha hg
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hy₀
  have hexp_eq : -(1 / 32 : ℝ) * (2 : ℝ) ^ (2 * ν) * a * (1 / 2 : ℝ) ^ 2 =
      -(1 / 128 : ℝ) * (2 : ℝ) ^ (2 * ν) * a := by ring
  rw [hexp_eq] at hconc
  refine hconc.trans (measure_mono fun γ hγ _ ↦ ?_)
  obtain ⟨d, hd, ht'_lt, hd_lt⟩ := hγ
  have hy₀_lt : |y₀| < (2 : ℝ) ^ ν := by
    rw [hy₀]; exact pow_lt_pow_right₀ (by norm_num) (Nat.sub_lt hν zero_lt_one)
  obtain ⟨hd_pos, _, hgain_eq⟩ := abs_linSol_at_postExitTime hν hy₀_lt γ hd
  have hd_pos_r : (0 : ℝ) < (d : ℝ) := NNReal.coe_pos.mpr hd_pos
  let b : ℝ := a - 2 * g
  have hb_lo : a / 2 ≤ b := by dsimp only [b]; linarith
  have hb_hi : b ≤ a := by dsimp only [b]; linarith
  have hb_pos : 0 < b := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hlog2_lt : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)]
  have ht''_eq : (Real.log 2 - Real.log (1 - (1 / 2 : ℝ))) / b = 2 * Real.log 2 / b := by
    rw [show (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]; ring
  have ht'_eq : (Real.log 2 - Real.log (1 + (1 / 2 : ℝ))) / b = Real.log (4 / 3) / b := by
    rw [← Real.log_div two_ne_zero (by norm_num), show (2 : ℝ) / (1 + 1 / 2) = 4 / 3 by norm_num]
  rw [hgain_eq, mem_properControlSet_iff]
  constructor
  · have hmul : (d : ℝ) * b < 2 * Real.log 2 := (lt_div_iff₀ hb_pos).mp (ht''_eq ▸ hd_lt)
    have hdiv_gt : 2 * b < C0 * Real.log 2 / (d : ℝ) := by
      rw [lt_div_iff₀ hd_pos_r, C0_def]; linarith
    linarith [mul_nonneg C1_pos.le hg0]
  · have ht'_gt : (1 / 4 : ℝ) / a < (d : ℝ) :=
      ((div_le_div_of_nonneg_left (by norm_num) hb_pos hb_hi).trans_lt
        (div_lt_div_of_pos_right one_quarter_lt_log_four_thirds hb_pos)).trans (ht'_eq ▸ ht'_lt)
    have had_gt : 1 < 4 * a * (d : ℝ) := by linarith [(div_lt_iff₀ ha).mp ht'_gt]
    have hdiv_lt : C0 * Real.log 2 / (d : ℝ) < 16 * a := by
      rw [div_lt_iff₀ hd_pos_r, C0_def]; nlinarith
    have hCg_le : C1 * g ≤ 1024 * a := by rw [C1_def, ellSharp_def]; linarith
    rw [ellSharp_def]; linarith

private lemma measurableSet_proper_or_ge_S (T : ℝ≥0) (a : ℝ) (ν : ℕ) :
    MeasurableSet {q : (ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ) |
      postExitTime a q.1.2.1 q.1.2.2 ν q.2 < ((T - q.1.1 : ℝ≥0) : WithTop ℝ≥0) →
        postEpochGain a q.1.2.1 q.1.2.2 ν q.2 ∈ properControlSet a} := by
  let proj3 : (ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ) → (ℝ × ℝ) × C(ℝ≥0, ℝ) :=
    fun q ↦ ((q.1.2.1, q.1.2.2), q.2)
  have hproj3 : Measurable proj3 :=
    (measurable_fst.snd.fst.prodMk measurable_fst.snd.snd).prodMk measurable_snd
  have hm_exit : Measurable (fun q : (ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ) ↦
      postExitTime a q.1.2.1 q.1.2.2 ν q.2) := by
    convert (measurable_postExitTime a ν).comp hproj3; dsimp only [Function.comp_def]
  have hm_rem : Measurable (fun q : (ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ) ↦
      ((T - q.1.1 : ℝ≥0) : WithTop ℝ≥0)) :=
    WithTop.continuous_coe.measurable.comp (measurable_const.sub measurable_fst.fst)
  have hm_post : Measurable (fun q : (ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ) ↦
      postEpochGain a q.1.2.1 q.1.2.2 ν q.2) := by
    convert (measurable_postEpochGain a ν).comp hproj3; dsimp only [Function.comp_def]
  have heq : {q : (ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ) |
        postExitTime a q.1.2.1 q.1.2.2 ν q.2 < ((T - q.1.1 : ℝ≥0) : WithTop ℝ≥0) →
          postEpochGain a q.1.2.1 q.1.2.2 ν q.2 ∈ properControlSet a} =
      {q | postExitTime a q.1.2.1 q.1.2.2 ν q.2 < ((T - q.1.1 : ℝ≥0) : WithTop ℝ≥0)}ᶜ ∪
        {q | postEpochGain a q.1.2.1 q.1.2.2 ν q.2 ∈ properControlSet a} := by
    ext q; simp only [mem_ofPred_eq, mem_union, mem_compl_iff]; exact imp_iff_not_or
  rw [heq]
  exact (measurableSet_lt hm_exit hm_rem).compl.union
    ((measurableSet_properControlSet a).preimage hm_post)

/-- Integrated stopped-Markov lower bound: for any measurable `X ⊆ [0, a / 4]`, `1 ≤ ν`, and
`0 < a`, on `A = epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' X` the joint probability of either
entering `properControlSet a` or not starting the next epoch before `T` is at least
`(1 - 3 * exp (-(1 / 128) * 2 ^ (2 * ν) * a)) * P A`. -/
theorem measure_inter_proper_or_not_occurs_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) {a : ℝ} (ha : 0 < a) {ν : ℕ} (hν : 1 ≤ ν)
    {X : Set ℝ} (hX_meas : MeasurableSet X) (hX_sub : X ⊆ Icc 0 (a / 4)) :
    let A := epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' X
    ENNReal.ofReal (1 - 3 * Real.exp (-(1 / 128 : ℝ) * (2 : ℝ) ^ (2 * ν) * a)) * P A ≤
      P (A ∩ (epochGainEvent T a W ν (properControlSet a) ∪ (epochOccurs T a W (ν + 1))ᶜ)) := by
  classical
  intro A
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ := epochBoundedStop T a W ν
  have hτ : IsStoppingTime ℱ τ := isStoppingTime_epochBoundedStop hW.adapted hcont T a ν
  have hτ_fin : ∀ᵐ ω ∂P, τ ω ≠ ⊤ := ae_of_all P (epochBoundedStop_ne_top T a W ν)
  have hA_meas : MeasurableSet[hτ.measurableSpace] A :=
    measurableSet_epochOccurs_inter_gain_stopped hW.adapted hcont T a ν hX_meas
  let Z : Ω → ℝ≥0 × ℝ × ℝ := epochPreState T a W ν
  have hZ_meas : Measurable[hτ.measurableSpace] Z :=
    measurable_epochPreState hW.adapted hcont T a ν
  let S : Set ((ℝ≥0 × ℝ × ℝ) × C(ℝ≥0, ℝ)) :=
    {q | postExitTime a q.1.2.1 q.1.2.2 ν q.2 < ((T - q.1.1 : ℝ≥0) : WithTop ℝ≥0) →
      postEpochGain a q.1.2.1 q.1.2.2 ν q.2 ∈ properControlSet a}
  have hS_meas : MeasurableSet S := measurableSet_proper_or_ge_S T a ν
  have hbrown := isBrownianReal_eval_map_shiftedPath hW hcont hτ hτ_fin
  have hM : ∀ ω ∈ A,
      ENNReal.ofReal (1 - 3 * Real.exp (-(1 / 128 : ℝ) * (2 : ℝ) ^ (2 * ν) * a)) ≤
        (P.map (shiftedPath W τ hcont)) {γ | (Z ω, γ) ∈ S} := by
    intro ω ⟨hocc, hgX⟩
    obtain ⟨hg0, hg_ub⟩ := hX_sub hgX
    have hy₀ : |epochStateInitPath a (fun s ↦ W s ω) ν| = (2 : ℝ) ^ (ν - 1) :=
      abs_epochStateInitPath_of_occurs_ge_one hcont hν hocc
    have hZ_eq : (Z ω).1 = (τ ω).untopD 0 ∧ (Z ω).2.1 = epochGainVar a W ν ω ∧
        (Z ω).2.2 = epochStateInitPath a (fun s ↦ W s ω) ν := by
      simp [Z, τ, epochPreState_def, hocc]
    have hset_eq : {γ | (Z ω, γ) ∈ S} =
        {γ | postExitTime a (epochGainVar a W ν ω) (epochStateInitPath a (fun s ↦ W s ω) ν) ν γ <
            ((T - (τ ω).untopD 0 : ℝ≥0) : WithTop ℝ≥0) →
          postEpochGain a (epochGainVar a W ν ω) (epochStateInitPath a (fun s ↦ W s ω) ν) ν γ ∈
            properControlSet a} := by
      ext γ; simp only [mem_ofPred_eq, S, hZ_eq.1, hZ_eq.2.1, hZ_eq.2.2]
    rw [hset_eq]
    exact prob_postExitTime_proper_or_ge hbrown.2.2 (T - (τ ω).untopD 0) hν ha hg0 hg_ub hy₀
  have hbound :=
    measure_inter_ge_mul_of_forall_stopped hW hcont hτ hτ_fin hZ_meas hA_meas hS_meas hM
  have heq_set : A ∩ {ω | (Z ω, shiftedPath W τ hcont ω) ∈ S} =
      A ∩ (epochGainEvent T a W ν (properControlSet a) ∪ (epochOccurs T a W (ν + 1))ᶜ) := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, mem_union, mem_compl_iff, mem_epochGainEvent_iff]
    refine ⟨fun ⟨hωA, hS⟩ ↦ ⟨hωA, ?_⟩, fun ⟨hωA, hor⟩ ↦ ⟨hωA, ?_⟩⟩
    · have hocc0 : ω ∈ epochOccurs T a W ν := hωA.1
      by_cases hocc1 : ω ∈ epochOccurs T a W (ν + 1)
      · refine Or.inl ⟨hocc1, ?_⟩
        have hZ_eq : (Z ω).1 = (τ ω).untopD 0 ∧ (Z ω).2.1 = epochGainVar a W ν ω ∧
            (Z ω).2.2 = epochStateInitPath a (fun s ↦ W s ω) ν := by
          simp [Z, τ, epochPreState_def, hocc0]
        change postExitTime a (Z ω).2.1 (Z ω).2.2 ν (shiftedPath W τ hcont ω) <
            ((T - (Z ω).1 : ℝ≥0) : WithTop ℝ≥0) →
          postEpochGain a (Z ω).2.1 (Z ω).2.2 ν (shiftedPath W τ hcont ω) ∈
            properControlSet a at hS
        rw [hZ_eq.1, hZ_eq.2.1, hZ_eq.2.2] at hS
        rw [epochGainVar_succ_eq_postEpochGain hcont hocc1]
        exact hS ((mem_epochOccurs_succ_iff_postExitTime hcont hocc0).mp hocc1)
      · exact Or.inr hocc1
    · have hocc0 : ω ∈ epochOccurs T a W ν := hωA.1
      have hZ_eq : (Z ω).1 = (τ ω).untopD 0 ∧ (Z ω).2.1 = epochGainVar a W ν ω ∧
          (Z ω).2.2 = epochStateInitPath a (fun s ↦ W s ω) ν := by
        simp [Z, τ, epochPreState_def, hocc0]
      change postExitTime a (Z ω).2.1 (Z ω).2.2 ν (shiftedPath W τ hcont ω) <
          ((T - (Z ω).1 : ℝ≥0) : WithTop ℝ≥0) →
        postEpochGain a (Z ω).2.1 (Z ω).2.2 ν (shiftedPath W τ hcont ω) ∈ properControlSet a
      rw [hZ_eq.1, hZ_eq.2.1, hZ_eq.2.2]
      intro hlt
      have hocc1 : ω ∈ epochOccurs T a W (ν + 1) :=
        (mem_epochOccurs_succ_iff_postExitTime hcont hocc0).mpr hlt
      rcases hor with ⟨_, hprop⟩ | hnot
      · rwa [← epochGainVar_succ_eq_postEpochGain hcont hocc1]
      · exact absurd hocc1 hnot
  rwa [← heq_set]

/-- Complementary upper bound: for any measurable `X ⊆ [0, a / 4]`, `1 ≤ ν`, and `0 < a`, the
joint probability on `A = epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' X` that epoch `ν` occurs
without landing in `properControlSet a` is at most
`3 * exp (-(1 / 128) * 2 ^ (2 * ν) * a) * P A`. -/
theorem measure_inter_occurs_not_proper_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) {a : ℝ} (ha : 0 < a) {ν : ℕ} (hν : 1 ≤ ν)
    {X : Set ℝ} (hX_meas : MeasurableSet X) (hX_sub : X ⊆ Icc 0 (a / 4)) :
    let A := epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' X
    P (A ∩ (epochOccurs T a W (ν + 1) \ epochGainEvent T a W ν (properControlSet a))) ≤
      ENNReal.ofReal (3 * Real.exp (-(1 / 128 : ℝ) * (2 : ℝ) ^ (2 * ν) * a)) * P A := by
  intro A
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let x : ℝ := 3 * Real.exp (-(1 / 128 : ℝ) * (2 : ℝ) ^ (2 * ν) * a)
  let B : Set Ω := epochGainEvent T a W ν (properControlSet a) ∪ (epochOccurs T a W (ν + 1))ᶜ
  rcases le_or_gt 1 x with hx1 | hx_lt
  · calc P (A ∩ (epochOccurs T a W (ν + 1) \ epochGainEvent T a W ν (properControlSet a)))
        ≤ P A := measure_mono inter_subset_left
      _ = 1 * P A := (one_mul _).symm
      _ ≤ ENNReal.ofReal x * P A := by
          gcongr; rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hx1
  · have hB_meas : MeasurableSet B :=
      (measurableSet_epochGainEvent hW.adapted hcont T a ν
        (measurableSet_properControlSet a)).union
        ((isStoppingTime_epochBoundedStop hW.adapted hcont T a (ν + 1)).measurableSpace_le _
          (measurableSet_epochOccurs_stopped hW.adapted hcont T a (ν + 1))).compl
    have hdiff_eq : A ∩ (epochOccurs T a W (ν + 1) \
        epochGainEvent T a W ν (properControlSet a)) = A \ B := by
      ext ω; simp only [B, mem_inter_iff, Set.mem_sdiff, mem_union, mem_compl_iff]; tauto
    rw [hdiff_eq]
    have hlo := measure_inter_proper_or_not_occurs_ge hW hcont T ha hν hX_meas hX_sub
    rw [ENNReal.ofReal_sub 1 (by positivity), ENNReal.ofReal_one] at hlo
    have hr_le : ENNReal.ofReal x ≤ 1 := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hx_lt.le
    have hadd_eq : (1 - ENNReal.ofReal x) * P A + ENNReal.ofReal x * P A = P A := by
      rw [← add_mul, tsub_add_cancel_of_le hr_le, one_mul]
    have hfin : (1 - ENNReal.ofReal x) * P A ≠ ⊤ :=
      ne_top_of_le_ne_top (measure_ne_top P A) (hlo.trans (measure_mono inter_subset_left))
    refine (ENNReal.add_le_add_iff_left hfin).mp ?_
    calc (1 - ENNReal.ofReal x) * P A + P (A \ B)
        ≤ P (A ∩ B) + P (A \ B) := add_le_add_left hlo _
      _ = P A := measure_inter_add_sdiff A hB_meas
      _ = (1 - ENNReal.ofReal x) * P A + ENNReal.ofReal x * P A := hadd_eq.symm

/-- Conditional-probability form of proper-control concentration: for measurable `X ⊆ [0, a / 4]`
with `P A ≠ 0`, the conditional probability of `epochGainEvent T a W ν (properControlSet a)` union
`(epochOccurs T a W (ν + 1))ᶜ` given `A` is at least `1 - 3 * exp (-(1 / 128) * 2 ^ (2 * ν) * a)`.
-/
theorem cond_proper_or_not_occurs_ge {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) {a : ℝ} (ha : 0 < a) {ν : ℕ} (hν : 1 ≤ ν)
    {X : Set ℝ} (hX_meas : MeasurableSet X) (hX_sub : X ⊆ Icc 0 (a / 4))
    (hPA : P (epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' X) ≠ 0) :
    let A := epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' X
    ENNReal.ofReal (1 - 3 * Real.exp (-(1 / 128 : ℝ) * (2 : ℝ) ^ (2 * ν) * a)) ≤
      P[epochGainEvent T a W ν (properControlSet a) ∪ (epochOccurs T a W (ν + 1))ᶜ | A] := by
  intro A
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hA_amb : MeasurableSet A :=
    measurableSet_epochOccurs_inter_gain hW.adapted hcont T a ν hX_meas
  have hlo := measure_inter_proper_or_not_occurs_ge hW hcont T ha hν hX_meas hX_sub
  rw [cond_apply hA_amb]
  let c := ENNReal.ofReal (1 - 3 * Real.exp (-(1 / 128 : ℝ) * (2 : ℝ) ^ (2 * ν) * a))
  calc c = c * ((P A)⁻¹ * P A) := by rw [ENNReal.inv_mul_cancel hPA (measure_ne_top P A), mul_one]
    _ = (P A)⁻¹ * (c * P A) := by ring
    _ ≤ (P A)⁻¹ *
          P (A ∩ (epochGainEvent T a W ν (properControlSet a) ∪
            (epochOccurs T a W (ν + 1))ᶜ)) := by gcongr

end ProperControlConcentration

/-! ### 3. Under-Control and Proper-Control Expected Cost Bounds -/

section UnderAndProperBounds

/-- Exponential decay of the under-control adaptive-gain probability for `0 < a` and `1 ≤ ν`:
`P (epochGainEvent T a W ν (underControlSet a)) ≤ 3 * exp (-(1 / 128) * 2 ^ (2 * ν) * a)`. -/
theorem prob_underControl_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) {a : ℝ} (ha : 0 < a) {ν : ℕ} (hν : 1 ≤ ν) :
    P (epochGainEvent T a W ν (underControlSet a)) ≤
      ENNReal.ofReal (3 * Real.exp (-(1 / 128 : ℝ) * (2 : ℝ) ^ (2 * ν) * a)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let A := epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' Icc 0 (a / 4)
  have hsub : epochGainEvent T a W ν (underControlSet a) ⊆
      A ∩ (epochOccurs T a W (ν + 1) \ epochGainEvent T a W ν (properControlSet a)) := by
    intro ω hω
    obtain ⟨hocc1, _, hg_lt⟩ := mem_epochGainEvent_iff.mp hω
    have hocc0 : ω ∈ epochOccurs T a W ν :=
      epochOccurs_subset_of_le T a W (Nat.le_succ ν) hocc1
    have hstep := epochGainVar_succ_ge_C1_mul hcont hν hocc1
    have hprev_le : epochGainVar a W ν ω ≤ a / 4 := by
      rw [C1_def, ellSharp_def] at hstep; linarith
    refine ⟨⟨hocc0, epochGainVar_nonneg a hcont ν ω, hprev_le⟩, hocc1, fun hp ↦ ?_⟩
    exact not_lt_of_ge (mem_epochGainEvent_iff.mp hp).2.1 hg_lt
  calc P (epochGainEvent T a W ν (underControlSet a))
      ≤ P (A ∩ (epochOccurs T a W (ν + 1) \ epochGainEvent T a W ν (properControlSet a))) :=
          measure_mono hsub
    _ ≤ ENNReal.ofReal (3 * Real.exp (-(1 / 128 : ℝ) * (2 : ℝ) ^ (2 * ν) * a)) * P A :=
          measure_inter_occurs_not_proper_le hW hcont T ha hν measurableSet_Icc Subset.rfl
    _ ≤ ENNReal.ofReal (3 * Real.exp (-(1 / 128 : ℝ) * (2 : ℝ) ^ (2 * ν) * a)) * 1 := by
          gcongr; exact prob_le_one
    _ = ENNReal.ofReal (3 * Real.exp (-(1 / 128 : ℝ) * (2 : ℝ) ^ (2 * ν) * a)) := mul_one _

/-- Under-control expected epoch cost bound: there exists `C > 0` depending only on `T` such that
for every continuous filtered Brownian space, `1 ≤ a`, and `1 ≤ ν`, the expected cost contribution
from `epochGainEvent T a W ν (underControlSet a)` is at most `C / 2 ^ (2 * ν)`. -/
theorem lemmaSnuPos_under (T : ℝ≥0) :
    ∃ C > 0, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
      IsFilteredPreBrownianReal ℱ W P → (∀ ω, Continuous (W · ω)) →
      ∀ {a : ℝ}, 1 ≤ a → ∀ {ν : ℕ}, 1 ≤ ν →
        (∫⁻ ω, epochCostENN T a W (ν + 1) ω
            ∂(P[|epochGainEvent T a W ν (underControlSet a)])) *
          P (epochGainEvent T a W ν (underControlSet a)) ≤
          ENNReal.ofReal (C / (2 : ℝ) ^ (2 * ν)) := by
  refine ⟨120 * 128 ^ 2 * (1 + (T : ℝ)), by positivity, ?_⟩
  intro Ω mΩ ℱ W P hW hcont a ha ν hν
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have ha_pos : 0 < a := by linarith
  let Eu := epochGainEvent T a W ν (underControlSet a)
  rw [lintegral_cond_mul_eq_setLIntegral]
  have hEu_inter : Eu ∩ epochOccurs T a W (ν + 1) = Eu :=
    inter_eq_left.mpr (epochGainEvent_subset_occurs T a W ν (underControlSet a))
  have hEu_meas : MeasurableSet (Eu ∩ epochOccurs T a W (ν + 1)) := by
    rw [hEu_inter]
    exact measurableSet_epochGainEvent hW.adapted hcont T a ν (measurableSet_underControlSet a)
  have hcost := setLIntegral_epochCostENN_le_of_gain_le_mul P hW.adapted hcont T a (ν + 1)
    ha_pos.le hEu_meas fun ω hω ↦ (mem_epochGainEvent_iff.mp hω.1).2.2.le
  have hprob := prob_underControl_le hW hcont T ha_pos hν
  let p : ℝ := (2 : ℝ) ^ (2 * ν)
  have hp_pos : 0 < p := by positivity
  have hexp_le : Real.exp (-(1 / 128 : ℝ) * p * a) ≤ 2 * 128 ^ 2 / (p ^ 2 * a ^ 2) := by
    have h := exp_neg_mul_le_div_sq (c := (1 / 128 : ℝ) * p) (x := a) (by positivity) ha_pos
    rw [show -((1 / 128 : ℝ) * p) * a = -(1 / 128 : ℝ) * p * a by ring] at h
    exact h.trans_eq (by field_simp [hp_pos.ne', ha_pos.ne'])
  have hpow_succ : (2 : ℝ) ^ (2 * (ν + 1)) = 4 * p := by
    dsimp only [p]; rw [Nat.mul_add, pow_add]; norm_num; ring
  have hc1 : (T : ℝ) * (1 + 4 * a ^ 2) * (2 : ℝ) ^ (2 * (ν + 1)) ≤
      (1 + (T : ℝ)) * (5 * a ^ 2) * (4 * p) := by
    rw [hpow_succ]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (by linarith) (by nlinarith) (by positivity) (by positivity)) (by positivity)
  have hc2 : 3 * Real.exp (-(1 / 128 : ℝ) * p * a) ≤ 3 * (2 * 128 ^ 2 / (p ^ 2 * a ^ 2)) :=
    mul_le_mul_of_nonneg_left hexp_le (by norm_num)
  calc ∫⁻ ω in Eu, epochCostENN T a W (ν + 1) ω ∂P
      ≤ ENNReal.ofReal ((T : ℝ) * (1 + 4 * a ^ 2) * (2 : ℝ) ^ (2 * (ν + 1))) *
          ENNReal.ofReal (3 * Real.exp (-(1 / 128 : ℝ) * p * a)) :=
          hcost.trans (mul_le_mul_of_nonneg_left hprob bot_le)
    _ ≤ ENNReal.ofReal ((1 + (T : ℝ)) * (5 * a ^ 2) * (4 * p)) *
          ENNReal.ofReal (3 * (2 * 128 ^ 2 / (p ^ 2 * a ^ 2))) :=
          mul_le_mul (ENNReal.ofReal_le_ofReal hc1) (ENNReal.ofReal_le_ofReal hc2) bot_le bot_le
    _ = ENNReal.ofReal ((120 * 128 ^ 2 * (1 + (T : ℝ))) / p) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [hp_pos.ne', ha_pos.ne']; ring

/-- Proper-control expected epoch cost bound: there exists `C > 0` depending only on `T` such that
for every continuous filtered Brownian space, `1 ≤ a`, and `1 ≤ ν`, the expected cost contribution
from `epochGainEvent T a W ν (properControlSet a)` is at most `C * a / 2 ^ (2 * ν)`. -/
theorem lemmaSnuPos_proper (T : ℝ≥0) :
    ∃ C > 0, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
      IsFilteredPreBrownianReal ℱ W P → (∀ ω, Continuous (W · ω)) →
      ∀ {a : ℝ}, 1 ≤ a → ∀ {ν : ℕ}, 1 ≤ ν →
        (∫⁻ ω, epochCostENN T a W (ν + 1) ω
            ∂(P[|epochGainEvent T a W ν (properControlSet a)])) *
          P (epochGainEvent T a W ν (properControlSet a)) ≤
          ENNReal.ofReal (C * a / (2 : ℝ) ^ (2 * ν)) := by
  let K₁ : ℝ := 4 * (1 + (2 : ℝ) ^ (2 * ellSharp)) * (1 + (T : ℝ))
  have hK₁_pos : 0 < K₁ := by positivity
  refine ⟨6 * 512 ^ 2 * K₁, by positivity, ?_⟩
  intro Ω mΩ ℱ W P hW hcont a ha ν hν
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have ha_pos : 0 < a := by linarith
  let Ep := epochGainEvent T a W ν (properControlSet a)
  rw [lintegral_cond_mul_eq_setLIntegral]
  have hEp_inter : Ep ∩ epochOccurs T a W (ν + 1) = Ep :=
    inter_eq_left.mpr (epochGainEvent_subset_occurs T a W ν (properControlSet a))
  let hτ := isStoppingTime_epochBoundedStop hW.adapted hcont T a (ν + 1)
  have hEp_meas : MeasurableSet[hτ.measurableSpace] (Ep ∩ epochOccurs T a W (ν + 1)) := by
    rw [hEp_inter]
    exact measurableSet_epochGainEvent_stopped hW.adapted hcont T a ν
      (measurableSet_properControlSet a)
  have hgen := setLIntegral_epochCostENN_le_mul hW hcont T a (ν + 1)
    (M := (2 : ℝ) ^ ellSharp * a) (m := a) (by positivity) ha_pos hEp_meas
    (fun ω hω ↦ by have h := (mem_epochGainEvent_iff.mp hω.1).2.1; linarith)
    (fun ω hω ↦ (mem_epochGainEvent_iff.mp hω.1).2.2.le)
  have hcoef : 2 * (1 + (T : ℝ)) * (1 + ((2 : ℝ) ^ ellSharp * a) ^ 2) *
        (1 + epochLevel (((ν + 1 : ℕ) : ℤ) - 1) ^ 2) / a ≤
      K₁ * a * (2 : ℝ) ^ (2 * ν) := by
    have hM2 : 1 + ((2 : ℝ) ^ ellSharp * a) ^ 2 ≤ (1 + (2 : ℝ) ^ (2 * ellSharp)) * a ^ 2 := by
      have hpow : ((2 : ℝ) ^ ellSharp * a) ^ 2 = (2 : ℝ) ^ (2 * ellSharp) * a ^ 2 := by
        rw [mul_pow, ← pow_mul, mul_comm ellSharp 2]
      rw [hpow]; nlinarith
    rw [div_le_iff₀ ha_pos]
    calc 2 * (1 + (T : ℝ)) * (1 + ((2 : ℝ) ^ ellSharp * a) ^ 2) *
          (1 + epochLevel (((ν + 1 : ℕ) : ℤ) - 1) ^ 2)
        ≤ 2 * (1 + (T : ℝ)) * ((1 + (2 : ℝ) ^ (2 * ellSharp)) * a ^ 2) *
            (2 * (2 : ℝ) ^ (2 * ν)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hM2 (by positivity))
            (one_add_epochLevel_succ_sq_le ν) (by positivity) (by positivity)
      _ = K₁ * a * (2 : ℝ) ^ (2 * ν) * a := by dsimp only [K₁]; ring
  have hcost : ∫⁻ ω in Ep, epochCostENN T a W (ν + 1) ω ∂P ≤
      ENNReal.ofReal (K₁ * a * (2 : ℝ) ^ (2 * ν)) * P Ep :=
    hgen.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hcoef) bot_le)
  rcases eq_or_lt_of_le hν with rfl | hν2
  · calc ∫⁻ ω in Ep, epochCostENN T a W 2 ω ∂P
        ≤ ENNReal.ofReal (K₁ * a * (2 : ℝ) ^ (2 * 1)) * 1 :=
            hcost.trans (mul_le_mul_of_nonneg_left prob_le_one bot_le)
      _ ≤ ENNReal.ofReal ((6 * 512 ^ 2 * K₁) * a / (2 : ℝ) ^ (2 * 1)) := by
            rw [mul_one]; refine ENNReal.ofReal_le_ofReal ?_
            have h16 : (16 : ℝ) ≤ 6 * 512 ^ 2 := by norm_num
            rw [show K₁ * a * (2 : ℝ) ^ (2 * 1) = 16 * K₁ * a / (2 : ℝ) ^ (2 * 1) by ring]
            exact div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h16 hK₁_pos.le) ha_pos.le)
              (by positivity)
  · obtain ⟨μ, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hν2)
    have hsub_u : Ep ⊆ epochGainEvent T a W (μ + 1) (underControlSet a) := by
      intro ω hω
      obtain ⟨hocc2, _, hg_lt⟩ := mem_epochGainEvent_iff.mp hω
      have hstep := epochGainVar_succ_ge_C1_mul hcont (by omega : 1 ≤ μ + 2) hocc2
      rw [C1_def] at hstep
      exact mem_epochGainEvent_iff.mpr
        ⟨epochOccurs_subset_of_le T a W (Nat.le_succ (μ + 2)) hocc2,
          epochGainVar_nonneg a hcont (μ + 2) ω,
          lt_of_mul_lt_mul_left (hstep.trans_lt hg_lt) (by positivity)⟩
    have hprob := (measure_mono hsub_u).trans
      (prob_underControl_le hW hcont T ha_pos (Nat.le_add_left 1 μ))
    let p : ℝ := (2 : ℝ) ^ (2 * (μ + 2))
    have hp_pos : 0 < p := by positivity
    have hpow_rel : (2 : ℝ) ^ (2 * (μ + 1)) = (1 / 4 : ℝ) * p := by
      dsimp only [p]; rw [show 2 * (μ + 2) = 2 * (μ + 1) + 2 by omega, pow_add]; norm_num; ring
    have hexp_le : Real.exp (-(1 / 128 : ℝ) * (2 : ℝ) ^ (2 * (μ + 1)) * a) ≤
        2 * 512 ^ 2 / (p ^ 2 * a ^ 2) := by
      have harg : -(1 / 128 : ℝ) * ((1 / 4 : ℝ) * p) * a = -((1 / 512 : ℝ) * p) * a := by ring
      rw [hpow_rel, harg]
      exact (exp_neg_mul_le_div_sq (by positivity) ha_pos).trans_eq
        (by field_simp [hp_pos.ne', ha_pos.ne'])
    calc ∫⁻ ω in Ep, epochCostENN T a W (μ + 3) ω ∂P
        ≤ ENNReal.ofReal (K₁ * a * p) *
            ENNReal.ofReal (3 * Real.exp (-(1 / 128 : ℝ) * (2 : ℝ) ^ (2 * (μ + 1)) * a)) :=
            hcost.trans (mul_le_mul_of_nonneg_left hprob bot_le)
      _ ≤ ENNReal.ofReal (K₁ * a * p) * ENNReal.ofReal (3 * (2 * 512 ^ 2 / (p ^ 2 * a ^ 2))) :=
            mul_le_mul_of_nonneg_left
              (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hexp_le (by norm_num))) bot_le
      _ = ENNReal.ofReal ((6 * 512 ^ 2 * K₁) / (a * p)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp [hp_pos.ne', ha_pos.ne']; norm_num
      _ ≤ ENNReal.ofReal ((6 * 512 ^ 2 * K₁) * a / p) := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [div_le_div_iff₀ (mul_pos ha_pos hp_pos) hp_pos]
            have ha2 : 1 ≤ a ^ 2 := by nlinarith
            calc (6 * 512 ^ 2 * K₁) * p
                = (6 * 512 ^ 2 * K₁ * p) * 1 := (mul_one _).symm
              _ ≤ (6 * 512 ^ 2 * K₁ * p) * a ^ 2 :=
                  mul_le_mul_of_nonneg_left ha2 (by positivity)
              _ = (6 * 512 ^ 2 * K₁) * a * (a * p) := by ring

end UnderAndProperBounds

/-! ### 4. Over-Control Dyadic Decomposition and Expected Cost Bound -/

section OverControlBounds

private lemma overControlSet_eq_iUnion_bins {a : ℝ} (ha : 0 < a) :
    overControlSet a = ⋃ j : ℕ, overControlBin a (j + ellSharp) := by
  ext x
  simp only [mem_overControlSet_iff, mem_iUnion, mem_overControlBin_iff]
  refine ⟨fun hx ↦ ?_, fun ⟨j, hlo, _⟩ ↦ ?_⟩
  · obtain ⟨ℓ, hℓ, hlo, hhi⟩ := exists_dyadic_ge ha hx
    exact ⟨ℓ - ellSharp, by rw [Nat.sub_add_cancel hℓ]; exact ⟨hlo, hhi⟩⟩
  · exact (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _)) ha.le).trans hlo

private lemma pairwise_disjoint_overControlBin_shift {a : ℝ} (ha : 0 < a) :
    Pairwise fun i j : ℕ ↦
      Disjoint (overControlBin a (i + ellSharp)) (overControlBin a (j + ellSharp)) :=
  fun _ _ hij ↦ pairwise_disjoint_dyadic_Ico ha (by omega)

private lemma pairwise_disjoint_relOver_shift {Ω : Type*} (T : ℝ≥0) (a : ℝ) (W : ℝ≥0 → Ω → ℝ)
    (ν : ℕ) {Y : Set ℝ} (hY_pos : ∀ y ∈ Y, 0 < y) :
    Pairwise fun i j : ℕ ↦
      Disjoint (epochRelOverEvent T a W ν (i + ellSharp) Y)
        (epochRelOverEvent T a W ν (j + ellSharp) Y) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro ω hωi hωj
  obtain ⟨_, hy, hi1, hi2⟩ := mem_epochRelOverEvent_iff.mp hωi
  obtain ⟨_, _, hj1, hj2⟩ := mem_epochRelOverEvent_iff.mp hωj
  exact Set.disjoint_left.mp (pairwise_disjoint_dyadic_Ico (hY_pos _ hy) (by omega))
    ⟨hi1, hi2⟩ ⟨hj1, hj2⟩

/-- Exact dyadic over-control expected cost decomposition for `1 ≤ ν` and `0 < a` across
relative-over-control bins over `overControlBin a (i + ellSharp)`, relative-over-control bins over
`properControlSet a`, and absolute over-control bins over `underControlSet a`. -/
theorem overControl_cost_decomp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) {a : ℝ} (ha : 0 < a) {ν : ℕ} (hν : 1 ≤ ν) :
    (∫⁻ ω, epochCostENN T a W (ν + 1) ω ∂(P[|epochGainEvent T a W ν (overControlSet a)])) *
        P (epochGainEvent T a W ν (overControlSet a)) =
      (∑' i : ℕ, ∑' j : ℕ,
        (∫⁻ ω, epochCostENN T a W (ν + 1) ω
            ∂(P[|epochRelOverEvent T a W ν (j + ellSharp) (overControlBin a (i + ellSharp))])) *
          P (epochRelOverEvent T a W ν (j + ellSharp) (overControlBin a (i + ellSharp)))) +
      (∑' j : ℕ,
        (∫⁻ ω, epochCostENN T a W (ν + 1) ω
            ∂(P[|epochRelOverEvent T a W ν (j + ellSharp) (properControlSet a)])) *
          P (epochRelOverEvent T a W ν (j + ellSharp) (properControlSet a))) +
      (∑' j : ℕ,
        (∫⁻ ω, epochCostENN T a W (ν + 1) ω
            ∂(P[|epochGainEvent T a W ν (overControlBin a (j + ellSharp)) ∩
                epochGainVar a W ν ⁻¹' underControlSet a])) *
          P (epochGainEvent T a W ν (overControlBin a (j + ellSharp)) ∩
              epochGainVar a W ν ⁻¹' underControlSet a)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  simp_rw [lintegral_cond_mul_eq_setLIntegral]
  let f := epochCostENN T a W (ν + 1)
  let Eo := epochGainEvent T a W ν (overControlSet a)
  let Eo_o := Eo ∩ epochGainVar a W ν ⁻¹' overControlSet a
  let Eo_p := Eo ∩ epochGainVar a W ν ⁻¹' properControlSet a
  let Eo_u := Eo ∩ epochGainVar a W ν ⁻¹' underControlSet a
  have hEo_p_meas : MeasurableSet Eo_p := by
    dsimp only [Eo_p, Eo]; rw [epochGainEvent_def]
    exact measurableSet_epochOccurs_inter_gain_inter_prev hW.adapted hcont T a ν
      (measurableSet_overControlSet a) (measurableSet_properControlSet a)
  have hEo_u_meas : MeasurableSet Eo_u := by
    dsimp only [Eo_u, Eo]; rw [epochGainEvent_def]
    exact measurableSet_epochOccurs_inter_gain_inter_prev hW.adapted hcont T a ν
      (measurableSet_overControlSet a) (measurableSet_underControlSet a)
  have hd_op : Disjoint Eo_o Eo_p :=
    ((disjoint_over_proper a).preimage _).mono inter_subset_right inter_subset_right
  have hd_ou : Disjoint Eo_o Eo_u :=
    ((disjoint_over_under ha).preimage _).mono inter_subset_right inter_subset_right
  have hd_pu : Disjoint Eo_p Eo_u :=
    ((disjoint_proper_under a).preimage _).mono inter_subset_right inter_subset_right
  have hEo_eq : Eo = (Eo_o ∪ Eo_p) ∪ Eo_u := by
    ext ω
    simp only [Eo_o, Eo_p, Eo_u, mem_union, mem_inter_iff, mem_preimage]
    refine ⟨fun hω ↦ ?_, fun h ↦ ?_⟩
    · rcases mem_controlRegimes_of_nonneg (a := a) (epochGainVar_nonneg a hcont ν ω) with
        ho | hp | hu
      · exact Or.inl (Or.inl ⟨hω, ho⟩)
      · exact Or.inl (Or.inr ⟨hω, hp⟩)
      · exact Or.inr ⟨hω, hu⟩
    · rcases h with (ho | hp) | hu
      · exact ho.1
      · exact hp.1
      · exact hu.1
  have hsplit3 : ∫⁻ ω in Eo, f ω ∂P =
      (∫⁻ ω in Eo_o, f ω ∂P) + (∫⁻ ω in Eo_p, f ω ∂P) + (∫⁻ ω in Eo_u, f ω ∂P) := by
    rw [hEo_eq, Measure.restrict_union (hd_ou.union_left hd_pu) hEo_u_meas, lintegral_add_measure,
      Measure.restrict_union hd_op hEo_p_meas, lintegral_add_measure]
  have hsum_u : ∫⁻ ω in Eo_u, f ω ∂P =
      ∑' j : ℕ, ∫⁻ ω in epochGainEvent T a W ν (overControlBin a (j + ellSharp)) ∩
        epochGainVar a W ν ⁻¹' underControlSet a, f ω ∂P := by
    have heq_u : Eo_u = ⋃ j : ℕ, (epochGainEvent T a W ν (overControlBin a (j + ellSharp)) ∩
        epochGainVar a W ν ⁻¹' underControlSet a) := by
      ext ω
      simp only [Eo_u, Eo, epochGainEvent_def, overControlSet_eq_iUnion_bins ha, preimage_iUnion,
        mem_inter_iff, mem_iUnion]
      tauto
    have hd_u : Pairwise fun j₁ j₂ : ℕ ↦
        Disjoint (epochGainEvent T a W ν (overControlBin a (j₁ + ellSharp)) ∩
            epochGainVar a W ν ⁻¹' underControlSet a)
          (epochGainEvent T a W ν (overControlBin a (j₂ + ellSharp)) ∩
            epochGainVar a W ν ⁻¹' underControlSet a) := by
      intro j₁ j₂ hj
      rw [epochGainEvent_def, epochGainEvent_def]
      exact ((pairwise_disjoint_overControlBin_shift ha hj).preimage _).mono
        (inter_subset_left.trans inter_subset_right) (inter_subset_left.trans inter_subset_right)
    have hm_u (j : ℕ) : MeasurableSet
        (epochGainEvent T a W ν (overControlBin a (j + ellSharp)) ∩
          epochGainVar a W ν ⁻¹' underControlSet a) := by
      rw [epochGainEvent_def]
      exact measurableSet_epochOccurs_inter_gain_inter_prev hW.adapted hcont T a ν
        (measurableSet_overControlBin a (j + ellSharp)) (measurableSet_underControlSet a)
    rw [heq_u, Measure.restrict_iUnion hd_u hm_u, lintegral_sum_measure]
  have hsum_p : ∫⁻ ω in Eo_p, f ω ∂P =
      ∑' j : ℕ, ∫⁻ ω in epochRelOverEvent T a W ν (j + ellSharp) (properControlSet a),
        f ω ∂P := by
    have heq_p : Eo_p =
        ⋃ j : ℕ, epochRelOverEvent T a W ν (j + ellSharp) (properControlSet a) := by
      ext ω
      simp only [Eo_p, Eo, mem_inter_iff, mem_epochGainEvent_iff, mem_preimage, mem_iUnion,
        mem_epochRelOverEvent_iff]
      refine ⟨fun ⟨⟨hocc, _⟩, hg_p⟩ ↦ ?_, fun ⟨j, hocc, hg_p, hlo, _⟩ ↦ ?_⟩
      · have hstep := epochGainVar_succ_ge_C1_mul hcont hν hocc
        rw [C1_def] at hstep
        obtain ⟨ℓ, hℓ, hlo, hhi⟩ := exists_dyadic_ge (ha.trans_le hg_p.1) hstep
        exact ⟨ℓ - ellSharp, hocc, hg_p, by rw [Nat.sub_add_cancel hℓ]; exact ⟨hlo, hhi⟩⟩
      · exact ⟨⟨hocc, (mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _)) hg_p.1
          ha.le (by positivity)).trans hlo⟩, hg_p⟩
    have hd_p := pairwise_disjoint_relOver_shift T a W ν (Y := properControlSet a)
      fun _ hy ↦ ha.trans_le hy.1
    have hm_p (j : ℕ) :
        MeasurableSet (epochRelOverEvent T a W ν (j + ellSharp) (properControlSet a)) :=
      measurableSet_epochRelOverEvent hW.adapted hcont T a ν (j + ellSharp)
        (measurableSet_properControlSet a)
    rw [heq_p, Measure.restrict_iUnion hd_p hm_p, lintegral_sum_measure]
  have hsum_o : ∫⁻ ω in Eo_o, f ω ∂P =
      ∑' i : ℕ, ∑' j : ℕ, ∫⁻ ω in epochRelOverEvent T a W ν (j + ellSharp)
        (overControlBin a (i + ellSharp)), f ω ∂P := by
    have heq_o1 : Eo_o =
        ⋃ i : ℕ, (Eo ∩ epochGainVar a W ν ⁻¹' overControlBin a (i + ellSharp)) := by
      ext ω
      simp only [Eo_o, overControlSet_eq_iUnion_bins ha, preimage_iUnion, mem_inter_iff,
        mem_iUnion]
      tauto
    have hd_o1 : Pairwise fun i₁ i₂ : ℕ ↦
        Disjoint (Eo ∩ epochGainVar a W ν ⁻¹' overControlBin a (i₁ + ellSharp))
          (Eo ∩ epochGainVar a W ν ⁻¹' overControlBin a (i₂ + ellSharp)) := fun i₁ i₂ hi ↦
      ((pairwise_disjoint_overControlBin_shift ha hi).preimage _).mono
        inter_subset_right inter_subset_right
    have hm_o1 (i : ℕ) :
        MeasurableSet (Eo ∩ epochGainVar a W ν ⁻¹' overControlBin a (i + ellSharp)) := by
      dsimp only [Eo]; rw [epochGainEvent_def]
      exact measurableSet_epochOccurs_inter_gain_inter_prev hW.adapted hcont T a ν
        (measurableSet_overControlSet a) (measurableSet_overControlBin a (i + ellSharp))
    rw [heq_o1, Measure.restrict_iUnion hd_o1 hm_o1, lintegral_sum_measure]
    refine tsum_congr fun i ↦ ?_
    have hbin_pos : ∀ y ∈ overControlBin a (i + ellSharp), 0 < y := fun _ hy ↦
      lt_of_lt_of_le (by positivity) hy.1
    have heq_o2 : Eo ∩ epochGainVar a W ν ⁻¹' overControlBin a (i + ellSharp) =
        ⋃ j : ℕ, epochRelOverEvent T a W ν (j + ellSharp) (overControlBin a (i + ellSharp)) := by
      ext ω
      simp only [Eo, mem_inter_iff, mem_epochGainEvent_iff, mem_preimage, mem_iUnion,
        mem_epochRelOverEvent_iff]
      refine ⟨fun ⟨⟨hocc, _⟩, hg_b⟩ ↦ ?_, fun ⟨j, hocc, hg_b, hlo, _⟩ ↦ ?_⟩
      · have hstep := epochGainVar_succ_ge_C1_mul hcont hν hocc
        rw [C1_def] at hstep
        obtain ⟨ℓ, hℓ, hlo, hhi⟩ := exists_dyadic_ge (hbin_pos _ hg_b) hstep
        exact ⟨ℓ - ellSharp, hocc, hg_b, by rw [Nat.sub_add_cancel hℓ]; exact ⟨hlo, hhi⟩⟩
      · have ha_le : a ≤ epochGainVar a W ν ω :=
          (le_mul_of_one_le_left ha.le (one_le_pow₀ (by norm_num))).trans hg_b.1
        exact ⟨⟨hocc, (mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.le_add_left _ _)) ha_le
          ha.le (by positivity)).trans hlo⟩, hg_b⟩
    have hd_o2 := pairwise_disjoint_relOver_shift T a W ν hbin_pos
    have hm_o2 (j : ℕ) : MeasurableSet
        (epochRelOverEvent T a W ν (j + ellSharp) (overControlBin a (i + ellSharp))) :=
      measurableSet_epochRelOverEvent hW.adapted hcont T a ν (j + ellSharp)
        (measurableSet_overControlBin a (i + ellSharp))
    rw [heq_o2, Measure.restrict_iUnion hd_o2 hm_o2, lintegral_sum_measure]
  rw [hsplit3, hsum_o, hsum_p, hsum_u]

/-- Initial-epoch (`ν = 1`) over-control cost decomposition: since `epochGainVar a W 1 = 0` lies
in `underControlSet a` when `0 < a`, the relative-over-control sums vanish and only the
`underControlSet a` sum remains. -/
theorem overControl_cost_decomp_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    (∫⁻ ω, epochCostENN T a W 2 ω ∂(P[|epochGainEvent T a W 1 (overControlSet a)])) *
        P (epochGainEvent T a W 1 (overControlSet a)) =
      ∑' j : ℕ,
        (∫⁻ ω, epochCostENN T a W 2 ω
            ∂(P[|epochGainEvent T a W 1 (overControlBin a (j + ellSharp)) ∩
                epochGainVar a W 1 ⁻¹' underControlSet a])) *
          P (epochGainEvent T a W 1 (overControlBin a (j + ellSharp)) ∩
              epochGainVar a W 1 ⁻¹' underControlSet a) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [overControl_cost_decomp hW hcont T ha le_rfl]
  have hemp1 (i j : ℕ) :
      epochRelOverEvent T a W 1 (j + ellSharp) (overControlBin a (i + ellSharp)) = ∅ := by
    ext ω
    simp only [mem_epochRelOverEvent_iff, epochGainVar_def, epochGainPath_one,
      mem_overControlBin_iff, mem_empty_iff_false, iff_false, not_and]
    exact fun _ h0 ↦ absurd h0.1 (not_le_of_gt (by positivity))
  have hemp2 (j : ℕ) :
      epochRelOverEvent T a W 1 (j + ellSharp) (properControlSet a) = ∅ := by
    ext ω
    simp only [mem_epochRelOverEvent_iff, epochGainVar_def, epochGainPath_one,
      mem_properControlSet_iff, mem_empty_iff_false, iff_false, not_and]
    exact fun _ h0 ↦ absurd h0.1 (not_le_of_gt ha)
  simp [hemp1, hemp2]

private lemma setLIntegral_epochCostENN_succ_le_of_one_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) (a : ℝ) (ν : ℕ) {M m : ℝ} (hM1 : 1 ≤ M) (hm : 0 < m) {A : Set Ω}
    (hA_sub : A ⊆ epochOccurs T a W (ν + 1))
    (hA_meas : @MeasurableSet Ω
      (isStoppingTime_epochBoundedStop hW.adapted hcont T a (ν + 1)).measurableSpace A)
    (hA_lb : ∀ ω ∈ A, (a + m) / 2 ≤ epochGainVar a W (ν + 1) ω)
    (hA_ub : ∀ ω ∈ A, epochGainVar a W (ν + 1) ω ≤ M) :
    ∫⁻ ω in A, epochCostENN T a W (ν + 1) ω ∂P ≤
      ENNReal.ofReal (8 * (1 + (T : ℝ)) * M ^ 2 * (2 : ℝ) ^ (2 * ν) / m) * P A := by
  let hτ := isStoppingTime_epochBoundedStop hW.adapted hcont T a (ν + 1)
  have hA_meas' : MeasurableSet[hτ.measurableSpace] (A ∩ epochOccurs T a W (ν + 1)) := by
    rwa [inter_eq_left.mpr hA_sub]
  have hgen := setLIntegral_epochCostENN_le_mul hW hcont T a (ν + 1) (zero_le_one.trans hM1) hm
    hA_meas' (fun ω hω ↦ hA_lb ω hω.1) (fun ω hω ↦ hA_ub ω hω.1)
  refine hgen.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le)
  refine div_le_div_of_nonneg_right ?_ hm.le
  calc 2 * (1 + (T : ℝ)) * (1 + M ^ 2) * (1 + epochLevel (((ν + 1 : ℕ) : ℤ) - 1) ^ 2)
      ≤ 2 * (1 + (T : ℝ)) * (2 * M ^ 2) * (2 * (2 : ℝ) ^ (2 * ν)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
          (one_add_epochLevel_succ_sq_le ν) (by positivity) (by positivity)
    _ = 8 * (1 + (T : ℝ)) * M ^ 2 * (2 : ℝ) ^ (2 * ν) := by ring

private lemma setLIntegral_epochRelOverEvent_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) {a : ℝ} (ha : 1 ≤ a) (ν : ℕ) {ℓ : ℕ} (hℓ : ellSharp ≤ ℓ)
    {Y : Set ℝ} (hY_meas : MeasurableSet Y) {mY MY : ℝ}
    (hmY : a ≤ mY) (hMY_ge : mY ≤ MY) (hY_bounds : ∀ y ∈ Y, mY ≤ y ∧ y ≤ MY) :
    ∫⁻ ω in epochRelOverEvent T a W ν ℓ Y, epochCostENN T a W (ν + 1) ω ∂P ≤
      ENNReal.ofReal (64 * (1 + (T : ℝ)) * (MY / mY) ^ 2 * ((2 : ℝ) ^ ℓ * mY) *
        (2 : ℝ) ^ (2 * ν)) * P (epochRelOverEvent T a W ν ℓ Y) := by
  have hmY_pos : 0 < mY := lt_of_lt_of_le zero_lt_one (ha.trans hmY)
  have hpow_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
    have : 1 ≤ ℓ := by rw [ellSharp_def] at hℓ; omega
    exact le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) this)
  let m : ℝ := (2 : ℝ) ^ ℓ * mY - a
  let M : ℝ := 2 * (2 : ℝ) ^ ℓ * MY
  have hm_lo : (1 / 2 : ℝ) * ((2 : ℝ) ^ ℓ * mY) ≤ m := by dsimp only [m]; nlinarith
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm_lo
  have hM1 : 1 ≤ M := by
    dsimp only [M]; have h1 : 1 ≤ MY := (ha.trans hmY).trans hMY_ge; nlinarith
  have hcost := setLIntegral_epochCostENN_succ_le_of_one_le hW hcont T a ν hM1 hm_pos
    (epochRelOverEvent_subset_occurs T a W ν ℓ Y)
    (measurableSet_epochRelOverEvent_stopped hW.adapted hcont T a ν ℓ hY_meas)
    (fun ω hω ↦ by
      obtain ⟨_, hy, hlo, _⟩ := mem_epochRelOverEvent_iff.mp hω
      have h1 : (2 : ℝ) ^ ℓ * mY ≤ epochGainVar a W (ν + 1) ω :=
        (mul_le_mul_of_nonneg_left (hY_bounds _ hy).1 (by positivity)).trans hlo
      have h2 : (a + m) / 2 ≤ (2 : ℝ) ^ ℓ * mY := by dsimp only [m]; linarith
      exact h2.trans h1)
    (fun ω hω ↦ by
      obtain ⟨_, hy, _, hhi⟩ := mem_epochRelOverEvent_iff.mp hω
      calc epochGainVar a W (ν + 1) ω
          ≤ (2 : ℝ) ^ (ℓ + 1) * epochGainVar a W ν ω := hhi.le
        _ ≤ (2 : ℝ) ^ (ℓ + 1) * MY :=
            mul_le_mul_of_nonneg_left (hY_bounds _ hy).2 (by positivity)
        _ = M := by dsimp only [M]; rw [pow_succ'])
  refine hcost.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le)
  rw [div_le_iff₀ hm_pos]
  have hM2 : M ^ 2 = 4 * (MY / mY) ^ 2 * ((2 : ℝ) ^ ℓ * mY) ^ 2 := by
    dsimp only [M]; field_simp [hmY_pos.ne']; ring
  rw [hM2]
  calc 8 * (1 + (T : ℝ)) * (4 * (MY / mY) ^ 2 * ((2 : ℝ) ^ ℓ * mY) ^ 2) * (2 : ℝ) ^ (2 * ν)
      = (64 * (1 + (T : ℝ)) * (MY / mY) ^ 2 * ((2 : ℝ) ^ ℓ * mY) * (2 : ℝ) ^ (2 * ν)) *
          ((1 / 2 : ℝ) * ((2 : ℝ) ^ ℓ * mY)) := by ring
    _ ≤ (64 * (1 + (T : ℝ)) * (MY / mY) ^ 2 * ((2 : ℝ) ^ ℓ * mY) * (2 : ℝ) ^ (2 * ν)) * m :=
        mul_le_mul_of_nonneg_left hm_lo (by positivity)

private lemma ratio_two_div_pow_lt_threshold {ℓ : ℕ} (hℓ : ellSharp + 1 ≤ ℓ) :
    (2 : ℝ) / (2 : ℝ) ^ (ℓ - 1) < 1 / (10 * C0 * Real.log 2) := by
  have hpow : (4096 : ℝ) ≤ (2 : ℝ) ^ (ℓ - 1) := by
    have : 12 ≤ ℓ - 1 := by rw [ellSharp_def] at hℓ; omega
    exact le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) this)
  have hle : (2 : ℝ) / (2 : ℝ) ^ (ℓ - 1) ≤ 1 / 40 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  exact hle.trans_lt inv_forty_lt_betaGamma_threshold

private lemma measure_inter_sub_ge_sq_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ ω, Continuous (W · ω))
    (T : ℝ≥0) (a : ℝ) {ν : ℕ} (hν : 1 ≤ ν)
    {X : Set ℝ} (hX_meas : MeasurableSet X) (hX_ne : X.Nonempty)
    (γ β : ℝ → ℝ) (hβ_meas : Measurable β) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hγ_pos : ∀ x ∈ X, 0 < γ x) (hβ_ge : ∀ x ∈ X, b₀ ≤ β x)
    (hdiff : ∀ x ∈ X, |a - 2 * x| ≤ γ x)
    (hratio : ∀ x ∈ X, γ x / β x < 1 / (10 * C0 * Real.log 2)) (E : Set Ω)
    (hE_sub : E ⊆ (epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' X) ∩
      (epochOccurs T a W (ν + 1) ∩
        {ω | β (epochGainVar a W ν ω) ≤
          epochGainVar a W (ν + 1) ω - C1 * epochGainVar a W ν ω})) :
    P E ≤ ENNReal.ofReal (4 * 90 ^ 2 / (((2 : ℝ) ^ (2 * ν)) ^ 2 * b₀ ^ 2)) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hbg := measure_inter_epochGainVar_sub_ge_le hW hcont T a hν hX_meas γ β hβ_meas hγ_pos
    (fun x hx ↦ hb₀.trans_le (hβ_ge x hx)) hdiff hratio
  obtain ⟨x₀, hx₀⟩ := hX_ne
  have hsInf : b₀ ≤ sInf (β '' X) := by
    refine le_csInf ⟨β x₀, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩; exact hβ_ge x hx
  let p : ℝ := (2 : ℝ) ^ (2 * ν)
  have hp_pos : 0 < p := by positivity
  refine (measure_mono hE_sub).trans (hbg.trans ?_)
  refine (mul_le_mul_of_nonneg_left prob_le_one bot_le).trans ?_
  rw [mul_one]; refine ENNReal.ofReal_le_ofReal ?_
  have hexp1 : Real.exp (-(1 / 90 : ℝ) * p * sInf (β '' X)) ≤
      Real.exp (-((1 / 90 : ℝ) * p) * b₀) := Real.exp_le_exp.mpr (by nlinarith)
  have hexp2 := exp_neg_mul_le_div_sq (c := (1 / 90 : ℝ) * p) (x := b₀) (by positivity) hb₀
  calc 2 * Real.exp (-(1 / 90 : ℝ) * p * sInf (β '' X))
      ≤ 2 * (2 / (((1 / 90 : ℝ) * p) ^ 2 * b₀ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hexp1.trans hexp2) (by norm_num)
    _ = 4 * 90 ^ 2 / (p ^ 2 * b₀ ^ 2) := by
        rw [← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]; ring

private lemma overControl_term_relOver_le (T : ℝ≥0) {R : ℝ} (hR : 2 ≤ R) :
    ∃ K > 0, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
      IsFilteredPreBrownianReal ℱ W P → (∀ ω, Continuous (W · ω)) →
      ∀ {a : ℝ}, 1 ≤ a → ∀ {ν : ℕ}, 1 ≤ ν →
      ∀ {Y : Set ℝ}, MeasurableSet Y → ∀ {mY : ℝ}, a ≤ mY → mY ∈ Y →
      (∀ y ∈ Y, mY ≤ y ∧ y < R * mY) → ∀ j : ℕ,
        ∫⁻ ω in epochRelOverEvent T a W ν (j + ellSharp) Y,
          epochCostENN T a W (ν + 1) ω ∂P ≤
          ENNReal.ofReal (K / ((2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ j * mY)) := by
  have hR_pos : 0 < R := by linarith
  let C_0 : ℝ := 64 * (1 + (T : ℝ)) * R ^ 2
  let K_a : ℝ := C_0 * (2 : ℝ) ^ ellSharp * 48 * 40 ^ 3 * R * (1 + 10 * (T : ℝ))
  let K_b : ℝ := C_0 * 16 * 90 ^ 2
  refine ⟨K_a + K_b, by positivity, ?_⟩
  intro Ω mΩ ℱ W P hW hcont a ha ν hν Y hY_meas mY hmY hmY_mem hY_bounds j
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have ha_pos : 0 < a := by linarith
  have hmY_pos : 0 < mY := ha_pos.trans_le hmY
  let ℓ := j + ellSharp
  let E := epochRelOverEvent T a W ν ℓ Y
  let p : ℝ := (2 : ℝ) ^ (2 * ν)
  have hp_pos : 0 < p := by positivity
  have hp1 : 1 ≤ p := one_le_pow₀ (by norm_num)
  have hcost := setLIntegral_epochRelOverEvent_le hW hcont T ha ν (Nat.le_add_left ellSharp j)
    hY_meas (MY := R * mY) hmY (le_mul_of_one_le_left hmY_pos.le (by linarith))
    (fun y hy ↦ ⟨(hY_bounds y hy).1, (hY_bounds y hy).2.le⟩)
  have hcost' : ∫⁻ ω in E, epochCostENN T a W (ν + 1) ω ∂P ≤
      ENNReal.ofReal (C_0 * (2 : ℝ) ^ ℓ * mY * p) * P E := by
    refine hcost.trans_eq ?_
    congr 2; dsimp only [C_0, p]
    rw [show R * mY / mY = R by field_simp [hmY_pos.ne']]; ring
  rcases eq_or_lt_of_le (Nat.zero_le j) with hj0 | hj_pos
  · have hℓ_eq : ℓ = ellSharp := by dsimp only [ℓ]; omega
    have hsub_neg : E ⊆ (epochOccurs T a W ν ∩ epochGainVar a W ν ⁻¹' Y) ∩
        epochOccurs T a W (ν + 1) := fun ω hω ↦ by
      obtain ⟨hocc1, hy, _⟩ := mem_epochRelOverEvent_iff.mp hω
      exact ⟨⟨epochOccurs_subset_of_le T a W (Nat.le_succ ν) hocc1, hy⟩, hocc1⟩
    have hM1 : 1 ≤ 2 * (R * mY) := by have := ha.trans hmY; nlinarith
    have hneg := measure_inter_epochOccurs_of_neg_drift_le_of_one_le hW hcont T a hν
      (m := (1 / 2 : ℝ) * mY) (M := 2 * (R * mY)) (by positivity) hM1 hY_meas
      (fun x hx ↦ ⟨by linarith [(hY_bounds x hx).1], by linarith [(hY_bounds x hx).2]⟩)
    have hPE : P E ≤ ENNReal.ofReal (8 * (1 + 10 * (T : ℝ)) * R * mY *
        (6 * 40 ^ 3 / (p ^ 3 * mY ^ 3))) := by
      refine (measure_mono hsub_neg).trans (hneg.trans ?_)
      refine (mul_le_mul_of_nonneg_left prob_le_one bot_le).trans ?_
      rw [mul_one]; refine ENNReal.ofReal_le_ofReal ?_
      have h := exp_neg_mul_le_div_cube (c := (1 / 40 : ℝ) * p) (x := mY) (by positivity) hmY_pos
      rw [show -((1 / 40 : ℝ) * p) * mY = -(1 / 20 : ℝ) * p * ((1 / 2 : ℝ) * mY) by ring] at h
      calc 4 * (1 + 10 * (T : ℝ)) * (2 * (R * mY)) *
            Real.exp (-(1 / 20 : ℝ) * p * ((1 / 2 : ℝ) * mY))
          ≤ 4 * (1 + 10 * (T : ℝ)) * (2 * (R * mY)) *
              (6 / (((1 / 40 : ℝ) * p) ^ 3 * mY ^ 3)) :=
            mul_le_mul_of_nonneg_left h (by positivity)
        _ = 8 * (1 + 10 * (T : ℝ)) * R * mY * (6 * 40 ^ 3 / (p ^ 3 * mY ^ 3)) := by
            rw [← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]
            ring
    refine (hcost'.trans (mul_le_mul_of_nonneg_left hPE bot_le)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnum : (C_0 * (2 : ℝ) ^ ℓ * mY * p) *
          (8 * (1 + 10 * (T : ℝ)) * R * mY * (6 * 40 ^ 3 / (p ^ 3 * mY ^ 3))) =
        K_a / (p ^ 2 * mY) := by
      rw [hℓ_eq]; dsimp only [K_a]
      rw [← mul_div_assoc, ← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [hnum, ← hj0, pow_zero, mul_one]
    have hden : p * mY ≤ p ^ 2 * mY := mul_le_mul_of_nonneg_right (by nlinarith) hmY_pos.le
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans
      (div_le_div_of_nonneg_right (by linarith [show 0 ≤ K_b by positivity]) (by positivity))
  · have hℓ_gt : ellSharp + 1 ≤ ℓ := by dsimp only [ℓ]; omega
    let β : ℝ → ℝ := fun x ↦ (2 : ℝ) ^ (ℓ - 1) * x
    let q : ℝ := (2 : ℝ) ^ ℓ
    have hq_pos : 0 < q := by positivity
    have hPE := measure_inter_sub_ge_sq_le hW hcont T a hν hY_meas ⟨mY, hmY_mem⟩
      (fun x ↦ 2 * x) β (measurable_const.mul measurable_id)
      (b₀ := (1 / 2 : ℝ) * q * mY) (by positivity)
      (fun x hx ↦ by linarith [(hY_bounds x hx).1])
      (fun x hx ↦ by
        dsimp only [β, q]
        rw [show (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ ℓ)]]
        calc (1 / 2 : ℝ) * (2 * (2 : ℝ) ^ (ℓ - 1)) * mY
            = (2 : ℝ) ^ (ℓ - 1) * mY := by ring
          _ ≤ (2 : ℝ) ^ (ℓ - 1) * x :=
              mul_le_mul_of_nonneg_left (hY_bounds x hx).1 (by positivity))
      (fun x hx ↦ abs_le.mpr ⟨by linarith, by linarith [(hY_bounds x hx).1]⟩)
      (fun x hx ↦ by
        have hx_pos : 0 < x := hmY_pos.trans_le (hY_bounds x hx).1
        dsimp only [β]
        rw [show 2 * x / ((2 : ℝ) ^ (ℓ - 1) * x) = 2 / (2 : ℝ) ^ (ℓ - 1) by
          rw [div_eq_div_iff (by positivity) (by positivity)]; ring]
        exact ratio_two_div_pow_lt_threshold hℓ_gt)
      E (fun ω hω ↦ by
        obtain ⟨hocc1, hy, hlo, _⟩ := mem_epochRelOverEvent_iff.mp hω
        refine ⟨⟨epochOccurs_subset_of_le T a W (Nat.le_succ ν) hocc1, hy⟩, hocc1, ?_⟩
        simp only [mem_ofPred_eq, β, C1_def]
        have hg_nn : 0 ≤ epochGainVar a W ν ω := hmY_pos.le.trans (hY_bounds _ hy).1
        have h1 : (2 : ℝ) ^ ellSharp ≤ (2 : ℝ) ^ (ℓ - 1) :=
          pow_le_pow_right₀ (by norm_num) (by omega)
        have h2 : (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ ℓ)]
        nlinarith [mul_le_mul_of_nonneg_right h1 hg_nn])
    refine (hcost'.trans (mul_le_mul_of_nonneg_left hPE bot_le)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnum : (C_0 * q * mY * p) *
          (4 * 90 ^ 2 / (p ^ 2 * ((1 / 2 : ℝ) * q * mY) ^ 2)) = K_b / (p * q * mY) := by
      dsimp only [K_b]
      rw [← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [hnum]
    have hden : p * (2 : ℝ) ^ j * mY ≤ p * q * mY :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right j ellSharp)) hp_pos.le) hmY_pos.le
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans
      (div_le_div_of_nonneg_right (by linarith [show 0 ≤ K_a by positivity]) (by positivity))

private lemma overControl_term_bin_bin_le (T : ℝ≥0) :
    ∃ K > 0, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
      IsFilteredPreBrownianReal ℱ W P → (∀ ω, Continuous (W · ω)) →
      ∀ {a : ℝ}, 1 ≤ a → ∀ {ν : ℕ}, 1 ≤ ν → ∀ i j : ℕ,
        ∫⁻ ω in epochRelOverEvent T a W ν (j + ellSharp) (overControlBin a (i + ellSharp)),
          epochCostENN T a W (ν + 1) ω ∂P ≤
          ENNReal.ofReal (K / ((2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ (i + j))) := by
  obtain ⟨K, hK_pos, hrel⟩ := overControl_term_relOver_le T (le_refl (2 : ℝ))
  refine ⟨K, hK_pos, ?_⟩
  intro Ω mΩ ℱ W P hW hcont a ha ν hν i j
  have ha_pos : 0 < a := by linarith
  let mY : ℝ := (2 : ℝ) ^ (i + ellSharp) * a
  have hmY_pos : 0 < mY := by positivity
  have h1 := hrel hW hcont ha hν (measurableSet_overControlBin a (i + ellSharp))
    (mY := mY) (le_mul_of_one_le_left ha_pos.le (one_le_pow₀ (by norm_num)))
    ⟨le_rfl, by dsimp only [mY]; rw [pow_succ']; linarith⟩
    (fun y hy ↦ ⟨hy.1, by have h := hy.2; dsimp only [mY]; rw [pow_succ'] at h; linarith⟩) j
  refine h1.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_left hK_pos.le (by positivity) ?_))
  have hi_le : (2 : ℝ) ^ i ≤ mY :=
    (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right i ellSharp)).trans
      (le_mul_of_one_le_right (by positivity) ha)
  rw [pow_add, mul_comm ((2 : ℝ) ^ i), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hi_le (by positivity)

private lemma overControl_term_proper_le (T : ℝ≥0) :
    ∃ K > 0, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
      IsFilteredPreBrownianReal ℱ W P → (∀ ω, Continuous (W · ω)) →
      ∀ {a : ℝ}, 1 ≤ a → ∀ {ν : ℕ}, 1 ≤ ν → ∀ j : ℕ,
        ∫⁻ ω in epochRelOverEvent T a W ν (j + ellSharp) (properControlSet a),
          epochCostENN T a W (ν + 1) ω ∂P ≤
          ENNReal.ofReal (K / ((2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ j)) := by
  obtain ⟨K, hK_pos, hrel⟩ := overControl_term_relOver_le T
    (R := (2 : ℝ) ^ ellSharp) (by rw [ellSharp_def]; norm_num)
  refine ⟨K, hK_pos, ?_⟩
  intro Ω mΩ ℱ W P hW hcont a ha ν hν j
  have h1 := hrel hW hcont ha hν (measurableSet_properControlSet a) le_rfl
    ⟨le_rfl, by rw [ellSharp_def]; linarith⟩ (fun _ hy ↦ hy) j
  refine h1.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_left hK_pos.le (by positivity) ?_))
  exact le_mul_of_one_le_right (by positivity) ha

private lemma overControl_term_under_le (T : ℝ≥0) :
    ∃ K > 0, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
      IsFilteredPreBrownianReal ℱ W P → (∀ ω, Continuous (W · ω)) →
      ∀ {a : ℝ}, 1 ≤ a → ∀ {ν : ℕ}, 1 ≤ ν → ∀ j : ℕ,
        ∫⁻ ω in epochGainEvent T a W ν (overControlBin a (j + ellSharp)) ∩
            epochGainVar a W ν ⁻¹' underControlSet a,
          epochCostENN T a W (ν + 1) ω ∂P ≤
          ENNReal.ofReal (K / ((2 : ℝ) ^ (2 * ν) * (2 : ℝ) ^ j)) := by
  let C_u0 : ℝ := 64 * (1 + (T : ℝ))
  let K_a : ℝ := C_u0 * (2 : ℝ) ^ ellSharp * 6 * 512 ^ 2
  let K_b : ℝ := C_u0 * 16 * 90 ^ 2
  refine ⟨K_a + K_b, by positivity, ?_⟩
  intro Ω mΩ ℱ W P hW hcont a ha ν hν j
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have ha_pos : 0 < a := by linarith
  let ℓ := j + ellSharp
  let E := epochGainEvent T a W ν (overControlBin a ℓ) ∩ epochGainVar a W ν ⁻¹' underControlSet a
  let m : ℝ := ((2 : ℝ) ^ ℓ - 1) * a
  let M : ℝ := (2 : ℝ) ^ (ℓ + 1) * a
  have hpow_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ ℓ := by
    have : 1 ≤ ℓ := by dsimp only [ℓ]; rw [ellSharp_def]; omega
    exact le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) this)
  have hm_lo : (1 / 2 : ℝ) * (2 : ℝ) ^ ℓ * a ≤ m := by dsimp only [m]; nlinarith
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm_lo
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) ha
  let hτ := isStoppingTime_epochBoundedStop hW.adapted hcont T a (ν + 1)
  have hE_meas : MeasurableSet[hτ.measurableSpace] E := by
    dsimp only [E]; rw [epochGainEvent_def]
    exact measurableSet_epochOccurs_inter_gain_inter_prev_stopped hW.adapted hcont T a ν
      (measurableSet_overControlBin a ℓ) (measurableSet_underControlSet a)
  have hcost := setLIntegral_epochCostENN_succ_le_of_one_le hW hcont T a ν hM1 hm_pos
    (inter_subset_left.trans (epochGainEvent_subset_occurs T a W ν _)) hE_meas
    (fun ω hω ↦ by
      have hlo := (mem_epochGainEvent_iff.mp hω.1).2.1
      have h2 : (a + m) / 2 ≤ (2 : ℝ) ^ ℓ * a := by dsimp only [m]; nlinarith
      exact h2.trans hlo)
    (fun ω hω ↦ (mem_epochGainEvent_iff.mp hω.1).2.2.le)
  have hcoef : 8 * (1 + (T : ℝ)) * M ^ 2 * (2 : ℝ) ^ (2 * ν) / m ≤
      C_u0 * (2 : ℝ) ^ ℓ * a * (2 : ℝ) ^ (2 * ν) := by
    rw [div_le_iff₀ hm_pos]
    have hM2 : M ^ 2 = 4 * ((2 : ℝ) ^ ℓ) ^ 2 * a ^ 2 := by
      dsimp only [M]; rw [pow_add]; norm_num; ring
    rw [hM2]
    calc 8 * (1 + (T : ℝ)) * (4 * ((2 : ℝ) ^ ℓ) ^ 2 * a ^ 2) * (2 : ℝ) ^ (2 * ν)
        = (C_u0 * (2 : ℝ) ^ ℓ * a * (2 : ℝ) ^ (2 * ν)) *
            ((1 / 2 : ℝ) * (2 : ℝ) ^ ℓ * a) := by dsimp only [C_u0]; ring
      _ ≤ (C_u0 * (2 : ℝ) ^ ℓ * a * (2 : ℝ) ^ (2 * ν)) * m :=
          mul_le_mul_of_nonneg_left hm_lo (by positivity)
  have hcost' : ∫⁻ ω in E, epochCostENN T a W (ν + 1) ω ∂P ≤
      ENNReal.ofReal (C_u0 * (2 : ℝ) ^ ℓ * a * (2 : ℝ) ^ (2 * ν)) * P E :=
    hcost.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hcoef) bot_le)
  let p : ℝ := (2 : ℝ) ^ (2 * ν)
  have hp_pos : 0 < p := by positivity
  rcases eq_or_lt_of_le (Nat.zero_le j) with hj0 | hj_pos
  · have hℓ_eq : ℓ = ellSharp := by dsimp only [ℓ]; omega
    have hPE_exp : P E ≤ ENNReal.ofReal (3 * Real.exp (-(1 / 512 : ℝ) * p * a)) := by
      rcases eq_or_lt_of_le hν with rfl | hν2
      · let A₁ := epochOccurs T a W 1 ∩ epochGainVar a W 1 ⁻¹' Icc 0 (a / 4)
        have hsub1 : E ⊆ A₁ ∩
            (epochOccurs T a W 2 \ epochGainEvent T a W 1 (properControlSet a)) := by
          intro ω hω
          obtain ⟨hocc2, hbin⟩ := mem_epochGainEvent_iff.mp hω.1
          have hg1 : epochGainVar a W 1 ω ∈ Icc 0 (a / 4) := by
            rw [epochGainVar_def, epochGainPath_one]; exact ⟨le_rfl, by positivity⟩
          refine ⟨⟨epochOccurs_subset_of_le T a W (Nat.le_succ 1) hocc2, hg1⟩, hocc2,
            fun hp_m ↦ not_lt_of_ge (hℓ_eq ▸ hbin.1) (mem_epochGainEvent_iff.mp hp_m).2.2⟩
        have h1 := (measure_mono hsub1).trans (measure_inter_occurs_not_proper_le
          hW hcont T ha_pos le_rfl measurableSet_Icc Subset.rfl)
        refine h1.trans ((mul_le_mul_of_nonneg_left prob_le_one bot_le).trans ?_)
        rw [mul_one]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by dsimp only [p]; linarith)) (by norm_num))
      · obtain ⟨μ, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.succ_le_of_lt hν2)
        have hsub2 : E ⊆ epochGainEvent T a W (μ + 1) (underControlSet a) := fun ω hω ↦
          mem_epochGainEvent_iff.mpr ⟨epochOccurs_subset_of_le T a W (Nat.le_succ (μ + 2))
            (mem_epochGainEvent_iff.mp hω.1).1, hω.2⟩
        have h2 := (measure_mono hsub2).trans
          (prob_underControl_le hW hcont T ha_pos (Nat.le_add_left 1 μ))
        refine h2.trans_eq ?_
        have hpow_rel : (2 : ℝ) ^ (2 * (μ + 1)) = (1 / 4 : ℝ) * p := by
          dsimp only [p]
          rw [show 2 * (μ + 2) = 2 * (μ + 1) + 2 by omega, pow_add]; norm_num; ring
        congr 1; congr 2; rw [hpow_rel]; ring
    have hPE : P E ≤ ENNReal.ofReal (6 * 512 ^ 2 / (p ^ 2 * a ^ 2)) := by
      refine hPE_exp.trans (ENNReal.ofReal_le_ofReal ?_)
      have h := exp_neg_mul_le_div_sq (c := (1 / 512 : ℝ) * p) (x := a) (by positivity) ha_pos
      rw [show -((1 / 512 : ℝ) * p) * a = -(1 / 512 : ℝ) * p * a by ring] at h
      calc 3 * Real.exp (-(1 / 512 : ℝ) * p * a)
          ≤ 3 * (2 / (((1 / 512 : ℝ) * p) ^ 2 * a ^ 2)) :=
            mul_le_mul_of_nonneg_left h (by norm_num)
        _ = 6 * 512 ^ 2 / (p ^ 2 * a ^ 2) := by
            rw [← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]; ring
    refine (hcost'.trans (mul_le_mul_of_nonneg_left hPE bot_le)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hℓ_eq, ← hj0, pow_zero, mul_one]
    have hnum : (C_u0 * (2 : ℝ) ^ ellSharp * a * p) *
          (6 * 512 ^ 2 / (p ^ 2 * a ^ 2)) = K_a / (p * a) := by
      dsimp only [K_a]
      rw [← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [hnum]
    exact (div_le_div_of_nonneg_left (by positivity) hp_pos
      (le_mul_of_one_le_right hp_pos.le ha)).trans
      (div_le_div_of_nonneg_right (by linarith [show 0 ≤ K_b by positivity]) hp_pos.le)
  · have hℓ_gt : ellSharp + 1 ≤ ℓ := by dsimp only [ℓ]; omega
    let β : ℝ → ℝ := fun _ ↦ (2 : ℝ) ^ (ℓ - 1) * a
    let q : ℝ := (2 : ℝ) ^ ℓ
    have hq_pos : 0 < q := by positivity
    have hPE := measure_inter_sub_ge_sq_le hW hcont T a hν (measurableSet_underControlSet a)
      ⟨0, le_rfl, ha_pos⟩ (fun _ ↦ a) β measurable_const
      (b₀ := (1 / 2 : ℝ) * q * a) (by positivity) (fun _ _ ↦ ha_pos)
      (fun _ _ ↦ by
        dsimp only [β, q]
        rw [show (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) by
          rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ ℓ)]]
        linarith)
      (fun _ hx ↦ abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      (fun _ _ ↦ by
        dsimp only [β]
        rw [show a / ((2 : ℝ) ^ (ℓ - 1) * a) = 1 / (2 : ℝ) ^ (ℓ - 1) by
          rw [div_eq_div_iff (by positivity) (by positivity)]; ring]
        exact (div_le_div_of_nonneg_right (by norm_num : (1 : ℝ) ≤ 2) (by positivity)).trans_lt
          (ratio_two_div_pow_lt_threshold hℓ_gt))
      E (fun ω hω ↦ by
        obtain ⟨hocc1, hbin⟩ := mem_epochGainEvent_iff.mp hω.1
        refine ⟨⟨epochOccurs_subset_of_le T a W (Nat.le_succ ν) hocc1, hω.2⟩, hocc1, ?_⟩
        simp only [mem_ofPred_eq, β, C1_def]
        have h1 : (2 : ℝ) ^ ellSharp * epochGainVar a W ν ω ≤ (2 : ℝ) ^ ellSharp * a :=
          mul_le_mul_of_nonneg_left hω.2.2.le (by positivity)
        have h2 : (2 : ℝ) ^ ellSharp * a ≤ (2 : ℝ) ^ (ℓ - 1) * a :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) ha_pos.le
        have h3 : (2 : ℝ) ^ ℓ * a = 2 * ((2 : ℝ) ^ (ℓ - 1) * a) := by
          rw [show (2 : ℝ) ^ ℓ = 2 * (2 : ℝ) ^ (ℓ - 1) by
            rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ ℓ)]]; ring
        linarith [hbin.1])
    refine (hcost'.trans (mul_le_mul_of_nonneg_left hPE bot_le)).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnum : (C_u0 * q * a * p) *
          (4 * 90 ^ 2 / (p ^ 2 * ((1 / 2 : ℝ) * q * a) ^ 2)) = K_b / (p * q * a) := by
      dsimp only [K_b]
      rw [← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [hnum]
    have hden : p * (2 : ℝ) ^ j ≤ p * q * a :=
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right j ellSharp)) hp_pos.le).trans
        (le_mul_of_one_le_right (by positivity) ha)
    exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans
      (div_le_div_of_nonneg_right (by linarith [show 0 ≤ K_a by positivity]) (by positivity))

/-- Over-control expected epoch cost bound: there exists `C > 0` depending only on `T` such that
for every continuous filtered Brownian space, `1 ≤ a`, and `1 ≤ ν`, the expected cost contribution
from `epochGainEvent T a W ν (overControlSet a)` is at most `C / 2 ^ (2 * ν)`. -/
theorem lemmaSnuPos_over (T : ℝ≥0) :
    ∃ C > 0, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
      IsFilteredPreBrownianReal ℱ W P → (∀ ω, Continuous (W · ω)) →
      ∀ {a : ℝ}, 1 ≤ a → ∀ {ν : ℕ}, 1 ≤ ν →
        (∫⁻ ω, epochCostENN T a W (ν + 1) ω
            ∂(P[|epochGainEvent T a W ν (overControlSet a)])) *
          P (epochGainEvent T a W ν (overControlSet a)) ≤
          ENNReal.ofReal (C / (2 : ℝ) ^ (2 * ν)) := by
  obtain ⟨K₁, hK₁_pos, h₁⟩ := overControl_term_bin_bin_le T
  obtain ⟨K₂, hK₂_pos, h₂⟩ := overControl_term_proper_le T
  obtain ⟨K₃, hK₃_pos, h₃⟩ := overControl_term_under_le T
  refine ⟨4 * K₁ + 2 * K₂ + 2 * K₃, by positivity, ?_⟩
  intro Ω mΩ ℱ W P hW hcont a ha ν hν
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have ha_pos : 0 < a := by linarith
  let p : ℝ := (2 : ℝ) ^ (2 * ν)
  rw [overControl_cost_decomp hW hcont T ha_pos hν]
  simp_rw [lintegral_cond_mul_eq_setLIntegral]
  have hsum1 : (∑' i : ℕ, ∑' j : ℕ,
        ∫⁻ ω in epochRelOverEvent T a W ν (j + ellSharp) (overControlBin a (i + ellSharp)),
          epochCostENN T a W (ν + 1) ω ∂P) ≤ ENNReal.ofReal (4 * K₁ / p) := by
    calc (∑' i : ℕ, ∑' j : ℕ,
            ∫⁻ ω in epochRelOverEvent T a W ν (j + ellSharp) (overControlBin a (i + ellSharp)),
              epochCostENN T a W (ν + 1) ω ∂P)
        ≤ ∑' i : ℕ, ∑' j : ℕ, ENNReal.ofReal (((K₁ / p) / (2 : ℝ) ^ i) / (2 : ℝ) ^ j) :=
            tsum_le_tsum fun i ↦ tsum_le_tsum fun j ↦
              (h₁ hW hcont ha hν i j).trans_eq (by congr 1; rw [pow_add]; ring)
      _ = ∑' i : ℕ, ENNReal.ofReal ((2 * K₁ / p) / (2 : ℝ) ^ i) :=
            tsum_congr fun _ ↦ by rw [tsum_ofReal_div_pow_two]; congr 1; ring
      _ = ENNReal.ofReal (4 * K₁ / p) := by rw [tsum_ofReal_div_pow_two]; congr 1; ring
  have hsum2 : (∑' j : ℕ,
        ∫⁻ ω in epochRelOverEvent T a W ν (j + ellSharp) (properControlSet a),
          epochCostENN T a W (ν + 1) ω ∂P) ≤ ENNReal.ofReal (2 * K₂ / p) := by
    calc (∑' j : ℕ, ∫⁻ ω in epochRelOverEvent T a W ν (j + ellSharp) (properControlSet a),
            epochCostENN T a W (ν + 1) ω ∂P)
        ≤ ∑' j : ℕ, ENNReal.ofReal ((K₂ / p) / (2 : ℝ) ^ j) :=
            tsum_le_tsum fun j ↦ (h₂ hW hcont ha hν j).trans_eq (by congr 1; ring)
      _ = ENNReal.ofReal (2 * K₂ / p) := by rw [tsum_ofReal_div_pow_two]; congr 1; ring
  have hsum3 : (∑' j : ℕ,
        ∫⁻ ω in epochGainEvent T a W ν (overControlBin a (j + ellSharp)) ∩
            epochGainVar a W ν ⁻¹' underControlSet a,
          epochCostENN T a W (ν + 1) ω ∂P) ≤ ENNReal.ofReal (2 * K₃ / p) := by
    calc (∑' j : ℕ, ∫⁻ ω in epochGainEvent T a W ν (overControlBin a (j + ellSharp)) ∩
              epochGainVar a W ν ⁻¹' underControlSet a,
            epochCostENN T a W (ν + 1) ω ∂P)
        ≤ ∑' j : ℕ, ENNReal.ofReal ((K₃ / p) / (2 : ℝ) ^ j) :=
            tsum_le_tsum fun j ↦ (h₃ hW hcont ha hν j).trans_eq (by congr 1; ring)
      _ = ENNReal.ofReal (2 * K₃ / p) := by rw [tsum_ofReal_div_pow_two]; congr 1; ring
  refine (add_le_add (add_le_add hsum1 hsum2) hsum3).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

end OverControlBounds

/-! ### 5. Combined Per-Epoch Bound and Main Large-Positive-`a` Expected Cost Theorem -/

section MainLargePos

/-- Combined per-regime expected epoch cost bounds for `1 ≤ a` and `1 ≤ ν`: there exists `C > 0`
depending only on `T` simultaneously bounding the under-control, proper-control, and over-control
epoch cost contributions. -/
theorem lemmaSnuPos (T : ℝ≥0) :
    ∃ C > 0, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
      IsFilteredPreBrownianReal ℱ W P → (∀ ω, Continuous (W · ω)) →
      ∀ {a : ℝ}, 1 ≤ a → ∀ {ν : ℕ}, 1 ≤ ν →
        (∫⁻ ω, epochCostENN T a W (ν + 1) ω
            ∂(P[|epochGainEvent T a W ν (underControlSet a)])) *
          P (epochGainEvent T a W ν (underControlSet a)) ≤
          ENNReal.ofReal (C / (2 : ℝ) ^ (2 * ν)) ∧
        (∫⁻ ω, epochCostENN T a W (ν + 1) ω
            ∂(P[|epochGainEvent T a W ν (properControlSet a)])) *
          P (epochGainEvent T a W ν (properControlSet a)) ≤
          ENNReal.ofReal (C * a / (2 : ℝ) ^ (2 * ν)) ∧
        (∫⁻ ω, epochCostENN T a W (ν + 1) ω
            ∂(P[|epochGainEvent T a W ν (overControlSet a)])) *
          P (epochGainEvent T a W ν (overControlSet a)) ≤
          ENNReal.ofReal (C / (2 : ℝ) ^ (2 * ν)) := by
  obtain ⟨C₁, hC₁, h₁⟩ := lemmaSnuPos_under T
  obtain ⟨C₂, hC₂, h₂⟩ := lemmaSnuPos_proper T
  obtain ⟨C₃, hC₃, h₃⟩ := lemmaSnuPos_over T
  refine ⟨C₁ + C₂ + C₃, by positivity, ?_⟩
  intro Ω mΩ ℱ W P hW hcont a ha ν hν
  have hp : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * ν) := by positivity
  refine ⟨(h₁ hW hcont ha hν).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (by linarith) hp)),
    (h₂ hW hcont ha hν).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by linarith)) hp)),
    (h₃ hW hcont ha hν).trans (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_right (by linarith) hp))⟩

/-- Total per-epoch expected cost bound for `1 ≤ a` and `1 ≤ ν`:
`epochExpectedCostENN T a W (ν + 1) P ≤ ENNReal.ofReal (C * a / 2 ^ (2 * ν))` with `C > 0`
depending only on `T`. -/
theorem epochExpectedCostENN_succ_le_pos (T : ℝ≥0) :
    ∃ C > 0, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
      IsFilteredPreBrownianReal ℱ W P → (∀ ω, Continuous (W · ω)) →
      ∀ {a : ℝ}, 1 ≤ a → ∀ {ν : ℕ}, 1 ≤ ν →
        epochExpectedCostENN T a W (ν + 1) P ≤
          ENNReal.ofReal (C * a / (2 : ℝ) ^ (2 * ν)) := by
  obtain ⟨C₀, hC₀_pos, hS⟩ := lemmaSnuPos T
  refine ⟨3 * C₀, by positivity, ?_⟩
  intro Ω mΩ ℱ W P hW hcont a ha ν hν
  obtain ⟨hu, hp, ho⟩ := hS hW hcont ha hν
  rw [epochExpectedCostENN_decomp_pos hW hcont T (by linarith) ν]
  have hle_a : ENNReal.ofReal (C₀ / (2 : ℝ) ^ (2 * ν)) ≤
      ENNReal.ofReal (C₀ * a / (2 : ℝ) ^ (2 * ν)) :=
    ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (le_mul_of_one_le_right hC₀_pos.le ha) (by positivity))
  refine (add_le_add (add_le_add (ho.trans hle_a) hp) (hu.trans hle_a)).trans_eq ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

/-- Linear-in-`a` total expected quadratic cost bound for the adaptive strategy in the large
positive drift regime `1 ≤ a`, with a constant `C > 0` depending only on the horizon `T`. -/
theorem lemmaMain2_large_pos (T : ℝ≥0) :
    ∃ C > 0, ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
      {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω},
      IsFilteredPreBrownianReal ℱ W P → (∀ ω, Continuous (W · ω)) →
      ∀ a : ℝ, 1 ≤ a →
        expectedCostENN T (starStateProcess a W) (starCtrlProcess a W) P ≤
          ENNReal.ofReal (C * a) ∧
        expectedCost T (starStateProcess a W) (starCtrlProcess a W) P ≤ C * a := by
  obtain ⟨C_ep, hC_ep_pos, h_ep⟩ := epochExpectedCostENN_succ_le_pos T
  let C : ℝ := 5 * (1 + (T : ℝ)) + C_ep / 3
  refine ⟨C, by positivity, ?_⟩
  intro Ω mΩ ℱ W P hW hcont a ha
  have h0 := epochExpectedCostENN_zero_le hW hcont T a
  have h1 := epochExpectedCostENN_one_le hW hcont T a
  have htail : (∑' n : ℕ, epochExpectedCostENN T a W (n + 2) P) ≤
      ENNReal.ofReal ((C_ep * a) / 3) :=
    (tsum_le_tsum fun n ↦ h_ep hW hcont ha (Nat.le_add_left 1 n)).trans_eq
      (tsum_ofReal_div_pow_two_double_succ (C_ep * a))
  have hENN : expectedCostENN T (starStateProcess a W) (starCtrlProcess a W) P ≤
      ENNReal.ofReal (C * a) := by
    rw [expectedCostENN_starProcess_split hW.adapted hcont T a]
    refine (add_le_add (add_le_add h0 h1) htail).trans ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by dsimp only [C]; nlinarith [T.coe_nonneg])
  refine ⟨hENN, ?_⟩
  rw [expectedCost_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hENN).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end MainLargePos

end Papers.arxiv_2109_06350

end
