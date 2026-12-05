module

/-
Source paper attribution (adapted work):
- Title: Bi-seasonal discrete time risk model with income rate two
- Authors: Alina Alencenovič, Andrius Grigutis
- Source: arXiv:2104.14771 (v1), https://arxiv.org/abs/2104.14771
  DOI: https://doi.org/10.1080/03610926.2022.2026962
- Copyright © 2021 Alina Alencenovič, Andrius Grigutis. Retained under CC BY 4.0.
- License: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
- Disclaimer of warranties: Provided without warranties as stated in Section 5 of CC BY 4.0.
- Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
- Non-endorsement notice: Nothing herein implies endorsement by the original authors or licensor.
-/

public import Papers.arxiv_2104_14771.Defs

/-!
# Bi-Seasonal Discrete-Time Risk Model: Finite-Time Survival and Surplus Expectations

This module establishes the exact finite-time survival probability formulas and two-step
recurrence for the bi-seasonal discrete-time risk model with income rate two, together with the
first-moment integrability and even/odd-horizon expectation formulas for the surplus process
$W(t) = u + \kappa t - \sum_{i=1}^t Z_i$.

## Main declarations

- `Papers.arxiv_2104_14771.IsBiseasonalClaimSeq.isProbabilityMeasure_left`,
  `Papers.arxiv_2104_14771.IsBiseasonalClaimSeq.isProbabilityMeasure_right`: marginal
  probability-measure instances deduced from a bi-seasonal claim sequence.
- `Papers.arxiv_2104_14771.biseasonalFiniteSurvivalProb_one_of_pos`,
  `Papers.arxiv_2104_14771.biseasonalFiniteSurvivalProb_two_one`,
  `Papers.arxiv_2104_14771.biseasonalFiniteSurvivalProb_two_of_pos`,
  `Papers.arxiv_2104_14771.biseasonalFiniteSurvivalProb_two_two`: closed-form finite-time
  survival probabilities $\varphi(u, 1)$ and $\varphi(u, 2)$ for $\kappa \ge 1$ and for
  $\kappa = 2$.
- `Papers.arxiv_2104_14771.biseasonalFiniteSurvivalProb_two_of_three_le`,
  `Papers.arxiv_2104_14771.biseasonalFiniteSurvivalProb_two_add_two`,
  `Papers.arxiv_2104_14771.biseasonalFiniteSurvivalProb_two_eq_sum_Icc`: two-step recurrence for
  $\varphi(u, T)$ ($T \ge 3$) at $\kappa = 2$, in `Finset.range (u + 4)`, `T + 2`, and
  `Finset.Icc 1 (u + 4)` forms.
- `Papers.arxiv_2104_14771.IsBiseasonalClaimSeq.measureReal_finiteSurvivalEvent_one`,
  `Papers.arxiv_2104_14771.IsBiseasonalClaimSeq.measureReal_finiteSurvivalEvent_two`,
  `Papers.arxiv_2104_14771.IsBiseasonalClaimSeq.measureReal_finiteSurvivalEvent_of_three_le`:
  process-level finite-time survival identities on arbitrary probability spaces $(\Omega, P, Z)$.
- `Papers.arxiv_2104_14771.IsBiseasonalClaimSeq.integrable_biseasonalSurplus`,
  `Papers.arxiv_2104_14771.IsBiseasonalClaimSeq.integral_biseasonalSurplus_even`,
  `Papers.arxiv_2104_14771.IsBiseasonalClaimSeq.integral_biseasonalSurplus_odd`,
  `Papers.arxiv_2104_14771.IsBiseasonalClaimSeq.integral_biseasonalSurplus_two_mul_sub_one`,
  `Papers.arxiv_2104_14771.exists_biseasonalLaw_integral_biseasonalSurplus_one_ne`: integrability
  and exact expectation formulas for $W(2t)$, $W(2t + 1)$, and $W(2t - 1)$.

## Source correspondence

Anchored to
`Bi-seasonal_discrete_time_risk_model_with_income_rate_two.tex`
(`arXiv:2104.14771v1`):
- Finite-time survival probability formulas and two-step recurrence (Theorem 1, Section 2
  lines 223–231 and Section 3 lines 524–552):
  `Papers.arxiv_2104_14771.biseasonalFiniteSurvivalProb_two_one`,
  `Papers.arxiv_2104_14771.biseasonalFiniteSurvivalProb_two_two`,
  `Papers.arxiv_2104_14771.biseasonalFiniteSurvivalProb_two_of_three_le`,
  `Papers.arxiv_2104_14771.biseasonalFiniteSurvivalProb_two_add_two`,
  `Papers.arxiv_2104_14771.biseasonalFiniteSurvivalProb_two_eq_sum_Icc`,
  `Papers.arxiv_2104_14771.IsBiseasonalClaimSeq.measureReal_finiteSurvivalEvent_one`,
  `Papers.arxiv_2104_14771.IsBiseasonalClaimSeq.measureReal_finiteSurvivalEvent_two`,
  `Papers.arxiv_2104_14771.IsBiseasonalClaimSeq.measureReal_finiteSurvivalEvent_of_three_le`.
- Even- and odd-horizon surplus expectations (Section 1, lines 180–183):
  `Papers.arxiv_2104_14771.IsBiseasonalClaimSeq.integrable_biseasonalSurplus`,
  `Papers.arxiv_2104_14771.IsBiseasonalClaimSeq.integral_biseasonalSurplus_even`,
  `Papers.arxiv_2104_14771.IsBiseasonalClaimSeq.integral_biseasonalSurplus_odd`,
  `Papers.arxiv_2104_14771.IsBiseasonalClaimSeq.integral_biseasonalSurplus_two_mul_sub_one`.

## Formalization notes

In the motivating display on line 182 of `arXiv:2104.14771v1` (Section 1), the odd-horizon
expectation is written as
$\mathbb{E}W(2t - 1) = u + \kappa + \mathbb{E}X + t(2\kappa - \mathbb{E}S)$ for $t \in \mathbb{N}$.
Since $W(2t + 1) = W(2t) + \kappa - Z_{2t+1}$ and $W(2t - 1) = W(2t) - \kappa + Z_{2t}$, the exact
odd-horizon formulas are $\mathbb{E}W(2t + 1) = u + \kappa - \mathbb{E}X + t(2\kappa - \mathbb{E}S)$
(`t ≥ 0`) and $\mathbb{E}W(2t - 1) = u - \kappa + \mathbb{E}Y + t(2\kappa - \mathbb{E}S)$ (`t ≥ 1`),
as witnessed on a non-degenerate law under `HasNetProfitCondition` in
`Papers.arxiv_2104_14771.exists_biseasonalLaw_integral_biseasonalSurplus_one_ne`.
-/

public section

namespace Papers.arxiv_2104_14771

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

/-! ### Marginal probability-measure projections and measure-theoretic helpers -/

/-- Under a probability measure `P`, the odd-season claim law `μX` of a bi-seasonal claim sequence
is a probability measure. -/
theorem IsBiseasonalClaimSeq.isProbabilityMeasure_left {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℕ → Ω → ℕ} {μX μY : Measure ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : IsBiseasonalClaimSeq Z μX μY P) : IsProbabilityMeasure μX :=
  ⟨by rw [← (hZ.hasLaw_odd 0).map_eq,
    Measure.map_apply_of_aemeasurable (hZ.hasLaw_odd 0).aemeasurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Under a probability measure `P`, the even-season claim law `μY` of a bi-seasonal claim sequence
is a probability measure. -/
theorem IsBiseasonalClaimSeq.isProbabilityMeasure_right {Ω : Type*} [MeasurableSpace Ω]
    {Z : ℕ → Ω → ℕ} {μX μY : Measure ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hZ : IsBiseasonalClaimSeq Z μX μY P) : IsProbabilityMeasure μY :=
  ⟨by rw [← (hZ.hasLaw_even 0).map_eq,
    Measure.map_apply_of_aemeasurable (hZ.hasLaw_even 0).aemeasurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma measureReal_biUnion_finset_nat {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (s : Finset ℕ) {f : ℕ → Set α}
    (hd : (s : Set ℕ).PairwiseDisjoint f) (hm : ∀ k ∈ s, MeasurableSet (f k)) :
    μ.real (⋃ k ∈ s, f k) = ∑ k ∈ s, μ.real (f k) := by
  rw [measureReal_def, measure_biUnion_finset hd hm,
    ENNReal.toReal_sum fun k _ ↦ measure_ne_top μ (f k)]; rfl

private lemma measureReal_prod_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure ν]
    (s : Set α) (t : Set β) : (μ.prod ν).real (s ×ˢ t) = μ.real s * ν.real t := by
  rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]

private lemma biseasonalSurplus_two_canonical (u κ : ℕ) (ω : ℕ → ℕ) :
    biseasonalSurplus u κ canonicalClaimSeq 2 ω =
      (u : ℤ) + 2 * (κ : ℤ) - (ω 0 : ℤ) - (ω 1 : ℤ) := by
  rw [biseasonalSurplus_succ, biseasonalSurplus_one, canonicalClaimSeq_succ,
    canonicalClaimSeq_succ]; ring

private lemma biseasonalSurplus_add_two_canonical {u κ : ℕ} {ω : ℕ → ℕ}
    (hω : ω 0 + ω 1 ≤ u + 2 * κ) (s : ℕ) :
    biseasonalSurplus u κ canonicalClaimSeq (s + 2) ω =
      biseasonalSurplus (u + 2 * κ - (ω 0 + ω 1)) κ canonicalClaimSeq s (fun k ↦ ω (k + 2)) := by
  induction s with
  | zero => rw [Nat.zero_add, biseasonalSurplus_two_canonical, biseasonalSurplus_zero]; omega
  | succ s ih =>
    rw [Nat.succ_add, biseasonalSurplus_succ, ih, biseasonalSurplus_succ,
      canonicalClaimSeq_succ, canonicalClaimSeq_succ]

/-! ### Finite-time survival probability formulas and two-step recurrence -/

section FiniteSurvivalProb
variable (μX μY : Measure ℕ) [IsProbabilityMeasure μX] [IsProbabilityMeasure μY]

/-- At horizon `T = 1` with positive premium rate `1 ≤ κ`, the finite-time survival probability
equals $X(u + \kappa - 1)$. -/
theorem biseasonalFiniteSurvivalProb_one_of_pos (u : ℕ) {κ : ℕ} (hκ : 1 ≤ κ) :
    biseasonalFiniteSurvivalProb μX μY κ u 1 = natCDF μX (u + κ - 1) := by
  have hX : HasLaw (fun ω : ℕ → ℕ ↦ ω 0) μX (biseasonalLaw μX μY) := by
    simpa only [Even.zero, ↓reduceIte] using hasLaw_eval_biseasonalLaw μX μY 0
  have hset : biseasonalFiniteSurvivalEvent u κ 1 canonicalClaimSeq =
      {ω : ℕ → ℕ | ω 0 ≤ u + κ - 1} := by
    ext ω; rw [mem_biseasonalFiniteSurvivalEvent, Set.mem_ofPred_eq]
    refine ⟨fun h ↦ ?_, fun h t ht1 ht ↦ ?_⟩
    · have h1 := h 1 le_rfl le_rfl
      rw [biseasonalSurplus_one, canonicalClaimSeq_succ] at h1; omega
    · obtain rfl : t = 1 := by omega
      rw [biseasonalSurplus_one, canonicalClaimSeq_succ]; omega
  rw [biseasonalFiniteSurvivalProb_def, hset, natCDF_eq_of_hasLaw hX]

/-- At horizon `T = 1` and income rate `2`, $\varphi(u, 1) = X(u + 1)$. -/
theorem biseasonalFiniteSurvivalProb_two_one (u : ℕ) :
    biseasonalFiniteSurvivalProb μX μY 2 u 1 = natCDF μX (u + 1) := by
  simpa using biseasonalFiniteSurvivalProb_one_of_pos μX μY u (κ := 2) (by decide)

/-- At horizon `T = 2` with positive premium rate `1 ≤ κ`,
$\varphi(u, 2) = \sum_{k=0}^{u + \kappa - 1} x_k Y(u + 2\kappa - 1 - k)$. -/
theorem biseasonalFiniteSurvivalProb_two_of_pos (u : ℕ) {κ : ℕ} (hκ : 1 ≤ κ) :
    biseasonalFiniteSurvivalProb μX μY κ u 2 =
      ∑ k ∈ Finset.range (u + κ), natPMF μX k * natCDF μY (u + 2 * κ - 1 - k) := by
  let H : (ℕ → ℕ) → ℕ × ℕ := fun ω ↦ (ω 0, ω 1)
  have hH := hasLaw_headPair_biseasonalLaw μX μY
  let S : ℕ → Set (ℕ × ℕ) := fun k ↦ ({k} : Set ℕ) ×ˢ Set.Iic (u + 2 * κ - 1 - k)
  have hS_meas : ∀ k ∈ Finset.range (u + κ), MeasurableSet (S k) := fun k _ ↦
    (measurableSet_singleton k).prod measurableSet_Iic
  have hS_disj : (↑(Finset.range (u + κ)) : Set ℕ).PairwiseDisjoint S := fun _ _ _ _ hij ↦
    Set.disjoint_left.mpr fun _ hp1 hp2 ↦ hij (hp1.1.symm.trans hp2.1)
  have hset : biseasonalFiniteSurvivalEvent u κ 2 canonicalClaimSeq =
      H ⁻¹' (⋃ k ∈ Finset.range (u + κ), S k) := by
    ext ω
    simp only [mem_biseasonalFiniteSurvivalEvent, Set.mem_preimage, Set.mem_iUnion,
      Finset.mem_range, S, H, Set.mem_prod, Set.mem_singleton_iff, Set.mem_Iic]
    refine ⟨fun h ↦ ?_, fun ⟨k, hk, h0, h1⟩ t ht1 ht2 ↦ ?_⟩
    · have h1 := h 1 le_rfl (by decide); have h2 := h 2 (by decide) le_rfl
      rw [biseasonalSurplus_one, canonicalClaimSeq_succ] at h1
      rw [biseasonalSurplus_two_canonical] at h2
      exact ⟨ω 0, by omega, rfl, by omega⟩
    · rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
      · rw [biseasonalSurplus_one, canonicalClaimSeq_succ]; omega
      · rw [biseasonalSurplus_two_canonical]; omega
  rw [biseasonalFiniteSurvivalProb_def, hset, measureReal_def,
    ← Measure.map_apply_of_aemeasurable hH.aemeasurable (Finset.measurableSet_biUnion _ hS_meas),
    hH.map_eq, ← measureReal_def,
    measureReal_biUnion_finset_nat (μX.prod μY) (Finset.range (u + κ)) hS_disj hS_meas]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [measureReal_prod_prod, ← natPMF_def, ← natCDF_def]

/-- At horizon `T = 2` and income rate `2`,
$\varphi(u, 2) = \sum_{k=0}^{u + 1} x_k Y(u + 3 - k)$. -/
theorem biseasonalFiniteSurvivalProb_two_two (u : ℕ) :
    biseasonalFiniteSurvivalProb μX μY 2 u 2 =
      ∑ k ∈ Finset.range (u + 2), natPMF μX k * natCDF μY (u + 3 - k) := by
  simpa using biseasonalFiniteSurvivalProb_two_of_pos μX μY u (κ := 2) (by decide)

private lemma measureReal_pair_shiftTwo_survivalEvent (a b v T : ℕ) :
    (biseasonalLaw μX μY).real ({ω : ℕ → ℕ | (ω 0, ω 1) = (a, b)} ∩
        (fun (ω : ℕ → ℕ) (k : ℕ) ↦ ω (k + 2)) ⁻¹'
          biseasonalFiniteSurvivalEvent v 2 T canonicalClaimSeq) =
      natPMF μX a * natPMF μY b * biseasonalFiniteSurvivalProb μX μY 2 v T := by
  have hind := indepFun_headPair_shiftTwo_biseasonalLaw μX μY
  have hH := hasLaw_headPair_biseasonalLaw μX μY; have hS := hasLaw_shiftTwo_biseasonalLaw μX μY
  have hF := measurableSet_biseasonalFiniteSurvivalEvent v 2 T measurable_canonicalClaimSeq
  have hpre : {ω : ℕ → ℕ | (ω 0, ω 1) = (a, b)} = (fun ω : ℕ → ℕ ↦ (ω 0, ω 1)) ⁻¹' {(a, b)} := rfl
  rw [hpre, measureReal_def,
    hind.measure_inter_preimage_eq_mul {(a, b)} _ (measurableSet_singleton (a, b)) hF,
    ENNReal.toReal_mul, ← Measure.map_apply_of_aemeasurable hH.aemeasurable
      (measurableSet_singleton (a, b)), hH.map_eq, ← Measure.map_apply_of_aemeasurable
      hS.aemeasurable hF, hS.map_eq, ← Set.singleton_prod_singleton, ← measureReal_def,
    measureReal_prod_prod, ← natPMF_def, ← natPMF_def, ← measureReal_def,
    ← biseasonalFiniteSurvivalProb_def]

private lemma measureReal_pairSum_shiftTwo_survivalEvent (k v T : ℕ) :
    (biseasonalLaw μX μY).real ({ω : ℕ → ℕ | ω 0 + ω 1 = k} ∩
        (fun (ω : ℕ → ℕ) (j : ℕ) ↦ ω (j + 2)) ⁻¹'
          biseasonalFiniteSurvivalEvent v 2 T canonicalClaimSeq) =
      biseasonalFiniteSurvivalProb μX μY 2 v T * natPMF (μX ∗ μY) k := by
  have hind : IndepFun (fun ω : ℕ → ℕ ↦ ω 0 + ω 1)
      (fun (ω : ℕ → ℕ) (j : ℕ) ↦ ω (j + 2)) (biseasonalLaw μX μY) := by
    simpa [Function.comp_def] using (indepFun_headPair_shiftTwo_biseasonalLaw μX μY).comp
      (by fun_prop : Measurable fun p : ℕ × ℕ ↦ p.1 + p.2) measurable_id
  have hSum : HasLaw (fun ω : ℕ → ℕ ↦ ω 0 + ω 1) (μX ∗ μY) (biseasonalLaw μX μY) := by
    simpa using hasLaw_pairSum_biseasonalLaw μX μY 0
  have hS := hasLaw_shiftTwo_biseasonalLaw μX μY
  have hF := measurableSet_biseasonalFiniteSurvivalEvent v 2 T measurable_canonicalClaimSeq
  have hpre : {ω : ℕ → ℕ | ω 0 + ω 1 = k} = (fun ω : ℕ → ℕ ↦ ω 0 + ω 1) ⁻¹' {k} := rfl
  rw [hpre, measureReal_def, hind.measure_inter_preimage_eq_mul {k} _ (measurableSet_singleton k)
    hF, ENNReal.toReal_mul, ← measureReal_def, ← hpre, natPMF_eq_of_hasLaw hSum k,
    ← Measure.map_apply_of_aemeasurable hS.aemeasurable hF, hS.map_eq, ← measureReal_def,
    ← biseasonalFiniteSurvivalProb_def, mul_comm]

/-- Two-step recurrence for the finite-time survival probability at income rate `2` (`3 ≤ T`):
$\varphi(u, T) = \sum_{k=0}^{u+3} \varphi(u + 4 - k, T - 2) s_k - x_{u+2} y_0 \varphi(2, T - 2)
- (x_{u+2} y_1 + x_{u+3} y_0) \varphi(1, T - 2)$. -/
theorem biseasonalFiniteSurvivalProb_two_of_three_le (u : ℕ) {T : ℕ} (hT : 3 ≤ T) :
    biseasonalFiniteSurvivalProb μX μY 2 u T =
      ∑ k ∈ Finset.range (u + 4),
          biseasonalFiniteSurvivalProb μX μY 2 (u + 4 - k) (T - 2) * natPMF (μX ∗ μY) k -
        natPMF μX (u + 2) * natPMF μY 0 * biseasonalFiniteSurvivalProb μX μY 2 2 (T - 2) -
        (natPMF μX (u + 2) * natPMF μY 1 + natPMF μX (u + 3) * natPMF μY 0) *
          biseasonalFiniteSurvivalProb μX μY 2 1 (T - 2) := by
  let P₀ := biseasonalLaw μX μY
  let S₂ : (ℕ → ℕ) → ℕ → ℕ := fun ω j ↦ ω (j + 2)
  have hS₂_meas : Measurable S₂ := by fun_prop
  let F : ℕ → Set (ℕ → ℕ) := fun v ↦ biseasonalFiniteSurvivalEvent v 2 (T - 2) canonicalClaimSeq
  have hF_meas : ∀ v, MeasurableSet (F v) := fun v ↦
    measurableSet_biseasonalFiniteSurvivalEvent v 2 (T - 2) measurable_canonicalClaimSeq
  let G_k : ℕ → Set (ℕ → ℕ) := fun k ↦ {ω | ω 0 + ω 1 = k} ∩ S₂ ⁻¹' F (u + 4 - k)
  have hGk_meas : ∀ k, MeasurableSet (G_k k) := fun k ↦
    ((measurableSet_singleton k).preimage (by fun_prop)).inter ((hF_meas _).preimage hS₂_meas)
  have hGk_disj : (↑(Finset.range (u + 4)) : Set ℕ).PairwiseDisjoint G_k := fun _ _ _ _ hij ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ hij (h1.1.symm.trans h2.1)
  let G : Set (ℕ → ℕ) := ⋃ k ∈ Finset.range (u + 4), G_k k
  let E : Set (ℕ → ℕ) := biseasonalFiniteSurvivalEvent u 2 T canonicalClaimSeq
  let C : ℕ → ℕ → Set (ℕ → ℕ) := fun a b ↦ {ω | (ω 0, ω 1) = (a, b)} ∩ S₂ ⁻¹' F (u + 4 - (a + b))
  have hC_meas : ∀ a b, MeasurableSet (C a b) := fun a b ↦
    ((measurableSet_singleton (a, b)).preimage (by fun_prop)).inter ((hF_meas _).preimage hS₂_meas)
  let D : Set (ℕ → ℕ) := C (u + 2) 0 ∪ (C (u + 2) 1 ∪ C (u + 3) 0)
  have hD_meas : MeasurableSet D := (hC_meas _ _).union ((hC_meas _ _).union (hC_meas _ _))
  have hED_disj : Disjoint E D := by
    refine Set.disjoint_left.mpr fun ω hE hD ↦ ?_
    have h1 := mem_biseasonalFiniteSurvivalEvent.mp hE 1 le_rfl (by omega)
    rw [biseasonalSurplus_one, canonicalClaimSeq_succ] at h1
    rcases hD with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h0, _⟩ <;> { injection h0 with ha _; omega }
  have hED_eq : E ∪ D = G := by
    ext ω
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_range, E, D, G, G_k, C, F, S₂,
      Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Prod.mk.injEq]
    constructor
    · rintro (hE | (⟨⟨h0, h1⟩, hS⟩ | ⟨⟨h0, h1⟩, hS⟩ | ⟨⟨h0, h1⟩, hS⟩))
      · rw [mem_biseasonalFiniteSurvivalEvent] at hE
        have h2 := hE 2 (by decide) (by omega)
        rw [biseasonalSurplus_two_canonical] at h2
        refine ⟨ω 0 + ω 1, by omega, rfl, mem_biseasonalFiniteSurvivalEvent.mpr fun s hs1 hsT ↦ ?_⟩
        have hst := hE (s + 2) (by omega) (by omega)
        rwa [biseasonalSurplus_add_two_canonical (κ := 2) (by omega) s] at hst
      · exact ⟨u + 2 + 0, by omega, by omega, hS⟩
      · exact ⟨u + 2 + 1, by omega, by omega, hS⟩
      · exact ⟨u + 3 + 0, by omega, by omega, hS⟩
    · rintro ⟨k, hk, rfl, hS⟩
      by_cases h0 : ω 0 ≤ u + 1
      · refine Or.inl (mem_biseasonalFiniteSurvivalEvent.mpr fun t ht1 htT ↦ ?_)
        rcases (by omega : t = 1 ∨ t = 2 ∨ 3 ≤ t) with rfl | rfl | ht3
        · rw [biseasonalSurplus_one, canonicalClaimSeq_succ]; omega
        · rw [biseasonalSurplus_two_canonical]; omega
        · obtain ⟨s, rfl⟩ : ∃ s, t = s + 2 := ⟨t - 2, by omega⟩
          rw [biseasonalSurplus_add_two_canonical (κ := 2) (by omega) s]
          exact mem_biseasonalFiniteSurvivalEvent.mp hS s (by omega) (by omega)
      · refine Or.inr ?_
        rcases (by omega : (ω 0 = u + 2 ∧ ω 1 = 0) ∨ (ω 0 = u + 2 ∧ ω 1 = 1) ∨
            (ω 0 = u + 3 ∧ ω 1 = 0)) with ⟨h0', h1'⟩ | ⟨h0', h1'⟩ | ⟨h0', h1'⟩
        · exact Or.inl ⟨⟨h0', h1'⟩, by simpa only [h0', h1'] using hS⟩
        · exact Or.inr (Or.inl ⟨⟨h0', h1'⟩, by simpa only [h0', h1'] using hS⟩)
        · exact Or.inr (Or.inr ⟨⟨h0', h1'⟩, by simpa only [h0', h1'] using hS⟩)
  have hC12 : Disjoint (C (u + 2) 1) (C (u + 3) 0) := Set.disjoint_left.mpr fun _ h1 h2 ↦ by
    injection h1.1 with ha _; injection h2.1 with ha' _; omega
  have hC0_12 : Disjoint (C (u + 2) 0) (C (u + 2) 1 ∪ C (u + 3) 0) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      injection h1.1 with ha hb; rcases h2 with h2 | h2 <;> { injection h2.1 with ha' hb'; omega }
  have hG_prob : P₀.real G = ∑ k ∈ Finset.range (u + 4),
      biseasonalFiniteSurvivalProb μX μY 2 (u + 4 - k) (T - 2) * natPMF (μX ∗ μY) k := by
    rw [measureReal_biUnion_finset_nat P₀ (Finset.range (u + 4)) hGk_disj fun k _ ↦ hGk_meas k]
    exact Finset.sum_congr rfl fun k _ ↦
      measureReal_pairSum_shiftTwo_survivalEvent μX μY k (u + 4 - k) (T - 2)
  have hD_prob : P₀.real D =
      natPMF μX (u + 2) * natPMF μY 0 * biseasonalFiniteSurvivalProb μX μY 2 2 (T - 2) +
        (natPMF μX (u + 2) * natPMF μY 1 + natPMF μX (u + 3) * natPMF μY 0) *
          biseasonalFiniteSurvivalProb μX μY 2 1 (T - 2) := by
    rw [measureReal_union hC0_12 ((hC_meas _ _).union (hC_meas _ _)),
      measureReal_union hC12 (hC_meas _ _)]; dsimp only [P₀, C, F, S₂]
    rw [measureReal_pair_shiftTwo_survivalEvent, measureReal_pair_shiftTwo_survivalEvent,
      measureReal_pair_shiftTwo_survivalEvent, show u + 4 - (u + 2 + 0) = 2 by omega,
      show u + 4 - (u + 2 + 1) = 1 by omega]; ring
  have hUD : P₀.real G = P₀.real E + P₀.real D := by
    rw [← hED_eq, measureReal_union hED_disj hD_meas]
  linarith [biseasonalFiniteSurvivalProb_def μX μY 2 u T]

/-- Two-step recurrence at horizon `T + 2` (`1 ≤ T`) avoiding truncated subtraction:
$\varphi(u, T + 2) = \sum_{k=0}^{u+3} \varphi(u + 4 - k, T) s_k - x_{u+2} y_0 \varphi(2, T)
- (x_{u+2} y_1 + x_{u+3} y_0) \varphi(1, T)$. -/
theorem biseasonalFiniteSurvivalProb_two_add_two (u : ℕ) {T : ℕ} (hT : 1 ≤ T) :
    biseasonalFiniteSurvivalProb μX μY 2 u (T + 2) =
      ∑ k ∈ Finset.range (u + 4),
          biseasonalFiniteSurvivalProb μX μY 2 (u + 4 - k) T * natPMF (μX ∗ μY) k -
        natPMF μX (u + 2) * natPMF μY 0 * biseasonalFiniteSurvivalProb μX μY 2 2 T -
        (natPMF μX (u + 2) * natPMF μY 1 + natPMF μX (u + 3) * natPMF μY 0) *
          biseasonalFiniteSurvivalProb μX μY 2 1 T := by
  simpa only [Nat.add_sub_cancel] using
    biseasonalFiniteSurvivalProb_two_of_three_le μX μY u (T := T + 2) (Nat.add_le_add_right hT 2)

/-- Reindexed `Finset.Icc 1 (u + 4)` form of the finite-time survival recurrence (`3 ≤ T`):
$\varphi(u, T) = \sum_{k=1}^{u+4} \varphi(k, T - 2) s_{u + 4 - k} - x_{u+2} y_0 \varphi(2, T - 2)
- (x_{u+2} y_1 + x_{u+3} y_0) \varphi(1, T - 2)$. -/
theorem biseasonalFiniteSurvivalProb_two_eq_sum_Icc (u : ℕ) {T : ℕ} (hT : 3 ≤ T) :
    biseasonalFiniteSurvivalProb μX μY 2 u T =
      ∑ k ∈ Finset.Icc 1 (u + 4),
          biseasonalFiniteSurvivalProb μX μY 2 k (T - 2) * natPMF (μX ∗ μY) (u + 4 - k) -
        natPMF μX (u + 2) * natPMF μY 0 * biseasonalFiniteSurvivalProb μX μY 2 2 (T - 2) -
        (natPMF μX (u + 2) * natPMF μY 1 + natPMF μX (u + 3) * natPMF μY 0) *
          biseasonalFiniteSurvivalProb μX μY 2 1 (T - 2) := by
  rw [biseasonalFiniteSurvivalProb_two_of_three_le μX μY u hT]
  congr 2
  refine Finset.sum_bij (fun j _ ↦ u + 4 - j) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega
  · intro i hi j hj hij; rw [Finset.mem_range] at hi hj; omega
  · intro k hk; rw [Finset.mem_Icc] at hk
    exact ⟨u + 4 - k, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj; rw [Finset.mem_range] at hj; rw [show u + 4 - (u + 4 - j) = j by omega]

end FiniteSurvivalProb

/-! ### Process-level finite-time survival corollaries on arbitrary probability spaces -/

section ProcessFiniteSurvival
variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μX μY : Measure ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- Process-level horizon `T = 1` survival identity at income rate `2`:
$P(W(1) > 0) = X(u + 1)$. -/
theorem IsBiseasonalClaimSeq.measureReal_finiteSurvivalEvent_one
    (hZ : IsBiseasonalClaimSeq Z μX μY P) (u : ℕ) :
    P.real (biseasonalFiniteSurvivalEvent u 2 1 Z) = natCDF μX (u + 1) := by
  have _ := hZ.isProbabilityMeasure_left; have _ := hZ.isProbabilityMeasure_right
  rw [hZ.measureReal_finiteSurvivalEvent, biseasonalFiniteSurvivalProb_two_one]

/-- Process-level horizon `T = 2` survival identity at income rate `2`:
$P(W(1) > 0 \cap W(2) > 0) = \sum_{k=0}^{u+1} x_k Y(u + 3 - k)$. -/
theorem IsBiseasonalClaimSeq.measureReal_finiteSurvivalEvent_two
    (hZ : IsBiseasonalClaimSeq Z μX μY P) (u : ℕ) :
    P.real (biseasonalFiniteSurvivalEvent u 2 2 Z) =
      ∑ k ∈ Finset.range (u + 2), natPMF μX k * natCDF μY (u + 3 - k) := by
  have _ := hZ.isProbabilityMeasure_left; have _ := hZ.isProbabilityMeasure_right
  rw [hZ.measureReal_finiteSurvivalEvent, biseasonalFiniteSurvivalProb_two_two]

/-- Process-level two-step recurrence for finite-time survival probabilities (`3 ≤ T`) at income
rate `2` on an arbitrary probability space. -/
theorem IsBiseasonalClaimSeq.measureReal_finiteSurvivalEvent_of_three_le
    (hZ : IsBiseasonalClaimSeq Z μX μY P) (u : ℕ) {T : ℕ} (hT : 3 ≤ T) :
    P.real (biseasonalFiniteSurvivalEvent u 2 T Z) =
      ∑ k ∈ Finset.range (u + 4),
          P.real (biseasonalFiniteSurvivalEvent (u + 4 - k) 2 (T - 2) Z) * natPMF (μX ∗ μY) k -
        natPMF μX (u + 2) * natPMF μY 0 * P.real (biseasonalFiniteSurvivalEvent 2 2 (T - 2) Z) -
        (natPMF μX (u + 2) * natPMF μY 1 + natPMF μX (u + 3) * natPMF μY 0) *
          P.real (biseasonalFiniteSurvivalEvent 1 2 (T - 2) Z) := by
  have _ := hZ.isProbabilityMeasure_left; have _ := hZ.isProbabilityMeasure_right
  simp_rw [hZ.measureReal_finiteSurvivalEvent]
  exact biseasonalFiniteSurvivalProb_two_of_three_le μX μY u hT

end ProcessFiniteSurvival

/-! ### Surplus integrability and even/odd-horizon expectation formulas -/

private lemma integrable_natCast_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {μ : Measure ℕ} (hX : HasLaw X μ P)
    (hμ : Integrable (fun m : ℕ ↦ (m : ℝ)) μ) : Integrable (fun ω ↦ (X ω : ℝ)) P := by
  rw [← hX.map_eq] at hμ
  exact (integrable_map_measure
    (by fun_prop : Measurable (fun m : ℕ ↦ (m : ℝ))).aestronglyMeasurable
    hX.aemeasurable).mp hμ

private lemma integral_natCast_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {μ : Measure ℕ} (hX : HasLaw X μ P) :
    (∫ ω, (X ω : ℝ) ∂P) = ∫ m : ℕ, (m : ℝ) ∂μ := by
  rw [← hX.map_eq, integral_map hX.aemeasurable
    (by fun_prop : Measurable (fun m : ℕ ↦ (m : ℝ))).aestronglyMeasurable]

section SurplusExpectation
variable {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ} {μX μY : Measure ℕ}
  {P : Measure Ω} [IsProbabilityMeasure P]

private lemma integrable_claim_succ (hZ : IsBiseasonalClaimSeq Z μX μY P)
    (hInt : Integrable (fun m : ℕ ↦ (m : ℝ)) (μX ∗ μY)) (k : ℕ) :
    Integrable (fun ω ↦ (Z (k + 1) ω : ℝ)) P := by
  have _ := hZ.isProbabilityMeasure_left; have _ := hZ.isProbabilityMeasure_right
  obtain ⟨hX, hY⟩ := (integrable_natCast_conv_iff μX μY).mp hInt
  refine integrable_natCast_of_hasLaw (hZ.hasLaw_succ k) ?_
  split_ifs <;> assumption

/-- When the two-season claim sum law `μX ∗ μY` has a finite first moment, the surplus `W(t)` is
Bochner integrable at every horizon `t : ℕ`. -/
theorem IsBiseasonalClaimSeq.integrable_biseasonalSurplus
    (hZ : IsBiseasonalClaimSeq Z μX μY P)
    (hInt : Integrable (fun m : ℕ ↦ (m : ℝ)) (μX ∗ μY)) (u κ t : ℕ) :
    Integrable (fun ω ↦ (biseasonalSurplus u κ Z t ω : ℝ)) P := by
  induction t with
  | zero =>
    have h0 : (fun ω ↦ (biseasonalSurplus u κ Z 0 ω : ℝ)) = fun _ ↦ (u : ℝ) := by
      ext ω; simp [biseasonalSurplus_zero]
    exact h0 ▸ integrable_const _
  | succ t ih =>
    have hstep : (fun ω ↦ (biseasonalSurplus u κ Z (t + 1) ω : ℝ)) =
        fun ω ↦ ((biseasonalSurplus u κ Z t ω : ℝ) + (κ : ℝ)) - (Z (t + 1) ω : ℝ) := by
      ext ω; rw [biseasonalSurplus_succ]; push_cast; rfl
    exact hstep ▸ (ih.add (integrable_const _)).sub (integrable_claim_succ hZ hInt t)

/-- Exact even-horizon surplus expectation formula:
$\mathbb{E}W(2t) = u + t(2\kappa - \mathbb{E}S)$. -/
theorem IsBiseasonalClaimSeq.integral_biseasonalSurplus_even
    (hZ : IsBiseasonalClaimSeq Z μX μY P)
    (hInt : Integrable (fun m : ℕ ↦ (m : ℝ)) (μX ∗ μY)) (u κ t : ℕ) :
    (∫ ω, (biseasonalSurplus u κ Z (2 * t) ω : ℝ) ∂P) =
      (u : ℝ) + (t : ℝ) * (2 * (κ : ℝ) - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) := by
  have _ := hZ.isProbabilityMeasure_left; have _ := hZ.isProbabilityMeasure_right
  obtain ⟨hX, hY⟩ := (integrable_natCast_conv_iff μX μY).mp hInt
  induction t with
  | zero => simp [biseasonalSurplus_zero]
  | succ t ih =>
    have hstep : (fun ω ↦ (biseasonalSurplus u κ Z (2 * (t + 1)) ω : ℝ)) =
        fun ω ↦ (((biseasonalSurplus u κ Z (2 * t) ω : ℝ) + 2 * (κ : ℝ)) -
          (Z (2 * t + 1) ω : ℝ)) - (Z (2 * (t + 1)) ω : ℝ) := by
      ext ω; rw [show 2 * (t + 1) = (2 * t + 1) + 1 by omega, biseasonalSurplus_succ,
        biseasonalSurplus_succ, show (2 * t + 1) + 1 = 2 * (t + 1) by omega]; push_cast; ring
    have hIW := hZ.integrable_biseasonalSurplus hInt u κ (2 * t)
    have hIWk : Integrable (fun ω ↦ (biseasonalSurplus u κ Z (2 * t) ω : ℝ) + 2 * (κ : ℝ)) P :=
      hIW.add (integrable_const _)
    have hIZ1 := integrable_natCast_of_hasLaw (hZ.hasLaw_odd t) hX
    have hIWkZ1 : Integrable (fun ω ↦
        ((biseasonalSurplus u κ Z (2 * t) ω : ℝ) + 2 * (κ : ℝ)) - (Z (2 * t + 1) ω : ℝ)) P :=
      hIWk.sub hIZ1
    rw [hstep, integral_sub hIWkZ1 (integrable_natCast_of_hasLaw (hZ.hasLaw_even t) hY),
      integral_sub hIWk hIZ1, integral_add hIW (integrable_const _), ih, integral_const,
      probReal_univ, one_smul, integral_natCast_of_hasLaw (hZ.hasLaw_odd t),
      integral_natCast_of_hasLaw (hZ.hasLaw_even t), integral_natCast_conv hX hY]
    push_cast; ring

/-- Exact odd-horizon surplus expectation formula at `2 * t + 1`:
$\mathbb{E}W(2t + 1) = u + \kappa - \mathbb{E}X + t(2\kappa - \mathbb{E}S)$. -/
theorem IsBiseasonalClaimSeq.integral_biseasonalSurplus_odd
    (hZ : IsBiseasonalClaimSeq Z μX μY P)
    (hInt : Integrable (fun m : ℕ ↦ (m : ℝ)) (μX ∗ μY)) (u κ t : ℕ) :
    (∫ ω, (biseasonalSurplus u κ Z (2 * t + 1) ω : ℝ) ∂P) =
      (u : ℝ) + (κ : ℝ) - (∫ m : ℕ, (m : ℝ) ∂μX) +
        (t : ℝ) * (2 * (κ : ℝ) - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) := by
  have _ := hZ.isProbabilityMeasure_left; have _ := hZ.isProbabilityMeasure_right
  obtain ⟨hX, _⟩ := (integrable_natCast_conv_iff μX μY).mp hInt
  have hstep : (fun ω ↦ (biseasonalSurplus u κ Z (2 * t + 1) ω : ℝ)) =
      fun ω ↦ ((biseasonalSurplus u κ Z (2 * t) ω : ℝ) + (κ : ℝ)) - (Z (2 * t + 1) ω : ℝ) := by
    ext ω; rw [biseasonalSurplus_succ]; push_cast; rfl
  have hIW := hZ.integrable_biseasonalSurplus hInt u κ (2 * t)
  have hIWk : Integrable (fun ω ↦ (biseasonalSurplus u κ Z (2 * t) ω : ℝ) + (κ : ℝ)) P :=
    hIW.add (integrable_const _)
  rw [hstep, integral_sub hIWk (integrable_natCast_of_hasLaw (hZ.hasLaw_odd t) hX),
    integral_add hIW (integrable_const _), hZ.integral_biseasonalSurplus_even hInt u κ t,
    integral_const, probReal_univ, one_smul, integral_natCast_of_hasLaw (hZ.hasLaw_odd t)]; ring

/-- Exact odd-horizon surplus expectation formula indexed by `2 * t - 1` (`1 ≤ t`):
$\mathbb{E}W(2t - 1) = u - \kappa + \mathbb{E}Y + t(2\kappa - \mathbb{E}S)$. -/
theorem IsBiseasonalClaimSeq.integral_biseasonalSurplus_two_mul_sub_one
    (hZ : IsBiseasonalClaimSeq Z μX μY P)
    (hInt : Integrable (fun m : ℕ ↦ (m : ℝ)) (μX ∗ μY)) (u κ : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    (∫ ω, (biseasonalSurplus u κ Z (2 * t - 1) ω : ℝ) ∂P) =
      (u : ℝ) - (κ : ℝ) + (∫ m : ℕ, (m : ℝ) ∂μY) +
        (t : ℝ) * (2 * (κ : ℝ) - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) := by
  have _ := hZ.isProbabilityMeasure_left; have _ := hZ.isProbabilityMeasure_right
  obtain ⟨hX, hY⟩ := (integrable_natCast_conv_iff μX μY).mp hInt
  rw [show 2 * t - 1 = 2 * (t - 1) + 1 by omega,
    hZ.integral_biseasonalSurplus_odd hInt u κ (t - 1), Nat.cast_sub ht,
    integral_natCast_conv hX hY]; ring

end SurplusExpectation

/-- Non-degenerate probability laws `μX, μY` on `ℕ` satisfying `HasNetProfitCondition μX μY` for
which at `u = 1, κ = 2, t = 1` the surplus expectation $\mathbb{E}W(2t - 1) = \mathbb{E}W(1)$
differs from $u + \kappa + \mathbb{E}X + t(2\kappa - \mathbb{E}S)$. -/
theorem exists_biseasonalLaw_integral_biseasonalSurplus_one_ne :
    ∃ μX μY : Measure ℕ, IsProbabilityMeasure μX ∧ IsProbabilityMeasure μY ∧
      0 < natPMF μX 0 ∧ 0 < natPMF μX 2 ∧ 0 < natPMF μY 0 ∧ 0 < natPMF μY 2 ∧
      HasNetProfitCondition μX μY ∧
      (∫ ω, (biseasonalSurplus 1 2 canonicalClaimSeq (2 * 1 - 1) ω : ℝ) ∂(biseasonalLaw μX μY)) ≠
        (1 : ℝ) + (2 : ℝ) + (∫ x : ℕ, (x : ℝ) ∂μX) +
          (1 : ℝ) * (2 * (2 : ℝ) - ∫ m : ℕ, (m : ℝ) ∂(μX ∗ μY)) := by
  let μ₀ : Measure ℕ := (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 + (2⁻¹ : ℝ≥0∞) • Measure.dirac 2
  have hprob : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀, ENNReal.inv_two_add_inv_two]⟩
  have hpmf0 : 0 < natPMF μ₀ 0 := by rw [natPMF_def, measureReal_def]; simp [μ₀]
  have hpmf2 : 0 < natPMF μ₀ 2 := by rw [natPMF_def, measureReal_def]; simp [μ₀]
  have hlint : (∫⁻ x : ℕ, (x : ℝ≥0∞) ∂μ₀) = 1 := by
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
      lintegral_dirac' _ (by fun_prop : Measurable fun x : ℕ ↦ (x : ℝ≥0∞)),
      lintegral_dirac' _ (by fun_prop : Measurable fun x : ℕ ↦ (x : ℝ≥0∞))]
    simp [ENNReal.inv_mul_cancel (a := (2 : ℝ≥0∞)) (by norm_num) (by norm_num)]
  have hlint_conv : (∫⁻ m : ℕ, (m : ℝ≥0∞) ∂(μ₀ ∗ μ₀)) = 2 := by
    rw [lintegral_natCast_conv μ₀ μ₀, hlint]; norm_num
  have hnpc : HasNetProfitCondition μ₀ μ₀ := by rw [hasNetProfitCondition_def, hlint_conv]; norm_num
  have hint0 := ((integrable_natCast_conv_iff μ₀ μ₀).mp hnpc.integrable).1
  have hint_eq0 : (∫ x : ℕ, (x : ℝ) ∂μ₀) = 1 := by
    rw [integral_natCast_eq_toReal_lintegral hint0, hlint]; norm_num
  have hint_eq_conv : (∫ m : ℕ, (m : ℝ) ∂(μ₀ ∗ μ₀)) = 2 := by
    rw [integral_natCast_eq_toReal_lintegral hnpc.integrable, hlint_conv]; norm_num
  refine ⟨μ₀, μ₀, hprob, hprob, hpmf0, hpmf2, hpmf0, hpmf2, hnpc, ?_⟩
  have hlhs := (isBiseasonalClaimSeq_canonicalClaimSeq μ₀ μ₀).integral_biseasonalSurplus_odd
    hnpc.integrable 1 2 0
  simp only [Nat.mul_zero, Nat.zero_add] at hlhs
  change (∫ ω, (biseasonalSurplus 1 2 canonicalClaimSeq 1 ω : ℝ) ∂(biseasonalLaw μ₀ μ₀)) ≠ _
  rw [hlhs, hint_eq0, hint_eq_conv]; norm_num

end Papers.arxiv_2104_14771
