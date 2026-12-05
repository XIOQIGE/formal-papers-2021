module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Vitalii Konarovskyi, "On Number of Particles in Coalescing-Fragmentating Wasserstein Dynamics",
arXiv:2102.10943v2 (submitted 2021-02-22, updated 2021-04-29),
https://arxiv.org/abs/2102.10943v2. Original paper copyright (c)
2021 Vitalii Konarovskyi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2102_10943.Auxiliary
public import Papers.arxiv_2102_10943.CoalescingLemma
public import Papers.arxiv_2102_10943.SupermartingaleStopping

import PaperLib.Probability.VariationalSPDE.CylindricalWiener

/-!
# Almost-Sure Finiteness for A.E. Time and Theorem 1.1 (`(i)`)

This module formalizes Equation `(3)` (`equ_finiteness_of_sharp_x`) and Part `(i)` of Theorem 1.1
(`thm_main_theorem`) from Sections 1 and 3 of Vitalii Konarovskyi's preprint *On Number of Particles
in Coalescing-Fragmentating Wasserstein Dynamics* (`arXiv:2102.10943`):

1. **Equation `(3)` (`equ_finiteness_of_sharp_x`)**: along every CFWD weak solution `X`, almost
   surely `♯X_t < ∞` for Lebesgue-almost all `t ∈ [0, ∞)`.
2. **Theorem 1.1 `(i)` (`thm_main_theorem_part1`)**: if `♯ξ = ∞`, then almost surely the random
   set `{t : ℝ≥0 | ♯X_t = ∞}` is dense in `[0, ∞)`.

## Main declarations

* `Papers.«arxiv-2102.10943».equ_finiteness_of_sharp_x`
* `Papers.«arxiv-2102.10943».thm_main_theorem_part1`

## Source correspondence

* `Konarovskyi.tex`, Section 1 (`equ_finiteness_of_sharp_x`,
  `thm_main_theorem` `(i)`) and Section 3 (proof of `(i)`).
-/

public section

noncomputable section

open Filter Set MeasureTheory
open scoped NNReal ENNReal Topology InnerProductSpace

namespace Papers.arxiv_2102_10943

private def ratToNNReal (q : ℚ) : ℝ≥0 := ⟨max (q : ℝ) 0, le_max_right _ _⟩

private lemma ratToNNReal_coe {q : ℚ} (hq : 0 ≤ q) : (ratToNNReal q : ℝ) = q :=
  max_eq_left (Rat.cast_nonneg.mpr hq)

private lemma exists_rat_Icc_of_open_inter_Icc {a b : ℝ≥0} (hab : a < b) {V : Set ℝ≥0}
    (hV : IsOpen V) {t₀ : ℝ≥0} (ht₀V : t₀ ∈ V) (ht₀Icc : t₀ ∈ Set.Icc a b) :
    ∃ q₁ q₂ : ℚ, 0 ≤ q₁ ∧ q₁ < q₂ ∧ a ≤ ratToNNReal q₁ ∧ ratToNNReal q₂ ≤ b ∧
      Set.Icc (ratToNNReal q₁) (ratToNNReal q₂) ⊆ V := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hV t₀ ht₀V
  have hlt : max (a : ℝ) ((t₀ : ℝ) - r) < min (b : ℝ) ((t₀ : ℝ) + r) := by
    have hab_r : (a : ℝ) < b := hab
    have ha_le : (a : ℝ) ≤ t₀ := ht₀Icc.1
    have hb_ge : (t₀ : ℝ) ≤ b := ht₀Icc.2
    exact max_lt (lt_min hab_r (by linarith)) (lt_min (by linarith) (by linarith))
  obtain ⟨q₁, hq1_gt, hq1_lt⟩ := exists_rat_btwn hlt
  obtain ⟨q₂, hq2_gt, hq2_lt⟩ := exists_rat_btwn hq1_lt
  have hq1_nn : 0 ≤ q₁ := Rat.cast_nonneg.mp (a.2.trans ((le_max_left _ _).trans hq1_gt.le))
  have hq2_nn : 0 ≤ q₂ := hq1_nn.trans (Rat.cast_lt.mp hq2_gt).le
  refine ⟨q₁, q₂, hq1_nn, Rat.cast_lt.mp hq2_gt, ?_, ?_, fun t ht ↦ hball ?_⟩
  · change (a : ℝ) ≤ ratToNNReal q₁
    rw [ratToNNReal_coe hq1_nn]
    exact (le_max_left _ _).trans hq1_gt.le
  · change (ratToNNReal q₂ : ℝ) ≤ b
    rw [ratToNNReal_coe hq2_nn]
    exact hq2_lt.le.trans (min_le_left _ _)
  · change |(t : ℝ) - (t₀ : ℝ)| < r
    have ht1 : (q₁ : ℝ) ≤ t := by
      have hle : (ratToNNReal q₁ : ℝ) ≤ t := ht.1
      rwa [ratToNNReal_coe hq1_nn] at hle
    have ht2 : (t : ℝ) ≤ q₂ := by
      have hle : (t : ℝ) ≤ ratToNNReal q₂ := ht.2
      rwa [ratToNNReal_coe hq2_nn] at hle
    have hlow : (t₀ : ℝ) - r < t := ((le_max_right _ _).trans_lt hq1_gt).trans_le ht1
    have hhigh : (t : ℝ) < (t₀ : ℝ) + r := ht2.trans_lt (hq2_lt.trans_le (min_le_right _ _))
    exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

/-- **Expected integrated particle count (`Konarovskyi.tex:133`)**: along every CFWD weak
solution `X`, `∫_0^t E[♯X_s] ds < ∞` for every `t : ℝ≥0`. -/
theorem lintegral_distinctValuesCount_lt_top {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ L2Unit} {g ξ : L2Monotone} {X : ℝ≥0 → Ω → L2Monotone}
    (hX : IsCFWDWeakSolution ℱ P β e g ξ X) (t : ℝ≥0) :
    (∫⁻ ω, (∫⁻ s : ℝ in Set.Icc (0 : ℝ) t,
      (distinctValuesCount (X s.toNNReal ω).1).toENNReal) ∂P) < ⊤ := by
  obtain ⟨_, _, _, _, I, hI_int, _⟩ := (isCFWDWeakSolution_iff ℱ P β e g ξ X).mp hX
  obtain ⟨Φ, hΦ, hΦ_eq⟩ := hI_int t
  have hae_inner :
      ∀ᵐ ω ∂P,
        (∫⁻ s : ℝ in Set.Icc (0 : ℝ) t,
          (distinctValuesCount (X s.toNNReal ω).1).toENNReal) =
        ENNReal.ofReal
          (∫ s in Set.Icc (0 : ℝ) t, (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) := by
    filter_upwards [hΦ_eq, hΦ.ae_integrableOn_hilbertSchmidtNorm_sq] with ω hω hω_int
    have hs_ae :
        (fun s : ℝ ↦ (distinctValuesCount (X s.toNNReal ω).1).toENNReal) =ᵐ[
          volume.restrict (Set.Icc (0 : ℝ) t)]
        fun s : ℝ ↦ ENNReal.ofReal ((Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc, hω] with s hs hs_eq
      have hsT : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.mpr hs.2
      have hhs : (projCLM (X s.toNNReal ω).1).IsHilbertSchmidt := by
        rw [← hs_eq]
        exact hΦ.isHilbertSchmidt hsT ω
      have hne : distinctValuesCount (X s.toNNReal ω).1 ≠ ⊤ :=
        (isHilbertSchmidt_projCLM_iff _).mp hhs
      have htoReal :
          ((distinctValuesCount (X s.toNNReal ω).1).toENNReal).toReal =
            (Φ s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
        rw [hs_eq, hilbertSchmidtNorm_sq_projCLM_eq_hilbertSchmidtEnergy_toReal]
      rw [← htoReal, ENNReal.ofReal_toReal (ENat.toENNReal_ne_top.mpr hne)]
    rw [lintegral_congr_ae hs_ae]
    exact (ofReal_integral_eq_lintegral_ofReal hω_int
      (Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
  rw [lintegral_congr_ae hae_inner,
    ← ofReal_integral_eq_lintegral_ofReal hΦ.integrable_integral_hilbertSchmidtNorm_sq
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
  exact ENNReal.ofReal_lt_top

/-- **Equation `(3)` (`equ_finiteness_of_sharp_x`)**: along every CFWD weak solution `X`, almost
surely `♯X_t < ∞` for Lebesgue-almost all `t ∈ [0, ∞)`. -/
theorem equ_finiteness_of_sharp_x {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ L2Unit} {g ξ : L2Monotone} {X : ℝ≥0 → Ω → L2Monotone}
    (hX : IsCFWDWeakSolution ℱ P β e g ξ X) :
    ∀ᵐ ω ∂P, ∀ᵐ s : ℝ ∂(volume.restrict (Set.Ici 0)),
      distinctValuesCount (X s.toNNReal ω).1 ≠ ⊤ := by
  obtain ⟨_, hXc, _, _, I, hI_int, _⟩ := (isCFWDWeakSolution_iff ℱ P β e g ξ X).mp hX
  have haeN (N : ℕ) :
      ∀ᵐ ω ∂P, ∀ᵐ s : ℝ ∂(volume.restrict (Set.Icc (0 : ℝ) (N : ℝ))),
        distinctValuesCount (X s.toNNReal ω).1 ≠ ⊤ := by
    obtain ⟨Φ, hΦ, hΦ_eq⟩ := hI_int (N : ℝ≥0)
    filter_upwards [hΦ_eq] with ω hω
    filter_upwards [ae_restrict_mem measurableSet_Icc, hω] with s hs hs_eq
    have hsT : s.toNNReal ≤ (N : ℝ≥0) := Real.toNNReal_le_iff_le_coe.mpr hs.2
    have hhs : (projCLM (X s.toNNReal ω).1).IsHilbertSchmidt := by
      rw [← hs_eq]
      exact hΦ.isHilbertSchmidt hsT ω
    exact (isHilbertSchmidt_projCLM_iff _).mp hhs
  filter_upwards [ae_all_iff.mpr haeN] with ω hω
  let S : Set ℝ := {s : ℝ | distinctValuesCount (X s.toNNReal ω).1 = ⊤}
  have hS_meas : MeasurableSet S := by
    have hlsc :
        LowerSemicontinuous (fun s : ℝ ↦ (distinctValuesCount (X s.toNNReal ω).1).toENNReal) :=
      lowerSemicontinuous_distinctValuesCount.comp ((hXc ω).comp continuous_real_toNNReal)
    have hS_eq :
        S = ⋂ n : ℕ, {s : ℝ | (n : ℝ≥0∞) < (distinctValuesCount (X s.toNNReal ω).1).toENNReal} := by
      ext s
      simp only [S, Set.mem_ofPred_eq, Set.mem_iInter]
      cases h : distinctValuesCount (X s.toNNReal ω).1 with
      | top =>
        simp only [ENat.toENNReal_top, true_iff]
        intro n
        exact ENNReal.natCast_lt_top n
      | coe m =>
        simp only [ENat.natCast_ne_top, ENat.toENNReal_coe, false_iff, not_forall, not_lt]
        exact ⟨m, le_rfl⟩
    rw [hS_eq]
    exact MeasurableSet.iInter fun n ↦ (hlsc.isOpen_preimage (n : ℝ≥0∞)).measurableSet
  have hS_ae : S = {s : ℝ | ¬ distinctValuesCount (X s.toNNReal ω).1 ≠ ⊤} := by
    ext s; simp [S]
  have hS_Icc (N : ℕ) : volume (S ∩ Set.Icc (0 : ℝ) N) = 0 := by
    have hres : (volume.restrict (Set.Icc (0 : ℝ) N)) S = 0 := by
      simpa only [hS_ae] using ae_iff.mp (hω N)
    rwa [Measure.restrict_apply hS_meas] at hres
  have hS_sub : S ∩ Set.Ici (0 : ℝ) ⊆ ⋃ N : ℕ, S ∩ Set.Icc (0 : ℝ) N := by
    rintro s ⟨hsS, hs0⟩
    obtain ⟨N, hN⟩ := exists_nat_ge s
    exact Set.mem_iUnion.mpr ⟨N, hsS, hs0, hN⟩
  have hS_Ici : volume (S ∩ Set.Ici (0 : ℝ)) = 0 :=
    measure_mono_null hS_sub (measure_iUnion_null hS_Icc)
  rw [← Measure.restrict_apply hS_meas] at hS_Ici
  exact ae_iff.mpr (by simpa only [← hS_ae] using hS_Ici)

private lemma false_of_constOn_pos_prob {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ L2Unit} {g ξ : L2Monotone} {X : ℝ≥0 → Ω → L2Monotone}
    (hX : IsCFWDWeakSolution ℱ P β e g ξ X)
    {u v : ℝ} (hu0 : 0 ≤ u) (huv : u < v) (hv1 : v ≤ 1)
    (hξ_pos : 0 < ⟪ξ.1, testStep u v⟫_ℝ) {a b : ℝ≥0} (hab : a < b)
    (hpos : 0 < P {ω | ∀ t ∈ Set.Icc a b,
      ∃ c : ℝ, ∀ x ∈ Set.Ioo u v, rightContVersion (X t ω).1 x = c}) : False := by
  classical
  have : TopologicalSpace.SeparableSpace L2Unit := separableSpace_L2Unit
  obtain ⟨hβ, hXc, _, _, _, _, _⟩ := (isCFWDWeakSolution_iff ℱ P β e g ξ X).mp hX
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  obtain ⟨I, hI_int, hIc, hae_eq1⟩ := hX.exists_stochasticIntegral_ae_forall
  let T : ℝ≥0 := b
  obtain ⟨Φ, hΦ, hΦ_eq⟩ := hI_int T
  let h : L2Unit := testStep u v
  let Ψ : ℝ≥0 → Ω → (L2Unit →L[ℝ] ℝ) := fun s ω ↦ (innerSL ℝ h).comp (Φ s ω)
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦ ⟪h, I t ω⟫_ℝ
  have hM : ProbabilityTheory.IsCylindricalHSWienerIntegral ℱ P β e T Ψ M :=
    ProbabilityTheory.IsCylindricalHSWienerIntegral.inner_const hβ h hΦ
  let M_min : ℝ≥0 → Ω → ℝ := fun t ω ↦ M (min t T) ω
  have hM_mart : Martingale M_min ℱ P :=
    ProbabilityTheory.IsCylindricalHSWienerIntegral.mart_min hβ hM
  have hM_cont (ω : Ω) : Continuous (M_min · ω) :=
    (continuous_const.inner (hIc ω)).comp (continuous_id.min continuous_const)
  let Q_raw : ℝ≥0 → Ω → ℝ := fun t ω ↦
    ∫ s in Set.Icc (0 : ℝ) ((min t T : ℝ≥0) : ℝ), (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2
  have hMQ_raw : Martingale (fun t ω ↦ M_min t ω ^ 2 - Q_raw t ω) ℱ P :=
    isCylindricalHSWienerIntegral_martingale_sq_sub_energy hβ hM
  let B : Set Ω := {ω | ¬ IntegrableOn
    (fun s : ℝ ↦ (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Set.Icc (0 : ℝ) T)}
  have hB_null : P B = 0 := ae_iff.mp hM.ae_integrableOn_hilbertSchmidtNorm_sq
  let N : Set Ω := MeasureTheory.toMeasurable P B
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable P B
  have hB_sub_N : B ⊆ N := subset_toMeasurable P B
  have hN_null : P N = 0 := (measure_toMeasurable B).trans hB_null
  have hN_F0 : MeasurableSet[ℱ 0] N := hβ.measurableSet_zero_of_null hN_meas hN_null
  let Q : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ N then 0 else Q_raw t ω
  have hQ_ae (t : ℝ≥0) : Q t =ᵐ[P] Q_raw t := by
    filter_upwards [compl_mem_ae_iff.mpr hN_null] with ω hωN
    dsimp only [Q]
    exact ite_eq_right fun h ↦ absurd h hωN
  have hQ_adp : StronglyAdapted ℱ Q := by
    intro t
    have hM_sm : StronglyMeasurable[ℱ t] (M_min t) :=
      (hM.hasContinuousSupMoment.stronglyAdapted (min_le_right t T)).mono
        (ℱ.mono (min_le_left t T))
    have hQ_raw_sm : StronglyMeasurable[ℱ t] (Q_raw t) := by
      have heq : Q_raw t = fun ω ↦ M_min t ω ^ 2 - (M_min t ω ^ 2 - Q_raw t ω) := by
        ext ω; ring
      rw [heq]
      exact (hM_sm.pow 2).sub (hMQ_raw.stronglyAdapted t)
    have hQ_ind : Q t = Nᶜ.indicator (Q_raw t) := by
      ext ω
      by_cases hω : ω ∈ N <;> simp [Q, hω]
    rw [hQ_ind]
    exact hQ_raw_sm.indicator (ℱ.mono bot_le N hN_F0).compl
  have hQc (ω : Ω) : Continuous (Q · ω) := by
    by_cases hω : ω ∈ N
    · have : (Q · ω) = fun _ ↦ 0 := by ext t; simp [Q, hω]
      rw [this]; exact continuous_const
    · have hInt : IntegrableOn
          (fun s : ℝ ↦ (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Set.Icc (0 : ℝ) T) :=
        by_contra fun hnot ↦ hω (hB_sub_N hnot)
      let g_int : ℝ → ℝ :=
        (Set.Icc (0 : ℝ) T).indicator fun s ↦ (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2
      have hg_int : Integrable g_int volume :=
        (integrable_indicator_iff measurableSet_Icc).mpr hInt
      have hprim :=
        intervalIntegral.continuous_primitive (fun _ _ ↦ hg_int.intervalIntegrable) 0
      have heq : (Q · ω) = fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..((min t T : ℝ≥0) : ℝ), g_int s := by
        ext t
        have h1 : Q t ω = Q_raw t ω := ite_eq_right fun h ↦ absurd h hω
        rw [h1]
        dsimp only [Q_raw]
        have h_rhs : ∫ s in (0 : ℝ)..((min t T : ℝ≥0) : ℝ), g_int s =
            ∫ s in Set.Ioc (0 : ℝ) ((min t T : ℝ≥0) : ℝ), g_int s :=
          intervalIntegral.integral_of_le (min t T).2
        rw [h_rhs, integral_Icc_eq_integral_Ioc]
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        have hsIcc : s ∈ Set.Icc (0 : ℝ) T :=
          ⟨hs.1.le, hs.2.trans (NNReal.coe_le_coe.mpr (min_le_right t T))⟩
        simp [g_int, hsIcc]
      rw [heq]
      exact hprim.comp (NNReal.continuous_coe.comp (continuous_id.min continuous_const))
  have hQm (ω : Ω) : Monotone (Q · ω) := by
    intro t₁ t₂ ht
    by_cases hω : ω ∈ N
    · simp [Q, hω]
    · have hInt : IntegrableOn
          (fun s : ℝ ↦ (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Set.Icc (0 : ℝ) T) :=
        by_contra fun hnot ↦ hω (hB_sub_N hnot)
      have h1 : Q t₁ ω = Q_raw t₁ ω := ite_eq_right fun h ↦ absurd h hω
      have h2 : Q t₂ ω = Q_raw t₂ ω := ite_eq_right fun h ↦ absurd h hω
      dsimp only
      rw [h1, h2]
      refine setIntegral_mono_set
        (hInt.mono_set (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr (min_le_right t₂ T))))
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (Set.Icc_subset_Icc_right
          (NNReal.coe_le_coe.mpr (min_le_min_right T ht))))
  have hQ_int (t : ℝ≥0) : Integrable (Q t) P := by
    have hM_sq : Integrable (fun ω ↦ M_min t ω ^ 2) P :=
      (hM.hasContinuousSupMoment.memLp_eval (min_le_right t T)).integrable_sq
    have hQ_raw_int : Integrable (Q_raw t) P := by
      have heq : Q_raw t = fun ω ↦ M_min t ω ^ 2 - (M_min t ω ^ 2 - Q_raw t ω) := by
        ext ω; ring
      rw [heq]
      exact hM_sq.sub (hMQ_raw.integrable t)
    exact hQ_raw_int.congr (hQ_ae t).symm
  have hMQ : Martingale (fun t ω ↦ M_min t ω ^ 2 - Q t ω) ℱ P := by
    refine hMQ_raw.congr (fun t ↦ ?_) fun t ↦ ?_
    · have hM_sm : StronglyMeasurable[ℱ t] (M_min t) :=
        (hM.hasContinuousSupMoment.stronglyAdapted (min_le_right t T)).mono
          (ℱ.mono (min_le_left t T))
      exact (hM_sm.pow 2).sub (hQ_adp t)
    · filter_upwards [hQ_ae t] with ω hω
      rw [hω]
  have hae_flat :=
    martingale_ae_forall_eq_of_sq_sub_martingale hM_mart hM_cont hQ_adp hQc hQm hQ_int hMQ hab.le
  let A : Set Ω := {ω | ∀ t ∈ Set.Icc a b,
    ∃ c : ℝ, ∀ x ∈ Set.Ioo u v, rightContVersion (X t ω).1 x = c}
  let S₁ : Set Ω := Nᶜ
  let S₂ : Set Ω := {ω | ∀ t : ℝ≥0, (X t ω).1 = g.1 + I t ω +
    ∫ s in Set.Icc (0 : ℝ) t, (ξ.1 - projCLM (X s.toNNReal ω).1 ξ.1)}
  let S₃ : Set Ω := {ω | Q b ω = Q a ω → ∀ t ∈ Set.Icc a b, M_min t ω = M_min a ω}
  let S₄ : Set Ω := {ω | ∀ᵐ s : ℝ ∂(volume.restrict (Set.Icc (0 : ℝ) T)),
    Φ s.toNNReal ω = projCLM (X s.toNNReal ω).1}
  let E_good : Set Ω := S₁ ∩ S₂ ∩ S₃ ∩ S₄
  have hE_full : P E_goodᶜ = 0 := by
    have h1 : P S₁ᶜ = 0 := by simpa [S₁] using hN_null
    have h2 : P S₂ᶜ = 0 := ae_iff.mp hae_eq1
    have h3 : P S₃ᶜ = 0 := ae_iff.mp hae_flat
    have h4 : P S₄ᶜ = 0 := ae_iff.mp hΦ_eq
    have hsub : E_goodᶜ ⊆ S₁ᶜ ∪ S₂ᶜ ∪ S₃ᶜ ∪ S₄ᶜ := fun ω hω ↦ by
      simp only [E_good, Set.mem_compl_iff, Set.mem_inter_iff, not_and] at hω
      by_cases h1' : ω ∈ S₁
      · by_cases h2' : ω ∈ S₂
        · by_cases h3' : ω ∈ S₃
          · exact Or.inr (hω ⟨⟨h1', h2'⟩, h3'⟩)
          · exact Or.inl (Or.inr h3')
        · exact Or.inl (Or.inl (Or.inr h2'))
      · exact Or.inl (Or.inl (Or.inl h1'))
    exact measure_mono_null hsub
      (measure_union_null (measure_union_null (measure_union_null h1 h2) h3) h4)
  have hAE_ne : (A ∩ E_good).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hsub : A ⊆ E_goodᶜ := fun ω hωA hωE ↦ by
      have : ω ∈ A ∩ E_good := ⟨hωA, hωE⟩
      rw [hemp] at this
      exact this
    exact hpos.ne' (le_antisymm ((measure_mono hsub).trans hE_full.le) bot_le)
  obtain ⟨ω, hωA, ⟨⟨hωN, hω_eq1⟩, hω_mart⟩, hω_Phi⟩ := hAE_ne
  have hωN' : ω ∉ N := hωN
  have hproj_zero (t : ℝ≥0) (ht : t ∈ Set.Icc a b) : projCLM (X t ω).1 h = 0 :=
    projCLM_testStep_eq_zero_of_constOn hu0 huv.le hv1 (hωA t ht)
  have hinner_zero (t : ℝ≥0) (ht : t ∈ Set.Icc a b) : ⟪h, (X t ω).1⟫_ℝ = 0 := by
    rw [real_inner_comm, ← projCLM_self (X t ω).2, inner_projCLM_left, hproj_zero t ht,
      inner_zero_right]
  have hQ_flat : Q b ω = Q a ω := by
    have hIntT : IntegrableOn
        (fun s : ℝ ↦ (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2) (Set.Icc (0 : ℝ) T) :=
      by_contra fun hnot ↦ hωN' (hB_sub_N hnot)
    have hdiff : Q b ω - Q a ω =
        ∫ s in Set.Ioc (a : ℝ) (b : ℝ), (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2 := by
      dsimp only [Q]
      rw [ite_eq_right fun h ↦ absurd h hωN', ite_eq_right fun h ↦ absurd h hωN']
      dsimp only [Q_raw]
      rw [min_eq_left (le_refl T), min_eq_left hab.le,
        integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
      have hunion : Set.Ioc (0 : ℝ) (b : ℝ) = Set.Ioc (0 : ℝ) a ∪ Set.Ioc a b :=
        (Set.Ioc_union_Ioc_eq_Ioc a.2 (NNReal.coe_le_coe.mpr hab.le)).symm
      rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hIntT.mono_set (Set.Ioc_subset_Icc_self.trans
          (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hab.le))))
        (hIntT.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left a.2)))]
      ring
    have hIoc_zero :
        ∫ s in Set.Ioc (a : ℝ) (b : ℝ), (Ψ s.toNNReal ω).hilbertSchmidtNorm ^ 2 = 0 := by
      refine integral_eq_zero_of_ae ?_
      have hae_Ioc :
          ∀ᵐ s : ℝ ∂(volume.restrict (Set.Ioc (a : ℝ) (b : ℝ))),
            Φ s.toNNReal ω = projCLM (X s.toNNReal ω).1 :=
        ae_restrict_of_ae_restrict_of_subset
          (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left a.2)) hω_Phi
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hae_Ioc] with s hs hs_eq
      have hs_Icc : s.toNNReal ∈ Set.Icc a b :=
        ⟨NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ (a.2.trans hs.1.le)]; exact hs.1.le),
         Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
      have hΨeq : Ψ s.toNNReal ω = (innerSL ℝ h).comp (projCLM (X s.toNNReal ω).1) := by
        dsimp only [Ψ]; rw [hs_eq]
      rw [hΨeq, hilbertSchmidtNorm_sq_innerSL_comp_projCLM, hproj_zero _ hs_Icc, norm_zero,
        zero_pow (by norm_num)]
      simp only [Pi.zero_apply]
    linarith
  have hM_eq : M b ω = M a ω := by
    have := hω_mart hQ_flat b ⟨hab.le, le_rfl⟩
    simp only [M_min, T, min_self, min_eq_left hab.le] at this
    exact this
  have hinner_eq1 (t : ℝ≥0) :
      ⟪h, (X t ω).1⟫_ℝ = ⟪h, g.1⟫_ℝ + M t ω +
        ∫ s in Set.Icc (0 : ℝ) t, ⟪h, ξ.1 - projCLM (X s.toNNReal ω).1 ξ.1⟫_ℝ := by
    have hint := integrableOn_sub_projCLM (hXc ω) ξ.1 0 t
    have hcomm := (innerSL ℝ h).integral_comp_comm hint
    have h1 := congrArg (fun z : L2Unit ↦ ⟪h, z⟫_ℝ) (hω_eq1 t)
    rw [inner_add_right, inner_add_right] at h1
    change _ = ⟪h, g.1⟫_ℝ + M t ω + (innerSL ℝ h) _ at h1
    rw [← hcomm] at h1
    simpa using h1
  have hdrift_diff :
      (∫ s in Set.Icc (0 : ℝ) (b : ℝ), ⟪h, ξ.1 - projCLM (X s.toNNReal ω).1 ξ.1⟫_ℝ) -
        ∫ s in Set.Icc (0 : ℝ) (a : ℝ), ⟪h, ξ.1 - projCLM (X s.toNNReal ω).1 ξ.1⟫_ℝ =
        ((b : ℝ) - a) * ⟪ξ.1, h⟫_ℝ := by
    have hint_b :
        IntegrableOn (fun s : ℝ ↦ ⟪h, ξ.1 - projCLM (X s.toNNReal ω).1 ξ.1⟫_ℝ)
          (Set.Icc (0 : ℝ) b) :=
      (innerSL ℝ h).integrable_comp (integrableOn_sub_projCLM (hXc ω) ξ.1 0 b)
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc]
    have hunion : Set.Ioc (0 : ℝ) (b : ℝ) = Set.Ioc (0 : ℝ) a ∪ Set.Ioc a b :=
      (Set.Ioc_union_Ioc_eq_Ioc a.2 (NNReal.coe_le_coe.mpr hab.le)).symm
    rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hint_b.mono_set (Set.Ioc_subset_Icc_self.trans
        (Set.Icc_subset_Icc_right (NNReal.coe_le_coe.mpr hab.le))))
      (hint_b.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left a.2))),
      add_sub_cancel_left]
    have hcongr :
        ∫ s in Set.Ioc (a : ℝ) (b : ℝ), ⟪h, ξ.1 - projCLM (X s.toNNReal ω).1 ξ.1⟫_ℝ =
          ∫ _ in Set.Ioc (a : ℝ) (b : ℝ), ⟪ξ.1, h⟫_ℝ := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hs_Icc : s.toNNReal ∈ Set.Icc a b :=
        ⟨NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ (a.2.trans hs.1.le)]; exact hs.1.le),
         Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
      rw [inner_sub_right, ← inner_projCLM_left, hproj_zero _ hs_Icc, inner_zero_left, sub_zero,
        real_inner_comm]
    rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real,
      Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hab.le))]
  have hb0 := hinner_zero b ⟨hab.le, le_rfl⟩
  have ha0 := hinner_zero a ⟨le_rfl, hab.le⟩
  rw [hinner_eq1 b] at hb0
  rw [hinner_eq1 a] at ha0
  have hprod_eq0 : ((b : ℝ) - a) * ⟪ξ.1, h⟫_ℝ = 0 := by linarith [hb0, ha0, hM_eq, hdrift_diff]
  have hpos_prod : 0 < ((b : ℝ) - a) * ⟪ξ.1, h⟫_ℝ :=
    mul_pos (sub_pos.mpr (NNReal.coe_lt_coe.mpr hab)) hξ_pos
  linarith

private lemma exists_accum_nonconst_of_distinctValuesCount_eq_top {ξ : L2Unit}
    (hξ : distinctValuesCount ξ = ⊤) :
    (∀ u₂ ∈ Set.Ioo (0 : ℝ) 1,
      ∃ x ∈ Set.Ioo 0 u₂, ∃ y ∈ Set.Ioo 0 u₂, rightContVersion ξ x ≠ rightContVersion ξ y) ∨
    (∀ u₁ ∈ Set.Ioo (0 : ℝ) 1,
      ∃ x ∈ Set.Ioo u₁ 1, ∃ y ∈ Set.Ioo u₁ 1, rightContVersion ξ x ≠ rightContVersion ξ y) ∨
    (∃ u₀ ∈ Set.Ioo (0 : ℝ) 1,
      (∀ u₁ ∈ Set.Ioo 0 u₀, ∃ x ∈ Set.Ioo u₁ u₀, ∃ y ∈ Set.Ioo u₁ u₀,
        rightContVersion ξ x ≠ rightContVersion ξ y) ∨
      (∀ u₂ ∈ Set.Ioo u₀ 1, ∃ x ∈ Set.Ioo u₀ u₂, ∃ y ∈ Set.Ioo u₀ u₂,
        rightContVersion ξ x ≠ rightContVersion ξ y)) := by
  by_contra hnot
  push Not at hnot
  obtain ⟨⟨u₂_0, hu₂_0, hconst0⟩, ⟨u₁_1, hu₁_1, hconst1⟩, hmid⟩ := hnot
  have hfin_nbhd (u : ℝ) (hu : u ∈ Set.Icc (0 : ℝ) 1) :
      ∃ U : Set ℝ, IsOpen U ∧ u ∈ U ∧ (rightContVersion ξ '' (U ∩ Set.Ioo 0 1)).Finite := by
    by_cases hu0 : u = 0
    · subst hu0
      refine ⟨Set.Ioo (-1) u₂_0, isOpen_Ioo, ⟨by norm_num, hu₂_0.1⟩, ?_⟩
      refine (Set.finite_singleton (rightContVersion ξ (u₂_0 / 2))).subset ?_
      rintro _ ⟨x, ⟨hxU, hx01⟩, rfl⟩
      exact hconst0 x ⟨hx01.1, hxU.2⟩ (u₂_0 / 2) ⟨half_pos hu₂_0.1, by linarith [hu₂_0.1]⟩
    · by_cases hu1 : u = 1
      · subst hu1
        refine ⟨Set.Ioo u₁_1 2, isOpen_Ioo, ⟨hu₁_1.2, by norm_num⟩, ?_⟩
        refine (Set.finite_singleton (rightContVersion ξ ((u₁_1 + 1) / 2))).subset ?_
        rintro _ ⟨x, ⟨hxU, hx01⟩, rfl⟩
        exact hconst1 x ⟨hxU.1, hx01.2⟩ ((u₁_1 + 1) / 2)
          ⟨by linarith [hu₁_1.2], by linarith [hu₁_1.2]⟩
      · have hu01 : u ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne hu.1 (Ne.symm hu0), lt_of_le_of_ne hu.2 hu1⟩
        obtain ⟨⟨u₁, hu₁, hconstL⟩, ⟨u₂, hu₂, hconstR⟩⟩ := hmid u hu01
        refine ⟨Set.Ioo u₁ u₂, isOpen_Ioo, ⟨hu₁.2, hu₂.1⟩, ?_⟩
        let S₀ : Set ℝ :=
          {rightContVersion ξ ((u₁ + u) / 2), rightContVersion ξ u,
            rightContVersion ξ ((u + u₂) / 2)}
        have hS₀ : S₀.Finite := by simp [S₀]
        refine hS₀.subset ?_
        rintro _ ⟨x, ⟨hxU, _⟩, rfl⟩
        rcases lt_trichotomy x u with hlt | rfl | hgt
        · left
          exact hconstL x ⟨hxU.1, hlt⟩ ((u₁ + u) / 2) ⟨by linarith [hu₁.2], by linarith [hu₁.2]⟩
        · right; left; rfl
        · right; right
          exact hconstR x ⟨hgt, hxU.2⟩ ((u + u₂) / 2) ⟨by linarith [hu₂.1], by linarith [hu₂.1]⟩
  have hfin_nbhd' (u : ℝ) :
      ∃ U : Set ℝ, IsOpen U ∧ (u ∈ Set.Icc (0 : ℝ) 1 → u ∈ U) ∧
        (rightContVersion ξ '' (U ∩ Set.Ioo 0 1)).Finite := by
    by_cases hu : u ∈ Set.Icc (0 : ℝ) 1
    · obtain ⟨U, h1, h2, h3⟩ := hfin_nbhd u hu
      exact ⟨U, h1, fun _ ↦ h2, h3⟩
    · exact ⟨∅, isOpen_empty, fun h ↦ absurd h hu, by simp⟩
  choose U hU_open huU hU_fin using hfin_nbhd'
  obtain ⟨F, hF⟩ := isCompact_Icc.elim_finite_subcover U hU_open fun u hu ↦
    Set.mem_iUnion.mpr ⟨u, huU u hu⟩
  have hsub : rightContVersion ξ '' Set.Ioo 0 1 ⊆
      ⋃ u ∈ F, rightContVersion ξ '' (U u ∩ Set.Ioo 0 1) := by
    rintro _ ⟨x, hx01, rfl⟩
    have hx_cov := hF ⟨hx01.1.le, hx01.2.le⟩
    simp only [Set.mem_iUnion, exists_prop] at hx_cov
    obtain ⟨u, huF, hxU⟩ := hx_cov
    exact Set.mem_biUnion huF ⟨x, ⟨hxU, hx01⟩, rfl⟩
  have hfin : (rightContVersion ξ '' Set.Ioo 0 1).Finite :=
    (F.finite_toSet.biUnion fun u _ ↦ hU_fin u).subset hsub
  exact (distinctValuesCount_eq_top_iff_infinite ξ).mp hξ hfin

private lemma exists_const_count_Icc_pos {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ L2Unit} {g ξ : L2Monotone} {X : ℝ≥0 → Ω → L2Monotone}
    (hX : IsCFWDWeakSolution ℱ P β e g ξ X) {a b : ℝ≥0} (hab : a < b)
    (hpos : 0 < P {ω | (⨆ t : Set.Icc a b, (distinctValuesCount (X t.1 ω).1).toENNReal) < ⊤}) :
    ∃ k₂ : ℕ, ∃ a₂ b₂ : ℝ≥0, 0 < k₂ ∧ a ≤ a₂ ∧ a₂ < b₂ ∧ b₂ ≤ b ∧
      0 < P {ω | ∀ t ∈ Set.Icc a₂ b₂, distinctValuesCount (X t ω).1 = k₂} := by
  have hXc : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω) :=
    ((isCFWDWeakSolution_iff ℱ P β e g ξ X).mp hX).2.1
  let QPair :=
    {p : ℚ × ℚ // 0 ≤ p.1 ∧ p.1 < p.2 ∧ a ≤ ratToNNReal p.1 ∧ ratToNNReal p.2 ≤ b}
  have : Countable QPair := Subtype.countable
  let E₁ : QPair × ℕ → Set Ω := fun qn ↦
    {ω | ∀ t ∈ Set.Icc (ratToNNReal qn.1.1.1) (ratToNNReal qn.1.1.2),
      distinctValuesCount (X t ω).1 ≤ qn.2}
  have hcov₁ :
      {ω | (⨆ t : Set.Icc a b, (distinctValuesCount (X t.1 ω).1).toENNReal) < ⊤} ⊆
        ⋃ qn : QPair × ℕ, E₁ qn := by
    intro ω hω
    have hfin (t : Set.Icc a b) : (distinctValuesCount (X t.1 ω).1).toENNReal < ⊤ :=
      (le_iSup (fun s : Set.Icc a b ↦ (distinctValuesCount (X s.1 ω).1).toENNReal) t).trans_lt hω
    let C : ℕ → Set (Set.Icc a b) := fun n ↦
      {t : Set.Icc a b | (distinctValuesCount (X t.1 ω).1).toENNReal ≤ n}
    have hC_closed (n : ℕ) : IsClosed (C n) := by
      have heq : C n = Subtype.val ⁻¹'
          {t : ℝ≥0 | t ∈ Set.Icc a b ∧ (distinctValuesCount (X t ω).1).toENNReal ≤ n} := by
        ext t; exact ⟨fun ht ↦ ⟨t.2, ht⟩, fun ht ↦ ht.2⟩
      rw [heq]
      exact (lem_closabilityofA ⟨fun t ↦ X t ω, hXc ω⟩ n a b).preimage continuous_subtype_val
    have hC_univ : (⋃ n : ℕ, C n) = Set.univ := by
      ext t
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, C, Set.mem_ofPred_eq]
      cases hd : distinctValuesCount (X t.1 ω).1 with
      | top =>
        exfalso
        have ht := hfin t
        simp [hd] at ht
      | coe m =>
        exact ⟨m, by simp⟩
    have : Nonempty (Set.Icc a b) := ⟨⟨a, le_rfl, hab.le⟩⟩
    obtain ⟨n, hInt⟩ := nonempty_interior_of_iUnion_of_closed hC_closed hC_univ
    obtain ⟨t₀, ht₀⟩ := hInt
    obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := C n))
    have ht₀_V : t₀.1 ∈ V := by
      change t₀ ∈ Subtype.val ⁻¹' V
      rw [hV_eq]
      exact ht₀
    obtain ⟨q₁, q₂, hq1_nn, hq12, haq1, hq2b, hsubV⟩ :=
      exists_rat_Icc_of_open_inter_Icc hab hV_open ht₀_V t₀.2
    refine Set.mem_iUnion.mpr ⟨(⟨(q₁, q₂), hq1_nn, hq12, haq1, hq2b⟩, n), fun t ht ↦ ?_⟩
    have ht_ab : t ∈ Set.Icc a b := ⟨haq1.trans ht.1, ht.2.trans hq2b⟩
    have ht_V : (⟨t, ht_ab⟩ : Set.Icc a b) ∈ Subtype.val ⁻¹' V := hsubV ht
    rw [hV_eq] at ht_V
    have ht_C : (⟨t, ht_ab⟩ : Set.Icc a b) ∈ C n := interior_subset ht_V
    exact ENat.toENNReal_le.mp ht_C
  have hex₁ : ∃ qn : QPair × ℕ, 0 < P (E₁ qn) := by
    by_contra hall
    push Not at hall
    have hall0 : ∀ qn, P (E₁ qn) = 0 := fun qn ↦ le_antisymm (hall qn) bot_le
    exact hpos.ne' (measure_mono_null hcov₁ (measure_iUnion_null hall0))
  obtain ⟨⟨⟨⟨r₁, r₂⟩, hr1_nn, hr12, har1, hr2b⟩, k₁⟩, hk₁_pos⟩ := hex₁
  let a₁ : ℝ≥0 := ratToNNReal r₁
  let b₁ : ℝ≥0 := ratToNNReal r₂
  have ha₁b₁ : a₁ < b₁ := by
    rw [← NNReal.coe_lt_coe, ratToNNReal_coe hr1_nn,
      ratToNNReal_coe (hr1_nn.trans hr12.le)]
    exact Rat.cast_lt.mpr hr12
  classical
  have hex_k : ∃ k : ℕ, 0 < P {ω | ∀ t ∈ Set.Icc a₁ b₁, distinctValuesCount (X t ω).1 ≤ k} :=
    ⟨k₁, hk₁_pos⟩
  let k₂ : ℕ := Nat.find hex_k
  have hk₂_pos : 0 < P {ω | ∀ t ∈ Set.Icc a₁ b₁, distinctValuesCount (X t ω).1 ≤ k₂} :=
    Nat.find_spec hex_k
  have hk₂_ne0 : 0 < k₂ := by
    by_contra h0
    have hk0 : k₂ = 0 := by omega
    simp only [hk0, Nat.cast_zero] at hk₂_pos
    have hemp : {ω | ∀ t ∈ Set.Icc a₁ b₁, distinctValuesCount (X t ω).1 ≤ (0 : ℕ∞)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
      refine ⟨a₁, ⟨le_rfl, ha₁b₁.le⟩, ?_⟩
      have h1 := distinctValuesCount_pos (X a₁ ω).1
      intro h0le
      have hle0 : (1 : ℕ∞) ≤ 0 := h1.trans h0le
      norm_num at hle0
    rw [hemp, measure_empty] at hk₂_pos
    exact lt_irrefl _ hk₂_pos
  have hk₂_prev0 :
      P {ω | ∀ t ∈ Set.Icc a₁ b₁, distinctValuesCount (X t ω).1 ≤ ((k₂ - 1 : ℕ) : ℕ∞)} = 0 := by
    have hle0 := not_lt.mp (Nat.find_min hex_k (Nat.sub_lt hk₂_ne0 Nat.one_pos))
    exact le_antisymm hle0 bot_le
  let G : Set Ω :=
    {ω | (∀ t ∈ Set.Icc a₁ b₁, distinctValuesCount (X t ω).1 ≤ k₂) ∧
      ¬ (∀ t ∈ Set.Icc a₁ b₁, distinctValuesCount (X t ω).1 ≤ ((k₂ - 1 : ℕ) : ℕ∞))}
  have hG_pos : 0 < P G := by
    by_contra h0
    have hG0 : P G = 0 := le_antisymm (not_lt.mp h0) bot_le
    let Prev : Set Ω :=
      {ω | ∀ t ∈ Set.Icc a₁ b₁, distinctValuesCount (X t ω).1 ≤ ((k₂ - 1 : ℕ) : ℕ∞)}
    have hsub : {ω | ∀ t ∈ Set.Icc a₁ b₁, distinctValuesCount (X t ω).1 ≤ k₂} ⊆ G ∪ Prev := by
      intro ω hω
      by_cases hprev : ω ∈ Prev
      · exact Or.inr hprev
      · exact Or.inl ⟨hω, hprev⟩
    have hle := (measure_mono hsub).trans (measure_union_le (μ := P) G Prev)
    have hPrev0 : P Prev = 0 := hk₂_prev0
    rw [hG0, hPrev0, add_zero] at hle
    exact hk₂_pos.not_ge hle
  let QPair₁ :=
    {p : ℚ × ℚ // 0 ≤ p.1 ∧ p.1 < p.2 ∧ a₁ ≤ ratToNNReal p.1 ∧ ratToNNReal p.2 ≤ b₁}
  have : Countable QPair₁ := Subtype.countable
  let E₂ : QPair₁ → Set Ω := fun q ↦
    {ω | ∀ t ∈ Set.Icc (ratToNNReal q.1.1) (ratToNNReal q.1.2),
      distinctValuesCount (X t ω).1 = k₂}
  have hcov₂ : G ⊆ ⋃ q : QPair₁, E₂ q := by
    rintro ω ⟨hω_le, hω_not⟩
    push Not at hω_not
    obtain ⟨t₀, ht₀, hgt⟩ := hω_not
    have hlsc :
        LowerSemicontinuous (fun t : ℝ≥0 ↦ (distinctValuesCount (X t ω).1).toENNReal) :=
      lowerSemicontinuous_distinctValuesCount.comp (hXc ω)
    let V : Set ℝ≥0 :=
      {t : ℝ≥0 | ((k₂ - 1 : ℕ) : ℝ≥0∞) < (distinctValuesCount (X t ω).1).toENNReal}
    have hV_open : IsOpen V := hlsc.isOpen_preimage ((k₂ - 1 : ℕ) : ℝ≥0∞)
    have ht₀V : t₀ ∈ V := by
      change ((k₂ - 1 : ℕ) : ℝ≥0∞) < (distinctValuesCount (X t₀ ω).1).toENNReal
      exact ENat.toENNReal_lt.mpr hgt
    obtain ⟨q₁, q₂, hq1_nn, hq12, ha1q1, hq2b1, hsubV⟩ :=
      exists_rat_Icc_of_open_inter_Icc ha₁b₁ hV_open ht₀V ht₀
    refine Set.mem_iUnion.mpr ⟨⟨(q₁, q₂), hq1_nn, hq12, ha1q1, hq2b1⟩, fun t ht ↦ ?_⟩
    have ht1 : distinctValuesCount (X t ω).1 ≤ k₂ := hω_le t ⟨ha1q1.trans ht.1, ht.2.trans hq2b1⟩
    have ht2 : ((k₂ - 1 : ℕ) : ℕ∞) < distinctValuesCount (X t ω).1 :=
      ENat.toENNReal_lt.mp (hsubV ht)
    cases hd : distinctValuesCount (X t ω).1 with
    | top =>
      rw [hd] at ht1
      simp at ht1
    | coe m =>
      rw [hd] at ht1 ht2
      have hm1 : m ≤ k₂ := Nat.cast_le.mp ht1
      have hm2 : k₂ - 1 < m := Nat.cast_lt.mp ht2
      congr 1
      omega
  have hex₂ : ∃ q : QPair₁, 0 < P (E₂ q) := by
    by_contra hall
    push Not at hall
    have hall0 : ∀ q, P (E₂ q) = 0 := fun q ↦ le_antisymm (hall q) bot_le
    exact hG_pos.ne' (measure_mono_null hcov₂ (measure_iUnion_null hall0))
  obtain ⟨⟨⟨q₁, q₂⟩, hq1_nn, hq12, ha1q1, hq2b1⟩, hq_pos⟩ := hex₂
  refine ⟨k₂, ratToNNReal q₁, ratToNNReal q₂, hk₂_ne0, har1.trans ha1q1, ?_, hq2b1.trans hr2b,
    hq_pos⟩
  rw [← NNReal.coe_lt_coe, ratToNNReal_coe hq1_nn, ratToNNReal_coe (hq1_nn.trans hq12.le)]
  exact Rat.cast_lt.mpr hq12

private lemma false_of_iSup_lt_top_pos {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ L2Unit} {g ξ : L2Monotone} {X : ℝ≥0 → Ω → L2Monotone}
    (hX : IsCFWDWeakSolution ℱ P β e g ξ X) (hξ : distinctValuesCount ξ.1 = ⊤)
    {a b : ℝ≥0} (hab : a < b)
    (hpos : 0 < P {ω | (⨆ t : Set.Icc a b, (distinctValuesCount (X t.1 ω).1).toENNReal) < ⊤}) :
    False := by
  have hXc : ∀ ω, Continuous (fun t : ℝ≥0 ↦ X t ω) :=
    ((isCFWDWeakSolution_iff ℱ P β e g ξ X).mp hX).2.1
  obtain ⟨k₂, a₂, b₂, hk₂_pos, _, ha₂b₂, _, hk₂_eq_pos⟩ := exists_const_count_Icc_pos hX hab hpos
  let G₂ : Set Ω := {ω | ∀ t ∈ Set.Icc a₂ b₂, distinctValuesCount (X t ω).1 = k₂}
  rcases exists_accum_nonconst_of_distinctValuesCount_eq_top hξ with
    h0_case | h1_case | ⟨u₀, hu₀, hmid_case⟩
  · let QTriple := {p : ℚ × ℚ × ℚ //
      0 < p.1 ∧ (p.1 : ℝ) < 1 ∧ 0 ≤ p.2.1 ∧ p.2.1 < p.2.2 ∧
      a₂ ≤ ratToNNReal p.2.1 ∧ ratToNNReal p.2.2 ≤ b₂}
    have : Countable QTriple := Subtype.countable
    let E₃ : QTriple → Set Ω := fun p ↦
      {ω | ∀ t ∈ Set.Icc (ratToNNReal p.1.2.1) (ratToNNReal p.1.2.2),
        ∃ c : ℝ, ∀ x ∈ Set.Ioo 0 (p.1.1 : ℝ), rightContVersion (X t ω).1 x = c}
    have hcov : G₂ ⊆ ⋃ p : QTriple, E₃ p := by
      intro ω hω
      obtain ⟨u₂, α, β, hu₂_pos, hu₂_lt1, haα, hαβ, hβb, hconst⟩ :=
        lem_coalescing_zero (f := ⟨fun t ↦ X t ω, hXc ω⟩) ha₂b₂ ⟨k₂, hω⟩
      obtain ⟨qu, hqu1, hqu2⟩ := exists_rat_btwn hu₂_pos
      obtain ⟨qα, qβ, hqα_nn, hqαβ, hαq, hqβ, _⟩ :=
        exists_rat_Icc_of_open_inter_Icc hαβ isOpen_univ (Set.mem_univ α) ⟨le_rfl, hαβ.le⟩
      refine Set.mem_iUnion.mpr ⟨⟨(qu, qα, qβ), Rat.cast_pos.mp hqu1,
        hqu2.trans hu₂_lt1, hqα_nn, hqαβ, haα.trans hαq, hqβ.trans hβb⟩, fun t ht ↦ ?_⟩
      obtain ⟨c, hc⟩ := hconst t ⟨hαq.trans ht.1, ht.2.trans hqβ⟩
      exact ⟨c, fun x hx ↦ hc x ⟨hx.1, hx.2.trans hqu2⟩⟩
    have hex : ∃ p : QTriple, 0 < P (E₃ p) := by
      by_contra hall
      push Not at hall
      exact hk₂_eq_pos.ne' (measure_mono_null hcov
        (measure_iUnion_null fun p ↦ le_antisymm (hall p) bot_le))
    obtain ⟨⟨⟨qu, qα, qβ⟩, hqu_pos, hqu_lt1, hqα_nn, hqαβ, _, _⟩, hE₃_pos⟩ := hex
    have hξ_pos : 0 < ⟪ξ.1, testStep 0 (qu : ℝ)⟫_ℝ :=
      inner_testStep_pos_of_strict ξ.2 le_rfl (Rat.cast_pos.mpr hqu_pos) hqu_lt1.le
        (h0_case (qu : ℝ) ⟨Rat.cast_pos.mpr hqu_pos, hqu_lt1⟩)
    have hq_lt : ratToNNReal qα < ratToNNReal qβ := by
      rw [← NNReal.coe_lt_coe, ratToNNReal_coe hqα_nn,
        ratToNNReal_coe (hqα_nn.trans hqαβ.le)]
      exact Rat.cast_lt.mpr hqαβ
    exact false_of_constOn_pos_prob hX le_rfl (Rat.cast_pos.mpr hqu_pos) hqu_lt1.le hξ_pos
      hq_lt hE₃_pos
  · let QTriple := {p : ℚ × ℚ × ℚ //
      0 < p.1 ∧ (p.1 : ℝ) < 1 ∧ 0 ≤ p.2.1 ∧ p.2.1 < p.2.2 ∧
      a₂ ≤ ratToNNReal p.2.1 ∧ ratToNNReal p.2.2 ≤ b₂}
    have : Countable QTriple := Subtype.countable
    let E₃ : QTriple → Set Ω := fun p ↦
      {ω | ∀ t ∈ Set.Icc (ratToNNReal p.1.2.1) (ratToNNReal p.1.2.2),
        ∃ c : ℝ, ∀ x ∈ Set.Ioo (p.1.1 : ℝ) 1, rightContVersion (X t ω).1 x = c}
    have hcov : G₂ ⊆ ⋃ p : QTriple, E₃ p := by
      intro ω hω
      obtain ⟨u₁, α, β, hu₁_pos, hu₁_lt1, haα, hαβ, hβb, hconst⟩ :=
        lem_coalescing_one (f := ⟨fun t ↦ X t ω, hXc ω⟩) ha₂b₂ ⟨k₂, hω⟩
      obtain ⟨qu, hqu1, hqu2⟩ := exists_rat_btwn hu₁_lt1
      obtain ⟨qα, qβ, hqα_nn, hqαβ, hαq, hqβ, _⟩ :=
        exists_rat_Icc_of_open_inter_Icc hαβ isOpen_univ (Set.mem_univ α) ⟨le_rfl, hαβ.le⟩
      refine Set.mem_iUnion.mpr ⟨⟨(qu, qα, qβ), Rat.cast_pos.mp (hu₁_pos.trans hqu1),
        hqu2, hqα_nn, hqαβ, haα.trans hαq, hqβ.trans hβb⟩, fun t ht ↦ ?_⟩
      obtain ⟨c, hc⟩ := hconst t ⟨hαq.trans ht.1, ht.2.trans hqβ⟩
      exact ⟨c, fun x hx ↦ hc x ⟨hqu1.le.trans hx.1.le, hx.2⟩⟩
    have hex : ∃ p : QTriple, 0 < P (E₃ p) := by
      by_contra hall
      push Not at hall
      exact hk₂_eq_pos.ne' (measure_mono_null hcov
        (measure_iUnion_null fun p ↦ le_antisymm (hall p) bot_le))
    obtain ⟨⟨⟨qu, qα, qβ⟩, hqu_pos, hqu_lt1, hqα_nn, hqαβ, _, _⟩, hE₃_pos⟩ := hex
    have hξ_pos : 0 < ⟪ξ.1, testStep (qu : ℝ) 1⟫_ℝ :=
      inner_testStep_pos_of_strict ξ.2 (Rat.cast_pos.mpr hqu_pos).le hqu_lt1 le_rfl
        (h1_case (qu : ℝ) ⟨Rat.cast_pos.mpr hqu_pos, hqu_lt1⟩)
    have hq_lt : ratToNNReal qα < ratToNNReal qβ := by
      rw [← NNReal.coe_lt_coe, ratToNNReal_coe hqα_nn,
        ratToNNReal_coe (hqα_nn.trans hqαβ.le)]
      exact Rat.cast_lt.mpr hqαβ
    exact false_of_constOn_pos_prob hX (Rat.cast_pos.mpr hqu_pos).le hqu_lt1 le_rfl hξ_pos
      hq_lt hE₃_pos
  · let QQuad := {p : (ℚ × ℚ) × (ℚ × ℚ) //
      0 < p.1.1 ∧ (p.1.1 : ℝ) < u₀ ∧ u₀ < p.1.2 ∧ (p.1.2 : ℝ) < 1 ∧
      0 ≤ p.2.1 ∧ p.2.1 < p.2.2 ∧ a₂ ≤ ratToNNReal p.2.1 ∧ ratToNNReal p.2.2 ≤ b₂}
    have : Countable QQuad := Subtype.countable
    let E₃ : QQuad → Set Ω := fun p ↦
      {ω | ∀ t ∈ Set.Icc (ratToNNReal p.1.2.1) (ratToNNReal p.1.2.2),
        (∃ c₁ : ℝ, ∀ x ∈ Set.Ioo (p.1.1.1 : ℝ) u₀, rightContVersion (X t ω).1 x = c₁) ∧
        (∃ c₂ : ℝ, ∀ x ∈ Set.Ioo u₀ (p.1.1.2 : ℝ), rightContVersion (X t ω).1 x = c₂)}
    have hcov : G₂ ⊆ ⋃ p : QQuad, E₃ p := by
      intro ω hω
      obtain ⟨u₁, u₂, α, β, hu₁_pos, hu₁_lt, hu₂_gt, hu₂_lt1, haα, hαβ, hβb, hconst⟩ :=
        lem_coalescing_interior (f := ⟨fun t ↦ X t ω, hXc ω⟩) ha₂b₂ ⟨k₂, hω⟩ hu₀
      obtain ⟨q₁, hq1_gt, hq1_lt⟩ := exists_rat_btwn hu₁_lt
      obtain ⟨q₂, hq2_gt, hq2_lt⟩ := exists_rat_btwn hu₂_gt
      obtain ⟨qα, qβ, hqα_nn, hqαβ, hαq, hqβ, _⟩ :=
        exists_rat_Icc_of_open_inter_Icc hαβ isOpen_univ (Set.mem_univ α) ⟨le_rfl, hαβ.le⟩
      refine Set.mem_iUnion.mpr ⟨⟨((q₁, q₂), (qα, qβ)),
        Rat.cast_pos.mp (hu₁_pos.trans hq1_gt), hq1_lt, hq2_gt, hq2_lt.trans hu₂_lt1,
        hqα_nn, hqαβ, haα.trans hαq, hqβ.trans hβb⟩, fun t ht ↦ ?_⟩
      obtain ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ := hconst t ⟨hαq.trans ht.1, ht.2.trans hqβ⟩
      exact ⟨⟨c₁, fun x hx ↦ hc₁ x ⟨hq1_gt.le.trans hx.1.le, hx.2⟩⟩,
        ⟨c₂, fun x hx ↦ hc₂ x ⟨hx.1.le, hx.2.trans hq2_lt⟩⟩⟩
    have hex : ∃ p : QQuad, 0 < P (E₃ p) := by
      by_contra hall
      push Not at hall
      exact hk₂_eq_pos.ne' (measure_mono_null hcov
        (measure_iUnion_null fun p ↦ le_antisymm (hall p) bot_le))
    obtain ⟨⟨⟨⟨q₁, q₂⟩, ⟨qα, qβ⟩⟩, hq1_pos, hq1_lt, hq2_gt, hq2_lt1, hqα_nn, hqαβ, _, _⟩,
      hE₃_pos⟩ := hex
    have hq_lt : ratToNNReal qα < ratToNNReal qβ := by
      rw [← NNReal.coe_lt_coe, ratToNNReal_coe hqα_nn,
        ratToNNReal_coe (hqα_nn.trans hqαβ.le)]
      exact Rat.cast_lt.mpr hqαβ
    rcases hmid_case with hL | hR
    · have hξ_pos : 0 < ⟪ξ.1, testStep (q₁ : ℝ) u₀⟫_ℝ :=
        inner_testStep_pos_of_strict ξ.2 (Rat.cast_pos.mpr hq1_pos).le hq1_lt hu₀.2.le
          (hL (q₁ : ℝ) ⟨Rat.cast_pos.mpr hq1_pos, hq1_lt⟩)
      have hposL : 0 < P {ω | ∀ t ∈ Set.Icc (ratToNNReal qα) (ratToNNReal qβ),
          ∃ c : ℝ, ∀ x ∈ Set.Ioo (q₁ : ℝ) u₀, rightContVersion (X t ω).1 x = c} :=
        lt_of_lt_of_le hE₃_pos (measure_mono fun ω hω t ht ↦ (hω t ht).1)
      exact false_of_constOn_pos_prob hX (Rat.cast_pos.mpr hq1_pos).le hq1_lt hu₀.2.le hξ_pos
        hq_lt hposL
    · have hξ_pos : 0 < ⟪ξ.1, testStep u₀ (q₂ : ℝ)⟫_ℝ :=
        inner_testStep_pos_of_strict ξ.2 hu₀.1.le hq2_gt hq2_lt1.le
          (hR (q₂ : ℝ) ⟨hq2_gt, hq2_lt1⟩)
      have hposR : 0 < P {ω | ∀ t ∈ Set.Icc (ratToNNReal qα) (ratToNNReal qβ),
          ∃ c : ℝ, ∀ x ∈ Set.Ioo u₀ (q₂ : ℝ), rightContVersion (X t ω).1 x = c} :=
        lt_of_lt_of_le hE₃_pos (measure_mono fun ω hω t ht ↦ (hω t ht).2)
      exact false_of_constOn_pos_prob hX hu₀.1.le hq2_gt hq2_lt1.le hξ_pos hq_lt hposR

/-- **Theorem 1.1 (`thm_main_theorem`), part `(i)`**: if `♯ξ = ∞`, then almost surely the random
set `{t : ℝ≥0 | ♯X_t = ∞}` is dense in `[0, ∞)`. -/
theorem thm_main_theorem_part1 {Ω κ : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : κ → ℝ≥0 → Ω → ℝ}
    {e : HilbertBasis κ ℝ L2Unit} {g ξ : L2Monotone} {X : ℝ≥0 → Ω → L2Monotone}
    (hX : IsCFWDWeakSolution ℱ P β e g ξ X) (hξ : distinctValuesCount ξ.1 = ⊤) :
    ∀ᵐ ω ∂P, Dense {t : ℝ≥0 | distinctValuesCount (X t ω).1 = ⊤} := by
  obtain ⟨hβ, hXc, hX_sm, _, _, _, _⟩ := (isCFWDWeakSolution_iff ℱ P β e g ξ X).mp hX
  have hXm : ∀ t : ℝ≥0, StronglyMeasurable (fun ω ↦ (X t ω).1) := fun t ↦
    (hX_sm t).mono (ℱ.le t)
  let QPair := {p : ℚ × ℚ // 0 ≤ p.1 ∧ p.1 < p.2}
  have : Countable QPair := Subtype.countable
  have hae_rat (p : QPair) :
      ∀ᵐ ω ∂P, ⨆ t : Set.Icc (ratToNNReal p.1.1) (ratToNNReal p.1.2),
        (distinctValuesCount (X t.1 ω).1).toENNReal = ⊤ := by
    have hlt_lt : ratToNNReal p.1.1 < ratToNNReal p.1.2 := by
      rw [← NNReal.coe_lt_coe, ratToNNReal_coe p.2.1,
        ratToNNReal_coe (p.2.1.trans p.2.2.le)]
      exact Rat.cast_lt.mpr p.2.2
    have hmeas : MeasurableSet
        {ω | (⨆ t : Set.Icc (ratToNNReal p.1.1) (ratToNNReal p.1.2),
          (distinctValuesCount (X t.1 ω).1).toENNReal) < ⊤} :=
      (measurable_iSup_distinctValuesCount_process hXm hXc hlt_lt.le) measurableSet_Iio
    have hzero : P {ω | (⨆ t : Set.Icc (ratToNNReal p.1.1) (ratToNNReal p.1.2),
        (distinctValuesCount (X t.1 ω).1).toENNReal) < ⊤} = 0 := by
      by_contra hne0
      exact false_of_iSup_lt_top_pos hX hξ hlt_lt (pos_iff_ne_zero.mpr hne0)
    filter_upwards [compl_mem_ae_iff.mpr hzero] with ω hω
    simpa [Set.mem_compl_iff, not_lt] using hω
  filter_upwards [ae_all_iff.mpr hae_rat] with ω hω
  rw [dense_iff_inter_open]
  intro U hU_open hU_ne
  obtain ⟨t₀, ht₀⟩ := hU_ne
  obtain ⟨q₁, q₂, hq1_nn, hq12, _, _, hsubU⟩ :=
    exists_rat_Icc_of_open_inter_Icc (lt_add_of_pos_right t₀ zero_lt_one) hU_open ht₀
      ⟨le_rfl, (lt_add_of_pos_right t₀ zero_lt_one).le⟩
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  let a : ℝ≥0 := ratToNNReal q₁
  let b : ℝ≥0 := ratToNNReal q₂
  have hab : a < b := by
    rw [← NNReal.coe_lt_coe, ratToNNReal_coe hq1_nn,
      ratToNNReal_coe (hq1_nn.trans hq12.le)]
    exact Rat.cast_lt.mpr hq12
  let C : ℕ → Set (Set.Icc a b) := fun n ↦
    {t : Set.Icc a b | (distinctValuesCount (X t.1 ω).1).toENNReal ≤ n}
  have hC_closed (n : ℕ) : IsClosed (C n) := by
    have heq : C n = Subtype.val ⁻¹'
        {t : ℝ≥0 | t ∈ Set.Icc a b ∧ (distinctValuesCount (X t ω).1).toENNReal ≤ n} := by
      ext t; exact ⟨fun ht ↦ ⟨t.2, ht⟩, fun ht ↦ ht.2⟩
    rw [heq]
    exact (lem_closabilityofA ⟨fun t ↦ X t ω, hXc ω⟩ n a b).preimage continuous_subtype_val
  have hC_univ : (⋃ n : ℕ, C n) = Set.univ := by
    ext t
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, C, Set.mem_ofPred_eq]
    have hnot_top : distinctValuesCount (X t.1 ω).1 ≠ ⊤ := fun htop ↦ by
      have hin : t.1 ∈ ({s : ℝ≥0 | distinctValuesCount (X s ω).1 = ⊤} ∩ U) :=
        ⟨htop, hsubU t.2⟩
      rw [Set.inter_comm, hemp] at hin
      exact hin
    cases hd : distinctValuesCount (X t.1 ω).1 with
    | top => exact absurd hd hnot_top
    | coe m => exact ⟨m, by simp⟩
  have : Nonempty (Set.Icc a b) := ⟨⟨a, le_rfl, hab.le⟩⟩
  obtain ⟨n, hInt⟩ := nonempty_interior_of_iUnion_of_closed hC_closed hC_univ
  obtain ⟨s₀, hs₀⟩ := hInt
  obtain ⟨V, hV_open, hV_eq⟩ := isOpen_induced_iff.mp (isOpen_interior (s := C n))
  have hs₀_V : s₀.1 ∈ V := by
    change s₀ ∈ Subtype.val ⁻¹' V
    rw [hV_eq]
    exact hs₀
  obtain ⟨r₁, r₂, hr1_nn, hr12, har1, hr2b, hsubV⟩ :=
    exists_rat_Icc_of_open_inter_Icc hab hV_open hs₀_V s₀.2
  have hsup_le :
      (⨆ t : Set.Icc (ratToNNReal r₁) (ratToNNReal r₂),
        (distinctValuesCount (X t.1 ω).1).toENNReal) ≤ n := by
    refine iSup_le fun t ↦ ?_
    have ht_ab : t.1 ∈ Set.Icc a b := ⟨har1.trans t.2.1, t.2.2.trans hr2b⟩
    have ht_V : (⟨t.1, ht_ab⟩ : Set.Icc a b) ∈ Subtype.val ⁻¹' V := hsubV t.2
    rw [hV_eq] at ht_V
    exact interior_subset ht_V
  have hsup_top := hω ⟨(r₁, r₂), hr1_nn, hr12⟩
  rw [hsup_top] at hsup_le
  exact absurd hsup_le (not_le.mpr (ENNReal.natCast_lt_top n))

end Papers.arxiv_2102_10943
