module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miguel Abadi, Vitor G. de Amorim, Sandro
   Gallo, "Potential well in Poincar\'e recurrence", arXiv:2101.12381 (v1),
   https://arxiv.org/abs/2101.12381, DOI: https://doi.org/10.3390/e23030379. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_12381.Setting
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.MarkovChain.Stationary

/-!
# Recurrence Bounds, Error Convergence, and Short-Return Estimates

Formalization in Lean with standard axioms of the Section 4.1 shortest-return upper bounds,
uniform error convergence, and short-return estimates from Abadi–de Amorim–Gallo
(`arXiv:2101.12381v1`).

## Main declarations

- **Shortest return upper bounds and uniform decay**:
  `shortestReturn_le_two_mul_of_psiThreshold_le`, `shortestReturn_le_neg_two_div_mul_log_add`,
  `tendsto_uniform_mul_shortestReturn_of_isProcessPsiMixing`,
  `tendsto_uniform_mul_shortestReturn_of_isSummableProcessPhiMixing`.
- **Uniform convergence of error terms**: `mul_shortestReturn_le_two_mul_psiError`,
  `tendsto_uniform_psiError`, `tendsto_uniform_phiError`,
  `tendsto_uniform_phiError_of_isSummableProcessPhiMixing`, `shortestReturn_le_of_completeGrammar`,
  `tendsto_uniform_phiError_of_completeGrammar`.
- **Short return bounds under $\psi$-mixing**: `escapingShortReturnsFinset`,
  `cond_measureReal_hittingTime_mem_escapingShortReturns_le`,
  `cond_measureReal_hittingTime_between_le`.

## Source correspondence

- Lemma `\ref{lemtau}`: `shortestReturn_le_two_mul_of_psiThreshold_le`,
  `shortestReturn_le_neg_two_div_mul_log_add`,
  `tendsto_uniform_mul_shortestReturn_of_isProcessPsiMixing`,
  `tendsto_uniform_mul_shortestReturn_of_isSummableProcessPhiMixing`.
- Remark `\ref{rem.error}`: `mul_shortestReturn_le_two_mul_psiError`, `tendsto_uniform_psiError`,
  `tendsto_uniform_phiError`, `tendsto_uniform_phiError_of_isSummableProcessPhiMixing`,
  `tendsto_uniform_phiError_of_completeGrammar`.
- Proposition `\ref{R(A)}`: `cond_measureReal_hittingTime_mem_escapingShortReturns_le`,
  `cond_measureReal_hittingTime_between_le`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

noncomputable section

namespace Papers.arxiv_2101_12381

/-! ### Shortest return upper bounds and uniform decay (`Lemma \ref{lemtau}`) -/

section ShortestReturnBounds

/-- Under a stationary $\psi$-mixing probability measure `μ`, for all `n ≥ psiThreshold μ` and
every `n`-word `w` with `μ (wordCylinder w) ≠ 0`, `shortestReturn μ (wordCylinder w) ≤ 2 * n`. -/
theorem shortestReturn_le_two_mul_of_psiThreshold_le {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    (hψ : ProbabilityTheory.IsProcessPsiMixing (coordProcess α) μ)
    {n : ℕ} (hn : psiThreshold μ ≤ n) (w : Fin n → α)
    (hA0 : μ (SymbolicDynamics.wordCylinder w) ≠ 0) :
    ProbabilityTheory.shortestReturn μ (SymbolicDynamics.wordCylinder w) ≤ 2 * n := by
  set A := SymbolicDynamics.wordCylinder w
  have hAm : MeasurableSet A := SymbolicDynamics.measurableSet_wordCylinder w
  have h2g := two_mul_psiMixingDelay_lt_psiThreshold hψ
  have hn1 : 1 ≤ n := by omega
  have hψ_lt := psiMixingCoeff_lt_one_of_psiThreshold_le hψ hn
  have hB_fut :
      MeasurableSet[ProbabilityTheory.processFutureSigma (coordProcess α) ((n - 1) + n)]
        ((TauCeti.Probability.shift α)^[2 * n] ⁻¹' A) :=
    ProbabilityTheory.processFutureSigma_anti (coordProcess α) (by omega) _
      (ProbabilityTheory.measurableSet_processFutureSigma_preimage_shift (2 * n) hAm)
  have hinter := ProbabilityTheory.le_measureReal_inter_psiMixingCoeff_mul
    (hψ_lt.trans ENNReal.one_lt_top)
    (ProbabilityTheory.measurableSet_processPastSigma_wordCylinder w) hB_fut
  rw [(measurePreserving_shift_iterate_of_isStationaryProcess hstat
    (2 * n)).measureReal_preimage hAm.nullMeasurableSet] at hinter
  have hApos : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
  have h1sub : 0 < 1 - (ProbabilityTheory.psiMixingCoeff (coordProcess α) μ n).toReal := by
    have := ENNReal.toReal_strict_mono ENNReal.one_ne_top hψ_lt; norm_num at this; linarith
  rw [ProbabilityTheory.shortestReturn_def]
  refine Nat.sInf_le ⟨by omega, ?_⟩
  rw [measureReal_def, ProbabilityTheory.cond_apply hAm μ, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def]
  exact mul_pos (inv_pos.mpr hApos) (lt_of_lt_of_le (mul_pos (mul_pos h1sub hApos) hApos) hinter)

private lemma tendsto_const_mul_exp_neg_atTop (K a : ℝ) (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ K * Real.exp (-a * (n : ℝ))) atTop (𝓝 0) := by
  simpa using (Real.tendsto_exp_atBot.comp
    (Tendsto.const_mul_atTop_of_neg (neg_neg_of_pos ha) tendsto_natCast_atTop_atTop)).const_mul K

private lemma tendsto_const_mul_nat_mul_exp_neg_atTop (K a : ℝ) (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ K * (n : ℝ) * Real.exp (-a * (n : ℝ))) atTop (𝓝 0) := by
  have hscaled := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
  rw [show (fun n : ℕ ↦ K * (n : ℝ) * Real.exp (-a * (n : ℝ))) =
      fun n : ℕ ↦ (K / a) * ((a * (n : ℝ)) ^ 1 * Real.exp (-(a * (n : ℝ)))) by
    ext n; rw [pow_one, show -a * (n : ℝ) = -(a * (n : ℝ)) by ring]; field_simp]
  simpa using hscaled.const_mul (K / a)

private lemma measureReal_biUnion_eq_sum_of_null_inter {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (S : Finset ℕ) (f : ℕ → Set Ω)
    (hf : ∀ j, MeasurableSet (f j))
    (hdisj : ∀ j1 ∈ S, ∀ j2 ∈ S, j1 ≠ j2 → μ.real (f j1 ∩ f j2) = 0) :
    μ.real (⋃ j ∈ S, f j) = ∑ j ∈ S, μ.real (f j) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    have hs_meas : MeasurableSet (⋃ j ∈ s, f j) :=
      MeasurableSet.biUnion (Finset.countable_toSet s) fun j _ ↦ hf j
    have hinter0 : μ.real (f a ∩ ⋃ j ∈ s, f j) = 0 := by
      rw [Set.inter_iUnion₂]
      exact le_antisymm ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_nonpos fun j hj ↦
        (hdisj a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj)
          (ne_of_mem_of_not_mem hj ha).symm).le)) measureReal_nonneg
    have hadd := measureReal_union_add_inter (μ := μ) (s := f a) hs_meas
      (measure_ne_top μ _) (measure_ne_top μ _)
    rw [hinter0, add_zero] at hadd
    rw [hadd, ih fun j1 hj1 j2 hj2 ↦
      hdisj j1 (Finset.mem_insert_of_mem hj1) j2 (Finset.mem_insert_of_mem hj2)]

private lemma gap_sq_mul_measureReal_le_sum_phiMixingCoeff {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α)
    (hA0 : μ (SymbolicDynamics.wordCylinder w) ≠ 0) :
    let A := SymbolicDynamics.wordCylinder w
    let G := ProbabilityTheory.shortestReturn μ A - n
    ((G : ℝ) * ((G : ℝ) + 1) / 2) * μ.real A ≤
      ∑ g ∈ Finset.Icc 1 G, ProbabilityTheory.phiMixingCoeff (coordProcess α) μ g := by
  intro A G
  have hAm : MeasurableSet A := SymbolicDynamics.measurableSet_wordCylinder w
  have hmp := measurePreserving_shift_of_isStationaryProcess hstat
  have hnull_shift : ∀ m : ℕ, 1 ≤ m → m < ProbabilityTheory.shortestReturn μ A →
      μ.real (A ∩ (TauCeti.Probability.shift α)^[m] ⁻¹' A) = 0 := by
    intro m hm1 hmτ
    have hcond0 : (μ[|A]).real ((TauCeti.Probability.shift α)^[m] ⁻¹' A) = 0 := by
      by_contra hne
      rw [ProbabilityTheory.shortestReturn_def] at hmτ
      exact not_le_of_gt hmτ (Nat.sInf_le ⟨hm1, lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)⟩)
    have hApos : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
    rw [measureReal_def, ProbabilityTheory.cond_apply hAm μ, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, mul_eq_zero] at hcond0
    exact hcond0.resolve_left (inv_ne_zero hApos.ne')
  have hterm : ∀ g ∈ Finset.Icc 1 G,
      ((G - g + 1 : ℕ) : ℝ) * μ.real A ≤
        ProbabilityTheory.phiMixingCoeff (coordProcess α) μ g := by
    intro g hg
    obtain ⟨hg1, hgG⟩ := Finset.mem_Icc.mp hg
    set I := Finset.Icc (n + g - 1) (n + G - 1)
    set B : Set (ℕ → α) := ⋃ j ∈ I, (TauCeti.Probability.shift α)^[j] ⁻¹' A
    have hB_fut : MeasurableSet[ProbabilityTheory.processFutureSigma (coordProcess α)
        ((n - 1) + g)] B :=
      MeasurableSet.biUnion (Finset.countable_toSet I) fun j hj ↦
        ProbabilityTheory.processFutureSigma_anti (coordProcess α)
          (by have := (Finset.mem_Icc.mp hj).1; omega) _
          (ProbabilityTheory.measurableSet_processFutureSigma_preimage_shift j hAm)
    have hAB0 : μ.real (A ∩ B) = 0 := by
      rw [Set.inter_iUnion₂]
      exact le_antisymm ((measureReal_biUnion_finset_le _ _).trans (Finset.sum_nonpos fun j hj ↦ by
        obtain ⟨hj1, hj2⟩ := Finset.mem_Icc.mp hj; exact (hnull_shift j (by omega) (by omega)).le))
        measureReal_nonneg
    have hpair : ∀ a b : ℕ, a ∈ I → b ∈ I → a < b →
        μ.real ((TauCeti.Probability.shift α)^[a] ⁻¹' A ∩
          (TauCeti.Probability.shift α)^[b] ⁻¹' A) = 0 := by
      intro a b ha hb hab
      obtain ⟨ha1, ha2⟩ := Finset.mem_Icc.mp ha
      obtain ⟨hb1, hb2⟩ := Finset.mem_Icc.mp hb
      have hpre : (TauCeti.Probability.shift α)^[a] ⁻¹' A ∩
          (TauCeti.Probability.shift α)^[b] ⁻¹' A =
          (TauCeti.Probability.shift α)^[a] ⁻¹'
            (A ∩ (TauCeti.Probability.shift α)^[b - a] ⁻¹' A) := by
        ext y; simp only [Set.mem_inter_iff, Set.mem_preimage]
        rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab.le]
      have hm_inter : MeasurableSet (A ∩ (TauCeti.Probability.shift α)^[b - a] ⁻¹' A) :=
        hAm.inter (hAm.preimage (TauCeti.Probability.measurable_shift_iterate _))
      rw [hpre, (hmp.iterate a).measureReal_preimage hm_inter.nullMeasurableSet]
      exact hnull_shift (b - a) (by omega) (by omega)
    have hB_meas : μ.real B = ((G - g + 1 : ℕ) : ℝ) * μ.real A := by
      rw [measureReal_biUnion_eq_sum_of_null_inter μ I
        (fun j ↦ (TauCeti.Probability.shift α)^[j] ⁻¹' A)
        (fun j ↦ hAm.preimage (TauCeti.Probability.measurable_shift_iterate j))
        (fun j1 hj1 j2 hj2 hne ↦ by
          rcases lt_or_gt_of_ne hne with hlt | hgt'
          · exact hpair j1 j2 hj1 hj2 hlt
          · rw [Set.inter_comm]; exact hpair j2 j1 hj2 hj1 hgt'),
        Finset.sum_congr rfl fun j _ ↦ (hmp.iterate j).measureReal_preimage hAm.nullMeasurableSet]
      have hcard : I.card = G - g + 1 := by dsimp [I]; rw [Nat.card_Icc]; omega
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
    have hphi := ProbabilityTheory.abs_cond_sub_le_phiMixingCoeff
      (ProbabilityTheory.measurableSet_processPastSigma_wordCylinder w) hAm hA0 hB_fut
    have hcond0 : (μ[|A]).real B = 0 := by
      rw [measureReal_def, ProbabilityTheory.cond_apply hAm μ, ENNReal.toReal_mul,
        ← measureReal_def, hAB0, mul_zero]
    rwa [hcond0, zero_sub, abs_neg, abs_of_nonneg measureReal_nonneg, hB_meas] at hphi
  refine le_trans ?_ (Finset.sum_le_sum hterm)
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ measureReal_nonneg
  have hnat : 2 * ∑ g ∈ Finset.Icc 1 G, (G - g + 1) = G * (G + 1) := by
    induction G with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), Nat.sub_self, zero_add]
      have hcongr : ∑ g ∈ Finset.Icc 1 m, (m + 1 - g + 1) =
          ∑ g ∈ Finset.Icc 1 m, ((m - g + 1) + 1) :=
        Finset.sum_congr rfl fun g hg ↦ by have := (Finset.mem_Icc.mp hg).2; omega
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
        Nat.add_sub_cancel, smul_eq_mul, mul_one]; linarith
  have hreal : (2 : ℝ) * ∑ g ∈ Finset.Icc 1 G, ((G - g + 1 : ℕ) : ℝ) =
      (G : ℝ) * ((G : ℝ) + 1) := by exact_mod_cast hnat
  linarith

/-- Under a stationary summably $\phi$-mixing probability measure `μ` with no single-letter
atoms (`∀ a, μ {y | y 0 = a} < 1`), there exists `n₂ ≥ 1` such that for all `n ≥ n₂` and all
`w : Fin n → α` with `μ (wordCylinder w) ≠ 0`, `μ.real (wordCylinder w) < 1` and
`shortestReturn μ (wordCylinder w) ≤ -2 / (μ.real (wordCylinder w) * Real.log (μ.real _)) + n`. -/
theorem shortestReturn_le_neg_two_div_mul_log_add {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    (hphi : ProbabilityTheory.IsSummableProcessPhiMixing (coordProcess α) μ)
    (hatom : ∀ a : α, μ {y | y 0 = a} < 1) :
    ∃ n₂ : ℕ, 1 ≤ n₂ ∧ ∀ (n : ℕ), n₂ ≤ n → ∀ (w : Fin n → α),
      μ (SymbolicDynamics.wordCylinder w) ≠ 0 →
      μ.real (SymbolicDynamics.wordCylinder w) < 1 ∧
      (ProbabilityTheory.shortestReturn μ (SymbolicDynamics.wordCylinder w) : ℝ) ≤
        -2 / (μ.real (SymbolicDynamics.wordCylinder w) *
          Real.log (μ.real (SymbolicDynamics.wordCylinder w))) + (n : ℝ) := by
  obtain ⟨C, _, c, hc, hexp⟩ := ProbabilityTheory.measureReal_wordCylinder_le_exp
    (by simpa [coordProcess_def] using hstat)
    (by simpa [coordProcess_def] using
      (ProbabilityTheory.isSummableProcessPhiMixing_iff.mp hphi).1) hatom
  set Φ : ℝ := ∑' k : ℕ, ProbabilityTheory.phiMixingCoeff (coordProcess α) μ (k + 1)
  have hΦ_nonneg : 0 ≤ Φ :=
    tsum_nonneg fun k ↦ ProbabilityTheory.phiMixingCoeff_nonneg (coordProcess α) μ (k + 1)
  set ε : ℝ := 2 / Real.sqrt (2 * Φ + 1)
  set δ' : ℝ := min 1 ((ε / 4) ^ 4)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((tendsto_order.1 (tendsto_const_mul_exp_neg_atTop C c hc)).2 δ' (by positivity))
  refine ⟨max N₀ 1, le_max_right N₀ 1, fun n hn w hA0 ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N₀ 1).trans hn
  set A := SymbolicDynamics.wordCylinder w
  have hApos : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
  have hAlt_δ' : μ.real A < δ' := (hexp n w).trans_lt (hN₀ n ((le_max_left N₀ 1).trans hn))
  have hAlt1 : μ.real A < 1 := hAlt_δ'.trans_le (min_le_left 1 _)
  have hAlt_pow : μ.real A < (ε / 4) ^ 4 := hAlt_δ'.trans_le (min_le_right 1 _)
  refine ⟨hAlt1, ?_⟩
  have hdenom_pos : 0 < μ.real A * (-Real.log (μ.real A)) :=
    mul_pos hApos (neg_pos.mpr (Real.log_neg hApos hAlt1))
  rcases le_or_gt (ProbabilityTheory.shortestReturn μ A) n with hle | hgt
  · have hpos_term : 0 ≤ -2 / (μ.real A * Real.log (μ.real A)) := by
      rw [show -2 / (μ.real A * Real.log (μ.real A)) =
        2 / (μ.real A * (-Real.log (μ.real A))) by ring]; positivity
    have : (ProbabilityTheory.shortestReturn μ A : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    linarith
  · set G : ℕ := ProbabilityTheory.shortestReturn μ A - n
    have hG_eq : (ProbabilityTheory.shortestReturn μ A : ℝ) = (G : ℝ) + (n : ℝ) := by
      exact_mod_cast (Nat.sub_add_cancel hgt.le).symm
    have hgap := gap_sq_mul_measureReal_le_sum_phiMixingCoeff hstat hn1 w hA0
    have hsum_Φ :
        ∑ g ∈ Finset.Icc 1 G, ProbabilityTheory.phiMixingCoeff (coordProcess α) μ g ≤ Φ := by
      have hshift_sum :
          ∑ g ∈ Finset.Icc 1 G, ProbabilityTheory.phiMixingCoeff (coordProcess α) μ g =
            ∑ k ∈ Finset.range G, ProbabilityTheory.phiMixingCoeff (coordProcess α) μ (k + 1) := by
        induction G with
        | zero => simp
        | succ m ih => rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), Finset.sum_range_succ, ih]
      rw [hshift_sum]
      exact (ProbabilityTheory.isSummableProcessPhiMixing_iff.mp hphi).2.sum_le_tsum
        (Finset.range G)
        (fun k _ ↦ ProbabilityTheory.phiMixingCoeff_nonneg (coordProcess α) μ (k + 1))
    have hG2 : (G : ℝ) ^ 2 * μ.real A ≤ 2 * Φ := by
      have : (G : ℝ) ^ 2 ≤ (G : ℝ) * ((G : ℝ) + 1) := by nlinarith
      nlinarith [hgap.trans hsum_Φ]
    have hsqrt_bd : Real.sqrt (μ.real A) * (-Real.log (μ.real A)) < ε := by
      set q : ℝ := Real.sqrt (Real.sqrt (μ.real A))
      have hq_pos : 0 < q := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hApos)
      have hq4 : q ^ 4 = μ.real A := by
        calc q ^ 4 = (q ^ 2) ^ 2 := by ring
          _ = (Real.sqrt (μ.real A)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
          _ = μ.real A := Real.sq_sqrt hApos.le
      have hneg_log_q : -Real.log q ≤ q⁻¹ := by
        have := Real.log_le_sub_one_of_pos (inv_pos.mpr hq_pos); rw [Real.log_inv] at this; linarith
      have hneg_log_A : -Real.log (μ.real A) ≤ 4 * q⁻¹ := by
        rw [← hq4, Real.log_pow]; push_cast; linarith
      have hq_lt : q < ε / 4 := lt_of_pow_lt_pow_left₀ 4 (by positivity) (hq4 ▸ hAlt_pow)
      calc Real.sqrt (μ.real A) * (-Real.log (μ.real A))
          ≤ q ^ 2 * (4 * q⁻¹) := by
            rw [← Real.sq_sqrt (Real.sqrt_nonneg _)]
            exact mul_le_mul_of_nonneg_left hneg_log_A (by positivity)
        _ = 4 * q := by field_simp
        _ < ε := by linarith
    have hG_le : (G : ℝ) ≤ -2 / (μ.real A * Real.log (μ.real A)) := by
      rw [show -2 / (μ.real A * Real.log (μ.real A)) =
        2 / (μ.real A * (-Real.log (μ.real A))) by ring, le_div_iff₀ hdenom_pos]
      have hG_sqrt : (G : ℝ) ≤ Real.sqrt ((2 * Φ + 1) / μ.real A) :=
        Real.le_sqrt_of_sq_le ((le_div_iff₀ hApos).mpr (by linarith))
      rw [Real.sqrt_div (by positivity)] at hG_sqrt
      have hsqrtA_pos : 0 < Real.sqrt (μ.real A) := Real.sqrt_pos.mpr hApos
      calc (G : ℝ) * (μ.real A * (-Real.log (μ.real A)))
          ≤ (Real.sqrt (2 * Φ + 1) / Real.sqrt (μ.real A)) *
              (Real.sqrt (μ.real A) * Real.sqrt (μ.real A) * (-Real.log (μ.real A))) := by
            rw [Real.mul_self_sqrt hApos.le]; exact mul_le_mul_of_nonneg_right hG_sqrt hdenom_pos.le
        _ = Real.sqrt (2 * Φ + 1) * (Real.sqrt (μ.real A) * (-Real.log (μ.real A))) := by
            field_simp
        _ ≤ Real.sqrt (2 * Φ + 1) * ε := mul_le_mul_of_nonneg_left hsqrt_bd.le (Real.sqrt_nonneg _)
        _ = 2 := by dsimp [ε]; field_simp
    linarith

/-- Uniform decay `μ.real (wordCylinder w) * shortestReturn μ (wordCylinder w) → 0` for
stationary $\psi$-mixing probability measures with no single-letter atoms. -/
theorem tendsto_uniform_mul_shortestReturn_of_isProcessPsiMixing {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    (hψ : ProbabilityTheory.IsProcessPsiMixing (coordProcess α) μ)
    (hatom : ∀ a : α, μ {y | y 0 = a} < 1) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ w : Fin n → α,
      μ (SymbolicDynamics.wordCylinder w) ≠ 0 →
      μ.real (SymbolicDynamics.wordCylinder w) *
        (ProbabilityTheory.shortestReturn μ (SymbolicDynamics.wordCylinder w) : ℝ) < ε := by
  obtain ⟨C, _, c, hc, hexp⟩ := ProbabilityTheory.measureReal_wordCylinder_le_exp
    (by simpa [coordProcess_def] using hstat)
    (by simpa [coordProcess_def] using hψ.isProcessPhiMixing) hatom
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((tendsto_order.1 (tendsto_const_mul_nat_mul_exp_neg_atTop (2 * C) c hc)).2 ε hε)
  refine ⟨max N₀ (psiThreshold μ), fun n hn w hA0 ↦ ?_⟩
  have hτ : (ProbabilityTheory.shortestReturn μ (SymbolicDynamics.wordCylinder w) : ℝ) ≤
      2 * (n : ℝ) := by
    exact_mod_cast shortestReturn_le_two_mul_of_psiThreshold_le hstat hψ
      ((le_max_right N₀ _).trans hn) w hA0
  calc μ.real (SymbolicDynamics.wordCylinder w) *
        (ProbabilityTheory.shortestReturn μ (SymbolicDynamics.wordCylinder w) : ℝ)
      ≤ (C * Real.exp (-c * (n : ℝ))) * (2 * (n : ℝ)) :=
          mul_le_mul (hexp n w) hτ (Nat.cast_nonneg _) (by positivity)
    _ = 2 * C * (n : ℝ) * Real.exp (-c * (n : ℝ)) := by ring
    _ < ε := hN₀ n ((le_max_left N₀ _).trans hn)

/-- Uniform decay `μ.real (wordCylinder w) * shortestReturn μ (wordCylinder w) → 0` for
stationary summably $\phi$-mixing probability measures with no single-letter atoms. -/
theorem tendsto_uniform_mul_shortestReturn_of_isSummableProcessPhiMixing {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    (hphi : ProbabilityTheory.IsSummableProcessPhiMixing (coordProcess α) μ)
    (hatom : ∀ a : α, μ {y | y 0 = a} < 1) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ w : Fin n → α,
      μ (SymbolicDynamics.wordCylinder w) ≠ 0 →
      μ.real (SymbolicDynamics.wordCylinder w) *
        (ProbabilityTheory.shortestReturn μ (SymbolicDynamics.wordCylinder w) : ℝ) < ε := by
  obtain ⟨C, hC, c, hc, hexp⟩ := ProbabilityTheory.measureReal_wordCylinder_le_exp
    (by simpa [coordProcess_def] using hstat)
    (by simpa [coordProcess_def] using
      (ProbabilityTheory.isSummableProcessPhiMixing_iff.mp hphi).1) hatom
  obtain ⟨n₂, _, hn₂⟩ := shortestReturn_le_neg_two_div_mul_log_add hstat hphi hatom
  have hbot : Tendsto (fun n : ℕ ↦ c * (n : ℝ) - Real.log C) atTop atTop :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc).atTop_add tendsto_const_nhds
  have hterm1 : Tendsto (fun n : ℕ ↦ 2 / (c * (n : ℝ) - Real.log C)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.div_atTop hbot
  have hsum_tend := by simpa using hterm1.add (tendsto_const_mul_nat_mul_exp_neg_atTop C c hc)
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.1 hsum_tend).2 ε hε)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((tendsto_order.1 (tendsto_const_mul_exp_neg_atTop C c hc)).2 1 zero_lt_one)
  refine ⟨max n₂ (max N₁ N₂), fun n hn w hA0 ↦ ?_⟩
  obtain ⟨hAlt1, hτ⟩ := hn₂ n ((le_max_left n₂ _).trans hn) w hA0
  set A := SymbolicDynamics.wordCylinder w
  have hApos : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
  have hmul_τ : μ.real A * (ProbabilityTheory.shortestReturn μ A : ℝ) ≤
      2 / (-Real.log (μ.real A)) + (n : ℝ) * μ.real A := by
    refine (mul_le_mul_of_nonneg_left hτ hApos.le).trans_eq ?_; field_simp
  have hlog_bd : c * (n : ℝ) - Real.log C ≤ -Real.log (μ.real A) := by
    have h1 := Real.log_le_log hApos (hexp n w)
    rw [Real.log_mul hC.ne' (Real.exp_ne_zero _), Real.log_exp] at h1; linarith
  have hpos_lin : 0 < c * (n : ℝ) - Real.log C := by
    have h1 := Real.log_neg (by positivity : 0 < C * Real.exp (-c * (n : ℝ)))
      (hN₂ n ((le_max_right N₁ N₂).trans ((le_max_right n₂ _).trans hn)))
    rw [Real.log_mul hC.ne' (Real.exp_ne_zero _), Real.log_exp] at h1; linarith
  have hdiv_le : 2 / (-Real.log (μ.real A)) ≤ 2 / (c * (n : ℝ) - Real.log C) :=
    div_le_div_of_nonneg_left (by norm_num) hpos_lin hlog_bd
  have hmul_exp : (n : ℝ) * μ.real A ≤ C * (n : ℝ) * Real.exp (-(c * (n : ℝ))) := by
    rw [show -(c * (n : ℝ)) = -c * (n : ℝ) by ring]
    exact (mul_le_mul_of_nonneg_left (hexp n w) (Nat.cast_nonneg n)).trans_eq (by ring)
  have hN1_lt := hN₁ n ((le_max_left N₁ N₂).trans ((le_max_right n₂ _).trans hn))
  linarith

end ShortestReturnBounds

/-! ### Uniform convergence of error terms (`Remark \ref{rem.error}`) -/

section ErrorConvergence

private lemma measureReal_wordSuffix_le_exp {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)} {C c : ℝ}
    (hexp : ∀ (m : ℕ) (u : Fin m → α),
      μ.real (SymbolicDynamics.wordCylinder u) ≤ C * Real.exp (-c * (m : ℝ)))
    {n : ℕ} (w : Fin n → α) (k : ℕ) :
    μ.real (wordSuffix w k) ≤ C * Real.exp (-c * ((min k n : ℕ) : ℝ)) := by
  rcases le_or_gt k n with hkn | hnk
  · rw [wordSuffix_of_le w hkn, Nat.min_eq_left hkn]; exact hexp k _
  · rw [wordSuffix_of_lt w hnk, Nat.min_eq_right hnk.le]; exact hexp n w

/-- For a stationary $\psi$-mixing probability measure `μ` and `n ≥ psiThreshold μ` with
`μ (wordCylinder w) ≠ 0`, `μ.real (wordCylinder w) * shortestReturn μ (wordCylinder w) ≤
2 * psiError μ w`. -/
theorem mul_shortestReturn_le_two_mul_psiError {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    (hψ : ProbabilityTheory.IsProcessPsiMixing (coordProcess α) μ)
    {n : ℕ} (hn : psiThreshold μ ≤ n) (w : Fin n → α)
    (hA0 : μ (SymbolicDynamics.wordCylinder w) ≠ 0) :
    μ.real (SymbolicDynamics.wordCylinder w) *
        (ProbabilityTheory.shortestReturn μ (SymbolicDynamics.wordCylinder w) : ℝ) ≤
      2 * psiError μ w := by
  set A := SymbolicDynamics.wordCylinder w
  set k := secondOrderReturnTime μ A - ProbabilityTheory.psiMixingDelay (coordProcess α) μ
  have hτ : (ProbabilityTheory.shortestReturn μ A : ℝ) ≤ 2 * (n : ℝ) := by
    exact_mod_cast shortestReturn_le_two_mul_of_psiThreshold_le hstat hψ hn w hA0
  have hsuf := measureReal_wordCylinder_le_wordSuffix hstat w k
  have hψ0 : 0 ≤ (ProbabilityTheory.psiMixingCoeff (coordProcess α) μ n).toReal :=
    ENNReal.toReal_nonneg
  rw [psiError_def]
  have hmul : (n : ℝ) * μ.real A ≤ (n : ℝ) * μ.real (wordSuffix w k) :=
    mul_le_mul_of_nonneg_left hsuf (Nat.cast_nonneg n)
  calc μ.real A * (ProbabilityTheory.shortestReturn μ A : ℝ)
      ≤ μ.real A * (2 * (n : ℝ)) := mul_le_mul_of_nonneg_left hτ measureReal_nonneg
    _ = 2 * ((n : ℝ) * μ.real A) := by ring
    _ ≤ 2 * ((n : ℝ) * μ.real (wordSuffix w k) +
          (ProbabilityTheory.psiMixingCoeff (coordProcess α) μ n).toReal) := by linarith

/-- Uniform convergence `psiError μ w → 0` for stationary $\psi$-mixing probability measures with
no single-letter atoms. -/
theorem tendsto_uniform_psiError {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    (hψ : ProbabilityTheory.IsProcessPsiMixing (coordProcess α) μ)
    (hatom : ∀ a : α, μ {y | y 0 = a} < 1) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ w : Fin n → α,
      μ (SymbolicDynamics.wordCylinder w) ≠ 0 → psiError μ w < ε := by
  have hphi := hψ.isProcessPhiMixing
  obtain ⟨C, hC, c, hc, hexp⟩ := ProbabilityTheory.measureReal_wordCylinder_le_exp
    (by simpa [coordProcess_def] using hstat) (by simpa [coordProcess_def] using hphi) hatom
  set g₀ := ProbabilityTheory.psiMixingDelay (coordProcess α) μ
  set C' : ℝ := C * Real.exp (c * (g₀ : ℝ))
  have hterm2 : Tendsto (fun n : ℕ ↦ (ProbabilityTheory.psiMixingCoeff (coordProcess α) μ n).toReal)
      atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp
        (ProbabilityTheory.isProcessPsiMixing_iff.mp hψ)
  have hsum_tend := (tendsto_const_mul_nat_mul_exp_neg_atTop C' (c / 2) (half_pos hc)).add hterm2
  rw [add_zero] at hsum_tend
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.1 hsum_tend).2 ε hε)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((tendsto_order.1 (tendsto_const_mul_exp_neg_atTop C c hc)).2 1 zero_lt_one)
  refine ⟨max (2 * g₀) (max N₁ N₂), fun n hn w hA0 ↦ ?_⟩
  have hn_2g : 2 * g₀ ≤ n := (le_max_left (2 * g₀) _).trans hn
  set A := SymbolicDynamics.wordCylinder w
  have hApos : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
  have hAlt1 : μ.real A < 1 :=
    (hexp n w).trans_lt (hN₂ n ((le_max_right N₁ N₂).trans ((le_max_right (2 * g₀) _).trans hn)))
  have h2nA : n + 1 ≤ 2 * secondOrderReturnTime μ A :=
    succ_le_two_mul_secondOrderReturnTime hstat w hA0
      (nonempty_escapingReturnSet_of_isProcessPhiMixing hstat hphi w hApos hAlt1)
  set k := secondOrderReturnTime μ A - g₀
  have hmin_ge : (n : ℝ) / 2 - (g₀ : ℝ) ≤ ((min k n : ℕ) : ℝ) := by
    rcases le_or_gt k n with hkn | hnk
    · rw [Nat.min_eq_left hkn]
      have h1 : (n : ℝ) ≤ 2 * (secondOrderReturnTime μ A : ℝ) := by
        exact_mod_cast (by omega : n ≤ _)
      have h2 : ((secondOrderReturnTime μ A - g₀ : ℕ) : ℝ) =
          (secondOrderReturnTime μ A : ℝ) - (g₀ : ℝ) := by rw [Nat.cast_sub (by omega)]
      dsimp [k]; linarith
    · rw [Nat.min_eq_right hnk.le]; linarith
  have hsuf_le : μ.real (wordSuffix w k) ≤ C' * Real.exp (-(c / 2) * (n : ℝ)) := by
    have hexp_eq : C * Real.exp (-c * ((n : ℝ) / 2 - (g₀ : ℝ))) =
        C' * Real.exp (-(c / 2) * (n : ℝ)) := by
      dsimp [C']; rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    exact (measureReal_wordSuffix_le_exp hexp w k).trans ((mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hmin_ge (neg_nonpos.mpr hc.le)))
      hC.le).trans_eq hexp_eq)
  rw [psiError_def]
  have hmul : (n : ℝ) * μ.real (wordSuffix w k) ≤ C' * (n : ℝ) * Real.exp (-(c / 2) * (n : ℝ)) :=
    (mul_le_mul_of_nonneg_left hsuf_le (Nat.cast_nonneg n)).trans_eq (by ring)
  linarith [hN₁ n ((le_max_left N₁ N₂).trans ((le_max_right (2 * g₀) _).trans hn))]

/-- Uniform convergence `phiError μ w → 0` for stationary $\phi$-mixing probability measures with
no single-letter atoms and uniform decay `μ.real (wordCylinder w) * shortestReturn μ _ → 0`. -/
theorem tendsto_uniform_phiError {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    (hphi : ProbabilityTheory.IsProcessPhiMixing (coordProcess α) μ)
    (hatom : ∀ a : α, μ {y | y 0 = a} < 1)
    (hunif : ∀ δ > 0, ∃ M : ℕ, ∀ n ≥ M, ∀ w : Fin n → α,
      μ (SymbolicDynamics.wordCylinder w) ≠ 0 →
      μ.real (SymbolicDynamics.wordCylinder w) *
        (ProbabilityTheory.shortestReturn μ (SymbolicDynamics.wordCylinder w) : ℝ) < δ) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ w : Fin n → α,
      μ (SymbolicDynamics.wordCylinder w) ≠ 0 → phiError μ w < ε := by
  obtain ⟨C, hC, c, hc, hexp⟩ := ProbabilityTheory.measureReal_wordCylinder_le_exp
    (by simpa [coordProcess_def] using hstat) (by simpa [coordProcess_def] using hphi) hatom
  have hb : Tendsto (fun n : ℕ ↦ ProbabilityTheory.phiMixingCoeff (coordProcess α) μ (n / 4))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro δ hδ
    have hphi' := ProbabilityTheory.isProcessPhiMixing_iff.mp hphi
    rw [Metric.tendsto_atTop] at hphi'
    obtain ⟨M, hM⟩ := hphi' δ hδ
    refine ⟨4 * (M + 1), fun n hn ↦ ?_⟩
    have hdiv : M + 1 ≤ n / 4 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
    have hle := ProbabilityTheory.phiMixingCoeff_antitone_on_pos (coordProcess α) μ
      (Nat.succ_pos M) hdiv
    have hM_lt := hM M le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg
      (ProbabilityTheory.phiMixingCoeff_nonneg (coordProcess α) μ (M + 1))] at hM_lt
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (ProbabilityTheory.phiMixingCoeff_nonneg (coordProcess α) μ (n / 4))]
    exact hle.trans_lt hM_lt
  have hbranch1 : Tendsto (fun n : ℕ ↦
      3 * C * (n : ℝ) * Real.exp (-(c / 4) * (n : ℝ)) +
        ProbabilityTheory.phiMixingCoeff (coordProcess α) μ (n / 4)) atTop (𝓝 0) := by
    simpa using (tendsto_const_mul_nat_mul_exp_neg_atTop (3 * C) (c / 4) (by positivity)).add hb
  have hphi_tend : Tendsto (fun n : ℕ ↦ ProbabilityTheory.phiMixingCoeff (coordProcess α) μ n)
      atTop (𝓝 0) := by
    rw [← tendsto_add_atTop_iff_nat 1]
    exact ProbabilityTheory.isProcessPhiMixing_iff.mp hphi
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp ((tendsto_order.1 hbranch1).2 ε hε)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp
    ((tendsto_order.1 (tendsto_const_mul_exp_neg_atTop C c hc)).2 1 zero_lt_one)
  obtain ⟨N₃, hN₃⟩ := hunif (ε / 4) (by positivity)
  obtain ⟨N₄, hN₄⟩ := eventually_atTop.mp ((tendsto_order.1 hphi_tend).2 (ε / 2) (by positivity))
  refine ⟨max 4 (max (max N₁ N₂) (max N₃ N₄)), fun n hn w hA0 ↦ ?_⟩
  have hn4 : 4 ≤ n := (le_max_left 4 _).trans hn
  have hn_rest := (le_max_right 4 _).trans hn
  have hn_N1 : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_left _ _).trans hn_rest)
  have hn_N2 : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_left _ _).trans hn_rest)
  have hn_N3 : N₃ ≤ n := (le_max_left N₃ N₄).trans ((le_max_right _ _).trans hn_rest)
  have hn_N4 : N₄ ≤ n := (le_max_right N₃ N₄).trans ((le_max_right _ _).trans hn_rest)
  set A := SymbolicDynamics.wordCylinder w
  set τ := ProbabilityTheory.shortestReturn μ A
  set nA := secondOrderReturnTime μ A
  have hApos : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
  have hAlt1 : μ.real A < 1 := (hexp n w).trans_lt (hN₂ n hn_N2)
  have hne := nonempty_escapingReturnSet_of_isProcessPhiMixing hstat hphi w hApos hAlt1
  have h2nA : n + 1 ≤ 2 * nA := succ_le_two_mul_secondOrderReturnTime hstat w hA0 hne
  have hτ_lt : τ < nA := shortestReturn_lt_secondOrderReturnTime hne
  rcases le_or_gt τ (2 * n) with hτ2n | h2nτ
  · set k : ℕ := (n + 3) / 4
    have hk1 : 1 ≤ k := by omega
    have hsuf_le : μ.real (wordSuffix w k) ≤ C * Real.exp (-(c / 4) * (n : ℝ)) := by
      rw [wordSuffix_of_le w (by omega)]
      have hn4_real : (n : ℝ) / 4 ≤ (k : ℝ) := by
        have h : (n : ℝ) ≤ 4 * (k : ℝ) := by exact_mod_cast (show n ≤ 4 * k by omega)
        linarith
      exact (hexp k _).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hC.le)
    have hphi_le := ProbabilityTheory.phiMixingCoeff_antitone_on_pos (coordProcess α) μ
      (by omega : 1 ≤ n / 4) (by omega : n / 4 ≤ nA - k)
    have hntau : (n : ℝ) + (τ : ℝ) ≤ 3 * (n : ℝ) := by
      have h : (τ : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hτ2n
      linarith
    have herr := phiError_le μ w hk1 (by omega : k ≤ nA)
    have hmul_le : ((n : ℝ) + (τ : ℝ)) * μ.real (wordSuffix w k) ≤
        3 * C * (n : ℝ) * Real.exp (-(c / 4) * (n : ℝ)) :=
      (mul_le_mul hntau hsuf_le measureReal_nonneg (by positivity)).trans_eq (by ring)
    linarith [hN₁ n hn_N1]
  · have hn1 : 1 ≤ n := by omega
    have herr := phiError_le μ w hn1 (by omega : n ≤ nA)
    rw [wordSuffix_self w] at herr
    have hntau : (n : ℝ) + (τ : ℝ) ≤ 2 * (τ : ℝ) := by
      have h : (n : ℝ) ≤ (τ : ℝ) := by exact_mod_cast (show n ≤ τ by omega)
      linarith
    have hmul_le : ((n : ℝ) + (τ : ℝ)) * μ.real A ≤ 2 * (μ.real A * (τ : ℝ)) :=
      (mul_le_mul_of_nonneg_right hntau measureReal_nonneg).trans_eq (by ring)
    have hphi_le := ProbabilityTheory.phiMixingCoeff_antitone_on_pos (coordProcess α) μ
      hn1 (by omega : n ≤ nA - n)
    linarith [hN₃ n hn_N3 w hA0, hN₄ n hn_N4]

/-- Uniform convergence `phiError μ w → 0` for stationary summably $\phi$-mixing probability
measures with no single-letter atoms. -/
theorem tendsto_uniform_phiError_of_isSummableProcessPhiMixing {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    (hphi : ProbabilityTheory.IsSummableProcessPhiMixing (coordProcess α) μ)
    (hatom : ∀ a : α, μ {y | y 0 = a} < 1) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ w : Fin n → α,
      μ (SymbolicDynamics.wordCylinder w) ≠ 0 → phiError μ w < ε :=
  tendsto_uniform_phiError hstat
    (ProbabilityTheory.isSummableProcessPhiMixing_iff.mp hphi).1 hatom
    (tendsto_uniform_mul_shortestReturn_of_isSummableProcessPhiMixing hstat hphi hatom)

/-- Under complete grammar (`∀ m u, μ (wordCylinder u) ≠ 0`), any nonempty cylinder `wordCylinder w`
of length `n ≥ 1` satisfies `shortestReturn μ (wordCylinder w) ≤ n`. -/
theorem shortestReturn_le_of_completeGrammar {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hcg : ∀ (m : ℕ) (u : Fin m → α), μ (SymbolicDynamics.wordCylinder u) ≠ 0)
    {n : ℕ} (hn1 : 1 ≤ n) (w : Fin n → α) :
    ProbabilityTheory.shortestReturn μ (SymbolicDynamics.wordCylinder w) ≤ n := by
  set A := SymbolicDynamics.wordCylinder w
  have hAm : MeasurableSet A := SymbolicDynamics.measurableSet_wordCylinder w
  have hApos : 0 < μ.real A := ENNReal.toReal_pos (hcg n w) (measure_ne_top μ A)
  let u : Fin (n + n) → α := fun i ↦
    if hi : i.val < n then w ⟨i.val, hi⟩ else w ⟨i.val - n, by omega⟩
  have hu_sub : SymbolicDynamics.wordCylinder u ⊆
      A ∩ (TauCeti.Probability.shift α)^[n] ⁻¹' A := by
    intro y hy
    refine ⟨SymbolicDynamics.mem_wordCylinder_iff.mpr fun i ↦ ?_, ?_⟩
    · simpa [u, dite_eq_left i.isLt] using
        SymbolicDynamics.mem_wordCylinder_iff.mp hy ⟨i.val, by omega⟩
    · simp only [A, Set.mem_preimage, SymbolicDynamics.mem_wordCylinder_iff,
        TauCeti.Probability.shift_iterate_apply]
      intro i
      have hi := SymbolicDynamics.mem_wordCylinder_iff.mp hy ⟨i.val + n, by omega⟩
      have hsub_idx : (⟨i.val + n - n, by omega⟩ : Fin n) = i :=
        Fin.ext (Nat.add_sub_cancel i.val n)
      dsimp [u] at hi; rwa [dite_eq_right (by omega), hsub_idx] at hi
  rw [ProbabilityTheory.shortestReturn_def]
  refine Nat.sInf_le ⟨hn1, ?_⟩
  rw [measureReal_def, ProbabilityTheory.cond_apply hAm μ, ENNReal.toReal_mul,
    ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def]
  exact mul_pos (inv_pos.mpr hApos)
    ((ENNReal.toReal_pos (hcg (n + n) u) (measure_ne_top μ _)).trans_le (measureReal_mono hu_sub))

/-- Uniform convergence `phiError μ w → 0` for stationary $\phi$-mixing probability measures with
no single-letter atoms and complete grammar. -/
theorem tendsto_uniform_phiError_of_completeGrammar {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    (hphi : ProbabilityTheory.IsProcessPhiMixing (coordProcess α) μ)
    (hatom : ∀ a : α, μ {y | y 0 = a} < 1)
    (hcg : ∀ (m : ℕ) (u : Fin m → α), μ (SymbolicDynamics.wordCylinder u) ≠ 0) :
    ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ w : Fin n → α,
      μ (SymbolicDynamics.wordCylinder w) ≠ 0 → phiError μ w < ε := by
  refine tendsto_uniform_phiError hstat hphi hatom ?_
  obtain ⟨C, _, c, hc, hexp⟩ := ProbabilityTheory.measureReal_wordCylinder_le_exp
    (by simpa [coordProcess_def] using hstat) (by simpa [coordProcess_def] using hphi) hatom
  intro δ hδ
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((tendsto_order.1 (tendsto_const_mul_nat_mul_exp_neg_atTop C c hc)).2 δ hδ)
  refine ⟨max N₀ 1, fun n hn w _ ↦ ?_⟩
  have hτ : (ProbabilityTheory.shortestReturn μ (SymbolicDynamics.wordCylinder w) : ℝ) ≤
      (n : ℝ) := by
    exact_mod_cast shortestReturn_le_of_completeGrammar hcg ((le_max_right N₀ 1).trans hn) w
  calc μ.real (SymbolicDynamics.wordCylinder w) *
        (ProbabilityTheory.shortestReturn μ (SymbolicDynamics.wordCylinder w) : ℝ)
      ≤ (C * Real.exp (-c * (n : ℝ))) * (n : ℝ) :=
          mul_le_mul (hexp n w) hτ (Nat.cast_nonneg _) (by positivity)
    _ = C * (n : ℝ) * Real.exp (-c * (n : ℝ)) := by ring
    _ < δ := hN₀ n ((le_max_left N₀ 1).trans hn)

end ErrorConvergence

/-! ### Short return bounds under $\psi$-mixing (`Proposition \ref{R(A)}`) -/

section ShortReturnBounds

/-- Finite set of escaping short return indices strictly below `n`. -/
def escapingShortReturnsFinset {α : Type*} [MeasurableSpace α]
    (μ : Measure (ℕ → α)) (A : Set (ℕ → α)) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico 1 n).filter (fun j ↦ j ∈ escapingReturnSet μ A)

/-- Definitional unfolding of `escapingShortReturnsFinset`. -/
lemma escapingShortReturnsFinset_def {α : Type*} [MeasurableSpace α]
    (μ : Measure (ℕ → α)) (A : Set (ℕ → α)) (n : ℕ) :
    escapingShortReturnsFinset μ A n =
      @Finset.filter ℕ (fun j ↦ j ∈ escapingReturnSet μ A) (Classical.decPred _)
        (Finset.Ico 1 n) := by rfl

/-- Membership equivalence between `escapingShortReturnsFinset` and `escapingShortReturns`. -/
@[simp, grind =]
lemma mem_escapingShortReturnsFinset_iff {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)} {A : Set (ℕ → α)} {n j : ℕ} :
    j ∈ escapingShortReturnsFinset μ A n ↔ j ∈ escapingShortReturns μ A n := by
  classical
  rw [escapingShortReturnsFinset_def, Finset.mem_filter, Finset.mem_Ico,
    mem_escapingShortReturns_iff]
  exact ⟨fun ⟨⟨_, hjn⟩, hj⟩ ↦ ⟨hj, hjn⟩,
    fun ⟨hj, hjn⟩ ↦ ⟨⟨(mem_escapingReturnSet_iff.mp hj).1, hjn⟩, hj⟩⟩

private lemma cond_measureReal_hittingTime_finset_le_of_biUnion {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)}
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (w : Fin n → α) (S : Finset ℕ) (m g : ℕ) (hmn : m ≤ n)
    (hlag : ∀ j ∈ S, (n - 1) + g ≤ j + (n - m)) {C D : ℝ} (hC : 0 ≤ C)
    (hcond : ∀ U : Set (ℕ → α),
      MeasurableSet[ProbabilityTheory.processFutureSigma (coordProcess α) ((n - 1) + g)] U →
      (μ[|SymbolicDynamics.wordCylinder w]).real U ≤ C * μ.real U + D) :
    let A := SymbolicDynamics.wordCylinder w
    (μ[|A]).real {y | ∃ j ∈ S, ProbabilityTheory.hittingTime A y = (j : ℕ∞)} ≤
      C * ((S.card : ℝ) * μ.real (wordSuffix w m)) + D := by
  intro A
  set U : Set (ℕ → α) :=
    ⋃ j ∈ S, (TauCeti.Probability.shift α)^[j + (n - m)] ⁻¹' wordSuffix w m
  have hsub : {y | ∃ j ∈ S, ProbabilityTheory.hittingTime A y = (j : ℕ∞)} ⊆ U := by
    intro y ⟨j, hj, hy⟩
    have hySuf := wordCylinder_subset_preimage_shift_wordSuffix_of_le w hmn
      (ProbabilityTheory.hittingTime_eq_iff.mp hy).2.1
    simp only [Set.mem_preimage, ← Function.iterate_add_apply, Nat.add_comm (n - m) j] at hySuf
    exact Set.mem_iUnion₂.mpr ⟨j, hj, hySuf⟩
  have hU_fut : MeasurableSet[ProbabilityTheory.processFutureSigma (coordProcess α) ((n - 1) + g)]
      U :=
    MeasurableSet.biUnion (Finset.countable_toSet S) fun j hj ↦
      ProbabilityTheory.processFutureSigma_anti (coordProcess α) (hlag j hj) _
        (measurableSet_processFutureSigma_wordSuffix (j + (n - m)) w m)
  have hU_le : μ.real U ≤ (S.card : ℝ) * μ.real (wordSuffix w m) := by
    refine (measureReal_biUnion_finset_le _ _).trans_eq ?_
    have hmp := measurePreserving_shift_of_isStationaryProcess hstat
    rw [Finset.sum_congr rfl fun j _ ↦ (hmp.iterate (j + (n - m))).measureReal_preimage
      (measurableSet_wordSuffix w m).nullMeasurableSet]
    simp [nsmul_eq_mul]
  exact (measureReal_mono hsub (measure_ne_top (μ[|A]) U)).trans
    ((hcond U hU_fut).trans (add_le_add_left (mul_le_mul_of_nonneg_left hU_le hC) D))

lemma cond_measureReal_hittingTime_finset_le_psi {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    (hψ : ProbabilityTheory.IsProcessPsiMixing (coordProcess α) μ)
    {n : ℕ} (w : Fin n → α) (S : Finset ℕ) (m : ℕ) (hmn : m ≤ n)
    (hlag : ∀ j ∈ S, (n - 1) + (ProbabilityTheory.psiMixingDelay (coordProcess α) μ + 1) ≤
      j + (n - m)) :
    let A := SymbolicDynamics.wordCylinder w
    (μ[|A]).real {y | ∃ j ∈ S, ProbabilityTheory.hittingTime A y = (j : ℕ∞)} ≤
      psiMixingConst μ * (S.card : ℝ) * μ.real (wordSuffix w m) := by
  intro A
  have h1 := cond_measureReal_hittingTime_finset_le_of_biUnion hstat w S m
    (ProbabilityTheory.psiMixingDelay (coordProcess α) μ + 1) hmn hlag (psiMixingConst_pos μ).le
    (D := 0) fun U hU_fut ↦ by
      rw [add_zero, psiMixingConst_def]
      exact ProbabilityTheory.cond_measureReal_le_psiMixingCoeff_mul
        hψ.psiMixingCoeff_delay_succ_lt_top
        (ProbabilityTheory.measurableSet_processPastSigma_wordCylinder w)
        (SymbolicDynamics.measurableSet_wordCylinder w) hU_fut
  dsimp only at h1; linarith

lemma cond_measureReal_hittingTime_finset_le_phi {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {n : ℕ} (w : Fin n → α) (hA0 : μ (SymbolicDynamics.wordCylinder w) ≠ 0)
    (S : Finset ℕ) (m g : ℕ) (hmn : m ≤ n)
    (hlag : ∀ j ∈ S, (n - 1) + g ≤ j + (n - m)) :
    let A := SymbolicDynamics.wordCylinder w
    (μ[|A]).real {y | ∃ j ∈ S, ProbabilityTheory.hittingTime A y = (j : ℕ∞)} ≤
      (S.card : ℝ) * μ.real (wordSuffix w m) +
        ProbabilityTheory.phiMixingCoeff (coordProcess α) μ g := by
  have h1 := cond_measureReal_hittingTime_finset_le_of_biUnion hstat w S m g hmn hlag zero_le_one
    (D := ProbabilityTheory.phiMixingCoeff (coordProcess α) μ g) fun U hU_fut ↦ by
      have hphi : (μ[|SymbolicDynamics.wordCylinder w]).real U ≤
          μ.real U + ProbabilityTheory.phiMixingCoeff (coordProcess α) μ g :=
        sub_le_iff_le_add'.mp (abs_le.mp (ProbabilityTheory.abs_cond_sub_le_phiMixingCoeff
          (ProbabilityTheory.measurableSet_processPastSigma_wordCylinder w)
          (SymbolicDynamics.measurableSet_wordCylinder w) hA0 hU_fut)).2
      simpa using hphi
  simpa using h1

/-- When `¬ μ.real A < 1` under a stationary probability measure `μ`, `μ.real A = 1`,
`shortestReturn μ A = 1`, `potentialWell μ A = 0`, `escapingReturnSet μ A = ∅`, and
`(μ[|A]).real (hittingTimeGtReal A t) = 0` for all `t ≥ 1`. -/
lemma recurrence_trivial_of_not_measureReal_lt_one {α : Type*} [MeasurableSpace α]
    {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    {A : Set (ℕ → α)} (hAm : MeasurableSet A) (hnot : ¬ μ.real A < 1) :
    μ.real A = 1 ∧ ProbabilityTheory.shortestReturn μ A = 1 ∧
      ProbabilityTheory.potentialWell μ A = 0 ∧ escapingReturnSet μ A = ∅ ∧
      (∀ t : ℝ, (1 : ℝ) ≤ t → (μ[|A]).real (hittingTimeGtReal A t) = 0) := by
  have hA1 : μ.real A = 1 :=
    le_antisymm ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ) (not_lt.mp hnot)
  have hA0 : μ A ≠ 0 := fun h0 ↦ by simp [measureReal_def, h0] at hA1
  have hmp := measurePreserving_shift_of_isStationaryProcess hstat
  set sh1 : Set (ℕ → α) := (TauCeti.Probability.shift α)^[1] ⁻¹' A
  have hAc : μ Aᶜ = 0 := (measureReal_eq_zero_iff (measure_ne_top μ _)).mp <| by
    rw [measureReal_compl hAm, probReal_univ, hA1, sub_self]
  have hsh1c : μ sh1ᶜ = 0 := by
    rw [show sh1ᶜ = (TauCeti.Probability.shift α)^[1] ⁻¹' Aᶜ from Set.preimage_compl]
    rwa [(hmp.iterate 1).measure_preimage hAm.compl.nullMeasurableSet]
  have hsh1m : MeasurableSet sh1 := hAm.preimage (TauCeti.Probability.measurable_shift_iterate 1)
  have hA_inter_1 : μ.real (A ∩ sh1) = 1 := by
    have hsdiff0 : μ.real (A \ (A ∩ sh1)) = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top μ _)).mpr <|
        measure_mono_null (show A \ (A ∩ sh1) ⊆ sh1ᶜ from
          fun _ ⟨hyA, hnot_in⟩ h1 ↦ hnot_in ⟨hyA, h1⟩) hsh1c
    have hdiff := measureReal_sdiff Set.inter_subset_left (hAm.inter hsh1m) (measure_ne_top μ A)
    rw [hsdiff0, hA1] at hdiff
    linarith
  have hcond_sh1 : (μ[|A]).real sh1 = 1 := by
    rw [measureReal_def, ProbabilityTheory.cond_apply hAm μ, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def, hA1, hA_inter_1]
    norm_num
  have hτ1 : ProbabilityTheory.shortestReturn μ A = 1 := by
    refine le_antisymm ?_ (ProbabilityTheory.shortestReturn_pos hmp hAm hA0)
    rw [ProbabilityTheory.shortestReturn_def]
    exact Nat.sInf_le ⟨le_rfl, by rw [hcond_sh1]; exact zero_lt_one⟩
  have hρ0 : ProbabilityTheory.potentialWell μ A = 0 := by
    have h := ProbabilityTheory.one_sub_potentialWell_eq hmp hAm hA0
    rw [hτ1, hA_inter_1, hA1, div_one] at h
    linarith
  have hesc : escapingReturnSet μ A = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun j hj ↦ by
    have hpos := (mem_escapingReturnSet_iff.mp hj).2
    rw [hτ1] at hpos
    have hzero : (μ[|A]).real (sh1ᶜ ∩ (TauCeti.Probability.shift α)^[j] ⁻¹' A) = 0 := by
      rw [measureReal_def, ProbabilityTheory.cond_apply hAm μ,
        measure_mono_null (Set.inter_subset_right.trans Set.inter_subset_left) hsh1c,
        mul_zero, ENNReal.toReal_zero]
    linarith
  refine ⟨hA1, hτ1, hρ0, hesc, fun t ht ↦ ?_⟩
  have hsub : hittingTimeGtReal A t ⊆ sh1ᶜ := fun y hy hy1 ↦ by
    rw [hittingTimeGtReal_eq] at hy
    exact (ProbabilityTheory.hittingTime_gt_iff.mp hy) 1 le_rfl
      (Nat.le_floor (by simpa using ht)) hy1
  rw [measureReal_def, ProbabilityTheory.cond_apply hAm μ,
    measure_mono_null (Set.inter_subset_right.trans hsub) hsh1c, mul_zero, ENNReal.toReal_zero]

/-- Short escaping return bound (`Proposition \ref{R(A)}(a)`): for a stationary $\psi$-mixing
probability measure `μ`, `n ≥ psiThreshold μ`, and `w : Fin n → α` with `μ (wordCylinder w) ≠ 0`,
the conditional probability of hitting `wordCylinder w` in `escapingShortReturns μ A n` is at most
`psiMixingConst μ * card * μ.real (wordSuffix w (secondOrderReturnTime μ A - psiMixingDelay _ μ))`.
-/
theorem cond_measureReal_hittingTime_mem_escapingShortReturns_le {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    (hψ : ProbabilityTheory.IsProcessPsiMixing (coordProcess α) μ)
    {n : ℕ} (hn : psiThreshold μ ≤ n) (w : Fin n → α)
    (hA0 : μ (SymbolicDynamics.wordCylinder w) ≠ 0) :
    let A := SymbolicDynamics.wordCylinder w
    (μ[|A]).real {y | ∃ j ∈ escapingShortReturns μ A n,
        ProbabilityTheory.hittingTime A y = (j : ℕ∞)} ≤
      psiMixingConst μ * ((escapingShortReturnsFinset μ A n).card : ℝ) *
        μ.real (wordSuffix w (secondOrderReturnTime μ A -
          ProbabilityTheory.psiMixingDelay (coordProcess α) μ)) := by
  intro A
  by_cases hAlt : μ.real A < 1
  · set R := escapingShortReturnsFinset μ A n
    set g₀ := ProbabilityTheory.psiMixingDelay (coordProcess α) μ
    set nA := secondOrderReturnTime μ A
    have hApos : 0 < μ.real A := ENNReal.toReal_pos hA0 (measure_ne_top μ A)
    have hne :=
      nonempty_escapingReturnSet_of_isProcessPhiMixing hstat hψ.isProcessPhiMixing w hApos hAlt
    have h2g : 2 * g₀ < psiThreshold μ := two_mul_psiMixingDelay_lt_psiThreshold hψ
    have h2nA : n + 1 ≤ 2 * nA := succ_le_two_mul_secondOrderReturnTime hstat w hA0 hne
    rcases R.eq_empty_or_nonempty with hR_empty | ⟨j₀, hj₀⟩
    · have hset_empty : {y | ∃ j ∈ escapingShortReturns μ A n,
          ProbabilityTheory.hittingTime A y = (j : ℕ∞)} = ∅ := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
          not_and]
        intro j hj; have hj' : j ∈ R := mem_escapingShortReturnsFinset_iff.mpr hj
        rw [hR_empty] at hj'; exact False.elim (Finset.notMem_empty j hj')
      rw [hset_empty, measureReal_empty]; have := (psiMixingConst_pos μ).le; positivity
    · have hj₀' := mem_escapingShortReturns_iff.mp (mem_escapingShortReturnsFinset_iff.mp hj₀)
      have hnA_le_j₀ : nA ≤ j₀ := secondOrderReturnTime_le hj₀'.1
      have hj₀_lt : j₀ < n := hj₀'.2
      have heq : {y | ∃ j ∈ escapingShortReturns μ A n,
          ProbabilityTheory.hittingTime A y = (j : ℕ∞)} =
          {y | ∃ j ∈ R, ProbabilityTheory.hittingTime A y = (j : ℕ∞)} := by ext y; simp [R]
      rw [heq]
      refine cond_measureReal_hittingTime_finset_le_psi hstat hψ w R (nA - g₀) (by omega)
        fun j hj ↦ ?_
      have hnA_j : nA ≤ j := secondOrderReturnTime_le
        (mem_escapingShortReturns_iff.mp (mem_escapingShortReturnsFinset_iff.mp hj)).1
      omega
  · have hesc := (recurrence_trivial_of_not_measureReal_lt_one hstat
      (SymbolicDynamics.measurableSet_wordCylinder w) hAlt).2.2.2.1
    have hset_empty : {y | ∃ j ∈ escapingShortReturns μ A n,
        ProbabilityTheory.hittingTime A y = (j : ℕ∞)} = ∅ := by
      ext y; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists,
        not_and]
      intro j hj; rw [mem_escapingShortReturns_iff, hesc] at hj; exact False.elim hj.1
    rw [hset_empty, measureReal_empty]
    have := (psiMixingConst_pos μ).le
    positivity

/-- Tail-interval return bound (`Proposition \ref{R(A)}(b)`): for a stationary $\psi$-mixing
probability measure `μ`, `n ≥ psiThreshold μ`, `w : Fin n → α`, and `k ≥ n`,
`(μ[|A]).real {y | n ≤ hittingTime A y ∧ hittingTime A y ≤ k} ≤
psiMixingConst μ * (k - n + 1) * μ.real (wordSuffix w (n - psiMixingDelay (coordProcess α) μ))`.
-/
theorem cond_measureReal_hittingTime_between_le {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {μ : Measure (ℕ → α)} [IsProbabilityMeasure μ]
    (hstat : ProbabilityTheory.IsStationaryProcess (coordProcess α) μ)
    (hψ : ProbabilityTheory.IsProcessPsiMixing (coordProcess α) μ)
    {n : ℕ} (hn : psiThreshold μ ≤ n) (w : Fin n → α) {k : ℕ} (hnk : n ≤ k) :
    let A := SymbolicDynamics.wordCylinder w
    (μ[|A]).real {y | (n : ℕ∞) ≤ ProbabilityTheory.hittingTime A y ∧
        ProbabilityTheory.hittingTime A y ≤ (k : ℕ∞)} ≤
      psiMixingConst μ * ((k - n + 1 : ℕ) : ℝ) *
        μ.real (wordSuffix w (n - ProbabilityTheory.psiMixingDelay (coordProcess α) μ)) := by
  intro A
  set g₀ := ProbabilityTheory.psiMixingDelay (coordProcess α) μ
  have h2g : 2 * g₀ < psiThreshold μ := two_mul_psiMixingDelay_lt_psiThreshold hψ
  have heq : {y | (n : ℕ∞) ≤ ProbabilityTheory.hittingTime A y ∧
      ProbabilityTheory.hittingTime A y ≤ (k : ℕ∞)} =
      {y | ∃ j ∈ Finset.Icc n k, ProbabilityTheory.hittingTime A y = (j : ℕ∞)} := by
    ext y; simp only [Set.mem_ofPred_eq, Finset.mem_Icc]
    refine ⟨fun ⟨hny, hyk⟩ ↦ ?_, fun ⟨j, ⟨hnj, hjk⟩, hy⟩ ↦
      ⟨hy ▸ Nat.cast_le.mpr hnj, hy ▸ Nat.cast_le.mpr hjk⟩⟩
    obtain ⟨j, hj⟩ := ENat.ne_top_iff_exists.mp (ne_top_of_le_ne_top (ENat.natCast_ne_top k) hyk)
    exact ⟨j, ⟨Nat.cast_le.mp (hj ▸ hny), Nat.cast_le.mp (hj ▸ hyk)⟩, hj.symm⟩
  have hcard : ((Finset.Icc n k).card : ℝ) = ((k - n + 1 : ℕ) : ℝ) := by
    rw [Nat.card_Icc]; congr 1; omega
  rw [heq, ← hcard]
  exact cond_measureReal_hittingTime_finset_le_psi hstat hψ w (Finset.Icc n k) (n - g₀)
    (Nat.sub_le n g₀) fun j hj ↦ by have := (Finset.mem_Icc.mp hj).1; omega

end ShortReturnBounds

end Papers.arxiv_2101_12381

end
