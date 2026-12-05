module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiyu Liang, Ruoyu Sun, R. Srikant,
   "Achieving Small Test Error in Mildly Overparameterized Neural Networks", arXiv:2104.11895
   (v1), https://arxiv.org/abs/2104.11895. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2104_11895.Algorithm
public import Papers.arxiv_2104_11895.Generalization

import Mathlib.Tactic

/-!
# Polynomial-Time Algorithm Convergence and Complexity (`thm::algo`, `cor::1`)

Formalization of sample-level and distribution-level repaired Theorem `thm::algo`
(`thm_algo_sample`, `thm_algo_repaired`, `thm_algo_log_repaired`) and repaired Corollary `cor::1`
(`cor_1_repaired`) from Section 4 and Appendix H (`text.tex:710-746, 1933-2133`) of
*Achieving Small Test Error in Mildly Overparameterized Neural Networks* (`arXiv:2104.11895v1`).

## Main declarations

- `Papers.arxiv_2104_11895.thm_algo_sample`: sample-level `thm::algo` assuming
  `DatasetAssumptions` on the realized sample.
- `Papers.arxiv_2104_11895.thm_algo_repaired`: distribution-level `thm::algo` under
  `DataDistributionAssumptions` via Hoeffding concentration (`E = n * ε + √(n ln(4/δ)/2)`).
- `Papers.arxiv_2104_11895.thm_algo_log_repaired`: specialization to `λ₀ = √n · ln n` (`n ≥ 3`).
- `Papers.arxiv_2104_11895.cor_1_repaired`: repaired `cor::1` using the symmetric normalized
  grid `approxDualMaximizer` (`C = λ₀`, grid size `≤ (2 ⌈√(nr)⌉ + 1)^r`).
-/

public section

noncomputable section

open scoped Real InnerProductSpace BigOperators
open MeasureTheory ProbabilityTheory Metric Set Filter Topology

namespace Papers.arxiv_2104_11895

private lemma inter_prob_ge_of_add {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {s t : Set α} {δ₁ δ₂ : ℝ} (hs : 1 - δ₁ ≤ μ.real s)
    (ht_meas : MeasurableSet t) (ht : 1 - δ₂ ≤ μ.real t) : 1 - (δ₁ + δ₂) ≤ μ.real (s ∩ t) := by
  have hreal : μ.real (s ∩ t) + μ.real (s \ t) = μ.real s := by
    rw [measureReal_def, measureReal_def, measureReal_def,
      ← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      measure_inter_add_sdiff s ht_meas]
  have hdiff : μ.real (s \ t) ≤ μ.real tᶜ :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono fun _ hx ↦ hx.2)
  have hcompl : μ.real tᶜ ≤ δ₂ := by rw [measureReal_compl ht_meas, probReal_univ]; linarith
  linarith

private lemma log_n_ge_one {n : ℕ} (hn3 : 3 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have h16 : (5 / 6 : ℝ) < Real.exp (-(1 / 6 : ℝ)) := by
    linarith [Real.add_one_lt_exp (show -(1 / 6 : ℝ) ≠ 0 by norm_num)]
  have hpos : Real.exp (1 / 6 : ℝ) < 6 / 5 := by
    rw [Real.exp_neg, ← one_div] at h16
    simpa using one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 5 / 6) h16
  have hexp1 : Real.exp 1 ≤ 3 := by
    rw [show (1 : ℝ) = ((6 : ℕ) : ℝ) * (1 / 6 : ℝ) by norm_num, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_nonneg _) hpos.le 6).trans (by norm_num)
  rw [← Real.log_exp 1]
  exact Real.log_le_log (Real.exp_pos 1) (hexp1.trans (by exact_mod_cast hn3))

private lemma eps_gd_ratio_sq_le_one {n K : ℕ} (hn : 0 < n) (hK : 0 < K) {lambda0 : ℝ}
    (hlam0 : 0 < lambda0) :
    (2 * (lambda0 / (16 * (K : ℝ) * Real.sqrt (n : ℝ))) / lambda0) ^ 2 ≤ 1 := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hn1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    simpa using Real.sqrt_le_sqrt (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  have hq : 2 * (lambda0 / (16 * (K : ℝ) * Real.sqrt (n : ℝ))) / lambda0 =
      1 / (8 * (K : ℝ) * Real.sqrt (n : ℝ)) := by
    field_simp [hlam0.ne', (by linarith : (K : ℝ) ≠ 0), (by linarith : Real.sqrt (n : ℝ) ≠ 0)]
    ring
  rw [hq, one_div, inv_pow, inv_le_one₀ (by positivity)]; exact one_le_pow₀ (by nlinarith)

private lemma exists_measurable_sample_pullback {d n : ℕ}
    {Ωx : Type*} [MeasurableSpace Ωx] {Px : Measure Ωx}
    (X : Fin n → Ωx → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ωx → ℝ)
    (hXY_indep : iIndepFun (fun i ξ ↦ (X i ξ, Y i ξ)) Px)
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hXY_law : ∀ i, HasLaw (fun ξ ↦ (X i ξ, Y i ξ)) P Px)
    {goodXY : Set (EuclideanSpace ℝ (Fin d) × ℝ)} (hgood_ae : ∀ᵐ xy ∂P, xy ∈ goodXY)
    {A_pi : Set (Fin n → EuclideanSpace ℝ (Fin d) × ℝ)} (hA_meas : MeasurableSet A_pi) :
    ∃ E : Set Ωx, MeasurableSet E ∧ Px.real E = (Measure.pi fun _ : Fin n ↦ P).real A_pi ∧
      ∀ ξ ∈ E, (fun i ↦ (X i ξ, Y i ξ)) ∈ A_pi ∧ ∀ i : Fin n, (X i ξ, Y i ξ) ∈ goodXY := by
  let Z : Ωx → Fin n → EuclideanSpace ℝ (Fin d) × ℝ := fun ξ i ↦ (X i ξ, Y i ξ)
  have hZ_meas : ∀ i, AEMeasurable (fun ξ ↦ Z ξ i) Px := fun i ↦ (hXY_law i).aemeasurable
  let Z' : Ωx → Fin n → EuclideanSpace ℝ (Fin d) × ℝ :=
    fun ξ i ↦ (hZ_meas i).mk (fun ξ' ↦ Z ξ' i) ξ
  have hZ'_meas : Measurable Z' := measurable_pi_iff.mpr fun i ↦ (hZ_meas i).measurable_mk
  have hZ'_ae : ∀ᵐ ξ ∂Px, Z' ξ = Z ξ :=
    (ae_all_iff.mpr fun i ↦ (hZ_meas i).ae_eq_mk.symm).mono fun _ h ↦ funext h
  have hZ'_map : Px.map Z' = Measure.pi fun _ : Fin n ↦ P := by
    rw [Measure.map_congr hZ'_ae, hXY_indep.map_fun_eq_pi_map hZ_meas]
    congr 1; funext i; exact (hXY_law i).map_eq
  have hgood_sample : ∀ᵐ ξ ∂Px, ∀ i : Fin n, (X i ξ, Y i ξ) ∈ goodXY := ae_all_iff.mpr fun i ↦
    ae_of_ae_map (hXY_law i).aemeasurable ((hXY_law i).map_eq.symm ▸ hgood_ae)
  obtain ⟨S_ae, hBad_sub, hS_meas, hS_null⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp (hZ'_ae.and hgood_sample))
  refine ⟨(Z' ⁻¹' A_pi) \ S_ae, (hA_meas.preimage hZ'_meas).diff hS_meas, ?_, fun ξ hξ ↦ ?_⟩
  · rw [measureReal_def, measure_sdiff_null hS_null, ← measureReal_def,
      ← map_measureReal_apply hZ'_meas hA_meas, hZ'_map]
  · have hgood : Z' ξ = Z ξ ∧ ∀ i : Fin n, (X i ξ, Y i ξ) ∈ goodXY := by
      by_contra hbad; exact hξ.2 (hBad_sub hbad)
    exact ⟨by change Z ξ ∈ A_pi; rw [← hgood.1]; exact hξ.1, hgood.2⟩

private lemma exists_measurable_dataset_event {d n : ℕ} (hn : 0 < n) {φ : ℕ → Fin d → ℝ}
    {Ωx : Type*} [MeasurableSpace Ωx] {Px : Measure Ωx}
    (X : Fin n → Ωx → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ωx → ℝ)
    (hXY_indep : iIndepFun (fun i ξ ↦ (X i ξ, Y i ξ)) Px)
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hXY_law : ∀ i, HasLaw (fun ξ ↦ (X i ξ, Y i ξ)) P Px)
    {eps gamma delta : ℝ} (hdist : DataDistributionAssumptions P φ eps gamma)
    (hdelta : 0 < delta) (hdelta1 : delta ≤ 1) :
    let E : ℝ := min (n : ℝ) ((n : ℝ) * eps + Real.sqrt ((n : ℝ) * Real.log (4 / delta) / 2))
    ∃ E_data : Set Ωx, MeasurableSet E_data ∧ 1 - delta / 2 ≤ Px.real E_data ∧
      ∀ ξ ∈ E_data, DatasetAssumptions φ (fun i ↦ X i ξ) (fun i ↦ Y i ξ) E gamma := by
  intro E; have : IsProbabilityMeasure P := hdist.isProb
  obtain ⟨h, hh_mem, hprob⟩ := hdist.margin_teacher
  have hh_cont : Continuous h := by
    rcases hh_mem with ⟨M, c, v, _, _, _, hrepr⟩
    rw [show h = reluNet φ ⟨c, v⟩ from funext hrepr]; exact continuous_reluNet_input φ ⟨c, v⟩
  let S_margin : Set (EuclideanSpace ℝ (Fin d) × ℝ) := {xy | gamma ≤ xy.2 * h xy.1}
  have hS_meas : MeasurableSet S_margin := (isClosed_le continuous_const
    (continuous_snd.mul (hh_cont.comp continuous_fst))).measurableSet
  let f_err : EuclideanSpace ℝ (Fin d) × ℝ → ℝ := fun xy ↦ if xy ∈ S_margin then 0 else 1
  have hf_meas : Measurable f_err := Measurable.ite hS_meas measurable_const measurable_const
  have hhoef := measureReal_abs_empiricalExpectation_sub_integral_le_ge_hoeffding (P := P) hn
    hf_meas zero_le_one (ae_of_all P fun xy ↦ by dsimp [f_err]; split_ifs <;> norm_num)
    (half_pos hdelta) (by linarith)
  have hf_int : ∫ xy, f_err xy ∂P ≤ eps := by
    simp_rw [show ∀ xy, f_err xy = 1 - S_margin.indicator (fun _ ↦ (1 : ℝ)) xy from fun xy ↦ by
      dsimp [f_err, Set.indicator]; split_ifs <;> norm_num]
    rw [integral_sub (integrable_const 1) ((integrable_const (1 : ℝ)).indicator hS_meas),
      integral_const, probReal_univ, one_smul]
    have hind : ∫ xy, S_margin.indicator (fun _ ↦ (1 : ℝ)) xy ∂P = P.real S_margin :=
      integral_indicator_one hS_meas
    linarith
  obtain ⟨E_data, hEd_meas, hEd_prob, hEd_spec⟩ := exists_measurable_sample_pullback X Y hXY_indep
    hXY_law (goodXY := {xy | ‖xy.1‖ ≤ 1 ∧ (xy.2 = 1 ∨ xy.2 = -1)})
    (hdist.ae_x_norm_le.and hdist.ae_y_pm_one) (measurableSet_le (continuous_abs.measurable.comp
      ((measurable_empiricalExpectation hf_meas).sub measurable_const)) measurable_const)
  refine ⟨E_data, hEd_meas, hEd_prob.symm ▸ hhoef, fun ξ hξ ↦ ?_⟩
  obtain ⟨hA_mem, hXY_good⟩ := hEd_spec ξ hξ
  change |empiricalExpectation (fun i ↦ (X i ξ, Y i ξ)) f_err - ∫ xy, f_err xy ∂P| ≤
    (1 - 0) * Real.sqrt (Real.log (2 / (delta / 2)) / (2 * (n : ℝ))) at hA_mem
  rw [sub_zero, one_mul, show 2 / (delta / 2) = 4 / delta by ring] at hA_mem
  refine ⟨le_min (Nat.cast_nonneg n) (add_nonneg (mul_nonneg (Nat.cast_nonneg n) hdist.eps_nonneg)
    (Real.sqrt_nonneg _)), min_le_left _ _, hdist.gamma_pos, hdist.gamma_le_one,
    fun i ↦ (hXY_good i).1, fun i ↦ (hXY_good i).2, h, hh_mem, ?_⟩
  classical
  let Ω := Finset.univ.filter fun i : Fin n ↦ gamma ≤ Y i ξ * h (X i ξ)
  let Ωc := Finset.univ.filter fun i : Fin n ↦ ¬ (gamma ≤ Y i ξ * h (X i ξ))
  have hcard_sum : (Ω.card : ℝ) + (Ωc.card : ℝ) = n := by
    simpa [Ω, Ωc] using Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun i : Fin n ↦ gamma ≤ Y i ξ * h (X i ξ)) (fun _ ↦ (1 : ℝ))
  have hΩc_le_n : (Ωc.card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (Fintype.card_fin n)
  have hemp_eq : empiricalExpectation (fun i ↦ (X i ξ, Y i ξ)) f_err = (Ωc.card : ℝ) / n := by
    rw [empiricalExpectation_def, Fintype.card_fin, div_eq_inv_mul]; congr 1
    rw [show (∑ i : Fin n, f_err (X i ξ, Y i ξ)) = ∑ i : Fin n,
        if ¬ (gamma ≤ Y i ξ * h (X i ξ)) then (1 : ℝ) else 0 from Finset.sum_congr rfl fun i _ ↦ by
      dsimp [f_err, S_margin]; split_ifs <;> simp_all, ← Finset.sum_filter]; simp [Ωc]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hΩc_div : (Ωc.card : ℝ) / n ≤ eps + Real.sqrt (Real.log (4 / delta) / (2 * n)) := by
    rw [← hemp_eq]; linarith [(abs_le.mp hA_mem).2]
  have hmul_le : (Ωc.card : ℝ) ≤ n * eps + Real.sqrt (n * Real.log (4 / delta) / 2) := by
    have hmul := mul_le_mul_of_nonneg_left hΩc_div hn_pos.le
    rw [mul_div_cancel₀ _ hn_pos.ne', mul_add] at hmul
    have hsqrt_eq : (n : ℝ) * Real.sqrt (Real.log (4 / delta) / (2 * n)) =
        Real.sqrt (n * Real.log (4 / delta) / 2) := by
      conv_lhs => arg 1; rw [← Real.sqrt_sq hn_pos.le]
      rw [← Real.sqrt_mul (sq_nonneg _), show (n : ℝ) ^ 2 * (Real.log (4 / delta) / (2 * n)) =
        n * Real.log (4 / delta) / 2 by field_simp [hn_pos.ne']]
    rwa [hsqrt_eq] at hmul
  linarith [le_min hΩc_le_n hmul_le]

private lemma testError_bound_mono_S {d n m : ℕ} {ℓ : ℝ → ℝ} {a_loss : ℝ}
    (hn : 0 < n) (hℓ : LossAssumptions ℓ a_loss) {φ : ℕ → Fin d → ℝ}
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} {θ : NetParams d m} {B₁ B₂ S₁ S₂ Klog : ℝ}
    (hB : B₁ ≤ B₂) (hS1 : 0 ≤ S₁) (hS : S₁ ≤ S₂)
    (h : testError P φ θ ≤ B₁ + (8 * (2 * S₁ + 1)) / (deriv ℓ 0 * Real.sqrt (n : ℝ)) +
      (4 / deriv ℓ 0) * Real.sqrt (2 * (Klog + Real.log (4 * (S₁ + 1))) / (n : ℝ))) :
    testError P φ θ ≤ B₂ + (8 * (2 * S₂ + 1)) / (deriv ℓ 0 * Real.sqrt (n : ℝ)) +
      (4 / deriv ℓ 0) * Real.sqrt (2 * (Klog + Real.log (4 * (S₂ + 1))) / (n : ℝ)) := by
  have hdn : 0 < deriv ℓ 0 := hℓ.deriv_zero_pos
  have h1 : (8 * (2 * S₁ + 1)) / (deriv ℓ 0 * Real.sqrt (n : ℝ)) ≤
      (8 * (2 * S₂ + 1)) / (deriv ℓ 0 * Real.sqrt (n : ℝ)) :=
    div_le_div_of_nonneg_right (by linarith)
      (mul_pos hdn (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))).le
  have h2 : (4 / deriv ℓ 0) * Real.sqrt (2 * (Klog + Real.log (4 * (S₁ + 1))) / n) ≤
      (4 / deriv ℓ 0) * Real.sqrt (2 * (Klog + Real.log (4 * (S₂ + 1))) / n) := by gcongr
  linarith

/-- Sample-level repaired Theorem `thm::algo` (`text.tex:713-718`): without needing
`DataDistributionAssumptions`, whenever the realized sample satisfies `DatasetAssumptions` and
`findDir` is `C`-approximate, Algorithm `algo::main` generalizes, terminates in `k₀ < K`, and
satisfies `algoTotalGDSteps` bounds. -/
theorem thm_algo_sample {d r n m : ℕ} (hn : 0 < n)
    {ℓ : ℝ → ℝ} {a_loss : ℝ} (hLoss : LossAssumptions ℓ a_loss)
    {φ : ℕ → Fin d → ℝ} (hφ : IsPeriodicMaskSeries d r φ) (hm : (n + 1) * (d - r + 1) ≤ m)
    {Ωx : Type*} [MeasurableSpace Ωx] {Px : Measure Ωx} [IsProbabilityMeasure Px]
    (X : Fin n → Ωx → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ωx → ℝ)
    (hXY_indep : iIndepFun (fun i ξ ↦ (X i ξ, Y i ξ)) Px)
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)} [IsProbabilityMeasure P]
    (hXY_law : ∀ i, HasLaw (fun ξ ↦ (X i ξ, Y i ξ)) P Px)
    (hX_bdd : ∀ᵐ xy ∂P, ‖xy.1‖ ≤ 1) (hY_pm : ∀ᵐ xy ∂P, xy.2 = 1 ∨ xy.2 = -1)
    {lambda0 : ℝ} (hlam0 : Real.sqrt (n : ℝ) ≤ lambda0)
    {u₀ : Fin m → EuclideanSpace ℝ (Fin d)} (hu₀ : ∀ j, ‖u₀ j‖ = 1) (a₀ : Fin m → ℝ)
    (findDir : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → ℝ) →
      Fin (d - r + 1) → NetParams d m → EuclideanSpace ℝ (Fin d))
    (hdir_unit : ∀ x y s θ, ‖findDir x y s θ‖ = 1) {delta : ℝ} (hdelta : 0 < delta)
    (hdelta1 : delta ≤ 1) :
    let hlambda0 : 0 < lambda0 := lt_of_lt_of_le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) hlam0
    1 - delta ≤ Px.real {ξ : Ωx |
      let x := fun i ↦ X i ξ; let y := fun i ↦ Y i ξ
      let θstar := algoOutput ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ (findDir x y)
      ∀ C E gamma : ℝ, DatasetAssumptions φ x y E gamma →
        (∀ s u, ‖u‖ ≤ 1 → dualCorr ℓ φ x y θstar (φ s.1) u ≤
          dualCorr ℓ φ x y θstar (φ s.1) (findDir x y s θstar) + C) →
        let S_bd : ℝ := (4 / lambda0) * (((5 * lambda0 + C + 2 * E) / gamma * Real.log (n : ℝ) +
          Real.exp (-1)) / a_loss) + 1
        testError P φ θstar ≤
          (5 * lambda0 + C + 2 * E) / (deriv ℓ 0 * gamma * (n : ℝ)) +
          (8 * (2 * S_bd + 1)) / (deriv ℓ 0 * Real.sqrt (n : ℝ)) +
          (4 / deriv ℓ 0) * Real.sqrt (2 * (Real.log (4 / delta) +
            Real.log (4 * (S_bd + 1))) / (n : ℝ)) ∧
        AlgoPolyTermination ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ (findDir x y)} := by
  intro hlambda0
  refine (other_gen_uniform hn hLoss hφ X Y hXY_indep hXY_law hX_bdd hY_pm hdelta hdelta1).trans
    (measureReal_mono fun ξ hξ C E gamma hdata happrox ↦ ?_)
  dsimp only; set x := fun i ↦ X i ξ; set y := fun i ↦ Y i ξ
  set K := algoOuterBudget ℓ φ x y lambda0 u₀ a₀
  set θstar := algoOutput ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ (findDir x y)
  set lamstar := algoOutputLam ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ (findDir x y)
  set eps_g := lambda0 / (16 * (K : ℝ) * Real.sqrt (n : ℝ))
  obtain ⟨hstat, hdual⟩ := claim_algo_2 hn hLoss hφ hm hdata.x_norm_le
    hdata.y_pm_one hlam0 hu₀ a₀ (fun s θ ↦ hdir_unit x y s θ) happrox
  rw [algoStationaryOutput_def] at hstat
  obtain ⟨hw, hgrad, _, hlam⟩ := hstat
  obtain ⟨_, _, hpoly, _⟩ := algo_gd_steps_bound hn hLoss hφ hm hdata.x_norm_le hdata.y_pm_one
    hlam0 hu₀ a₀ (fun s θ ↦ hdir_unit x y s θ)
  have hpac := hξ (5 * lambda0 + C) E gamma eps_g lambda0 hlambda0 hdata _ lamstar θstar
    (fun j ↦ (hlam j).1) hw hgrad (fun s u hu ↦ by simpa only [dualCorr_def] using hdual s u hu)
  dsimp only at hpac
  have heps_le := eps_gd_ratio_sq_le_one hn (algoOuterBudget_pos ℓ φ x y lambda0 u₀ a₀) hlambda0
  have hC_nn : 0 ≤ 5 * lambda0 + C :=
    (dualCorr_nonneg _ _ _ _ _ _ _).trans (hdual ⟨0, Nat.succ_pos _⟩ 0 (by simp))
  have hS_nn : 0 ≤ (4 / lambda0) * (((5 * lambda0 + C + 2 * E) / gamma * Real.log (n : ℝ) +
      Real.exp (-1)) / a_loss) + (2 * eps_g / lambda0) ^ 2 := by
    have := Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)
    have := hdata.E_nonneg; have := hdata.gamma_pos; have := hLoss.a_pos; positivity
  exact ⟨testError_bound_mono_S hn hLoss le_rfl hS_nn (by linarith) hpac, hpoly⟩

/-- Distribution-level repaired Theorem `thm::algo` under `DataDistributionAssumptions`
(`text.tex:713-718`), via Hoeffding concentration (`E = n * ε + √(n log(4 / δ) / 2)`). -/
theorem thm_algo_repaired {d r n m : ℕ} (hn : 0 < n)
    {ℓ : ℝ → ℝ} {a_loss : ℝ} (hLoss : LossAssumptions ℓ a_loss)
    {φ : ℕ → Fin d → ℝ} (hφ : IsPeriodicMaskSeries d r φ) (hm : (n + 1) * (d - r + 1) ≤ m)
    {Ωx : Type*} [MeasurableSpace Ωx] {Px : Measure Ωx} [IsProbabilityMeasure Px]
    (X : Fin n → Ωx → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ωx → ℝ)
    (hXY_indep : iIndepFun (fun i ξ ↦ (X i ξ, Y i ξ)) Px)
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hXY_law : ∀ i, HasLaw (fun ξ ↦ (X i ξ, Y i ξ)) P Px)
    {eps gamma lambda0 delta : ℝ} (hdist : DataDistributionAssumptions P φ eps gamma)
    (hlam0 : Real.sqrt (n : ℝ) ≤ lambda0)
    {u₀ : Fin m → EuclideanSpace ℝ (Fin d)} (hu₀ : ∀ j, ‖u₀ j‖ = 1) (a₀ : Fin m → ℝ)
    (findDir : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → ℝ) →
      Fin (d - r + 1) → NetParams d m → EuclideanSpace ℝ (Fin d))
    (hdir_unit : ∀ x y s θ, ‖findDir x y s θ‖ = 1) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1) :
    let hlambda0 : 0 < lambda0 := lt_of_lt_of_le (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)) hlam0
    let E : ℝ := (n : ℝ) * eps + Real.sqrt ((n : ℝ) * Real.log (4 / delta) / 2)
    1 - delta ≤ Px.real {ξ : Ωx |
      let x := fun i ↦ X i ξ; let y := fun i ↦ Y i ξ
      let θstar := algoOutput ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ (findDir x y)
      ∀ C : ℝ, ((∀ i, ‖x i‖ ≤ 1) → (∀ i, y i = 1 ∨ y i = -1) →
          ∀ s u, ‖u‖ ≤ 1 → dualCorr ℓ φ x y θstar (φ s.1) u ≤
            dualCorr ℓ φ x y θstar (φ s.1) (findDir x y s θstar) + C) →
        let S_bd : ℝ := (4 / lambda0) * (((5 * lambda0 + C + 2 * E) / gamma * Real.log (n : ℝ) +
          Real.exp (-1)) / a_loss) + 1
        testError P φ θstar ≤
          (5 * lambda0 + C + 2 * E) / (deriv ℓ 0 * gamma * (n : ℝ)) +
          (8 * (2 * S_bd + 1)) / (deriv ℓ 0 * Real.sqrt (n : ℝ)) +
          (4 / deriv ℓ 0) * Real.sqrt (2 * (Real.log (8 / delta) +
            Real.log (4 * (S_bd + 1))) / (n : ℝ)) ∧
        AlgoPolyTermination ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ (findDir x y)} := by
  intro hlambda0 E; have : IsProbabilityMeasure P := hdist.isProb
  have hs := thm_algo_sample hn hLoss hφ hm X Y hXY_indep hXY_law hdist.ae_x_norm_le
    hdist.ae_y_pm_one hlam0 hu₀ a₀ findDir hdir_unit (half_pos hdelta) (by linarith)
  obtain ⟨E_data, hEd_meas, hEd_prob, hEd_spec⟩ := exists_measurable_dataset_event hn X Y
    hXY_indep hXY_law hdist hdelta hdelta1
  have hinter := inter_prob_ge_of_add hs hEd_meas hEd_prob
  rw [show delta / 2 + delta / 2 = delta by ring] at hinter
  refine hinter.trans (measureReal_mono fun ξ ⟨hξs, hξd⟩ C happrox ↦ ?_)
  dsimp only; have hdata := hEd_spec ξ hξd
  obtain ⟨htest, hpoly⟩ := hξs C (min (n : ℝ) E) gamma hdata
    (happrox hdata.x_norm_le hdata.y_pm_one)
  rw [show 4 / (delta / 2) = 8 / delta by ring] at htest
  have hC_nn : 0 ≤ 5 * lambda0 + C := by
    obtain ⟨_, hdual0⟩ := claim_algo_2_base hn hLoss hφ hm hdata.x_norm_le hdata.y_pm_one
      hlam0 hu₀ a₀ (fun s θ ↦ hdir_unit (fun i ↦ X i ξ) (fun i ↦ Y i ξ) s θ)
    have ha := happrox hdata.x_norm_le hdata.y_pm_one ⟨0, Nat.succ_pos _⟩ 0 (by simp)
    dsimp only at ha; rw [dualCorr_zero] at ha
    linarith [hdual0 ⟨0, Nat.succ_pos _⟩]
  have := Real.log_nonneg (by exact_mod_cast hn : (1 : ℝ) ≤ n)
  have := hdata.E_nonneg; have hE_le : min (n : ℝ) E ≤ E := min_le_right _ _
  have := hdist.gamma_pos; have := hLoss.a_pos; have := hLoss.deriv_zero_pos
  have hS1_nn : 0 ≤ (4 / lambda0) * (((5 * lambda0 + C + 2 * min (n : ℝ) E) / gamma *
      Real.log (n : ℝ) + Real.exp (-1)) / a_loss) + 1 := by positivity
  have hS_le : (4 / lambda0) * (((5 * lambda0 + C + 2 * min (n : ℝ) E) / gamma * Real.log (n : ℝ)
      + Real.exp (-1)) / a_loss) + 1 ≤ (4 / lambda0) * (((5 * lambda0 + C + 2 * E) / gamma *
        Real.log (n : ℝ) + Real.exp (-1)) / a_loss) + 1 := by gcongr
  have hB_le : (5 * lambda0 + C + 2 * min (n : ℝ) E) / (deriv ℓ 0 * gamma * (n : ℝ)) ≤
      (5 * lambda0 + C + 2 * E) / (deriv ℓ 0 * gamma * (n : ℝ)) := by gcongr
  exact ⟨testError_bound_mono_S hn hLoss hB_le hS1_nn hS_le htest, hpoly⟩

/-- Specialization of `thm_algo_repaired` to `λ₀ = √n · log n` (`n ≥ 3`). -/
theorem thm_algo_log_repaired {d r n m : ℕ} (hn3 : 3 ≤ n)
    {ℓ : ℝ → ℝ} {a_loss : ℝ} (hLoss : LossAssumptions ℓ a_loss)
    {φ : ℕ → Fin d → ℝ} (hφ : IsPeriodicMaskSeries d r φ) (hm : (n + 1) * (d - r + 1) ≤ m)
    {Ωx : Type*} [MeasurableSpace Ωx] {Px : Measure Ωx} [IsProbabilityMeasure Px]
    (X : Fin n → Ωx → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ωx → ℝ)
    (hXY_indep : iIndepFun (fun i ξ ↦ (X i ξ, Y i ξ)) Px)
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hXY_law : ∀ i, HasLaw (fun ξ ↦ (X i ξ, Y i ξ)) P Px)
    {eps gamma delta : ℝ} (hdist : DataDistributionAssumptions P φ eps gamma)
    {u₀ : Fin m → EuclideanSpace ℝ (Fin d)} (hu₀ : ∀ j, ‖u₀ j‖ = 1) (a₀ : Fin m → ℝ)
    (findDir : (Fin n → EuclideanSpace ℝ (Fin d)) → (Fin n → ℝ) →
      Fin (d - r + 1) → NetParams d m → EuclideanSpace ℝ (Fin d))
    (hdir_unit : ∀ x y s θ, ‖findDir x y s θ‖ = 1) (hdelta : 0 < delta) (hdelta1 : delta ≤ 1) :
    let lambda0 : ℝ := Real.sqrt (n : ℝ) * Real.log (n : ℝ)
    let hlambda0 : 0 < lambda0 :=
      mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))) (by linarith [log_n_ge_one hn3])
    let E : ℝ := (n : ℝ) * eps + Real.sqrt ((n : ℝ) * Real.log (4 / delta) / 2)
    1 - delta ≤ Px.real {ξ : Ωx |
      let x := fun i ↦ X i ξ; let y := fun i ↦ Y i ξ
      let θstar := algoOutput ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ (findDir x y)
      ∀ C : ℝ, ((∀ i, ‖x i‖ ≤ 1) → (∀ i, y i = 1 ∨ y i = -1) →
          ∀ s u, ‖u‖ ≤ 1 → dualCorr ℓ φ x y θstar (φ s.1) u ≤
            dualCorr ℓ φ x y θstar (φ s.1) (findDir x y s θstar) + C) →
        let S_bd : ℝ := 20 * Real.log (n : ℝ) / (a_loss * gamma) +
          4 * (C + 2 * E) / (a_loss * gamma * Real.sqrt (n : ℝ)) +
          4 * Real.exp (-1) / (a_loss * lambda0) + 1
        testError P φ θstar ≤
          5 * Real.log (n : ℝ) / (deriv ℓ 0 * gamma * Real.sqrt (n : ℝ)) +
          (C + 2 * E) / (deriv ℓ 0 * gamma * (n : ℝ)) +
          (8 * (2 * S_bd + 1)) / (deriv ℓ 0 * Real.sqrt (n : ℝ)) +
          (4 / deriv ℓ 0) * Real.sqrt (2 * (Real.log (8 / delta) +
            Real.log (4 * (S_bd + 1))) / (n : ℝ)) ∧
        AlgoPolyTermination ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ (findDir x y)} := by
  intro lambda0 hlambda0 E; have hn : 0 < n := by omega
  have hlog1 := log_n_ge_one hn3
  have hlam0 : Real.sqrt (n : ℝ) ≤ lambda0 := le_mul_of_one_le_right (Real.sqrt_nonneg _) hlog1
  refine (thm_algo_repaired hn hLoss hφ hm X Y hXY_indep hXY_law hdist hlam0 hu₀ a₀
    findDir hdir_unit hdelta hdelta1).trans (measureReal_mono fun ξ hξ C happrox ↦ ?_)
  obtain ⟨htest, hpoly⟩ := hξ C happrox
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hlog_pos : 0 < Real.log (n : ℝ) := by linarith
  have hB_eq : (5 * lambda0 + C + 2 * E) / (deriv ℓ 0 * gamma * n) =
      5 * Real.log (n : ℝ) / (deriv ℓ 0 * gamma * Real.sqrt (n : ℝ)) +
      (C + 2 * E) / (deriv ℓ 0 * gamma * n) := by
    have h1 : (5 * lambda0) / (deriv ℓ 0 * gamma * n) =
        5 * Real.log (n : ℝ) / (deriv ℓ 0 * gamma * Real.sqrt (n : ℝ)) := by
      dsimp [lambda0]
      have hden : deriv ℓ 0 * gamma * n =
          (deriv ℓ 0 * gamma * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := by
        rw [mul_assoc (deriv ℓ 0 * gamma), Real.mul_self_sqrt hn_pos.le]
      rw [hden]; field_simp [hsq_pos.ne', hLoss.deriv_zero_pos.ne', hdist.gamma_pos.ne']
    rw [← h1, ← add_div]; congr 1; ring
  have hS_eq : (4 / lambda0) * (((5 * lambda0 + C + 2 * E) / gamma * Real.log (n : ℝ) +
        Real.exp (-1)) / a_loss) + 1 = 20 * Real.log (n : ℝ) / (a_loss * gamma) +
      4 * (C + 2 * E) / (a_loss * gamma * Real.sqrt (n : ℝ)) +
      4 * Real.exp (-1) / (a_loss * lambda0) + 1 := by
    dsimp [lambda0]; field_simp [hsq_pos.ne', hlog_pos.ne', hLoss.a_pos.ne', hdist.gamma_pos.ne']
    ring
  exact ⟨by rwa [← hB_eq, ← hS_eq], hpoly⟩

/-- **Repaired Corollary `cor::1` (`text.tex:730-736`)**: instantiating `algo::main` with the
repaired exhaustive search grid solver `approxDualMaximizer r λ₀` (`C = λ₀`, grid size
`≤ (2 ⌈√(nr)⌉ + 1)^r`, `λ₀ = √n log n`, `n ≥ 3`). -/
theorem cor_1_repaired {d r n m : ℕ} [NeZero d] (hn3 : 3 ≤ n)
    {ℓ : ℝ → ℝ} {a_loss : ℝ} (hLoss : LossAssumptions ℓ a_loss)
    {φ : ℕ → Fin d → ℝ} (hφ : IsPeriodicMaskSeries d r φ) (hm : (n + 1) * (d - r + 1) ≤ m)
    {Ωx : Type*} [MeasurableSpace Ωx] {Px : Measure Ωx} [IsProbabilityMeasure Px]
    (X : Fin n → Ωx → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ωx → ℝ)
    (hXY_indep : iIndepFun (fun i ξ ↦ (X i ξ, Y i ξ)) Px)
    {P : Measure (EuclideanSpace ℝ (Fin d) × ℝ)}
    (hXY_law : ∀ i, HasLaw (fun ξ ↦ (X i ξ, Y i ξ)) P Px)
    {eps gamma delta : ℝ} (hdist : DataDistributionAssumptions P φ eps gamma)
    {u₀ : Fin m → EuclideanSpace ℝ (Fin d)} (hu₀ : ∀ j, ‖u₀ j‖ = 1) (a₀ : Fin m → ℝ)
    (hdelta : 0 < delta) (hdelta1 : delta ≤ 1) :
    let lambda0 : ℝ := Real.sqrt (n : ℝ) * Real.log (n : ℝ)
    let hlambda0 : 0 < lambda0 :=
      mul_pos (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))) (by linarith [log_n_ge_one hn3])
    let findDir := fun x y (s : Fin (d - r + 1)) (θ : NetParams d m) ↦
      approxDualMaximizer r lambda0 ℓ φ x y θ (φ s.1)
    let E : ℝ := (n : ℝ) * eps + Real.sqrt ((n : ℝ) * Real.log (4 / delta) / 2)
    let S_bd : ℝ := 24 * Real.log (n : ℝ) / (a_loss * gamma) +
      8 * E / (a_loss * gamma * Real.sqrt (n : ℝ)) + 4 * Real.exp (-1) / (a_loss * lambda0) + 1
    (∀ s : Fin (d - r + 1), (approxUnitBallGrid d r n lambda0 (φ s.1)).card ≤
      (2 * Nat.ceil (Real.sqrt ((n : ℝ) * (r : ℝ))) + 1) ^ r) ∧
    1 - delta ≤ Px.real {ξ : Ωx |
      let x := fun i ↦ X i ξ; let y := fun i ↦ Y i ξ
      let θstar := algoOutput ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ (findDir x y)
      testError P φ θstar ≤
        6 * Real.log (n : ℝ) / (deriv ℓ 0 * gamma * Real.sqrt (n : ℝ)) +
        2 * E / (deriv ℓ 0 * gamma * (n : ℝ)) +
        (8 * (2 * S_bd + 1)) / (deriv ℓ 0 * Real.sqrt (n : ℝ)) +
        (4 / deriv ℓ 0) * Real.sqrt (2 * (Real.log (8 / delta) +
          Real.log (4 * (S_bd + 1))) / (n : ℝ)) ∧
      AlgoPolyTermination ℓ φ hφ hm x y lambda0 hlambda0 u₀ a₀ (findDir x y)} := by
  intro lambda0 hlambda0 findDir E S_bd; have hn : 0 < n := by omega
  have hlam0 : Real.sqrt (n : ℝ) ≤ lambda0 :=
    le_mul_of_one_le_right (Real.sqrt_nonneg _) (log_n_ge_one hn3)
  refine ⟨fun s ↦ (card_approxUnitBallGrid_le lambda0 (hφ.support_card_le s)).trans
    (Nat.pow_le_pow_left ?_ r), ?_⟩
  · have hnr : 1 ≤ (n : ℝ) * r := by exact_mod_cast Nat.mul_pos hn hφ.hr_pos
    have hceil1 : 1 ≤ Nat.ceil (Real.sqrt ((n : ℝ) * r)) :=
      Nat.one_le_ceil_iff.mpr (by linarith [Real.sqrt_le_sqrt hnr, Real.sqrt_one])
    have hdiv : (n : ℝ) * Real.sqrt (r : ℝ) / lambda0 ≤ Real.sqrt ((n : ℝ) * r) := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
      rw [Real.sqrt_mul hn_pos.le, div_le_iff₀ hlambda0]
      calc (n : ℝ) * Real.sqrt (r : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (r : ℝ) * Real.sqrt (n : ℝ)
          := by rw [mul_right_comm, Real.mul_self_sqrt hn_pos.le]
        _ ≤ Real.sqrt (n : ℝ) * Real.sqrt (r : ℝ) * lambda0 := by gcongr
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (max_le hceil1 (Nat.ceil_mono hdiv))) 1
  · refine (thm_algo_log_repaired hn3 hLoss hφ hm X Y hXY_indep hXY_law hdist hu₀ a₀ findDir
      (fun x y s θ ↦ norm_approxDualMaximizer_eq_one r lambda0 ℓ φ x y θ (φ s.1))
      hdelta hdelta1).trans (measureReal_mono fun ξ hξ ↦ ?_)
    have hbound := hξ lambda0 fun hx hy s u hu ↦
      approxDualMaximizer_spec r hn hlambda0 hLoss hx hy (hφ.binary s.1)
        (hφ.support_card_le s) hu
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    have h1 : 5 * Real.log (n : ℝ) / (deriv ℓ 0 * gamma * Real.sqrt (n : ℝ)) +
        (lambda0 + 2 * E) / (deriv ℓ 0 * gamma * n) =
        6 * Real.log (n : ℝ) / (deriv ℓ 0 * gamma * Real.sqrt (n : ℝ)) +
        2 * E / (deriv ℓ 0 * gamma * n) := by
      have hlam_eq : lambda0 / (deriv ℓ 0 * gamma * n) =
          Real.log (n : ℝ) / (deriv ℓ 0 * gamma * Real.sqrt (n : ℝ)) := by
        dsimp [lambda0]
        have hden : deriv ℓ 0 * gamma * n =
            (deriv ℓ 0 * gamma * Real.sqrt (n : ℝ)) * Real.sqrt (n : ℝ) := by
          rw [mul_assoc (deriv ℓ 0 * gamma), Real.mul_self_sqrt hn_pos.le]
        rw [hden]; field_simp [hsq_pos.ne', hLoss.deriv_zero_pos.ne', hdist.gamma_pos.ne']
      rw [add_div, show ∀ a b c : ℝ, a + (b + c) = (a + b) + c by intros; ring, hlam_eq]; ring
    have h2 : 20 * Real.log (n : ℝ) / (a_loss * gamma) +
        4 * (lambda0 + 2 * E) / (a_loss * gamma * Real.sqrt (n : ℝ)) +
        4 * Real.exp (-1) / (a_loss * lambda0) + 1 = S_bd := by
      dsimp [S_bd, lambda0]
      field_simp [hsq_pos.ne', hLoss.a_pos.ne', hdist.gamma_pos.ne', hlambda0.ne']
      ring
    rw [h1, h2] at hbound; exact hbound

end Papers.arxiv_2104_11895
