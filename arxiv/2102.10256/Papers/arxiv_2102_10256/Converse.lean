module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiwei Cheng, Sidharth Jaggi, Qiaoqiao Zhou,
   "Generalized Group Testing", arXiv:2102.10256, https://arxiv.org/abs/2102.10256, DOI:
   https://doi.org/10.1109/tit.2022.3218174. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2102_10256.Defs
public import PaperLib.InformationTheory.Entropy.Conditional
public import TauCeti.Probability.Distributions.Hypergeometric.Sampling

/-!
# Information-Theoretic Converse Bound for Non-Adaptive Group Testing

Formalizes the information-theoretic lower bound on the number of tests `T` required by any
non-adaptive group testing algorithm achieving reconstruction error at most `ε` under a monotone
probabilistic measurement function `f : ℕ → ℝ` (`lem:cv:series`, `lem:cv_H`, `thm:converse`).

## Formalization Notes
None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set Finset
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2102_10256

/-! ### Analytic logarithmic and binary-entropy bounds -/

/-- Lemma `lem:cv:series` (`lem_cv.tex`): for `a ∈ (0, 1)` and `b ∈ (-a, 1 - a)`,
`-a * Real.log a + (a + b) * Real.log (a + b) ≤ b * (1 + Real.log a) + b ^ 2 / a`. -/
theorem neg_mul_log_add_le {a b : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1)
    (hb : b ∈ Set.Ioo (-a) (1 - a)) :
    -a * Real.log a + (a + b) * Real.log (a + b) ≤ b * (1 + Real.log a) + b ^ 2 / a := by
  have ha0 : 0 < a := ha.1; have hab : 0 < a + b := by linarith [hb.1]
  have h1ba : 1 + b / a = (a + b) / a := by field_simp
  have hlog : Real.log (1 + b / a) ≤ b / a :=
    (Real.log_le_sub_one_of_pos (by rw [h1ba]; exact div_pos hab ha0)).trans_eq (by ring)
  rw [h1ba, Real.log_div hab.ne' ha0.ne'] at hlog
  have hmul := mul_nonneg hab.le (sub_nonneg.mpr hlog)
  have hba : (a + b) * (b / a) = b + b ^ 2 / a := by field_simp
  nlinarith

/-- Pointwise binary-entropy difference bound (`upb:H(Y_i)-H(Y_i|Z_i=a)`): for `μ ∈ (0, 1)` and
`p ∈ [0, 1]`, `Real.binEntropy μ - Real.binEntropy p` is at most
`(p - μ) * (Real.log μ - Real.log (1 - μ)) + (p - μ) ^ 2 / (μ * (1 - μ))`. -/
theorem binEntropy_sub_binEntropy_le {μ p : ℝ} (hμ : μ ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    Real.binEntropy μ - Real.binEntropy p ≤
      (p - μ) * (Real.log μ - Real.log (1 - μ)) + (p - μ) ^ 2 / (μ * (1 - μ)) := by
  have hμ0 : 0 < μ := hμ.1; have hμ1 : 0 < 1 - μ := sub_pos.mpr hμ.2
  rcases eq_or_lt_of_le hp.1 with rfl | hp0
  · rw [Real.binEntropy_zero, sub_zero, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def]
    have hlog : -Real.log (1 - μ) ≤ μ / (1 - μ) := by
      rw [← Real.log_inv]
      exact (Real.log_le_sub_one_of_pos (inv_pos.mpr hμ1)).trans_eq (by field_simp; ring)
    rw [show (0 - μ) ^ 2 / (μ * (1 - μ)) = μ / (1 - μ) by field_simp; ring]; linarith
  rcases eq_or_lt_of_le hp.2 with rfl | hp1
  · rw [Real.binEntropy_one, sub_zero, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    simp only [Real.negMulLog_def]
    have hlog : -Real.log μ ≤ (1 - μ) / μ := by
      rw [← Real.log_inv]
      exact (Real.log_le_sub_one_of_pos (inv_pos.mpr hμ0)).trans_eq (by field_simp)
    rw [show (1 - μ) ^ 2 / (μ * (1 - μ)) = (1 - μ) / μ by field_simp]; linarith
  · have h1 := neg_mul_log_add_le hμ (b := p - μ) ⟨by linarith, by linarith⟩
    have h2 := neg_mul_log_add_le (a := 1 - μ) ⟨hμ1, by linarith⟩ (b := μ - p)
      ⟨by linarith, by linarith⟩
    rw [add_sub_cancel] at h1
    rw [show 1 - μ + (μ - p) = 1 - p by ring, show (μ - p) ^ 2 = (p - μ) ^ 2 by ring] at h2
    have hquad : (p - μ) ^ 2 / μ + (p - μ) ^ 2 / (1 - μ) = (p - μ) ^ 2 / (μ * (1 - μ)) := by
      field_simp; ring
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub μ,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub p]
    simp only [Real.negMulLog_def]; linarith

/-! ### Hypergeometric sampling and single-test mutual information -/

private abbrev hgW (n d χ a : ℕ) := TauCeti.Probability.hypergeometricWeight n d χ a
private abbrev mDisc {α β : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] {g : α → β} : Measurable g := Measurable.of_discrete
private abbrev aemDisc {α β : Type*} [MeasurableSpace α] [DiscreteMeasurableSpace α]
    [MeasurableSpace β] {P : Measure α} {g : α → β} : AEMeasurable g P := mDisc.aemeasurable
private abbrev TrialSample (n T : ℕ) :=
  Finset (Fin n) × Matrix (Fin T) (Fin n) Bool × (Fin T → Bool) × Finset (Fin n)
private abbrev TestMat (T n : ℕ) := Matrix (Fin T) (Fin n) Bool
private abbrev Decoder (T n : ℕ) := TestMat T n → (Fin T → Bool) → PMF (Finset (Fin n))
private abbrev OutcomeProb (f : ℕ → ℝ) := ∀ x, f x ∈ Set.Icc 0 1
private abbrev FixedMeasure (f : ℕ → ℝ) (hf : OutcomeProb f) {n d T : ℕ}
    (hd : d ≤ n) (M : TestMat T n) (decoder : Decoder T n) :=
  nonAdaptiveTrialMeasure f hf n d T hd (PMF.pure M) decoder
private def poolDefectivesFin {T n : ℕ} (D : Finset (Fin n)) (M : TestMat T n) (t : Fin T) :
    Fin (n + 1) :=
  ⟨poolDefectives D M t, Nat.lt_succ_of_le
    ((poolDefectives_le_card D M t).trans ((Finset.card_le_univ D).trans_eq (Fintype.card_fin n)))⟩
private lemma hgW_eq_zero_of_not_mem (n d χ a : ℕ) (h : ¬ (a ≤ d ∧ a ≤ χ ∧ χ - a ≤ n - d)) :
    hgW n d χ a = 0 := by
  by_contra hne; exact h ((TauCeti.Probability.hypergeometricWeight_ne_zero_iff n d χ a).mp hne)
private lemma sum_hgW_range_eq_min {M : Type*} [AddCommMonoid M] [Module ℝ≥0∞ M]
    (n k₁ k₂ k₃ : ℕ) (hk : min k₂ k₃ ≤ k₁) (g : ℕ → M) :
    ∑ a ∈ Finset.range (k₁ + 1), hgW n k₂ k₃ a • g a =
      ∑ a ∈ Finset.range (min k₂ k₃ + 1), hgW n k₂ k₃ a • g a := by
  refine (Finset.sum_subset (Finset.range_mono (by omega)) fun a ha hnot ↦ ?_).symm
  simp only [Finset.mem_range, Nat.min_def] at ha hnot
  rw [hgW_eq_zero_of_not_mem n k₂ k₃ a (by split_ifs at ha hnot <;> omega), zero_smul]
private lemma sum_pmf_toReal_eq_one {α : Type*} [Fintype α] (p : PMF α) :
    ∑ a : α, (p a).toReal = 1 := by
  let _ : MeasurableSpace α := ⊤; have h1 : (∑ a : α, p a) = 1 := by
    have h := measure_univ (μ := p.toMeasure); rw [PMF.toMeasure_apply_fintype] at h
    simpa only [Set.indicator_univ] using h
  rw [← ENNReal.toReal_sum (fun _ _ ↦ PMF.apply_ne_top _ _), h1, ENNReal.toReal_one]
private lemma sum_ite_pmf_toReal {α : Type*} [Fintype α] (p : PMF α) (c : ℝ) (P : Prop)
    [Decidable P] : (∑ a : α, if P then c * (p a).toReal else 0) = if P then c else 0 := by
  by_cases hP : P
  · simp only [hP, ite_true, ← Finset.mul_sum, sum_pmf_toReal_eq_one, mul_one]
  · simp [hP]
private lemma map_real_singleton {Ω α : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] (P : Measure Ω)
    (g : Ω → α) (x : α) : (P.map g).real {x} = P.real (g ⁻¹' {x}) := by
  rw [Measure.real, Measure.real, Measure.map_apply mDisc (measurableSet_singleton x)]
private lemma map_pair_real_singleton {Ω α β : Type*} [MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] [DiscreteMeasurableSpace (α × β)]
    (P : Measure Ω) (U : Ω → α) (V : Ω → β) (u : α) (v : β) :
    (P.map fun ω ↦ (U ω, V ω)).real {(u, v)} = P.real (U ⁻¹' {u} ∩ V ⁻¹' {v}) := by
  rw [map_real_singleton]; congr 1; ext ω; simp
private lemma measureReal_eq_sum_inter {Ω α : Type*} [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω]
    [Fintype α] (P : Measure Ω) [IsFiniteMeasure P] (f : Ω → α) (S : Set Ω) :
    P.real S = ∑ a : α, P.real (f ⁻¹' {a} ∩ S) := by
  conv_lhs => rw [← show (⋃ a ∈ (Finset.univ : Finset α), (f ⁻¹' {a} ∩ S)) = S by ext ω; simp]
  rw [← measureReal_biUnion_finset (s := Finset.univ) (f := fun a : α ↦ f ⁻¹' {a} ∩ S)
    (fun i _ j _ hij ↦ Set.disjoint_left.mpr fun ω h1 h2 ↦ hij (h1.1.symm.trans h2.1))
    (fun _ _ ↦ MeasurableSet.of_discrete)]
private lemma hgW_symm {n d χ a : ℕ} (hd : d ≤ n) (hχ : χ ≤ n) : hgW n χ d a = hgW n d χ a := by
  by_cases h : a ≤ χ ∧ a ≤ d ∧ d - a ≤ n - χ
  · dsimp only [hgW]; rw [TauCeti.Probability.hypergeometricWeight_of_le h.2.1,
      TauCeti.Probability.hypergeometricWeight_of_le h.1,
      ENNReal.div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_pos hχ).ne')
        (ENNReal.natCast_ne_top _) (Nat.cast_ne_zero.mpr (Nat.choose_pos hd).ne')
        (ENNReal.natCast_ne_top _)]; norm_cast
    have h2 : (n - a).choose (χ - a) = (n - a).choose (n - χ) := by
      rw [← Nat.choose_symm (by omega : χ - a ≤ n - a), show (n - a) - (χ - a) = n - χ by omega]
    have h3 := Nat.choose_mul (n := n - a) (k := n - χ) (s := d - a) (by omega)
    rw [show (n - a) - (d - a) = n - d by omega,
      show (n - χ) - (d - a) = (n - d) - (χ - a) by omega,
      Nat.choose_symm (by omega : χ - a ≤ n - d)] at h3
    calc n.choose χ * (χ.choose a * (n - χ).choose (d - a))
        = (n.choose χ * χ.choose a) * (n - χ).choose (d - a) := by ring
      _ = n.choose a * ((n - a).choose (χ - a) * (n - χ).choose (d - a)) := by
          rw [Nat.choose_mul (n := n) h.1]; ring
      _ = (n.choose a * (n - a).choose (d - a)) * (n - d).choose (χ - a) := by rw [h2, h3]; ring
      _ = n.choose d * (d.choose a * (n - d).choose (χ - a)) := by
          rw [← Nat.choose_mul (n := n) h.2.1]; ring
  · rw [hgW_eq_zero_of_not_mem n χ d a h, hgW_eq_zero_of_not_mem n d χ a (by omega)]
private lemma map_poolDefectives_uniformDefectivePMF {T n d : ℕ} (hd : d ≤ n)
    (M : TestMat T n) (t : Fin T) :
    (uniformDefectivePMF n d hd).toMeasure.map (fun D ↦ poolDefectives D M t) =
      TauCeti.Probability.hypergeometricMeasure n d (poolSize M t) := by
  rw [toMeasure_uniformDefectivePMF n d hd, show (fun D : Finset (Fin n) ↦ poolDefectives D M t) =
      fun D ↦ #(D ∩ Finset.univ.filter fun i ↦ M t i) from funext fun D ↦
        poolDefectives_eq_card_inter D M t,
    Finset.map_card_inter_uniformOn_powersetCard, show #(Finset.univ : Finset (Fin n)) = n by simp,
    show #(Finset.univ ∩ Finset.univ.filter fun i ↦ M t i) = poolSize M t by
      rw [Finset.univ_inter, poolSize_def],
    TauCeti.Probability.hypergeometricMeasure_eq_sum_dirac (poolSize_le M t),
    TauCeti.Probability.hypergeometricMeasure_eq_sum_dirac hd,
    sum_hgW_range_eq_min n d (poolSize M t) d (Nat.min_le_right _ _),
    sum_hgW_range_eq_min n (poolSize M t) d (poolSize M t) (Nat.min_le_right _ _),
    Nat.min_comm (poolSize M t) d]
  exact Finset.sum_congr rfl fun a _ ↦ by rw [hgW_symm hd (poolSize_le M t)]
private lemma nonAdaptiveTrialPMF_map_fst (f : ℕ → ℝ) (hf : OutcomeProb f) (n d T : ℕ)
    (hd : d ≤ n) (design : PMF (TestMat T n)) (decoder : Decoder T n) :
    (nonAdaptiveTrialPMF f hf n d T hd design decoder).map Prod.fst =
      uniformDefectivePMF n d hd := by
  simp only [nonAdaptiveTrialPMF_def, PMF.map_bind, PMF.map_comp, Function.comp_def,
    show ∀ D : Finset (Fin n), (fun _ : Finset (Fin n) ↦ D) = Function.const _ D from fun _ ↦ rfl,
    PMF.map_const, PMF.bind_const, PMF.bind_pure]
private lemma fixedMeasure_real_eq_sum {f : ℕ → ℝ} {hf : OutcomeProb f} {n d T : ℕ} {hd : d ≤ n}
    {M : TestMat T n} {decoder : Decoder T n} (p : TrialSample n T → Prop) [DecidablePred p] :
    (FixedMeasure f hf hd M decoder).real {ω | p ω} =
      ∑ D : Finset (Fin n), ∑ Y : Fin T → Bool, ∑ Dhat : Finset (Fin n),
        if p (D, M, Y, Dhat) then
          (uniformDefectivePMF n d hd D).toReal * (testOutcomePMF f hf D M Y).toReal *
            (decoder M Y Dhat).toReal else 0 := by
  rw [Measure.real, FixedMeasure, nonAdaptiveTrialMeasure_def,
    (nonAdaptiveTrialPMF f hf n d T hd (PMF.pure M) decoder).toMeasure_apply_fintype,
    ENNReal.toReal_sum (fun _ _ ↦ by
      rw [Set.indicator_apply]; split_ifs <;> simp [PMF.apply_ne_top]),
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun D _ ↦ ?_; simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single M (fun M' _ hM' ↦ Finset.sum_eq_zero fun _ _ ↦
        Finset.sum_eq_zero fun _ _ ↦ by rw [Set.indicator_apply]; split_ifs <;> simp [hM'])
      (fun h ↦ absurd (Finset.mem_univ M) h)]
  refine Finset.sum_congr rfl fun Y _ ↦ Finset.sum_congr rfl fun Dhat _ ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs with hp
  · by_cases hD : D.card = d <;>
      simp [nonAdaptiveTrialPMF_apply, uniformDefectivePMF_apply, hD, ENNReal.toReal_mul]
  · simp
private lemma fixedMeasure_real_DYDhat {f : ℕ → ℝ} {hf : OutcomeProb f} {n d T : ℕ} {hd : d ≤ n}
    {M : TestMat T n} {decoder : Decoder T n} (D Dhat : Finset (Fin n)) (Y : Fin T → Bool) :
    (FixedMeasure f hf hd M decoder).real ((fun ω ↦ ω.1) ⁻¹' {D} ∩
        ((fun ω ↦ ω.2.2.2) ⁻¹' {Dhat} ∩ (fun ω ↦ ω.2.2.1) ⁻¹' {Y})) =
      (uniformDefectivePMF n d hd D).toReal * (testOutcomePMF f hf D M Y).toReal *
        (decoder M Y Dhat).toReal := by
  change (FixedMeasure f hf hd M decoder).real {ω | ω.1 = D ∧ ω.2.2.2 = Dhat ∧ ω.2.2.1 = Y} = _
  rw [fixedMeasure_real_eq_sum]; dsimp only
  rw [Finset.sum_eq_single D (fun _ _ h ↦ by simp [h]) (by simp),
    Finset.sum_eq_single Y (fun _ _ h ↦ by simp [h]) (by simp),
    Finset.sum_eq_single Dhat (fun _ _ h ↦ by simp [h]) (by simp)]; simp
private lemma fixedMeasure_real_D_and {f : ℕ → ℝ} {hf : OutcomeProb f} {n d T : ℕ} {hd : d ≤ n}
    {M : TestMat T n} {decoder : Decoder T n} (D : Finset (Fin n))
    (q : (Fin T → Bool) → Prop) [DecidablePred q] :
    (FixedMeasure f hf hd M decoder).real {ω | ω.1 = D ∧ q ω.2.2.1} =
      (uniformDefectivePMF n d hd D).toReal *
        ∑ Y ∈ Finset.univ.filter q, (testOutcomePMF f hf D M Y).toReal := by
  rw [fixedMeasure_real_eq_sum]; dsimp only
  rw [Finset.sum_eq_single D (fun _ _ h ↦ by simp [h]) (by simp)]
  simp only [eq_self, true_and, sum_ite_pmf_toReal]
  simp_rw [← mul_ite_zero, ← Finset.mul_sum, ← Finset.sum_filter]
private lemma fixedMeasure_real_DY {f : ℕ → ℝ} {hf : OutcomeProb f} {n d T : ℕ} {hd : d ≤ n}
    {M : TestMat T n} {decoder : Decoder T n} (D : Finset (Fin n)) (Y : Fin T → Bool) :
    (FixedMeasure f hf hd M decoder).real ((fun ω ↦ ω.1) ⁻¹' {D} ∩ (fun ω ↦ ω.2.2.1) ⁻¹' {Y}) =
      (uniformDefectivePMF n d hd D).toReal * (testOutcomePMF f hf D M Y).toReal := by
  change (FixedMeasure f hf hd M decoder).real {ω | ω.1 = D ∧ ω.2.2.1 = Y} = _
  rw [fixedMeasure_real_D_and D (fun Y' ↦ Y' = Y), Finset.filter_eq',
    ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ Y) h), Finset.sum_singleton]
private lemma testOutcomePMF_map_eval (f : ℕ → ℝ) (hf : OutcomeProb f) {T n : ℕ}
    (D : Finset (Fin n)) (M : TestMat T n) (t : Fin T) :
    (testOutcomePMF f hf D M).map (fun Y ↦ Y t) =
      bernoulliBitPMF (f (poolDefectives D M t)) (hf _) := by
  ext b; rw [PMF.map_apply, tsum_eq_sum (fun a ha ↦ absurd (Finset.mem_univ a) ha)]
  let e : (Fin T → Bool) ≃ Bool × ({s : Fin T // s ≠ t} → Bool) :=
    { toFun := fun Y ↦ (Y t, fun s ↦ Y s.1),
      invFun := fun p s ↦ if h : s = t then p.1 else p.2 ⟨s, h⟩,
      left_inv := fun Y ↦ funext fun s ↦ by dsimp; split_ifs with h <;> simp [h],
      right_inv := fun ⟨b', Y'⟩ ↦ Prod.ext (by simp) (funext fun x ↦ by simp [x.2]) }
  convert (Equiv.sum_comp e.symm (fun Y : Fin T → Bool ↦
    if b = Y t then testOutcomePMF f hf D M Y else 0)).symm.trans ?_
  simp only [e, Equiv.coe_fn_symm_mk, testOutcomePMF_apply, Fintype.sum_prod_type, dite_true]
  have hsingle (b' : Bool) : ∑ Y' : {s : Fin T // s ≠ t} → Bool,
        (if b = b' then ∏ s : Fin T, bernoulliBitPMF (f (poolDefectives D M s)) (hf _)
          (if h : s = t then b' else Y' ⟨s, h⟩) else 0) =
      if b = b' then bernoulliBitPMF (f (poolDefectives D M t)) (hf _) b' else 0 := by
    by_cases hbb : b = b'
    · subst hbb; simp only [ite_true]
      have hprod (Y' : {s : Fin T // s ≠ t} → Bool) :
          ∏ s : Fin T, bernoulliBitPMF (f (poolDefectives D M s)) (hf _)
            (if h : s = t then b else Y' ⟨s, h⟩) =
          bernoulliBitPMF (f (poolDefectives D M t)) (hf _) b * ∏ s : {s : Fin T // s ≠ t},
              bernoulliBitPMF (f (poolDefectives D M s.1)) (hf _) (Y' s) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t), dite_eq_left rfl]
        congr 1; refine Finset.prod_bij
          (fun (s : Fin T) hs ↦ (⟨s, (Finset.mem_erase.mp hs).1⟩ : {s : Fin T // s ≠ t}))
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun s _ ↦ ⟨s.1, Finset.mem_erase.mpr ⟨s.2, Finset.mem_univ _⟩, rfl⟩)
          (fun s hs ↦ by simp [(Finset.mem_erase.mp hs).1])
      simp_rw [hprod, ← Finset.mul_sum]; rw [← Fintype.prod_sum, Finset.prod_eq_one, mul_one]
      intro s _; rw [Fintype.sum_bool]
      simpa [bernoulliBitPMF_apply] using bernoulliBitPMF_sum _ (hf _)
    · simp [hbb]
  rw [Finset.sum_congr rfl fun b' _ ↦ hsingle b']; simp
private lemma map_poolDefectivesFin_outcome_eval (f : ℕ → ℝ) (hf : OutcomeProb f) {n d T : ℕ}
    (hd : d ≤ n) (M : TestMat T n) (decoder : Decoder T n) (t : Fin T)
    (a : Fin (n + 1)) (b : Bool) :
    ((FixedMeasure f hf hd M decoder).map
        (fun ω ↦ (poolDefectivesFin ω.1 M t, ω.2.2.1 t))).real {(a, b)} =
      (hgW n d (poolSize M t) a).toReal * (if b then f a else 1 - f a) := by
  have hpre : ((fun ω : TrialSample n T ↦ (poolDefectivesFin ω.1 M t, ω.2.2.1 t)) ⁻¹' {(a, b)}) =
      {ω | poolDefectivesFin ω.1 M t = a ∧ ω.2.2.1 t = b} := by ext ω; simp
  rw [map_real_singleton, hpre, fixedMeasure_real_eq_sum]; dsimp only
  have hfix (D : Finset (Fin n)) : (∑ Y : Fin T → Bool, ∑ Dhat : Finset (Fin n),
        if poolDefectivesFin D M t = a ∧ Y t = b then
          (uniformDefectivePMF n d hd D).toReal * (testOutcomePMF f hf D M Y).toReal *
            (decoder M Y Dhat).toReal else 0) =
      if poolDefectivesFin D M t = a then
        (uniformDefectivePMF n d hd D).toReal * (if b then f a else 1 - f a) else 0 := by
    by_cases hDa : poolDefectivesFin D M t = a
    · simp only [hDa, true_and, ite_true, sum_ite_pmf_toReal]
      simp_rw [← mul_ite_zero, ← Finset.mul_sum]
      have hmap : ∑ Y : Fin T → Bool, (if Y t = b then (testOutcomePMF f hf D M Y).toReal else 0) =
          ((testOutcomePMF f hf D M).map (fun Y ↦ Y t) b).toReal := by
        rw [PMF.map_apply, tsum_eq_sum (fun y hy ↦ absurd (Finset.mem_univ y) hy),
          ENNReal.toReal_sum (fun _ _ ↦ by
            split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
        refine Finset.sum_congr rfl fun Y _ ↦ ?_; by_cases hYb : Y t = b <;> simp [hYb, Ne.symm]
      rw [hmap, testOutcomePMF_map_eval, bernoulliBitPMF_toReal,
        show poolDefectives D M t = a from congrArg Fin.val hDa]
    · simp [hDa]
  simp_rw [hfix, ← Finset.sum_filter, ← Finset.sum_mul]; congr 1
  have h1 := congrArg (fun μ : Measure ℕ ↦ μ.real {(a : ℕ)})
    (map_poolDefectives_uniformDefectivePMF hd M t)
  simp only [Measure.real, TauCeti.Probability.hypergeometricMeasure_singleton hd a] at h1
  classical
  rw [← h1, Measure.map_apply mDisc (measurableSet_singleton _),
    (uniformDefectivePMF n d hd).toMeasure_apply_fintype, ENNReal.toReal_sum (fun D _ ↦ by
      rw [Set.indicator_apply]; split_ifs
      · simp only [uniformDefectivePMF_apply, ne_eq]
        split_ifs
        · exact ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.choose_pos hd).ne')
        · exact ENNReal.zero_ne_top
      · exact ENNReal.zero_ne_top)]
  simp_rw [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff,
    apply_ite ENNReal.toReal, ENNReal.toReal_zero, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext D; simp [poolDefectivesFin, Fin.ext_iff]
private lemma sum_hgW_range_eq_univ {n d χ : ℕ} (hd : d ≤ n) (g : ℕ → ℝ) :
    ∑ a ∈ Finset.range (d + 1), (hgW n d χ a).toReal * g a =
      ∑ a : Fin (n + 1), (hgW n d χ a).toReal * g a := by
  rw [Fin.sum_univ_eq_sum_range (n := n + 1) (f := fun a : ℕ ↦ (hgW n d χ a).toReal * g a)]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun a ha hnot ↦ ?_
  rw [Finset.mem_range] at ha hnot; simp [hgW_eq_zero_of_not_mem n d χ a (by omega)]
private lemma sum_hgW_toReal {n d χ : ℕ} (hd : d ≤ n) (hχ : χ ≤ n) :
    ∑ a ∈ Finset.range (d + 1), (hgW n d χ a).toReal = 1 := by
  have h1 : ∑ a ∈ Finset.range (d + 1), hgW n d χ a =
      ∑ a ∈ Finset.range (min d χ + 1), hgW n d χ a := by
    simpa only [smul_eq_mul, mul_one] using
      sum_hgW_range_eq_min n d d χ (Nat.min_le_left _ _) (fun _ ↦ (1 : ℝ≥0∞))
  have h2 : ∑ a ∈ Finset.range (χ + 1), hgW n d χ a =
      ∑ a ∈ Finset.range (min d χ + 1), hgW n d χ a := by
    simpa only [smul_eq_mul, mul_one] using
      sum_hgW_range_eq_min n χ d χ (Nat.min_le_right _ _) (fun _ ↦ (1 : ℝ≥0∞))
  rw [← ENNReal.toReal_sum (fun a _ ↦ TauCeti.Probability.hypergeometricWeight_ne_top n d χ a hχ),
    h1, ← h2, TauCeti.Probability.sum_hypergeometricWeight hd hχ, ENNReal.toReal_one]
private lemma mutualInfoRV_outcome_poolDefectives_eq_fin (f : ℕ → ℝ) (hf : OutcomeProb f)
    {n d T : ℕ} (hd : d ≤ n) (M : TestMat T n) (decoder : Decoder T n) (t : Fin T) :
    mutualInfoRV (fun ω ↦ ω.2.2.1 t) (fun ω ↦ poolDefectives ω.1 M t)
        (FixedMeasure f hf hd M decoder) =
      mutualInfoRV (fun ω ↦ ω.2.2.1 t) (fun ω ↦ poolDefectivesFin ω.1 M t)
        (FixedMeasure f hf hd M decoder) := by
  refine le_antisymm ?_ ?_
  · have h1 := mutualInfoRV_comp_le (P := FixedMeasure f hf hd M decoder)
      (X := fun ω ↦ ω.2.2.1 t) (Y := fun ω ↦ poolDefectivesFin ω.1 M t)
      aemDisc aemDisc (f := id) (g := Fin.val) mDisc mDisc
    dsimp only [Function.comp_def, id_eq] at h1; exact h1
  · let clampA : ℕ → Fin (n + 1) := fun a ↦ ⟨min a n, Nat.lt_succ_of_le (min_le_right a n)⟩
    have h2 := mutualInfoRV_comp_le (P := FixedMeasure f hf hd M decoder)
      (X := fun ω ↦ ω.2.2.1 t) (Y := fun ω ↦ poolDefectives ω.1 M t) (f := id) (g := clampA)
      aemDisc aemDisc mDisc mDisc
    have hcomp2 : (clampA ∘ fun ω : TrialSample n T ↦ poolDefectives ω.1 M t) =
        fun ω ↦ poolDefectivesFin ω.1 M t := by
      ext ω; exact min_eq_left (Nat.lt_succ_iff.mp (poolDefectivesFin ω.1 M t).2)
    simpa [Function.comp_def] using (hcomp2 ▸ h2)
private lemma toReal_mutualInfoRV_outcome_poolDefectives_eq_sum (f : ℕ → ℝ) (hf : OutcomeProb f)
    {n d T : ℕ} (hd : d ≤ n) (M : TestMat T n) (decoder : Decoder T n) (t : Fin T) :
    (mutualInfoRV (fun ω ↦ ω.2.2.1 t) (fun ω ↦ poolDefectives ω.1 M t)
        (FixedMeasure f hf hd M decoder)).toReal =
      ∑ a ∈ Finset.range (d + 1), (hgW n d (poolSize M t) a).toReal *
        (Real.binEntropy (hypergeomTestMean f n d (poolSize M t)) - Real.binEntropy (f a)) := by
  let P := FixedMeasure f hf hd M decoder; let χ := poolSize M t; have hχ : χ ≤ n := poolSize_le M t
  rw [mutualInfoRV_outcome_poolDefectives_eq_fin,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal aemDisc aemDisc]
  have hY : shannonEntropyRVReal (fun ω ↦ ω.2.2.1 t) P =
      Real.binEntropy (hypergeomTestMean f n d χ) := by
    rw [shannonEntropyRVReal_def, shannonEntropyReal_def, Fintype.sum_bool]
    have hpt (b : Bool) : (P.map fun ω ↦ ω.2.2.1 t).real {b} =
        ∑ a ∈ Finset.range (d + 1), (hgW n d χ a).toReal * (if b then f a else 1 - f a) := by
      rw [map_real_singleton, measureReal_eq_sum_inter P (fun ω ↦ poolDefectivesFin ω.1 M t)]
      simp_rw [← map_pair_real_singleton, P, map_poolDefectivesFin_outcome_eval f hf hd M decoder t]
      exact (sum_hgW_range_eq_univ hd (fun a ↦ if b then f a else 1 - f a)).symm
    have htrue : (P.map fun ω ↦ ω.2.2.1 t).real {true} = hypergeomTestMean f n d χ := by
      rw [hpt true, hypergeomTestMean_def]; simp
    have hfalse : (P.map fun ω ↦ ω.2.2.1 t).real {false} = 1 - hypergeomTestMean f n d χ := by
      have huniv : ({true} : Set Bool) ∪ {false} = Set.univ := by ext b; cases b <;> simp
      have hsum : (P.map fun ω ↦ ω.2.2.1 t).real {true} +
          (P.map fun ω ↦ ω.2.2.1 t).real {false} = 1 := by
        rw [← measureReal_union (by simp) (measurableSet_singleton _), huniv,
          Measure.real, measure_univ, ENNReal.toReal_one]
      linarith
    rw [htrue, hfalse, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have hYcond : condEntropyRVReal (fun ω ↦ ω.2.2.1 t) (fun ω ↦ poolDefectivesFin ω.1 M t) P =
      ∑ a ∈ Finset.range (d + 1), (hgW n d χ a).toReal * Real.binEntropy (f a) := by
    rw [condEntropyRVReal_def, condEntropyReal_def]
    have hpair (b : Bool) (a : Fin (n + 1)) :
        (P.map fun ω ↦ (ω.2.2.1 t, poolDefectivesFin ω.1 M t)).real {(b, a)} =
          (hgW n d χ a).toReal * (if b then f a else 1 - f a) := by
      rw [map_pair_real_singleton, Set.inter_comm, ← map_pair_real_singleton]
      exact map_poolDefectivesFin_outcome_eval f hf hd M decoder t a b
    have hsnd (a : Fin (n + 1)) :
        (P.map fun ω ↦ (ω.2.2.1 t, poolDefectivesFin ω.1 M t)).snd.real {a} =
          (hgW n d χ a).toReal := by
      rw [Measure.real, Measure.snd_apply (measurableSet_singleton a), ← Measure.real,
        measureReal_eq_sum_inter _ Prod.fst, Fintype.sum_bool,
        show (Prod.fst ⁻¹' {true} ∩ Prod.snd ⁻¹' {a} : Set (Bool × Fin (n + 1))) = {(true, a)} by
          ext ⟨x, y⟩; simp,
        show (Prod.fst ⁻¹' {false} ∩ Prod.snd ⁻¹' {a} : Set (Bool × Fin (n + 1))) = {(false, a)} by
          ext ⟨x, y⟩; simp, hpair true a, hpair false a]; simp; ring
    simp_rw [hsnd, hpair, Fintype.sum_bool]
    rw [Finset.sum_add_distrib, ← Finset.sum_add_distrib, sum_hgW_range_eq_univ hd]
    refine Finset.sum_congr rfl fun a _ ↦ ?_; set w := (hgW n d χ a).toReal
    by_cases hw : w = 0
    · simp [hw]
    · have h1 : w / (w * f a) = (f a)⁻¹ := by by_cases hfa : f a = 0 <;> [simp [hfa]; field_simp]
      have h2 : w / (w * (1 - f a)) = (1 - f a)⁻¹ := by
        by_cases hfa : 1 - f a = 0 <;> [simp [hfa]; field_simp]
      simp only [ite_true, ite_false, Bool.false_eq_true]
      rw [h1, h2, Real.log_inv, Real.log_inv, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
      simp only [Real.negMulLog_def]; ring
  calc shannonEntropyRVReal (fun ω ↦ ω.2.2.1 t) P -
        condEntropyRVReal (fun ω ↦ ω.2.2.1 t) (fun ω ↦ poolDefectivesFin ω.1 M t) P
      = (∑ a ∈ Finset.range (d + 1), (hgW n d χ a).toReal) *
          Real.binEntropy (hypergeomTestMean f n d χ) -
        ∑ a ∈ Finset.range (d + 1), (hgW n d χ a).toReal * Real.binEntropy (f a) := by
        rw [hY, hYcond, sum_hgW_toReal hd hχ, one_mul]
    _ = ∑ a ∈ Finset.range (d + 1), (hgW n d (poolSize M t) a).toReal *
          (Real.binEntropy (hypergeomTestMean f n d (poolSize M t)) - Real.binEntropy (f a)) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ ↦ ?_; dsimp only [χ]; ring
private lemma hypergeomTestVar_zero_or_full (f : ℕ → ℝ) {n d χ : ℕ}
    (hd : d ≤ n) (hχ : χ = 0 ∨ χ = n) : hypergeomTestVar f n d χ = 0 := by
  rw [hypergeomTestVar_def]; refine Finset.sum_eq_zero fun a ha ↦ ?_; rw [Finset.mem_range] at ha
  rcases hχ with hχ0 | hχn
  · by_cases ha0 : a = 0
    · rw [hχ0, ha0]; have hm0 : hypergeomTestMean f n d 0 = f 0 := by
        rw [hypergeomTestMean_def, Finset.sum_eq_single 0
          (fun b _ hb0 ↦ by simp [hgW_eq_zero_of_not_mem n d 0 b (by omega)]) (by simp),
          TauCeti.Probability.hypergeometricWeight_of_le (Nat.zero_le _)]; simp
      rw [hm0, sub_self]; ring
    · simp [hgW_eq_zero_of_not_mem n d χ a (by omega)]
  · by_cases had : a = d
    · rw [hχn, had]; have hmd : hypergeomTestMean f n d n = f d := by
        rw [hypergeomTestMean_def, Finset.sum_eq_single d
          (fun b _ hbd ↦ by simp [hgW_eq_zero_of_not_mem n d n b (by omega)]) (by simp),
          TauCeti.Probability.hypergeometricWeight_of_le hd]; simp
      rw [hmd, sub_self]; ring
    · simp [hgW_eq_zero_of_not_mem n d χ a (by omega)]

/-- When `hypergeomTestVar f n d (poolSize M t) = 0` (including when `poolSize M t = 0` or
`poolSize M t = n`), the single-test mutual information `I(Y_t; A_t)` vanishes. -/
theorem toReal_mutualInfoRV_outcome_poolDefectives_eq_zero_of_var_eq_zero (f : ℕ → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc 0 1) {n d T : ℕ} (hd : d ≤ n) (M : Matrix (Fin T) (Fin n) Bool)
    (decoder : Matrix (Fin T) (Fin n) Bool → (Fin T → Bool) → PMF (Finset (Fin n)))
    (t : Fin T) (hvar : hypergeomTestVar f n d (poolSize M t) = 0) :
    (mutualInfoRV (fun ω ↦ ω.2.2.1 t) (fun ω ↦ poolDefectives ω.1 M t)
      (nonAdaptiveTrialMeasure f hf n d T hd (PMF.pure M) decoder)).toReal = 0 := by
  rw [toReal_mutualInfoRV_outcome_poolDefectives_eq_sum f hf hd M decoder t]
  refine Finset.sum_eq_zero fun a ha ↦ ?_
  by_cases hw : (hgW n d (poolSize M t) a).toReal = 0
  · simp [hw]
  · have hpos : 0 < (hgW n d (poolSize M t) a).toReal :=
      lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hw)
    have hle : (hgW n d (poolSize M t) a).toReal *
        (f a - hypergeomTestMean f n d (poolSize M t)) ^ 2 ≤
        hypergeomTestVar f n d (poolSize M t) := by
      rw [hypergeomTestVar_def]
      exact Finset.single_le_sum (f := fun b ↦ (hgW n d (poolSize M t) b).toReal *
        (f b - hypergeomTestMean f n d (poolSize M t)) ^ 2) (fun b _ ↦ by positivity) ha
    have hsq : (f a - hypergeomTestMean f n d (poolSize M t)) ^ 2 = 0 := by nlinarith
    simp [sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)]

/-- Lemma `lem:cv_H` (`converse.tex:97-104`, `lem_cv.tex:17-72`): single-test hypergeometric
mutual information bound `I(Y_t; A_t) / log 2 ≤ σ²(χ_t) log₂ e / (μ(χ_t)(1 - μ(χ_t)))` when
`0 < σ²(χ_t)`, and `I(Y_t; A_t) / log 2 ≤ log₂ e / h(f)` for every test `t`. -/
theorem toReal_mutualInfoRV_outcome_poolDefectives_le (f : ℕ → ℝ)
    (hf_mono : Monotone f) (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) {n d T : ℕ}
    (hd1 : 1 ≤ d) (hdn : d < n) (hf_lt : f 0 < f d) (M : Matrix (Fin T) (Fin n) Bool)
    (decoder : Matrix (Fin T) (Fin n) Bool → (Fin T → Bool) → PMF (Finset (Fin n)))
    (t : Fin T) :
    (0 < hypergeomTestVar f n d (poolSize M t) →
      (mutualInfoRV (fun ω ↦ ω.2.2.1 t) (fun ω ↦ poolDefectives ω.1 M t)
          (nonAdaptiveTrialMeasure f hf_mem n d T hdn.le (PMF.pure M) decoder)).toReal /
          Real.log 2 ≤
        (hypergeomTestVar f n d (poolSize M t) * Real.logb 2 (Real.exp 1)) /
          (hypergeomTestMean f n d (poolSize M t) *
            (1 - hypergeomTestMean f n d (poolSize M t)))) ∧
    (mutualInfoRV (fun ω ↦ ω.2.2.1 t) (fun ω ↦ poolDefectives ω.1 M t)
        (nonAdaptiveTrialMeasure f hf_mem n d T hdn.le (PMF.pure M) decoder)).toReal /
        Real.log 2 ≤
      Real.logb 2 (Real.exp 1) / concentrationParam f n d := by
  let χ := poolSize M t; have hχ : χ ≤ n := poolSize_le M t
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb : Real.logb 2 (Real.exp 1) = (Real.log 2)⁻¹ := by simp [Real.logb]
  have hw1 := sum_hgW_toReal hdn.le hχ
  have hvar_bound (hvar : 0 < hypergeomTestVar f n d χ) :
      (mutualInfoRV (fun ω ↦ ω.2.2.1 t) (fun ω ↦ poolDefectives ω.1 M t)
          (FixedMeasure f hf_mem hdn.le M decoder)).toReal / Real.log 2 ≤
        (hypergeomTestVar f n d χ * Real.logb 2 (Real.exp 1)) /
          (hypergeomTestMean f n d χ * (1 - hypergeomTestMean f n d χ)) := by
    have hmean_pos := hvar.trans_le (hypergeomTestVar_le_mul_one_sub hdn.le hχ hf_mem)
    have hm0 := (hf_mem 0).1.trans (le_hypergeomTestMean hdn.le hχ hf_mono)
    have hm1 := (hypergeomTestMean_le hdn.le hχ hf_mono).trans (hf_mem d).2
    have hμ : hypergeomTestMean f n d χ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by
      by_contra! h0; rw [le_antisymm h0 hm0, zero_mul] at hmean_pos; exact lt_irrefl 0 hmean_pos, by
      by_contra! h1; rw [le_antisymm hm1 h1, sub_self, mul_zero] at hmean_pos
      exact lt_irrefl 0 hmean_pos⟩
    rw [toReal_mutualInfoRV_outcome_poolDefectives_eq_sum f hf_mem hdn.le M decoder t]
    set μ := hypergeomTestMean f n d χ
    let g (a : ℕ) := (f a - μ) * (Real.log μ - Real.log (1 - μ)) + (f a - μ) ^ 2 / (μ * (1 - μ))
    have hsum_le : ∑ a ∈ Finset.range (d + 1),
        (hgW n d χ a).toReal * (Real.binEntropy μ - Real.binEntropy (f a)) ≤
        ∑ a ∈ Finset.range (d + 1), (hgW n d χ a).toReal * g a :=
      Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
        (binEntropy_sub_binEntropy_le hμ (hf_mem a)) ENNReal.toReal_nonneg
    have hsum_eq : ∑ a ∈ Finset.range (d + 1), (hgW n d χ a).toReal * g a =
        hypergeomTestVar f n d χ / (μ * (1 - μ)) := by
      dsimp only [g]
      simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul,
        ← mul_div_assoc, ← Finset.sum_div, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [hw1, one_mul, ← hypergeomTestMean_def, sub_self]
      simp only [zero_mul, sub_zero, zero_add]; rw [← hypergeomTestVar_def]
    refine (div_le_div_of_nonneg_right (hsum_le.trans_eq hsum_eq) hlog2.le).trans_eq ?_
    rw [hlogb, div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]; ring
  refine ⟨hvar_bound, ?_⟩
  rcases eq_or_lt_of_le (show 0 ≤ hypergeomTestVar f n d χ by
      rw [hypergeomTestVar_def]
      exact Finset.sum_nonneg fun _ _ ↦ by positivity) with hvar0 | hvar_pos
  · rw [toReal_mutualInfoRV_outcome_poolDefectives_eq_zero_of_var_eq_zero f hf_mem hdn.le M
      decoder t hvar0.symm, zero_div]
    have hc := zero_lt_one.trans_le (one_le_concentrationParam hd1 hdn hf_mono hf_mem hf_lt)
    rw [hlogb]; positivity
  · have hχ1 : 1 ≤ χ := by
      by_contra! hlt; linarith [hypergeomTestVar_zero_or_full f hdn.le (Or.inl (by omega : χ = 0))]
    have hχn1 : χ ≤ n - 1 := by
      by_contra! hgt; linarith [hypergeomTestVar_zero_or_full f hdn.le (Or.inr (by omega : χ = n))]
    have hratio := div_le_inv_concentrationParam hd1 hdn hf_mono hf_mem hf_lt
      (Finset.mem_Icc.mpr ⟨hχ1, hχn1⟩)
    refine (hvar_bound hvar_pos).trans ?_
    rw [mul_comm _ (Real.logb 2 (Real.exp 1)), mul_div_assoc, div_eq_mul_inv (Real.logb 2 _)]
    exact mul_le_mul_of_nonneg_left hratio (by rw [hlogb]; positivity)

/-! ### Entropy of the defective set, Fano inequality, and chain rule -/

private lemma nonAdaptiveTrialMeasure_defective_card_ne_null (f : ℕ → ℝ) (hf : OutcomeProb f)
    {n d T : ℕ} (hd : d ≤ n) (design : PMF (TestMat T n)) (decoder : Decoder T n) :
    nonAdaptiveTrialMeasure f hf n d T hd design decoder {ω | ω.1.card ≠ d} = 0 := by
  change nonAdaptiveTrialMeasure f hf n d T hd design decoder
    (Prod.fst ⁻¹' {D : Finset (Fin n) | D.card ≠ d}) = 0
  rw [← Measure.map_apply mDisc MeasurableSet.of_discrete, nonAdaptiveTrialMeasure_def,
    PMF.toMeasure_map (p := nonAdaptiveTrialPMF f hf n d T hd design decoder) (f := Prod.fst) mDisc,
    nonAdaptiveTrialPMF_map_fst, (uniformDefectivePMF n d hd).toMeasure_apply_fintype]
  refine Finset.sum_eq_zero fun D _ ↦ ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs with hD <;>
    simp [uniformDefectivePMF_apply, hD]

/-- Equation `eq:cv:H(x)` (`converse.tex:24-26`): `H(D) = log (n.choose d)`. -/
theorem shannonEntropyRVReal_defective_eq (f : ℕ → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1)
    {n d T : ℕ} (hd : d ≤ n) (design : PMF (Matrix (Fin T) (Fin n) Bool))
    (decoder : Matrix (Fin T) (Fin n) Bool → (Fin T → Bool) → PMF (Finset (Fin n))) :
    shannonEntropyRVReal (fun ω ↦ ω.1)
        (nonAdaptiveTrialMeasure f hf n d T hd design decoder) =
      Real.log (n.choose d) := by
  rw [shannonEntropyRVReal_def, nonAdaptiveTrialMeasure_def,
    PMF.toMeasure_map (p := nonAdaptiveTrialPMF f hf n d T hd design decoder)
      (f := fun ω : TrialSample n T ↦ ω.1) mDisc,
    nonAdaptiveTrialPMF_map_fst, shannonEntropyReal_def]
  have hpos : (0 : ℝ) < n.choose d := Nat.cast_pos.mpr (Nat.choose_pos hd)
  rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset (Fin n)).powersetCard d))
    (fun D _ hnot ↦ by
      have hd_ne : D.card ≠ d := fun heq ↦
        hnot (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ D, heq⟩)
      simp [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        uniformDefectivePMF_apply, hd_ne])]
  have hterm : ∀ D ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
      Real.negMulLog ((uniformDefectivePMF n d hd).toMeasure.real {D}) =
        ((n.choose d : ℝ))⁻¹ * Real.log (n.choose d) := fun D hD ↦ by
    simp [Measure.real, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      uniformDefectivePMF_apply, (Finset.mem_powersetCard.mp hD).2,
      Real.negMulLog_eq_neg, Real.log_inv]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

/-- Fano inequality `eq:cv:H(x|xh)` (`converse.tex:27-30`): for fixed test matrix `M` and
`1 ≤ d < n`, `H(D | Dhat) ≤ log 2 + Pr[Dhat ≠ D] * log (n.choose d)`. -/
theorem condEntropyRVReal_defective_le_fano (f : ℕ → ℝ) (hf : ∀ x, f x ∈ Set.Icc 0 1)
    {n d T : ℕ} (hd1 : 1 ≤ d) (hdn : d < n) (M : Matrix (Fin T) (Fin n) Bool)
    (decoder : Matrix (Fin T) (Fin n) Bool → (Fin T → Bool) → PMF (Finset (Fin n))) :
    condEntropyRVReal (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.2)
        (nonAdaptiveTrialMeasure f hf n d T hdn.le (PMF.pure M) decoder) ≤
      Real.log 2 +
        (nonAdaptiveTrialMeasure f hf n d T hdn.le (PMF.pure M) decoder).real
          {ω | ω.2.2.2 ≠ ω.1} * Real.log (n.choose d) := by
  let P := FixedMeasure f hf hdn.le M decoder; let Sd := {D : Finset (Fin n) // D.card = d}
  have hcardSd : Fintype.card Sd = n.choose d := by
    rw [Fintype.card_subtype, show (Finset.univ.filter fun D : Finset (Fin n) ↦ D.card = d) =
        (Finset.univ : Finset (Fin n)).powersetCard d by ext D; simp [Finset.mem_powersetCard],
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have h2le : 2 ≤ Fintype.card Sd := by
    rw [hcardSd]; obtain ⟨n', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    rw [Nat.choose_succ_succ, Nat.succ_eq_add_one]
    have := Nat.choose_pos (n := n') (k := d') (by omega)
    have := Nat.choose_pos (n := n') (k := d' + 1) (by omega); omega
  have hne : Nonempty Sd := Fintype.card_pos_iff.mp (by omega)
  let clamp : Finset (Fin n) → Sd :=
    fun E ↦ if h : E.card = d then ⟨E, h⟩ else Classical.arbitrary Sd
  have hnull := nonAdaptiveTrialMeasure_defective_card_ne_null f hf hdn.le (PMF.pure M) decoder
  have hcond_eq : condEntropyRVReal (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.2) P =
      condEntropyRVReal (fun ω ↦ clamp ω.1) (fun ω ↦ ω.2.2.2) P := by
    rw [condEntropyRVReal_def, condEntropyRVReal_def, condEntropyReal_def, condEntropyReal_def]
    let μ₁ := P.map fun ω ↦ (ω.1, ω.2.2.2); let μ₂ := P.map fun ω ↦ (clamp ω.1, ω.2.2.2)
    have hsnd : μ₁.snd = μ₂.snd := by
      dsimp only [μ₁, μ₂]
      rw [Measure.snd, Measure.snd, Measure.map_map mDisc mDisc, Measure.map_map mDisc mDisc]; rfl
    rw [hsnd]; refine Finset.sum_congr rfl fun Dhat _ ↦ ?_
    have hbij (E : Sd) : μ₂.real {(E, Dhat)} = μ₁.real {(E.1, Dhat)} := by
      simp only [μ₁, μ₂, Measure.real, Measure.map_apply mDisc (measurableSet_singleton _)]
      congr 1; refine measure_congr (Filter.eventuallyEqSet_iff.mpr ?_)
      filter_upwards [ae_iff.mpr hnull] with ω hω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, clamp, dite_eq_left hω]
      rw [Subtype.ext_iff]
    rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset (Fin n)).powersetCard d))
      (fun D _ hnot ↦ by
        have hsub0 : P ((fun ω ↦ (ω.1, ω.2.2.2)) ⁻¹' {(D, Dhat)}) = 0 :=
          measure_mono_null (fun ω hω ↦ by
            simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq] at hω
            exact fun heq ↦ hnot (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ D, hω.1 ▸ heq⟩))
            hnull
        simp [Measure.real, Measure.map_apply mDisc (measurableSet_singleton _), hsub0])]
    exact (Finset.sum_bij (fun (E : Sd) _ ↦ E.1)
      (fun E _ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, E.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun D hD ↦ ⟨⟨D, (Finset.mem_powersetCard.mp hD).2⟩, Finset.mem_univ _, rfl⟩)
      (fun E _ ↦ by rw [hbij E])).symm
  have hfano := condEntropyRVReal_sub_log_two_le_mul_error (P := P) (U := fun ω ↦ clamp ω.1)
    (V := fun ω ↦ ω.2.2.2) (gHat := clamp) h2le aemDisc aemDisc mDisc
  rw [hcardSd] at hfano
  have herr_le : P.real {ω | clamp ω.2.2.2 ≠ clamp ω.1} ≤ P.real {ω | ω.2.2.2 ≠ ω.1} := by
    rw [Measure.real, Measure.real]; refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    have hsub : ({ω : TrialSample n T | clamp ω.2.2.2 ≠ clamp ω.1}) ⊆
        {ω | ω.2.2.2 ≠ ω.1} ∪ {ω | ω.1.card ≠ d} := by
      intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_cases hcard : ω.1.card = d
      · left; intro heq; exact hω (by rw [heq])
      · exact Or.inr hcard
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans_eq (by rw [hnull, add_zero]))
  have h2r : (2 : ℝ) ≤ n.choose d := by exact_mod_cast (hcardSd ▸ h2le)
  have hprod_le : P.real {ω | clamp ω.2.2.2 ≠ clamp ω.1} * Real.log ((n.choose d : ℝ) - 1) ≤
      P.real {ω | ω.2.2.2 ≠ ω.1} * Real.log (n.choose d) :=
    mul_le_mul herr_le (Real.log_le_log (by linarith) (by linarith))
      (Real.log_nonneg (by linarith)) measureReal_nonneg
  linarith

private def prefixOutcome {T : ℕ} (k : ℕ) (hk : k ≤ T) (Y : Fin T → Bool) : Fin k → Bool :=
  fun i ↦ Y ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩
private lemma sum_testOutcome_filter_prefix (f : ℕ → ℝ) (hf : OutcomeProb f) {n T : ℕ}
    (D : Finset (Fin n)) (M : TestMat T n) (k : ℕ) (hk : k + 1 ≤ T)
    (yp : Fin k → Bool) (y' : Bool) :
    ∑ Y ∈ Finset.univ.filter
        (fun Y : Fin T → Bool ↦ Y ⟨k, hk⟩ = y' ∧ prefixOutcome k (by omega) Y = yp),
      (testOutcomePMF f hf D M Y).toReal =
    (bernoulliBitPMF (f (poolDefectives D M ⟨k, hk⟩)) (hf _) y').toReal *
      ∑ Y ∈ Finset.univ.filter (fun Y : Fin T → Bool ↦ prefixOutcome k (by omega) Y = yp),
        (testOutcomePMF f hf D M Y).toReal := by
  let t : Fin T := ⟨k, hk⟩
  let F (b : Bool) := Finset.univ.filter
    (fun Y : Fin T → Bool ↦ Y t = b ∧ prefixOutcome k (by omega) Y = yp)
  have hsum_pair : ∑ Y ∈ Finset.univ.filter
        (fun Y : Fin T → Bool ↦ prefixOutcome k (by omega) Y = yp),
      (testOutcomePMF f hf D M Y).toReal =
      (∑ Y ∈ F true, (testOutcomePMF f hf D M Y).toReal) +
      (∑ Y ∈ F false, (testOutcomePMF f hf D M Y).toReal) := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (fun Y : Fin T → Bool ↦ Y t = true)]
    congr 1 <;> (congr 1; ext Y; simp [F, and_comm])
  have hswap : (bernoulliBitPMF (f (poolDefectives D M t)) (hf _) false).toReal *
      (∑ Y ∈ F true, (testOutcomePMF f hf D M Y).toReal) =
      (bernoulliBitPMF (f (poolDefectives D M t)) (hf _) true).toReal *
      (∑ Y ∈ F false, (testOutcomePMF f hf D M Y).toReal) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    have hpref_upd (b : Bool) (Y : Fin T → Bool) :
        prefixOutcome k (by omega) (Function.update Y t b) =
          prefixOutcome k (by omega) Y := funext fun i ↦ by
      have hne : (⟨i.1, Nat.lt_of_lt_of_le i.2 (by omega)⟩ : Fin T) ≠ t := by
        intro h; have := congrArg Fin.val h; dsimp [t] at this; omega
      exact Function.update_of_ne hne b Y
    refine Finset.sum_bij (fun (Y : Fin T → Bool) _ ↦ Function.update Y t false)
      (fun Y hY ↦ by simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hY ⊢
                     exact ⟨by simp, by rw [hpref_upd, hY.2]⟩)
      (fun Y₁ hY₁ Y₂ hY₂ heq ↦ funext fun s ↦ by
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hY₁ hY₂; by_cases hst : s = t
        · rw [hst, hY₁.1, hY₂.1]
        · simpa [Function.update_of_ne hst] using congrFun heq s)
      (fun Y hY ↦ by
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hY
        refine ⟨Function.update Y t true, ?_, ?_⟩
        · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨by simp, by rw [hpref_upd, hY.2]⟩
        · ext s; by_cases hst : s = t <;> simp [hst, hY.1])
      (fun Y hY ↦ by
        simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, testOutcomePMF_apply,
          ENNReal.toReal_prod] at hY ⊢
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t),
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ t), Function.update_self, hY.1]
        have hrest : ∏ s ∈ Finset.univ.erase t, (bernoulliBitPMF (f (poolDefectives D M s)) (hf _)
              (Function.update Y t false s)).toReal =
            ∏ s ∈ Finset.univ.erase t,
            (bernoulliBitPMF (f (poolDefectives D M s)) (hf _) (Y s)).toReal :=
          Finset.prod_congr rfl fun s hs ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
        rw [hrest]; ring)
  change ∑ Y ∈ F y', _ = _; rw [hsum_pair]
  cases y' <;> simp only [bernoulliBitPMF_toReal, ite_true, ite_false,
    Bool.false_eq_true] at hswap ⊢ <;> linarith
private lemma condMutualInfo_outcome_prefix_defective_poolDefectives (f : ℕ → ℝ)
    (hf : OutcomeProb f) {n d T : ℕ} (hd : d ≤ n) (M : TestMat T n) (decoder : Decoder T n)
    (k : ℕ) (hk : k + 1 ≤ T) :
    condMutualInfoRVReal (fun ω ↦ ω.2.2.1 ⟨k, hk⟩)
      (fun ω ↦ (prefixOutcome k (by omega) ω.2.2.1, ω.1))
      (fun ω ↦ poolDefectivesFin ω.1 M ⟨k, hk⟩) (FixedMeasure f hf hd M decoder) = 0 := by
  let P := FixedMeasure f hf hd M decoder; let t : Fin T := ⟨k, hk⟩
  rw [condMutualInfoRVReal_eq_zero_iff aemDisc aemDisc aemDisc]; intro y ⟨yp, D⟩ a
  let EY : Set (TrialSample n T) := (fun ω ↦ ω.2.2.1 t) ⁻¹' {y}
  let Ep : Set (TrialSample n T) :=
    (fun ω ↦ (prefixOutcome k (by omega) ω.2.2.1, ω.1)) ⁻¹' {(yp, D)}
  let EA : Set (TrialSample n T) := (fun ω ↦ poolDefectivesFin ω.1 M t) ⁻¹' {a}
  change P.real (EY ∩ (Ep ∩ EA)) * P.real EA = P.real (EY ∩ EA) * P.real (Ep ∩ EA)
  by_cases ha : poolDefectivesFin D M t = a
  · subst ha
    have hYD : P.real (EY ∩ (Ep ∩ EA)) =
        (bernoulliBitPMF (f (poolDefectives D M t)) (hf _) y).toReal * P.real (Ep ∩ EA) := by
      have heq1 : EY ∩ (Ep ∩ EA) =
          {ω | ω.1 = D ∧ ω.2.2.1 t = y ∧ prefixOutcome k (by omega) ω.2.2.1 = yp} := by
        ext ω; simp only [EY, Ep, EA, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Prod.mk.injEq, Set.mem_ofPred_eq]
        exact ⟨fun ⟨h1, ⟨h2, h3⟩, _⟩ ↦ ⟨h3, h1, h2⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h2, ⟨h3, h1⟩, by rw [h1]⟩⟩
      have heq2 : Ep ∩ EA = {ω | ω.1 = D ∧ prefixOutcome k (by omega) ω.2.2.1 = yp} := by
        ext ω; simp only [Ep, EA, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
          Prod.mk.injEq, Set.mem_ofPred_eq]
        exact ⟨fun ⟨⟨h1, h2⟩, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h2, h1⟩, by rw [h1]⟩⟩
      rw [heq1, heq2,
        fixedMeasure_real_D_and D (fun Y ↦ Y t = y ∧ prefixOutcome k (by omega) Y = yp),
        fixedMeasure_real_D_and D (fun Y ↦ prefixOutcome k (by omega) Y = yp),
        sum_testOutcome_filter_prefix f hf D M k hk yp y]; ring
    have hYA : P.real (EY ∩ EA) =
        (bernoulliBitPMF (f (poolDefectives D M t)) (hf _) y).toReal * P.real EA := by
      have h1 : P.real (EY ∩ EA) =
          (P.map fun ω ↦ (poolDefectivesFin ω.1 M t, ω.2.2.1 t)).real
            {(poolDefectivesFin D M t, y)} := by rw [map_pair_real_singleton, Set.inter_comm]
      have h2 : P.real ((fun ω ↦ poolDefectivesFin ω.1 M t) ⁻¹' {poolDefectivesFin D M t}) =
          (P.map fun ω ↦ (poolDefectivesFin ω.1 M t, ω.2.2.1 t)).real
            {(poolDefectivesFin D M t, true)} +
          (P.map fun ω ↦ (poolDefectivesFin ω.1 M t, ω.2.2.1 t)).real
            {(poolDefectivesFin D M t, false)} := by
        rw [measureReal_eq_sum_inter P (fun ω ↦ ω.2.2.1 t), Fintype.sum_bool]
        simp_rw [map_pair_real_singleton, Set.inter_comm]
      dsimp only [EA]; rw [h1, h2,
        map_poolDefectivesFin_outcome_eval f hf hd M decoder t (poolDefectivesFin D M t) y,
        map_poolDefectivesFin_outcome_eval f hf hd M decoder t (poolDefectivesFin D M t) true,
        map_poolDefectivesFin_outcome_eval f hf hd M decoder t (poolDefectivesFin D M t) false]
      simp only [poolDefectivesFin, bernoulliBitPMF_toReal]; cases y <;> simp <;> ring
    rw [hYD, hYA]; ring
  · have hemp1 : EY ∩ (Ep ∩ EA) = ∅ := by
      ext ω; simp only [EY, Ep, EA, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Prod.mk.injEq, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ h2 hA; exact ha (h2.2 ▸ hA)
    have hemp2 : Ep ∩ EA = ∅ := by
      ext ω; simp only [Ep, EA, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        Prod.mk.injEq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h2 hA; exact ha (h2.2 ▸ hA)
    rw [hemp1, hemp2]; simp

/-- Chain rule + Markov conditional independence (`eq:cv:mi_3`, `converse.tex:51-61`):
`I(D; Y) ≤ ∑ t, I(A_t; Y_t)`. -/
theorem toReal_mutualInfoRV_defective_outcome_le_sum (f : ℕ → ℝ)
    (hf : ∀ x, f x ∈ Set.Icc 0 1) {n d T : ℕ} (hd : d ≤ n) (M : Matrix (Fin T) (Fin n) Bool)
    (decoder : Matrix (Fin T) (Fin n) Bool → (Fin T → Bool) → PMF (Finset (Fin n))) :
    (mutualInfoRV (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.1)
        (nonAdaptiveTrialMeasure f hf n d T hd (PMF.pure M) decoder)).toReal ≤
      ∑ t : Fin T, (mutualInfoRV (fun ω ↦ poolDefectives ω.1 M t) (fun ω ↦ ω.2.2.1 t)
        (nonAdaptiveTrialMeasure f hf n d T hd (PMF.pure M) decoder)).toReal := by
  let P := FixedMeasure f hf hd M decoder
  rw [mutualInfoRV_comm aemDisc aemDisc,
    toReal_mutualInfoRV_eq_sub_condEntropyRVReal aemDisc aemDisc]
  have hpref : ∀ (k : ℕ) (hk : k ≤ T),
      shannonEntropyRVReal (fun ω ↦ prefixOutcome k hk ω.2.2.1) P -
        condEntropyRVReal (fun ω ↦ prefixOutcome k hk ω.2.2.1) (fun ω ↦ ω.1) P ≤
      ∑ i : Fin k, (mutualInfoRV (fun ω ↦ ω.2.2.1 ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩)
        (fun ω ↦ poolDefectives ω.1 M ⟨i.1, Nat.lt_of_lt_of_le i.2 hk⟩) P).toReal := by
    intro k; induction k with
    | zero =>
      intro hk; rw [show (fun ω : TrialSample n T ↦ prefixOutcome 0 hk ω.2.2.1) =
          fun _ ↦ fun i : Fin 0 ↦ Fin.elim0 i by ext ω i; exact Fin.elim0 i,
        shannonEntropyRVReal_const,
        condEntropyRVReal_const_left (fun i : Fin 0 ↦ Fin.elim0 i) aemDisc]; simp
    | succ k ih =>
      intro hk; let t : Fin T := ⟨k, hk⟩
      let eSplit : (Fin (k + 1) → Bool) ≃ᵐ Bool × (Fin k → Bool) :=
        { toEquiv := { toFun := fun v ↦ (v (Fin.last k), fun i : Fin k ↦ v i.castSucc),
                       invFun := fun p ↦ Fin.snoc p.2 p.1,
                       left_inv := fun v ↦ Fin.snoc_init_self v,
                       right_inv := fun ⟨b, v⟩ ↦ by ext i <;> simp },
          measurable_toFun := mDisc, measurable_invFun := mDisc }
      have hcomp_split : (eSplit ∘ fun ω : TrialSample n T ↦ prefixOutcome (k + 1) hk ω.2.2.1) =
            fun ω ↦ (ω.2.2.1 t, prefixOutcome k (by omega) ω.2.2.1) := by ext ω <;> rfl
      have hH_step : shannonEntropyRVReal (fun ω ↦ prefixOutcome (k + 1) hk ω.2.2.1) P ≤
          shannonEntropyRVReal (fun ω ↦ prefixOutcome k (by omega) ω.2.2.1) P +
            shannonEntropyRVReal (fun ω ↦ ω.2.2.1 t) P := by
        rw [← shannonEntropyRVReal_comp_equiv eSplit aemDisc, hcomp_split,
          shannonEntropyRVReal_prod_eq_left aemDisc aemDisc]
        have hle := condEntropyRVReal_le_shannonEntropyRVReal (P := P)
          (U := fun ω ↦ prefixOutcome k (by omega) ω.2.2.1) (V := fun ω ↦ ω.2.2.1 t)
          aemDisc aemDisc
        linarith
      have hHcond_step :
          condEntropyRVReal (fun ω ↦ prefixOutcome (k + 1) hk ω.2.2.1) (fun ω ↦ ω.1) P =
            condEntropyRVReal (fun ω ↦ prefixOutcome k (by omega) ω.2.2.1) (fun ω ↦ ω.1) P +
              condEntropyRVReal (fun ω ↦ ω.2.2.1 t) (fun ω ↦ poolDefectivesFin ω.1 M t) P := by
        rw [← condEntropyRVReal_comp_equiv_left eSplit aemDisc aemDisc, hcomp_split,
          condEntropyRVReal_prod_left aemDisc aemDisc aemDisc]
        refine congrArg₂ (· + ·) rfl ?_
        have hmarkov :=
          condMutualInfo_outcome_prefix_defective_poolDefectives f hf hd M decoder k hk
        rw [condMutualInfoRVReal_eq_cond_sub aemDisc aemDisc aemDisc] at hmarkov
        have hdet : condEntropyRVReal (fun ω ↦ ω.2.2.1 t)
            (fun ω ↦ ((prefixOutcome k (by omega) ω.2.2.1, ω.1), poolDefectivesFin ω.1 M t)) P =
            condEntropyRVReal (fun ω ↦ ω.2.2.1 t)
              (fun ω ↦ (prefixOutcome k (by omega) ω.2.2.1, ω.1)) P := by
          refine le_antisymm ?_
            (condEntropyRVReal_le_comp_right (h := fun p : (Fin k → Bool) × Finset (Fin n) ↦
              (p, poolDefectivesFin p.2 M t)) aemDisc aemDisc mDisc)
          rw [← condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm aemDisc aemDisc]
          exact condEntropyRVReal_prod_right_le (P := P) (U := fun ω : TrialSample n T ↦ ω.2.2.1 t)
            (V := fun ω : TrialSample n T ↦ poolDefectivesFin ω.1 M t)
            (W := fun ω : TrialSample n T ↦ (prefixOutcome k (by omega) ω.2.2.1, ω.1))
            aemDisc aemDisc aemDisc
        linarith
      have hmi_t : (mutualInfoRV (fun ω ↦ ω.2.2.1 t) (fun ω ↦ poolDefectives ω.1 M t) P).toReal =
          shannonEntropyRVReal (fun ω ↦ ω.2.2.1 t) P -
            condEntropyRVReal (fun ω ↦ ω.2.2.1 t) (fun ω ↦ poolDefectivesFin ω.1 M t) P := by
        rw [mutualInfoRV_outcome_poolDefectives_eq_fin,
          toReal_mutualInfoRV_eq_sub_condEntropyRVReal aemDisc aemDisc]
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      have ihk := ih (by omega); linarith
  have hfull := hpref T le_rfl
  rw [show (fun ω : TrialSample n T ↦ prefixOutcome T le_rfl ω.2.2.1) = fun ω ↦ ω.2.2.1 by
    ext ω i; rfl] at hfull
  refine hfull.trans_eq (Finset.sum_congr rfl fun t _ ↦ ?_); rw [mutualInfoRV_comm aemDisc aemDisc]

private lemma condEntropyRVReal_defective_outcome_le_decode (f : ℕ → ℝ) (hf : OutcomeProb f)
    {n d T : ℕ} (hd : d ≤ n) (M : TestMat T n) (decoder : Decoder T n) :
    condEntropyRVReal (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.1) (FixedMeasure f hf hd M decoder) ≤
      condEntropyRVReal (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.2) (FixedMeasure f hf hd M decoder) := by
  let P := FixedMeasure f hf hd M decoder
  have hcmi : condMutualInfoRVReal (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.2) (fun ω ↦ ω.2.2.1) P = 0 := by
    rw [condMutualInfoRVReal_eq_zero_iff aemDisc aemDisc aemDisc]; intro D Dhat Y
    have h2 : P.real ((fun ω ↦ ω.2.2.1) ⁻¹' {Y}) = ∑ D' : Finset (Fin n),
          (uniformDefectivePMF n d hd D').toReal * (testOutcomePMF f hf D' M Y).toReal := by
      rw [measureReal_eq_sum_inter P (fun ω ↦ ω.1)]
      exact Finset.sum_congr rfl fun D' _ ↦ fixedMeasure_real_DY D' Y
    have h4 : P.real ((fun ω ↦ ω.2.2.2) ⁻¹' {Dhat} ∩ (fun ω ↦ ω.2.2.1) ⁻¹' {Y}) =
        (∑ D' : Finset (Fin n),
          (uniformDefectivePMF n d hd D').toReal * (testOutcomePMF f hf D' M Y).toReal) *
          (decoder M Y Dhat).toReal := by
      rw [measureReal_eq_sum_inter P (fun ω ↦ ω.1), Finset.sum_mul]
      exact Finset.sum_congr rfl fun D' _ ↦ fixedMeasure_real_DYDhat D' Dhat Y
    change P.real _ * P.real _ = P.real _ * P.real _
    rw [fixedMeasure_real_DYDhat, fixedMeasure_real_DY, h2, h4]; ring
  rw [condMutualInfoRVReal_eq_cond_sub aemDisc aemDisc aemDisc] at hcmi
  have hswap : condEntropyRVReal (fun ω ↦ ω.1) (fun ω ↦ (ω.2.2.2, ω.2.2.1)) P =
      condEntropyRVReal (fun ω ↦ ω.1) (fun ω ↦ (ω.2.2.1, ω.2.2.2)) P := by
    rw [← condEntropyRVReal_comp_equiv_right MeasurableEquiv.prodComm aemDisc aemDisc]; rfl
  have hdrop := condEntropyRVReal_prod_right_le (P := P) (U := fun ω ↦ ω.1)
    (V := fun ω ↦ ω.2.2.1) (W := fun ω ↦ ω.2.2.2) aemDisc aemDisc aemDisc
  change condEntropyRVReal (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.1) P ≤
    condEntropyRVReal (fun ω ↦ ω.1) (fun ω ↦ ω.2.2.2) P; linarith

/-! ### Fixed-design and general non-adaptive converse bounds (`thm:converse`) -/

/-- Fixed-matrix converse inequality (`eq:cv:lower_bound`, `converse.tex:123-128`): for any
fixed test matrix `M` and decoder,
`(1 - err(M)) * log₂ (n.choose d) - 1 ≤ T * log₂ e / h(f)`. -/
theorem fixedDesign_converse_bound (f : ℕ → ℝ) (hf_mono : Monotone f)
    (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) {n d T : ℕ} (hd1 : 1 ≤ d) (hdn : d < n)
    (hf_lt : f 0 < f d) (M : Matrix (Fin T) (Fin n) Bool)
    (decoder : Matrix (Fin T) (Fin n) Bool → (Fin T → Bool) → PMF (Finset (Fin n))) :
    (1 - (nonAdaptiveTrialMeasure f hf_mem n d T hdn.le (PMF.pure M) decoder).real
          {ω | ω.2.2.2 ≠ ω.1}) * Real.logb 2 (n.choose d) - 1 ≤
      (T : ℝ) * Real.logb 2 (Real.exp 1) / concentrationParam f n d := by
  let P := FixedMeasure f hf_mem hdn.le M decoder
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hH := shannonEntropyRVReal_defective_eq f hf_mem hdn.le (PMF.pure M) decoder
  have hfano := condEntropyRVReal_defective_le_fano f hf_mem hd1 hdn M decoder
  have hdrop := condEntropyRVReal_defective_outcome_le_decode f hf_mem hdn.le M decoder
  have hmi_eq := toReal_mutualInfoRV_eq_sub_condEntropyRVReal (P := P)
    (U := fun ω ↦ ω.1) (V := fun ω ↦ ω.2.2.1) aemDisc aemDisc
  have hchain := toReal_mutualInfoRV_defective_outcome_le_sum f hf_mem hdn.le M decoder
  have hsum_le : ∑ t : Fin T,
      (mutualInfoRV (fun ω ↦ poolDefectives ω.1 M t) (fun ω ↦ ω.2.2.1 t) P).toReal ≤
      (T : ℝ) * (Real.log 2 * (Real.logb 2 (Real.exp 1) / concentrationParam f n d)) := by
    have hcomm (t : Fin T) :
        (mutualInfoRV (fun ω ↦ poolDefectives ω.1 M t) (fun ω ↦ ω.2.2.1 t) P).toReal ≤
          Real.log 2 * (Real.logb 2 (Real.exp 1) / concentrationParam f n d) := by
      rw [mutualInfoRV_comm aemDisc aemDisc]; exact (div_le_iff₀' hlog2).mp
        (toReal_mutualInfoRV_outcome_poolDefectives_le f hf_mono hf_mem hd1 hdn hf_lt M
          decoder t).2
    exact (Finset.sum_le_sum fun t _ ↦ hcomm t).trans_eq (by simp)
  have hmain : Real.log (n.choose d) -
      (Real.log 2 + P.real {ω | ω.2.2.2 ≠ ω.1} * Real.log (n.choose d)) ≤
      (T : ℝ) * (Real.log 2 * (Real.logb 2 (Real.exp 1) / concentrationParam f n d)) := by
    linarith
  change (1 - P.real {ω | ω.2.2.2 ≠ ω.1}) * Real.logb 2 (n.choose d) - 1 ≤
    (T : ℝ) * Real.logb 2 (Real.exp 1) / concentrationParam f n d
  have hdiv := div_le_div_of_nonneg_right hmain hlog2.le
  rw [Real.logb]; field_simp at hdiv ⊢; linarith

/-- **Theorem `thm:converse` (`main_results.tex:133-139`, `eq:T:lower:bound`)**: for any
non-adaptive group testing design and decoder achieving reconstruction error at most `ε`,
`T ≥ (1 / log₂ e) * h(f) * ((1 - ε) * log₂ (n.choose d) - 1)`. -/
theorem converse_num_tests_ge (f : ℕ → ℝ) (hf_mono : Monotone f)
    (hf_mem : ∀ x, f x ∈ Set.Icc 0 1) {n d T : ℕ} (hd1 : 1 ≤ d) (hdn : d < n)
    (hf_lt : f 0 < f d) (design : PMF (Matrix (Fin T) (Fin n) Bool))
    (decoder : Matrix (Fin T) (Fin n) Bool → (Fin T → Bool) → PMF (Finset (Fin n)))
    {ε : ℝ}
    (herr : (nonAdaptiveTrialMeasure f hf_mem n d T hdn.le design decoder).real
      {ω | ω.2.2.2 ≠ ω.1} ≤ ε) :
    (1 / Real.logb 2 (Real.exp 1)) * concentrationParam f n d *
        ((1 - ε) * Real.logb 2 (n.choose d) - 1) ≤ (T : ℝ) := by
  let errM (M : TestMat T n) :=
    (FixedMeasure f hf_mem hdn.le M decoder).real {ω | ω.2.2.2 ≠ ω.1}
  let errAll := (nonAdaptiveTrialMeasure f hf_mem n d T hdn.le design decoder).real
    {ω | ω.2.2.2 ≠ ω.1}
  have herr_avg : errAll = ∑ M : TestMat T n, (design M).toReal * errM M := by
    dsimp only [errAll, errM]; rw [Measure.real, nonAdaptiveTrialMeasure_def,
      (nonAdaptiveTrialPMF f hf_mem n d T hdn.le design decoder).toMeasure_apply_fintype,
      ENNReal.toReal_sum (fun _ _ ↦ by
        rw [Set.indicator_apply]; split_ifs <;> simp [PMF.apply_ne_top]),
      Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type, fixedMeasure_real_eq_sum, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun M _ ↦ Finset.sum_congr rfl fun D _ ↦
      Finset.sum_congr rfl fun Y _ ↦ Finset.sum_congr rfl fun Dhat _ ↦ ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]; split_ifs with herr'
    · by_cases hD : D.card = d <;>
        simp [nonAdaptiveTrialPMF_apply, uniformDefectivePMF_apply, hD, ENNReal.toReal_mul]; ring
    · simp
  have hsum_design := sum_pmf_toReal_eq_one design
  have havg_bound : (1 - errAll) * Real.logb 2 (n.choose d) - 1 ≤
      (T : ℝ) * Real.logb 2 (Real.exp 1) / concentrationParam f n d := by
    have hsum_le : ∑ M : TestMat T n,
          (design M).toReal * ((1 - errM M) * Real.logb 2 (n.choose d) - 1) ≤
        ∑ M : TestMat T n,
          (design M).toReal * ((T : ℝ) * Real.logb 2 (Real.exp 1) / concentrationParam f n d) :=
      Finset.sum_le_sum fun M _ ↦ mul_le_mul_of_nonneg_left
        (fixedDesign_converse_bound f hf_mono hf_mem hd1 hdn hf_lt M decoder) ENNReal.toReal_nonneg
    have hlhs : ∑ M : TestMat T n,
          (design M).toReal * ((1 - errM M) * Real.logb 2 (n.choose d) - 1) =
        (1 - errAll) * Real.logb 2 (n.choose d) - 1 := by
      calc ∑ M : TestMat T n,
            (design M).toReal * ((1 - errM M) * Real.logb 2 (n.choose d) - 1)
          = (∑ M : TestMat T n, (design M).toReal) * (Real.logb 2 (n.choose d) - 1) -
            (∑ M : TestMat T n, (design M).toReal * errM M) * Real.logb 2 (n.choose d) := by
            simp_rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun M _ ↦ by ring
        _ = (1 - errAll) * Real.logb 2 (n.choose d) - 1 := by
            rw [hsum_design, one_mul, ← herr_avg]; ring
    have hrhs : ∑ M : TestMat T n,
        (design M).toReal * ((T : ℝ) * Real.logb 2 (Real.exp 1) / concentrationParam f n d) =
        (T : ℝ) * Real.logb 2 (Real.exp 1) / concentrationParam f n d := by
      rw [← Finset.sum_mul, hsum_design, one_mul]
    linarith
  have hlogb_nn : 0 ≤ Real.logb 2 (n.choose d) := by
    refine Real.logb_nonneg (by norm_num) ?_; exact_mod_cast Nat.choose_pos hdn.le
  have heps_le : (1 - ε) * Real.logb 2 (n.choose d) - 1 ≤
      (1 - errAll) * Real.logb 2 (n.choose d) - 1 := by
    have herr' : errAll ≤ ε := herr; nlinarith
  have hc_pos := zero_lt_one.trans_le (one_le_concentrationParam hd1 hdn hf_mono hf_mem hf_lt)
  have hloge_pos : 0 < Real.logb 2 (Real.exp 1) := by
    simp only [Real.logb, Real.log_exp]; exact div_pos zero_lt_one (Real.log_pos (by norm_num))
  have htrans := heps_le.trans havg_bound; rw [le_div_iff₀ hc_pos] at htrans
  rw [one_div, inv_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ hloge_pos]; linarith

end Papers.arxiv_2102_10256
