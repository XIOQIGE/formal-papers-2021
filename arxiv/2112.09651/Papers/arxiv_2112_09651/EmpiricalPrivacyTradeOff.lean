module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihong Wu, Jinchuan Tang, Shuping Dang,
   Gaojie Chen, "Data Privacy and Utility Trade-Off Based on Mutual Information Neural
   Estimator", arXiv:2112.09651 (v1), https://arxiv.org/abs/2112.09651. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2112_09651.PrivacyUtilityTradeOff

/-!
# Finite-Sample Empirical Base-2 MINE Privacy-Utility Trade-Off (Section III-C, Eq. 14)

This module formalizes the finite-sample empirical base-2 (bits) dual MINE privacy-utility
trade-off optimization problem of Section III-C, Eq. (14) (`bare_jrnl.tex:730–734`) from
Qihong Wu, Jinchuan Tang, Shuping Dang, and Gaojie Chen, *"Data Privacy and Utility Trade-Off Based
on Mutual Information Neural Estimator"* (`arXiv:2112.09651v1`), under standard Lean axioms.

Whereas `Papers.arxiv_2112_09651.PrivacyUtilityTradeOff` provides the Markov-kernel formulations
(`minePrivacyUtilityTradeOff`, `minePrivacyUtilityTradeOffBits`, `measurePrivacyUtilityTradeOff`,
`measurePrivacyUtilityTradeOffBits`, `exactPrivacyUtilityTradeOff`), this module directly uses the
finite-sample empirical estimator `mineEstimatorBits` from
`Papers.arxiv_2112_09651.MutualInformationEstimator` and
`TauCeti.Probability.empiricalMeasureOfFintype` over measurable privacy mappings $f : X \to Y$ on
$n$-sample data `(s⁽ⁱ⁾, x⁽ⁱ⁾)` (`n ≥ 1`), and bridges the deterministic-map empirical trade-off to
`minePrivacyUtilityTradeOffBits` on the empirical prior measure.

## Main declarations

* `empiricalExactFeasibleMapsBits`, `const_mem_empiricalExactFeasibleMapsBits`
* `empiricalMineFeasibleMapsBits`, `empiricalMineFeasibleMapsBits_mono`,
  `empiricalExactFeasibleMapsBits_subset_mineBits`
* `empiricalMinePrivacyUtilityTradeOffBits`, `empiricalMinePrivacyUtilityTradeOffBits_mono`,
  `empiricalMinePrivacyUtilityTradeOffBits_le_iSup_mutualInfoBits`
* `empiricalMinePrivacyUtilityTradeOffBits_le_minePrivacyUtilityTradeOffBits`
* `exists_nontrivial_empiricalMinePrivacyUtilityTradeOffBits`

## Source correspondence

* `bare_jrnl.tex` (`arXiv:2112.09651v1`):
  - Section III-B, Definition 1 (Eq. 12, lines 671–679): finite-sample empirical MINE estimator
    `mineEstimatorBits`.
  - Section III-C, Eq. (14) (lines 730–734) and Section IV-B/C (lines 815–865): empirical dual
    MINE privacy-utility trade-off $T_\epsilon(X; Y)$ and budget monotonicity.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_09651

open scoped BigOperators ENNReal NNReal
open InformationTheory MeasureTheory ProbabilityTheory Set TauCeti.Probability

section EmpiricalPrivacyTradeOff

variable {S X Y Θ₁ Θ₂ : Type*} [MeasurableSpace S] [MeasurableSpace X] [MeasurableSpace Y]

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (I : Finset ι)
    (μ : ι → Measure α) (s : Set α) : (∑ i ∈ I, μ i) s = ∑ i ∈ I, μ i s := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a I ha ih => rw [Finset.sum_insert ha, add_apply, Finset.sum_insert ha, ih]

private lemma map_empiricalMeasureOfFintype_put {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {n : ℕ} [NeZero n] (samples : Fin n → α) {g : α → β} (hg : Measurable g) :
    (empiricalMeasureOfFintype samples : Measure α).map g =
      (empiricalMeasureOfFintype (g ∘ samples) : Measure β) := by
  rw [empiricalMeasureOfFintype_toMeasure, empiricalMeasureOfFintype_toMeasure,
    Measure.map_finset_sum hg.aemeasurable]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.map_smul _ hg.aemeasurable, Measure.map_dirac' hg, Function.comp_apply]

/-- Exact base-2 (bits) privacy-feasible measurable mappings `f : X → Y` on finite samples
`samplesSX : Fin n → S × X` (`n ≥ 1`, Section III-C, Eq. 14). -/
def empiricalExactFeasibleMapsBits {n : ℕ} [NeZero n] (samplesSX : Fin n → S × X) (ε : ℝ≥0∞) :
    Set (X → Y) :=
  {f : X → Y | Measurable f ∧
    mutualInfoBits (empiricalMeasureOfFintype (fun i ↦ ((samplesSX i).1, f (samplesSX i).2)) :
      Measure (S × Y)) ≤ ε}

/-- Definitional unfolding of `empiricalExactFeasibleMapsBits`. -/
lemma empiricalExactFeasibleMapsBits_def {n : ℕ} [NeZero n] (samplesSX : Fin n → S × X)
    (ε : ℝ≥0∞) :
    empiricalExactFeasibleMapsBits samplesSX ε =
      {f : X → Y | Measurable f ∧
        mutualInfoBits
          (empiricalMeasureOfFintype (fun i ↦ ((samplesSX i).1, f (samplesSX i).2)) :
            Measure (S × Y)) ≤ ε} := by rfl

/-- Membership characterization for `empiricalExactFeasibleMapsBits`. -/
theorem mem_empiricalExactFeasibleMapsBits_iff {n : ℕ} [NeZero n] (samplesSX : Fin n → S × X)
    (ε : ℝ≥0∞) {f : X → Y} :
    f ∈ empiricalExactFeasibleMapsBits samplesSX ε ↔
      Measurable f ∧
        mutualInfoBits
          (empiricalMeasureOfFintype (fun i ↦ ((samplesSX i).1, f (samplesSX i).2)) :
            Measure (S × Y)) ≤ ε := Iff.rfl

/-- Any constant map `fun _ ↦ y₀` belongs to `empiricalExactFeasibleMapsBits samplesSX ε`. -/
theorem const_mem_empiricalExactFeasibleMapsBits {n : ℕ} [NeZero n]
    (samplesSX : Fin n → S × X) (y₀ : Y) (ε : ℝ≥0∞) :
    (fun _ : X ↦ y₀) ∈ empiricalExactFeasibleMapsBits samplesSX ε := by
  refine ⟨measurable_const, ?_⟩
  have hprod : (empiricalMeasureOfFintype (fun i ↦ ((samplesSX i).1, y₀)) : Measure (S × Y)) =
      (empiricalMeasureOfFintype (Prod.fst ∘ samplesSX) : Measure S).prod
        (Measure.dirac y₀) := by
    rw [empiricalMeasureOfFintype_toMeasure, empiricalMeasureOfFintype_toMeasure]
    ext s hs
    rw [Measure.prod_apply hs, measure_finset_sum_apply, lintegral_finsetSum_measure]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_apply, lintegral_smul_measure,
      lintegral_dirac' _ (measurable_measure_prodMk_left hs),
      Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (hs.preimage measurable_prodMk_left)]
    rfl
  rw [mutualInfoBits_def, hprod, mutualInfo_prod, ENNReal.zero_div]; exact zero_le

/-- Finite-sample base-2 (bits) MINE privacy-feasible measurable mappings `f : X → Y`
(Section III-C, Eq. 14 & Definition 1) evaluated via `mineEstimatorBits`. -/
def empiricalMineFeasibleMapsBits {n : ℕ} (samplesSX : Fin n → S × X) (TSY : Θ₁ → S × Y → ℝ)
    (ε : ℝ≥0∞) : Set (X → Y) :=
  {f : X → Y | Measurable f ∧
    mineEstimatorBits (fun i ↦ ((samplesSX i).1, f (samplesSX i).2))
      (fun i ↦ f (samplesSX i).2) TSY ≤ ε}

omit [MeasurableSpace S] in
/-- Definitional unfolding of `empiricalMineFeasibleMapsBits`. -/
lemma empiricalMineFeasibleMapsBits_def {n : ℕ} (samplesSX : Fin n → S × X)
    (TSY : Θ₁ → S × Y → ℝ) (ε : ℝ≥0∞) :
    empiricalMineFeasibleMapsBits samplesSX TSY ε =
      {f : X → Y | Measurable f ∧
        mineEstimatorBits (fun i ↦ ((samplesSX i).1, f (samplesSX i).2))
          (fun i ↦ f (samplesSX i).2) TSY ≤ ε} := by rfl

omit [MeasurableSpace S] in
/-- Membership characterization for `empiricalMineFeasibleMapsBits`. -/
theorem mem_empiricalMineFeasibleMapsBits_iff {n : ℕ} (samplesSX : Fin n → S × X)
    (TSY : Θ₁ → S × Y → ℝ) (ε : ℝ≥0∞) {f : X → Y} :
    f ∈ empiricalMineFeasibleMapsBits samplesSX TSY ε ↔
      Measurable f ∧
        mineEstimatorBits (fun i ↦ ((samplesSX i).1, f (samplesSX i).2))
          (fun i ↦ f (samplesSX i).2) TSY ≤ ε := Iff.rfl

omit [MeasurableSpace S] in
/-- Increasing the privacy budget `ε₁ ≤ ε₂` enlarges `empiricalMineFeasibleMapsBits`. -/
theorem empiricalMineFeasibleMapsBits_mono {n : ℕ} (samplesSX : Fin n → S × X)
    (TSY : Θ₁ → S × Y → ℝ) {ε₁ ε₂ : ℝ≥0∞} (hε : ε₁ ≤ ε₂) :
    empiricalMineFeasibleMapsBits samplesSX TSY ε₁ ⊆
      empiricalMineFeasibleMapsBits samplesSX TSY ε₂ :=
  fun _ hf ↦ ⟨hf.1, hf.2.trans hε⟩

/-- **Exact-to-MINE empirical base-2 feasibility relaxation**: every exact empirical
privacy-feasible map `f` lies in `empiricalMineFeasibleMapsBits` whenever `TSY θ` is measurable. -/
theorem empiricalExactFeasibleMapsBits_subset_mineBits {n : ℕ} [NeZero n]
    (samplesSX : Fin n → S × X) (TSY : Θ₁ → S × Y → ℝ) (hT : ∀ θ, Measurable (TSY θ))
    (ε : ℝ≥0∞) :
    empiricalExactFeasibleMapsBits samplesSX ε ⊆
      empiricalMineFeasibleMapsBits samplesSX TSY ε :=
  fun f hf ↦ ⟨hf.1, (mineEstimatorBits_le_mutualInfoBits_empirical
    (fun i ↦ ((samplesSX i).1, f (samplesSX i).2)) TSY hT).trans hf.2⟩

/-- **Finite-Sample Empirical Base-2 (bits) Dual MINE Privacy-Utility Trade-Off** (Section III-C,
Eq. 14): supremum of `mineEstimatorBits` for $(X, Y)$ over `empiricalMineFeasibleMapsBits`. -/
def empiricalMinePrivacyUtilityTradeOffBits {n : ℕ} (samplesSX : Fin n → S × X)
    (TSY : Θ₁ → S × Y → ℝ) (TXY : Θ₂ → X × Y → ℝ) (ε : ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ f ∈ empiricalMineFeasibleMapsBits samplesSX TSY ε,
    mineEstimatorBits (fun i ↦ ((samplesSX i).2, f (samplesSX i).2))
      (fun i ↦ f (samplesSX i).2) TXY

omit [MeasurableSpace S] in
/-- Definitional unfolding of `empiricalMinePrivacyUtilityTradeOffBits`. -/
lemma empiricalMinePrivacyUtilityTradeOffBits_def {n : ℕ} (samplesSX : Fin n → S × X)
    (TSY : Θ₁ → S × Y → ℝ) (TXY : Θ₂ → X × Y → ℝ) (ε : ℝ≥0∞) :
    empiricalMinePrivacyUtilityTradeOffBits samplesSX TSY TXY ε =
      ⨆ f ∈ empiricalMineFeasibleMapsBits samplesSX TSY ε,
        mineEstimatorBits (fun i ↦ ((samplesSX i).2, f (samplesSX i).2))
          (fun i ↦ f (samplesSX i).2) TXY := by rfl

omit [MeasurableSpace S] in
/-- **Budget monotonicity of `empiricalMinePrivacyUtilityTradeOffBits`** (Eq. 14, Section IV-B/C).
-/
theorem empiricalMinePrivacyUtilityTradeOffBits_mono {n : ℕ} (samplesSX : Fin n → S × X)
    (TSY : Θ₁ → S × Y → ℝ) (TXY : Θ₂ → X × Y → ℝ) {ε₁ ε₂ : ℝ≥0∞} (hε : ε₁ ≤ ε₂) :
    empiricalMinePrivacyUtilityTradeOffBits samplesSX TSY TXY ε₁ ≤
      empiricalMinePrivacyUtilityTradeOffBits samplesSX TSY TXY ε₂ :=
  biSup_mono (empiricalMineFeasibleMapsBits_mono samplesSX TSY hε)

omit [MeasurableSpace S] in
/-- **Upper bound of `empiricalMinePrivacyUtilityTradeOffBits` by empirical base-2 mutual
information**. -/
theorem empiricalMinePrivacyUtilityTradeOffBits_le_iSup_mutualInfoBits {n : ℕ} [NeZero n]
    (samplesSX : Fin n → S × X) (TSY : Θ₁ → S × Y → ℝ) (TXY : Θ₂ → X × Y → ℝ)
    (hT : ∀ θ, Measurable (TXY θ)) (ε : ℝ≥0∞) :
    empiricalMinePrivacyUtilityTradeOffBits samplesSX TSY TXY ε ≤
      ⨆ f ∈ empiricalMineFeasibleMapsBits samplesSX TSY ε,
        mutualInfoBits
          (empiricalMeasureOfFintype (fun i ↦ ((samplesSX i).2, f (samplesSX i).2)) :
            Measure (X × Y)) := by
  refine iSup₂_le fun f hf ↦ ?_
  exact (mineEstimatorBits_le_mutualInfoBits_empirical
    (fun i ↦ ((samplesSX i).2, f (samplesSX i).2)) TXY hT).trans
    (le_biSup (fun f' ↦ mutualInfoBits
      (empiricalMeasureOfFintype (fun i ↦ ((samplesSX i).2, f' (samplesSX i).2)) :
        Measure (X × Y))) hf)

private lemma privacyMechanismJointSY_empirical_deterministic {n : ℕ} [NeZero n]
    (samplesSX : Fin n → S × X) {f : X → Y} (hf : Measurable f) :
    privacyMechanismJointSY (empiricalMeasureOfFintype samplesSX : Measure (S × X))
        (Kernel.deterministic f hf) =
      (empiricalMeasureOfFintype (fun i ↦ ((samplesSX i).1, f (samplesSX i).2)) :
        Measure (S × Y)) := by
  ext s hs
  rw [privacyMechanismJointSY_def, Measure.bind_apply hs (Kernel.aemeasurable _),
    empiricalMeasureOfFintype_toMeasure, empiricalMeasureOfFintype_toMeasure,
    lintegral_finsetSum_measure, measure_finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_smul_measure, smul_apply, lintegral_dirac' _ (Kernel.measurable_coe _ hs),
    Kernel.parallelComp_apply, Kernel.id_apply, Kernel.deterministic_apply, Measure.prod_dirac,
    Measure.map_dirac' measurable_prodMk_right]

private lemma privacyMechanismJointXY_empirical_deterministic {n : ℕ} [NeZero n]
    (samplesSX : Fin n → S × X) {f : X → Y} (hf : Measurable f) :
    privacyMechanismJointXY (empiricalMeasureOfFintype samplesSX : Measure (S × X))
        (Kernel.deterministic f hf) =
      (empiricalMeasureOfFintype (fun i ↦ ((samplesSX i).2, f (samplesSX i).2)) :
        Measure (X × Y)) := by
  rw [privacyMechanismJointXY_def, Measure.snd,
    map_empiricalMeasureOfFintype_put samplesSX measurable_snd]
  ext s hs
  rw [Measure.compProd_apply hs, empiricalMeasureOfFintype_toMeasure,
    empiricalMeasureOfFintype_toMeasure, lintegral_finsetSum_measure, measure_finset_sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lintegral_smul_measure, smul_apply]
  have hind : (fun a : X ↦ (Kernel.deterministic f hf a) (Prod.mk a ⁻¹' s)) =
      ((fun a : X ↦ (a, f a)) ⁻¹' s).indicator 1 := by
    classical
    ext a
    rw [Kernel.deterministic_apply, Measure.dirac_apply' _ (hs.preimage measurable_prodMk_left),
      Set.indicator_apply, Set.indicator_apply]
    simp only [Set.mem_preimage, Pi.one_apply]
  rw [hind, lintegral_indicator_one (hs.preimage (measurable_id'.prodMk hf)),
    Measure.dirac_apply' _ (hs.preimage (measurable_id'.prodMk hf)), Measure.dirac_apply' _ hs]
  rfl

private lemma neuralMutualInfoBoundBits_empirical_eq_mineEstimatorBits {A B Θ : Type*}
    [MeasurableSpace A] [MeasurableSpace B] {n : ℕ} [NeZero n] (jointSamples : Fin n → A × B)
    (T : Θ → A × B → ℝ) (hT : ∀ θ, Measurable (T θ)) :
    neuralMutualInfoBoundBits (empiricalMeasureOfFintype jointSamples : Measure (A × B)) T =
      mineEstimatorBits jointSamples (Prod.snd ∘ jointSamples) T := by
  rw [neuralMutualInfoBoundBits_def, mineEstimatorBits_def]
  refine iSup_congr fun θ ↦ congrArg ENNReal.ofReal ?_
  have hfst : (empiricalMeasureOfFintype jointSamples : Measure (A × B)).fst =
      (empiricalMeasureOfFintype (Prod.fst ∘ jointSamples) : Measure A) :=
    map_empiricalMeasureOfFintype_put jointSamples measurable_fst
  have hsnd : (empiricalMeasureOfFintype jointSamples : Measure (A × B)).snd =
      (empiricalMeasureOfFintype (Prod.snd ∘ jointSamples) : Measure B) :=
    map_empiricalMeasureOfFintype_put jointSamples measurable_snd
  rw [hfst, hsnd, mineObjectiveBits_eq_empirical_dv jointSamples (Prod.snd ∘ jointSamples) (hT θ)]

/-- **Bridge between finite-sample empirical and Markov-kernel base-2 MINE trade-offs**:
every empirical MINE-feasible map `f` embeds as `Kernel.deterministic f hf` into
`minePrivacyFeasibleKernelsBits (empiricalMeasureOfFintype samplesSX) TSY ε`. -/
theorem empiricalMinePrivacyUtilityTradeOffBits_le_minePrivacyUtilityTradeOffBits {n : ℕ} [NeZero n]
    (samplesSX : Fin n → S × X) (TSY : Θ₁ → S × Y → ℝ) (TXY : Θ₂ → X × Y → ℝ)
    (hTSY : ∀ θ, Measurable (TSY θ)) (hTXY : ∀ θ, Measurable (TXY θ)) (ε : ℝ≥0∞) :
    empiricalMinePrivacyUtilityTradeOffBits samplesSX TSY TXY ε ≤
      minePrivacyUtilityTradeOffBits (empiricalMeasureOfFintype samplesSX : Measure (S × X))
        TSY TXY ε := by
  rw [empiricalMinePrivacyUtilityTradeOffBits_def, minePrivacyUtilityTradeOffBits_def]
  refine iSup₂_le fun f hf ↦ ?_
  have hκ : Kernel.deterministic f hf.1 ∈
      minePrivacyFeasibleKernelsBits (empiricalMeasureOfFintype samplesSX : Measure (S × X))
        TSY ε := by
    rw [mem_minePrivacyFeasibleKernelsBits_iff]
    refine ⟨inferInstance, ?_⟩
    rw [privacyMechanismJointSY_empirical_deterministic samplesSX hf.1,
      neuralMutualInfoBoundBits_empirical_eq_mineEstimatorBits _ TSY hTSY]
    exact hf.2
  refine le_of_eq_of_le ?_ (le_biSup (fun κ ↦ neuralMutualInfoBoundBits
    (privacyMechanismJointXY (empiricalMeasureOfFintype samplesSX : Measure (S × X)) κ) TXY) hκ)
  rw [privacyMechanismJointXY_empirical_deterministic samplesSX hf.1,
    neuralMutualInfoBoundBits_empirical_eq_mineEstimatorBits _ TXY hTXY]
  rfl

private lemma mutualInfoBits_diagonalBoolMeasure_emp :
    mutualInfoBits diagonalBoolMeasure = 1 := by
  rw [mutualInfoBits_def, mutualInfo_diagonalBoolMeasure,
    ENNReal.div_self (ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two)).ne' ENNReal.ofReal_ne_top]

private lemma neuralMutualInfoBoundBits_diagonalBoolMeasure_pos_emp :
    0 < neuralMutualInfoBoundBits diagonalBoolMeasure
      (fun (θ : ℝ) (z : Bool × Bool) ↦ if z.1 = z.2 then θ else 0) := by
  let T : ℝ → Bool × Bool → ℝ := fun θ z ↦ if z.1 = z.2 then θ else 0
  have hdiag : ∫ z, T 1 z ∂diagonalBoolMeasure = 1 := by
    rw [diagonalBoolMeasure_def,
      integral_map (measurable_of_finite (fun b : Bool ↦ (b, b))).aemeasurable
        (measurable_of_finite _).aestronglyMeasurable]
    simp only [T, ↓reduceIte, integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, mul_one]
  have hinner : ∀ a : Bool,
      ∫ b, (2 : ℝ) ^ (T 1 (a, b)) ∂uniformBoolMeasure = (2 + 1) / 2 := fun a ↦ by
    rw [uniformBoolMeasure_def, integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, integral_dirac]
    cases a <;> simp [T, NNReal.smul_def] <;> ring
  have hprod : ∫ z, (2 : ℝ) ^ (T 1 z)
      ∂(diagonalBoolMeasure.fst.prod diagonalBoolMeasure.snd) = (2 + 1) / 2 := by
    rw [fst_diagonalBoolMeasure, snd_diagonalBoolMeasure, integral_prod _ Integrable.of_finite]
    simp_rw [hinner]
    simp only [integral_const, Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      one_mul]
  have hdv_pos : 0 < ∫ z, T 1 z ∂diagonalBoolMeasure -
      Real.logb 2 (∫ z, (2 : ℝ) ^ (T 1 z)
        ∂(diagonalBoolMeasure.fst.prod diagonalBoolMeasure.snd)) := by
    rw [hdiag, hprod]
    have hlt : Real.logb 2 ((2 + 1 : ℝ) / 2) < 1 :=
      (Real.logb_lt_logb one_lt_two (by norm_num) (by norm_num)).trans_eq
        (Real.logb_self_eq_one one_lt_two)
    linarith
  rw [neuralMutualInfoBoundBits_def]
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hdv_pos)
    (le_iSup (fun θ : ℝ ↦ ENNReal.ofReal (∫ z, T θ z ∂diagonalBoolMeasure -
      Real.logb 2 (∫ z, (2 : ℝ) ^ (T θ z)
        ∂(diagonalBoolMeasure.fst.prod diagonalBoolMeasure.snd)))) 1)

/-- **Intended-domain non-vacuity of `empiricalMinePrivacyUtilityTradeOffBits`**: on
`Fin 2 → Bool × Bool` with `samplesSX = ![(false, false), (true, true)]`,
`T θ z = if z.1 = z.2 then θ else 0`, and `ε = 1` bit, the feasible map set is nonempty and
`0 < empiricalMinePrivacyUtilityTradeOffBits samplesSX T T 1 ≤ 1`. -/
theorem exists_nontrivial_empiricalMinePrivacyUtilityTradeOffBits :
    ∃ (samplesSX : Fin 2 → Bool × Bool) (T : ℝ → Bool × Bool → ℝ),
      (∀ θ, Measurable (T θ)) ∧
      (empiricalMineFeasibleMapsBits samplesSX T 1).Nonempty ∧
      0 < empiricalMinePrivacyUtilityTradeOffBits samplesSX T T 1 ∧
      empiricalMinePrivacyUtilityTradeOffBits samplesSX T T 1 ≤ 1 := by
  let samplesSX : Fin 2 → Bool × Bool := ![(false, false), (true, true)]
  let T : ℝ → Bool × Bool → ℝ := fun θ z ↦ if z.1 = z.2 then θ else 0
  have hT : ∀ θ, Measurable (T θ) := fun _ ↦ measurable_of_finite _
  have hdiag_meas : Measurable (fun b : Bool ↦ (b, b)) := measurable_id.prodMk measurable_id
  have hemp : (empiricalMeasureOfFintype samplesSX : Measure (Bool × Bool)) =
      diagonalBoolMeasure := by
    rw [empiricalMeasureOfFintype_toMeasure, diagonalBoolMeasure_def, uniformBoolMeasure_def,
      Measure.map_add _ _ hdiag_meas, Measure.map_smul _ hdiag_meas.aemeasurable,
      Measure.map_smul _ hdiag_meas.aemeasurable,
      Measure.map_dirac' hdiag_meas, Measure.map_dirac' hdiag_meas, Fin.sum_univ_two]
    ext s hs; simp [samplesSX, ENNReal.smul_def]
  have hid_mem : id ∈ empiricalMineFeasibleMapsBits samplesSX T 1 := by
    refine empiricalExactFeasibleMapsBits_subset_mineBits samplesSX T hT 1 ⟨measurable_id, ?_⟩
    have hid_eq : (fun i ↦ ((samplesSX i).1, id (samplesSX i).2)) = samplesSX := by
      ext i <;> fin_cases i <;> rfl
    rw [hid_eq, hemp, mutualInfoBits_diagonalBoolMeasure_emp]
  have hpos : 0 < empiricalMinePrivacyUtilityTradeOffBits samplesSX T T 1 := by
    refine lt_of_lt_of_le ?_ (le_biSup (fun f ↦ mineEstimatorBits
      (fun i ↦ ((samplesSX i).2, f (samplesSX i).2)) (fun i ↦ f (samplesSX i).2) T) hid_mem)
    have hid_eq : (fun i ↦ ((samplesSX i).2, id (samplesSX i).2)) = samplesSX := by
      ext i <;> fin_cases i <;> rfl
    rw [show (fun i ↦ id (samplesSX i).2) =
        Prod.snd ∘ (fun i ↦ ((samplesSX i).2, id (samplesSX i).2)) from rfl,
      hid_eq, ← neuralMutualInfoBoundBits_empirical_eq_mineEstimatorBits samplesSX T hT, hemp]
    exact neuralMutualInfoBoundBits_diagonalBoolMeasure_pos_emp
  have hle : empiricalMinePrivacyUtilityTradeOffBits samplesSX T T 1 ≤ 1 := by
    refine (empiricalMinePrivacyUtilityTradeOffBits_le_iSup_mutualInfoBits
      samplesSX T T hT 1).trans ?_
    refine iSup₂_le fun f hf ↦ ?_
    have hfun : (fun i ↦ ((samplesSX i).2, f (samplesSX i).2)) = Prod.map id f ∘ samplesSX := by
      ext i <;> fin_cases i <;> rfl
    have hmap : (empiricalMeasureOfFintype (fun i ↦ ((samplesSX i).2, f (samplesSX i).2)) :
        Measure (Bool × Bool)) = diagonalBoolMeasure.map (Prod.map id f) := by
      rw [hfun, ← map_empiricalMeasureOfFintype_put samplesSX (measurable_id.prodMap hf.1), hemp]
    rw [hmap, mutualInfoBits_def, ← mutualInfoBits_diagonalBoolMeasure_emp, mutualInfoBits_def]
    exact ENNReal.div_le_div_right
      (mutualInfo_map_prodMap_le diagonalBoolMeasure measurable_id hf.1) _
  exact ⟨samplesSX, T, hT, ⟨id, hid_mem⟩, hpos, hle⟩

end EmpiricalPrivacyTradeOff

end Papers.arxiv_2112_09651

end
