module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Rocha, "A multiplicative measure on
   the positive real axis", arXiv:2106.02784, https://arxiv.org/abs/2106.02784. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_02784.Measurability
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar

import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-!
# Connection Between the Multiplicative Measure $\mu$ and Lebesgue Measure

This module formalizes Section 4 of Pablo Rocha, *A multiplicative measure on the positive real
axis* (`arXiv:2106.02784`, `main.tex`, lines 598–634; CC0 1.0),
establishing the exact equivalence between the multiplicative Carathéodory measure $\mu$ on
`Set.Ioi (0 : ℝ)` and the exponential integral measure
$\lambda(E) = \exp\left(\int_E x^{-1}\,dx\right)$, bridged to `TauCeti.multHaar` and Lebesgue
`volume` on `ℝ`, together with concrete evaluations and a Vitali non-measurable witness.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2106_02784`:

- **The exponential integral measure $\lambda$ and `TauCeti.multHaar` bridge**:
  - `lambdaMeasure`, `lambdaMeasure_def`, `one_le_lambdaMeasure`, `lambdaMeasure_empty`,
    `lambdaMeasure_mono`, `lambdaMeasure_eq_exp_multHaar`, `lambdaMeasure_eq_ofReal_exp_integral`.
- **Agreement on intervals, Borel sets, and open sets**:
  - `lambdaMeasure_Icc`, `lambdaMeasure_Ico`, `multOuterMeasure_Icc_eq_lambdaMeasure`,
    `multOuterMeasure_Ico_eq_lambdaMeasure`.
  - `measurableSpace_le_multMeasurableSpace`, `logMultMeasure_trim_eq_comap_multHaar`.
  - `multOuterMeasure_eq_lambdaMeasure_of_measurableSet`,
    `multOuterMeasure_eq_lambdaMeasure_of_isOpen`.
- **$G_\delta$ difference characterization, null-set equivalence, and main equivalence**:
  - `isMultMeasurable_iff_exists_isGDelta_diff`.
  - `multOuterMeasure_eq_one_iff_volume_eq_zero`, `multOuterMeasure_eq_one_iff_multHaar_eq_zero`.
  - `isMultMeasurable_iff_nullMeasurableSet`, `isMultMeasurable_iff_nullMeasurableSet_multHaar`.
  - `multOuterMeasure_eq_lambdaMeasure`, `logMultMeasure_eq_multHaar`,
    `lambdaMeasure_iUnion_of_pairwise_disjoint`.
- **Concrete intended-domain evaluations and non-measurable witness**:
  - `multOuterMeasure_Icc_two_six`, `lambdaMeasure_Icc_two_six`, `lambdaMeasure_Ioo_zero_one`,
    `lambdaMeasure_univ`, `lambdaMeasure_singleton`, `exists_not_isMultMeasurable`.

## Source correspondence

- `main.tex` Section 4 (`lines 600–605`):
  - Definition of $\lambda(E) = \exp\left(\int_E x^{-1}\,dx\right)$: `lambdaMeasure`,
    `lambdaMeasure_def`, `one_le_lambdaMeasure`, `lambdaMeasure_eq_exp_multHaar`,
    `lambdaMeasure_eq_ofReal_exp_integral`.
- `main.tex` Section 4 (`lines 606–607`):
  - Agreement on closed intervals and open sets: `lambdaMeasure_Icc`, `lambdaMeasure_Ico`,
    `multOuterMeasure_Icc_eq_lambdaMeasure`, `multOuterMeasure_Ico_eq_lambdaMeasure`,
    `logMultMeasure_trim_eq_comap_multHaar`, `multOuterMeasure_eq_lambdaMeasure_of_measurableSet`,
    `multOuterMeasure_eq_lambdaMeasure_of_isOpen`.
- `main.tex` Section 4 (``, `lines 609–634`):
  - $G_\delta \setminus U$ characterization, $\mu(U) = 1 \iff |U|_e = 0$, coincidence of
    $\mathcal{M}$ with Lebesgue-measurable subsets of $(0, \infty)$, and $\mu \equiv \lambda$:
    `isMultMeasurable_iff_exists_isGDelta_diff`, `multOuterMeasure_eq_one_iff_volume_eq_zero`,
    `multOuterMeasure_eq_one_iff_multHaar_eq_zero`, `isMultMeasurable_iff_nullMeasurableSet`,
    `isMultMeasurable_iff_nullMeasurableSet_multHaar`, `multOuterMeasure_eq_lambdaMeasure`,
    `logMultMeasure_eq_multHaar`, `lambdaMeasure_iUnion_of_pairwise_disjoint`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_02784

open Filter Function MeasureTheory Measure Set Topology
open scoped ENNReal

section Helpers

private lemma coe_image_subset_Ioi (E : Set (Set.Ioi (0 : ℝ))) :
    (Subtype.val '' E : Set ℝ) ⊆ Set.Ioi (0 : ℝ) := by
  rintro _ ⟨y, -, rfl⟩
  exact y.2

private lemma measurableSet_coe_image {E : Set (Set.Ioi (0 : ℝ))} (hE : MeasurableSet E) :
    MeasurableSet (Subtype.val '' E : Set ℝ) :=
  (MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurableSet_image.mpr hE

private lemma coe_image_Icc (a b : Set.Ioi (0 : ℝ)) :
    (Subtype.val '' Set.Icc a b : Set ℝ) = Set.Icc (a : ℝ) (b : ℝ) := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨⟨x, lt_of_lt_of_le a.2 hx.1⟩, hx, rfl⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact hy

private lemma coe_image_Ico (a b : Set.Ioi (0 : ℝ)) :
    (Subtype.val '' Set.Ico a b : Set ℝ) = Set.Ico (a : ℝ) (b : ℝ) := by
  ext x
  refine ⟨?_, fun hx ↦ ⟨⟨x, lt_of_lt_of_le a.2 hx.1⟩, hx, rfl⟩⟩
  rintro ⟨y, hy, rfl⟩
  exact hy

private lemma multHaar_coe_image_eq_lintegral (E : Set (Set.Ioi (0 : ℝ))) :
    TauCeti.multHaar (Subtype.val '' E) =
      ∫⁻ x in (Subtype.val '' E : Set ℝ), ENNReal.ofReal x⁻¹ := by
  rw [TauCeti.multHaar_def, withDensity_apply',
    restrict_restrict_of_subset (coe_image_subset_Ioi E)]

private lemma eq_of_ereal_exp_coe_eq {x y : ℝ≥0∞}
    (h : EReal.exp (x : EReal) = EReal.exp (y : EReal)) : x = y :=
  EReal.coe_ennreal_eq_coe_ennreal_iff.mp (EReal.expOrderIso.injective h)

private lemma log_sub_log_eq_log_intervalLength {a b : Set.Ioi (0 : ℝ)} :
    Real.log (b : ℝ) - Real.log (a : ℝ) = Real.log (intervalLength a b) := by
  rw [intervalLength_def, Real.log_mul b.2.ne' (inv_ne_zero a.2.ne'), Real.log_inv, sub_eq_add_neg]

private lemma exp_ofReal_log_intervalLength {a b : Set.Ioi (0 : ℝ)} (hab : a ≤ b) :
    EReal.exp ((ENNReal.ofReal (Real.log (intervalLength a b)) : ℝ≥0∞) : EReal) =
      ENNReal.ofReal (intervalLength a b) := by
  have hlog_nonneg : 0 ≤ Real.log (intervalLength a b) :=
    Real.log_nonneg (one_le_intervalLength hab)
  rw [EReal.coe_ennreal_ofReal, max_eq_left hlog_nonneg, EReal.exp_coe,
    Real.exp_log (intervalLength_pos a b)]

private lemma preimage_exp_coe_image (E : Set (Set.Ioi (0 : ℝ))) :
    Real.exp ⁻¹' (Subtype.val '' E : Set ℝ) = Real.log '' (Subtype.val '' E : Set ℝ) := by
  ext t
  refine ⟨fun ht ↦ ?_, ?_⟩
  · exact ⟨Real.exp t, ht, Real.log_exp t⟩
  · rintro ⟨x, ⟨y, hy, rfl⟩, rfl⟩
    change Real.exp (Real.log (y : ℝ)) ∈ Subtype.val '' E
    rw [Real.exp_log y.2]
    exact ⟨y, hy, rfl⟩

private lemma image_exp_image_log_coe_image (E : Set (Set.Ioi (0 : ℝ))) :
    Real.exp '' (Real.log '' (Subtype.val '' E : Set ℝ)) = (Subtype.val '' E : Set ℝ) := by
  ext x
  refine ⟨?_, fun hx ↦ ?_⟩
  · rintro ⟨t, ⟨z, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    rw [Real.exp_log y.2]
    exact ⟨y, hy, rfl⟩
  · obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨Real.log (y : ℝ), ⟨(y : ℝ), ⟨y, hy, rfl⟩, rfl⟩, Real.exp_log y.2⟩

private lemma tendsto_ofReal_one_add_inv_succ :
    Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1))) Filter.atTop (𝓝 1) := by
  have htend : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1)))
      Filter.atTop (𝓝 (ENNReal.ofReal (1 + 0))) := by
    refine ENNReal.tendsto_ofReal (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop ?_))
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  rwa [add_zero, ENNReal.ofReal_one] at htend

end Helpers

section LambdaMeasure

/-- The exponential integral measure $\lambda(E) = \exp\left(\int_E x^{-1}\,dx\right)$ on subsets
`E` of `Set.Ioi (0 : ℝ)`, formulated via the Lebesgue integral `∫⁻` of `ENNReal.ofReal x⁻¹` and
`EReal.exp` so that sets with non-integrable density `x⁻¹` (such as `(0, 1)` and `(0, ∞)`)
faithfully evaluate to `⊤`. -/
noncomputable def lambdaMeasure (E : Set (Set.Ioi (0 : ℝ))) : ℝ≥0∞ :=
  EReal.exp ((∫⁻ x in (Subtype.val '' E : Set ℝ), ENNReal.ofReal x⁻¹ : ℝ≥0∞) : EReal)

/-- Definitional unfolding of `lambdaMeasure`. -/
theorem lambdaMeasure_def (E : Set (Set.Ioi (0 : ℝ))) :
    lambdaMeasure E =
      EReal.exp ((∫⁻ x in (Subtype.val '' E : Set ℝ), ENNReal.ofReal x⁻¹ : ℝ≥0∞) : EReal) :=
  rfl

/-- Every subset of `Set.Ioi (0 : ℝ)` has `lambdaMeasure` at least `1`. -/
theorem one_le_lambdaMeasure (E : Set (Set.Ioi (0 : ℝ))) : 1 ≤ lambdaMeasure E := by
  rw [lambdaMeasure_def, ← EReal.exp_zero]
  exact EReal.exp_monotone (EReal.coe_ennreal_nonneg _)

/-- The empty subset of `Set.Ioi (0 : ℝ)` has `lambdaMeasure` equal to `1`. -/
@[simp]
theorem lambdaMeasure_empty : lambdaMeasure ∅ = 1 := by
  rw [lambdaMeasure_def]
  simp

/-- For every subset `E` of `Set.Ioi (0 : ℝ)`, `lambdaMeasure E` is the exponential of the
multiplicative Haar measure `TauCeti.multHaar (Subtype.val '' E)`. -/
theorem lambdaMeasure_eq_exp_multHaar (E : Set (Set.Ioi (0 : ℝ))) :
    lambdaMeasure E = EReal.exp ((TauCeti.multHaar (Subtype.val '' E) : ℝ≥0∞) : EReal) := by
  rw [lambdaMeasure_def, multHaar_coe_image_eq_lintegral]

/-- Monotonicity of `lambdaMeasure` under set inclusion. -/
@[gcongr]
theorem lambdaMeasure_mono {E₁ E₂ : Set (Set.Ioi (0 : ℝ))} (h : E₁ ⊆ E₂) :
    lambdaMeasure E₁ ≤ lambdaMeasure E₂ := by
  rw [lambdaMeasure_eq_exp_multHaar, lambdaMeasure_eq_exp_multHaar]
  exact EReal.exp_monotone (EReal.coe_ennreal_le_coe_ennreal_iff.mpr
    (measure_mono (Set.image_mono h)))

/-- Whenever `x ↦ x⁻¹` is Bochner integrable on `Subtype.val '' E` with respect to Lebesgue
measure, `lambdaMeasure E` agrees with `ENNReal.ofReal (Real.exp (∫ x in Subtype.val '' E, x⁻¹))`.
-/
theorem lambdaMeasure_eq_ofReal_exp_integral {E : Set (Set.Ioi (0 : ℝ))}
    (hE : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Subtype.val '' E) volume) :
    lambdaMeasure E = ENNReal.ofReal (Real.exp (∫ x in (Subtype.val '' E : Set ℝ), x⁻¹)) := by
  let S : Set ℝ := Subtype.val '' E
  have hae : 0 ≤ᵐ[volume.restrict S] (fun x : ℝ ↦ x⁻¹) := by
    rw [Filter.EventuallyLE, ae_iff]
    have hset : {x : ℝ | ¬ (0 : ℝ) ≤ x⁻¹} ⊆ (Set.Ioi (0 : ℝ))ᶜ := fun x hx ↦ by
      rw [Set.mem_compl_iff, Set.mem_Ioi, not_lt]
      exact inv_nonpos.mp (not_le.mp hx).le
    refine measure_mono_null hset ?_
    have hempty : (Set.Ioi (0 : ℝ))ᶜ ∩ S = ∅ := by
      ext x
      exact ⟨fun hx ↦ absurd (coe_image_subset_Ioi E hx.2) hx.1, False.elim⟩
    rw [Measure.restrict_apply measurableSet_Ioi.compl, hempty, measure_empty]
  have hint_eq := ofReal_integral_eq_lintegral_ofReal hE hae
  have hint_nonneg : 0 ≤ ∫ x in S, x⁻¹ := integral_nonneg_of_ae hae
  rw [lambdaMeasure_def, ← hint_eq, EReal.coe_ennreal_ofReal, max_eq_left hint_nonneg,
    EReal.exp_coe]

end LambdaMeasure

section IntervalsAndBorelSets

/-- Evaluation of `lambdaMeasure` on a closed interval `Set.Icc a b` (`a ≤ b`) in
`Set.Ioi (0 : ℝ)`. -/
theorem lambdaMeasure_Icc {a b : Set.Ioi (0 : ℝ)} (hab : a ≤ b) :
    lambdaMeasure (Set.Icc a b) = ENNReal.ofReal (intervalLength a b) := by
  rw [lambdaMeasure_eq_exp_multHaar, coe_image_Icc, TauCeti.multHaar_Icc a.2 hab,
    log_sub_log_eq_log_intervalLength, exp_ofReal_log_intervalLength hab]

/-- Evaluation of `lambdaMeasure` on a half-open interval `Set.Ico a b` (`a ≤ b`) in
`Set.Ioi (0 : ℝ)`. -/
theorem lambdaMeasure_Ico {a b : Set.Ioi (0 : ℝ)} (hab : a ≤ b) :
    lambdaMeasure (Set.Ico a b) = ENNReal.ofReal (intervalLength a b) := by
  rw [lambdaMeasure_eq_exp_multHaar, coe_image_Ico, TauCeti.multHaar_Ico a.2 hab,
    log_sub_log_eq_log_intervalLength, exp_ofReal_log_intervalLength hab]

/-- On every closed interval `Set.Icc a b` (`a ≤ b`) in `Set.Ioi (0 : ℝ)`, `multOuterMeasure` and
`lambdaMeasure` coincide. -/
theorem multOuterMeasure_Icc_eq_lambdaMeasure {a b : Set.Ioi (0 : ℝ)} (hab : a ≤ b) :
    multOuterMeasure (Set.Icc a b) = lambdaMeasure (Set.Icc a b) := by
  rw [multOuterMeasure_Icc hab, lambdaMeasure_Icc hab]

/-- On every half-open interval `Set.Ico a b` (`a ≤ b`) in `Set.Ioi (0 : ℝ)`, `multOuterMeasure`
and `lambdaMeasure` coincide. -/
theorem multOuterMeasure_Ico_eq_lambdaMeasure {a b : Set.Ioi (0 : ℝ)} (hab : a ≤ b) :
    multOuterMeasure (Set.Ico a b) = lambdaMeasure (Set.Ico a b) := by
  rw [multOuterMeasure_Ico hab, lambdaMeasure_Ico hab]

/-- The Borel measurable space instance on `Set.Ioi (0 : ℝ)` is coarser than
`multMeasurableSpace`. -/
theorem measurableSpace_le_multMeasurableSpace :
    (inferInstance : MeasurableSpace (Set.Ioi (0 : ℝ))) ≤ multMeasurableSpace :=
  fun _ hE ↦ isMultMeasurable_of_measurableSet hE

/-- Trimming `logMultMeasure` to the Borel $\sigma$-algebra on `Set.Ioi (0 : ℝ)` yields the
pullback of `TauCeti.multHaar` along `Subtype.val`. -/
theorem logMultMeasure_trim_eq_comap_multHaar :
    logMultMeasure.trim measurableSpace_le_multMeasurableSpace =
      TauCeti.multHaar.comap Subtype.val := by
  refine Measure.ext_of_Ico' _ _ (fun a b hab ↦ ?_) (fun a b hab ↦ ?_)
  · rw [trim_measurableSet_eq measurableSpace_le_multMeasurableSpace measurableSet_Ico,
      logMultMeasure_apply (measurableSpace_le_multMeasurableSpace _ measurableSet_Ico),
      logMultOuterMeasure_apply, multOuterMeasure_Ico hab.le]
    rw [ENNReal.log_ofReal, ite_eq_right (not_le_of_gt (intervalLength_pos a b))]
    simp only [ne_eq, EReal.coe_ne_top, not_false_eq_true, EReal.toENNReal_of_ne_top,
      EReal.toReal_coe, ENNReal.ofReal_ne_top]
  · rw [trim_measurableSet_eq measurableSpace_le_multMeasurableSpace measurableSet_Ico,
      Measure.comap_apply Subtype.val Subtype.val_injective
        (fun _ hs ↦ measurableSet_coe_image hs) _ measurableSet_Ico]
    refine eq_of_ereal_exp_coe_eq ?_
    rw [exp_logMultMeasure_eq (measurableSpace_le_multMeasurableSpace _ measurableSet_Ico),
      ← lambdaMeasure_eq_exp_multHaar, multOuterMeasure_Ico_eq_lambdaMeasure hab.le]

/-- On every Borel-measurable subset `E` of `Set.Ioi (0 : ℝ)`, `multOuterMeasure E` equals
`lambdaMeasure E`. -/
theorem multOuterMeasure_eq_lambdaMeasure_of_measurableSet {E : Set (Set.Ioi (0 : ℝ))}
    (hE : MeasurableSet E) : multOuterMeasure E = lambdaMeasure E := by
  have hlog : logMultMeasure E = TauCeti.multHaar (Subtype.val '' E) := by
    rw [← trim_measurableSet_eq measurableSpace_le_multMeasurableSpace hE,
      logMultMeasure_trim_eq_comap_multHaar,
      Measure.comap_apply Subtype.val Subtype.val_injective
        (fun _ hs ↦ measurableSet_coe_image hs) _ hE]
  rw [← exp_logMultMeasure_eq (measurableSpace_le_multMeasurableSpace E hE), hlog,
    lambdaMeasure_eq_exp_multHaar]

/-- On every open subset `G` of `Set.Ioi (0 : ℝ)`, `multOuterMeasure G` equals
`lambdaMeasure G`. -/
theorem multOuterMeasure_eq_lambdaMeasure_of_isOpen {G : Set (Set.Ioi (0 : ℝ))} (hG : IsOpen G) :
    multOuterMeasure G = lambdaMeasure G :=
  multOuterMeasure_eq_lambdaMeasure_of_measurableSet hG.measurableSet

end IntervalsAndBorelSets

section NullSetsAndMeasurabilityEquivalence

/-- A subset `E` of `Set.Ioi (0 : ℝ)` is $\mu$-measurable if and only if it can be written as
`H \ U` where `H` is a $G_\delta$ set and `multOuterMeasure U = 1`. -/
theorem isMultMeasurable_iff_exists_isGDelta_diff (E : Set (Set.Ioi (0 : ℝ))) :
    IsMultMeasurable E ↔
      ∃ H U : Set (Set.Ioi (0 : ℝ)), IsGδ H ∧ multOuterMeasure U = 1 ∧ E = H \ U := by
  refine ⟨fun hE ↦ ?_, ?_⟩
  · have hex : ∀ n : ℕ, ∃ G : Set (Set.Ioi (0 : ℝ)), IsOpen G ∧ E ⊆ G ∧
        multOuterMeasure (G \ E) < ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1)) :=
      fun n ↦ (isMultMeasurable_iff E).mp hE _ (by positivity)
    choose G hG_open hEG hG_lt using hex
    let H : Set (Set.Ioi (0 : ℝ)) := ⋂ n : ℕ, G n
    have hEH : E ⊆ H := Set.subset_iInter hEG
    have hH_gdelta : IsGδ H := IsGδ.iInter_of_isOpen hG_open
    have hHE_le : multOuterMeasure (H \ E) ≤ 1 := by
      refine ge_of_tendsto tendsto_ofReal_one_add_inv_succ (Filter.Eventually.of_forall fun n ↦ ?_)
      exact (multOuterMeasure_mono (Set.sdiff_subset_sdiff_left (Set.iInter_subset G n))).trans
        (hG_lt n).le
    have hHE_eq : multOuterMeasure (H \ E) = 1 :=
      le_antisymm hHE_le (one_le_multOuterMeasure _)
    have hdiff : E = H \ (H \ E) := by
      ext x
      exact ⟨fun hx ↦ ⟨hEH hx, fun h ↦ h.2 hx⟩,
        fun hx ↦ by by_contra hnot; exact hx.2 ⟨hx.1, hnot⟩⟩
    exact ⟨H, H \ E, hH_gdelta, hHE_eq, hdiff⟩
  · rintro ⟨H, U, hH, hU, rfl⟩
    exact isMultMeasurable_sdiff (isMultMeasurable_of_measurableSet hH.measurableSet)
      (isMultMeasurable_of_multOuterMeasure_eq_one hU)

/-- A subset `U` of `Set.Ioi (0 : ℝ)` has multiplicative exterior measure `1` if and only if its
image in `ℝ` has Lebesgue outer measure `0`. -/
theorem multOuterMeasure_eq_one_iff_volume_eq_zero (U : Set (Set.Ioi (0 : ℝ))) :
    multOuterMeasure U = 1 ↔ volume (Subtype.val '' U) = 0 := by
  refine ⟨fun hU ↦ ?_, fun hvol ↦ ?_⟩
  · have hlogU_le : ∀ n : ℕ,
        volume (Real.log '' (Subtype.val '' U : Set ℝ)) ≤
          ENNReal.ofReal (Real.log (1 + 1 / ((n : ℝ) + 1))) := by
      intro n
      have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      obtain ⟨G, hG_open, hUG, hG_le⟩ := exists_isOpen_multOuterMeasure_le U hε
      rw [hU, mul_one] at hG_le
      have hG_meas : MeasurableSet (Subtype.val '' G : Set ℝ) :=
        measurableSet_coe_image hG_open.measurableSet
      have hvol_logG : volume (Real.log '' (Subtype.val '' G : Set ℝ)) =
          TauCeti.multHaar (Subtype.val '' G) := by
        rw [← TauCeti.map_volume_exp, Measure.map_apply Real.measurable_exp hG_meas,
          preimage_exp_coe_image]
      have hexp_le : EReal.exp ((volume (Real.log '' (Subtype.val '' G : Set ℝ)) : ℝ≥0∞) : EReal) ≤
          ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1)) := by
        rw [hvol_logG, ← lambdaMeasure_eq_exp_multHaar,
          ← multOuterMeasure_eq_lambdaMeasure_of_isOpen hG_open]
        exact hG_le
      have hlogG_le : volume (Real.log '' (Subtype.val '' G : Set ℝ)) ≤
          ENNReal.ofReal (Real.log (1 + 1 / ((n : ℝ) + 1))) := by
        have hpos : 0 < 1 + 1 / ((n : ℝ) + 1) := by positivity
        have hlog_nonneg : 0 ≤ Real.log (1 + 1 / ((n : ℝ) + 1)) :=
          Real.log_nonneg (by linarith)
        have h1 : (volume (Real.log '' (Subtype.val '' G : Set ℝ)) : EReal) ≤
            ENNReal.log (ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1))) := by
          simpa only [EReal.log_exp] using ENNReal.log_le_log hexp_le
        rw [ENNReal.log_ofReal, ite_eq_right (not_le_of_gt hpos)] at h1
        have h2 : (volume (Real.log '' (Subtype.val '' G : Set ℝ)) : EReal) ≤
            (ENNReal.ofReal (Real.log (1 + 1 / ((n : ℝ) + 1))) : EReal) := by
          rwa [EReal.coe_ennreal_ofReal, max_eq_left hlog_nonneg]
        exact EReal.coe_ennreal_le_coe_ennreal_iff.mp h2
      exact (measure_mono (Set.image_mono (Set.image_mono hUG))).trans hlogG_le
    have hlogU_zero : volume (Real.log '' (Subtype.val '' U : Set ℝ)) = 0 := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n : ℝ) + 1))
          Filter.atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [add_zero] at h1
      have htend : Filter.Tendsto
          (fun n : ℕ ↦ ENNReal.ofReal (Real.log (1 + 1 / ((n : ℝ) + 1))))
          Filter.atTop (𝓝 (ENNReal.ofReal (Real.log 1))) :=
        ENNReal.tendsto_ofReal ((Real.continuousAt_log one_ne_zero).tendsto.comp h1)
      rw [Real.log_one, ENNReal.ofReal_zero] at htend
      exact nonpos_iff_eq_zero.mp
        (ge_of_tendsto htend (Filter.Eventually.of_forall hlogU_le))
    have hexp_zero : volume (Real.exp '' (Real.log '' (Subtype.val '' U : Set ℝ))) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        Real.differentiable_exp.differentiableOn hlogU_zero
    rwa [image_exp_image_log_coe_image] at hexp_zero
  · refine le_antisymm ?_ (one_le_multOuterMeasure U)
    have hsub_ne : (Subtype.val '' U : Set ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun x hx ↦
      Set.mem_compl_singleton_iff.mpr ((coe_image_subset_Ioi U hx).ne')
    have hlogU_zero : volume (Real.log '' (Subtype.val '' U : Set ℝ)) = 0 :=
      addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
        (Real.differentiableOn_log.mono hsub_ne) hvol
    have hle_seq : ∀ n : ℕ,
        multOuterMeasure U ≤ ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1)) := by
      intro n
      have h1lt : 1 < 1 + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right 1 (by positivity)
      have hlog_pos : 0 < Real.log (1 + 1 / ((n : ℝ) + 1)) := Real.log_pos h1lt
      have hr_pos : 0 < ENNReal.ofReal (Real.log (1 + 1 / ((n : ℝ) + 1))) :=
        ENNReal.ofReal_pos.mpr hlog_pos
      obtain ⟨V, hUV, hV_open, hV_lt⟩ := Set.exists_isOpen_lt_of_lt
        (Real.log '' (Subtype.val '' U : Set ℝ))
        (ENNReal.ofReal (Real.log (1 + 1 / ((n : ℝ) + 1)))) (hlogU_zero.symm ▸ hr_pos)
      let G : Set (Set.Ioi (0 : ℝ)) := {x : Set.Ioi (0 : ℝ) | Real.log (x : ℝ) ∈ V}
      have hG_open : IsOpen G :=
        hV_open.preimage (Real.continuousOn_log.comp_continuous continuous_subtype_val
          fun x ↦ x.2.ne')
      have hUG : U ⊆ G := fun x hx ↦ hUV ⟨(x : ℝ), ⟨x, hx, rfl⟩, rfl⟩
      have hpreG : Real.exp ⁻¹' (Subtype.val '' G : Set ℝ) = V := by
        ext t
        refine ⟨?_, fun ht ↦ ⟨⟨Real.exp t, Real.exp_pos t⟩, ?_, rfl⟩⟩
        · rintro ⟨x, hxG, htx⟩
          have hlog : Real.log (x : ℝ) = t := by rw [htx, Real.log_exp]
          exact hlog ▸ hxG
        · change Real.log (Real.exp t) ∈ V
          rwa [Real.log_exp]
      have hG_meas : MeasurableSet (Subtype.val '' G : Set ℝ) :=
        measurableSet_coe_image hG_open.measurableSet
      have hmultG : TauCeti.multHaar (Subtype.val '' G) = volume V := by
        rw [← TauCeti.map_volume_exp, Measure.map_apply Real.measurable_exp hG_meas, hpreG]
      calc
        multOuterMeasure U ≤ multOuterMeasure G := multOuterMeasure_mono hUG
        _ = lambdaMeasure G := multOuterMeasure_eq_lambdaMeasure_of_isOpen hG_open
        _ = EReal.exp ((volume V : ℝ≥0∞) : EReal) := by
          rw [lambdaMeasure_eq_exp_multHaar, hmultG]
        _ ≤ EReal.exp ((ENNReal.ofReal (Real.log (1 + 1 / ((n : ℝ) + 1))) : ℝ≥0∞) : EReal) :=
          EReal.exp_monotone (EReal.coe_ennreal_le_coe_ennreal_iff.mpr hV_lt.le)
        _ = ENNReal.ofReal (1 + 1 / ((n : ℝ) + 1)) := by
          rw [EReal.coe_ennreal_ofReal, max_eq_left hlog_pos.le, EReal.exp_coe,
            Real.exp_log (zero_lt_one.trans h1lt)]
    exact ge_of_tendsto tendsto_ofReal_one_add_inv_succ (Filter.Eventually.of_forall hle_seq)

/-- A subset `U` of `Set.Ioi (0 : ℝ)` has multiplicative exterior measure `1` if and only if its
image in `ℝ` has `TauCeti.multHaar` measure `0`. -/
theorem multOuterMeasure_eq_one_iff_multHaar_eq_zero (U : Set (Set.Ioi (0 : ℝ))) :
    multOuterMeasure U = 1 ↔ TauCeti.multHaar (Subtype.val '' U) = 0 := by
  rw [multOuterMeasure_eq_one_iff_volume_eq_zero, multHaar_coe_image_eq_lintegral]
  refine ⟨fun hvol ↦ ?_, fun hlint ↦ ?_⟩
  · rw [Measure.restrict_eq_zero.mpr hvol, lintegral_zero_measure]
  · have hae : ∀ᵐ x ∂volume.restrict (Subtype.val '' U), ENNReal.ofReal x⁻¹ = 0 :=
      (lintegral_eq_zero_iff measurable_inv.ennreal_ofReal).mp hlint
    rw [ae_iff] at hae
    have hIoi : Set.Ioi (0 : ℝ) ⊆ {x : ℝ | ¬ ENNReal.ofReal x⁻¹ = 0} := fun x hx ↦
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr hx)).ne'
    have hzero : (volume.restrict (Subtype.val '' U)) (Set.Ioi (0 : ℝ)) = 0 :=
      measure_mono_null hIoi hae
    rwa [Measure.restrict_apply measurableSet_Ioi,
      Set.inter_eq_self_of_subset_right (coe_image_subset_Ioi U)] at hzero

private lemma isMultMeasurable_iff_nullMeasurableSet_of_null_iff {ν : Measure ℝ}
    (hnull_iff : ∀ U : Set (Set.Ioi (0 : ℝ)), multOuterMeasure U = 1 ↔ ν (Subtype.val '' U) = 0)
    (E : Set (Set.Ioi (0 : ℝ))) :
    IsMultMeasurable E ↔ NullMeasurableSet (Subtype.val '' E) ν := by
  refine ⟨fun hE ↦ ?_, fun hnull ↦ ?_⟩
  · obtain ⟨H, U, hH, hU, rfl⟩ := (isMultMeasurable_iff_exists_isGDelta_diff E).mp hE
    rw [Set.image_sdiff Subtype.val_injective]
    exact (measurableSet_coe_image hH.measurableSet).nullMeasurableSet.diff
      (NullMeasurableSet.of_null ((hnull_iff U).mp hU))
  · obtain ⟨T, hT_meas, hae⟩ := hnull
    obtain ⟨hET_null, hTE_null⟩ := ae_eq_set.mp hae
    let B : Set (Set.Ioi (0 : ℝ)) := Subtype.val ⁻¹' T
    have hB : IsMultMeasurable B :=
      isMultMeasurable_of_measurableSet (hT_meas.preimage measurable_subtype_coe)
    have hEB_sub : (Subtype.val '' (E \ B) : Set ℝ) ⊆ (Subtype.val '' E) \ T := by
      rintro _ ⟨x, ⟨hxE, hxB⟩, rfl⟩
      exact ⟨⟨x, hxE, rfl⟩, hxB⟩
    have hBE_sub : (Subtype.val '' (B \ E) : Set ℝ) ⊆ T \ (Subtype.val '' E) := by
      rintro _ ⟨x, ⟨hxB, hxE⟩, rfl⟩
      exact ⟨hxB, fun ⟨y, hyE, hyx⟩ ↦ hxE (Subtype.val_injective hyx ▸ hyE)⟩
    have hEB : IsMultMeasurable (E \ B) :=
      isMultMeasurable_of_multOuterMeasure_eq_one
        ((hnull_iff _).mpr (measure_mono_null hEB_sub hET_null))
    have hBE : IsMultMeasurable (B \ E) :=
      isMultMeasurable_of_multOuterMeasure_eq_one
        ((hnull_iff _).mpr (measure_mono_null hBE_sub hTE_null))
    have hE_eq : E = (B \ (B \ E)) ∪ (E \ B) := by
      ext x
      by_cases hxB : x ∈ B <;> simp [hxB]
    rw [hE_eq]
    exact isMultMeasurable_union (isMultMeasurable_sdiff hB hBE) hEB

/-- The $\sigma$-algebra of $\mu$-measurable subsets of `Set.Ioi (0 : ℝ)` coincides with the
Lebesgue-measurable (`NullMeasurableSet ... volume`) subsets of `(0, ∞)`. -/
theorem isMultMeasurable_iff_nullMeasurableSet (E : Set (Set.Ioi (0 : ℝ))) :
    IsMultMeasurable E ↔ NullMeasurableSet (Subtype.val '' E) volume :=
  isMultMeasurable_iff_nullMeasurableSet_of_null_iff multOuterMeasure_eq_one_iff_volume_eq_zero E

/-- A subset `E` of `Set.Ioi (0 : ℝ)` is $\mu$-measurable if and only if its image in `ℝ` is
null-measurable with respect to `TauCeti.multHaar`. -/
theorem isMultMeasurable_iff_nullMeasurableSet_multHaar (E : Set (Set.Ioi (0 : ℝ))) :
    IsMultMeasurable E ↔ NullMeasurableSet (Subtype.val '' E) TauCeti.multHaar :=
  isMultMeasurable_iff_nullMeasurableSet_of_null_iff
    multOuterMeasure_eq_one_iff_multHaar_eq_zero E

/-- On every $\mu$-measurable subset `E` of `Set.Ioi (0 : ℝ)` (equivalently, every
Lebesgue-measurable subset of `(0, ∞)`), the multiplicative measure `multOuterMeasure E` agrees
with `lambdaMeasure E`. -/
theorem multOuterMeasure_eq_lambdaMeasure {E : Set (Set.Ioi (0 : ℝ))} (hE : IsMultMeasurable E) :
    multOuterMeasure E = lambdaMeasure E := by
  obtain ⟨H, U, hH, hU, rfl⟩ := (isMultMeasurable_iff_exists_isGDelta_diff E).mp hE
  have hmu_eq : multOuterMeasure (H \ U) = multOuterMeasure H := by
    refine le_antisymm (multOuterMeasure_mono Set.sdiff_subset) ?_
    calc
      multOuterMeasure H ≤ multOuterMeasure ((H \ U) ∪ U) :=
        multOuterMeasure_mono (Set.subset_sdiff_union H U)
      _ ≤ multOuterMeasure (H \ U) * multOuterMeasure U := multOuterMeasure_union_le _ _
      _ = multOuterMeasure (H \ U) := by rw [hU, mul_one]
  have hhaar_eq : TauCeti.multHaar (Subtype.val '' (H \ U)) =
      TauCeti.multHaar (Subtype.val '' H) := by
    have hU_zero : TauCeti.multHaar (Subtype.val '' U) = 0 :=
      (multOuterMeasure_eq_one_iff_multHaar_eq_zero U).mp hU
    refine le_antisymm (measure_mono (Set.image_mono Set.sdiff_subset)) ?_
    have hcov : (Subtype.val '' H : Set ℝ) ⊆
        (Subtype.val '' (H \ U)) ∪ (Subtype.val '' U) := by
      rw [← Set.image_union]
      exact Set.image_mono (Set.subset_sdiff_union H U)
    calc
      TauCeti.multHaar (Subtype.val '' H) ≤
          TauCeti.multHaar ((Subtype.val '' (H \ U)) ∪ (Subtype.val '' U)) := measure_mono hcov
      _ ≤ TauCeti.multHaar (Subtype.val '' (H \ U)) + TauCeti.multHaar (Subtype.val '' U) :=
        measure_union_le _ _
      _ = TauCeti.multHaar (Subtype.val '' (H \ U)) := by rw [hU_zero, add_zero]
  rw [hmu_eq, multOuterMeasure_eq_lambdaMeasure_of_measurableSet hH.measurableSet,
    lambdaMeasure_eq_exp_multHaar, lambdaMeasure_eq_exp_multHaar, hhaar_eq]

/-- On every $\mu$-measurable subset `E` of `Set.Ioi (0 : ℝ)`, `logMultMeasure E` agrees with
`TauCeti.multHaar (Subtype.val '' E)`. -/
theorem logMultMeasure_eq_multHaar {E : Set (Set.Ioi (0 : ℝ))} (hE : IsMultMeasurable E) :
    logMultMeasure E = TauCeti.multHaar (Subtype.val '' E) := by
  refine eq_of_ereal_exp_coe_eq ?_
  rw [exp_logMultMeasure_eq ((measurableSet_multMeasurableSpace_iff E).mpr hE),
    multOuterMeasure_eq_lambdaMeasure hE, lambdaMeasure_eq_exp_multHaar]

/-- Countable multiplicativity of `lambdaMeasure` over `ℕ`-indexed pairwise disjoint
$\mu$-measurable subsets of `Set.Ioi (0 : ℝ)`. -/
theorem lambdaMeasure_iUnion_of_pairwise_disjoint {E : ℕ → Set (Set.Ioi (0 : ℝ))}
    (hE : ∀ j, IsMultMeasurable (E j)) (hd : Pairwise (Disjoint on E)) :
    lambdaMeasure (⋃ j, E j) = ennSeqProd (fun j ↦ lambdaMeasure (E j)) := by
  rw [← multOuterMeasure_eq_lambdaMeasure (isMultMeasurable_iUnion hE),
    multOuterMeasure_iUnion_of_pairwise_disjoint hE hd]
  exact congrArg ennSeqProd (funext fun j ↦ multOuterMeasure_eq_lambdaMeasure (hE j))

end NullSetsAndMeasurabilityEquivalence

section ConcreteEvaluationsAndVitali

/-- Concrete evaluation on `[2, 6]` in `Set.Ioi (0 : ℝ)`: `multOuterMeasure` equals `3`. -/
theorem multOuterMeasure_Icc_two_six :
    multOuterMeasure
      (Set.Icc ⟨2, zero_lt_two⟩
        ⟨6, Nat.cast_ofNat (R := ℝ) (n := 6) ▸ Nat.cast_pos.mpr (Nat.succ_pos 5)⟩) = 3 := by
  have hab : (⟨2, zero_lt_two⟩ : Set.Ioi (0 : ℝ)) ≤
      ⟨6, Nat.cast_ofNat (R := ℝ) (n := 6) ▸ Nat.cast_pos.mpr (Nat.succ_pos 5)⟩ := by
    change (2 : ℝ) ≤ 6
    norm_num
  rw [multOuterMeasure_Icc hab, intervalLength_def]
  norm_num

/-- Concrete evaluation on `[2, 6]` in `Set.Ioi (0 : ℝ)`: `lambdaMeasure` equals `3`. -/
theorem lambdaMeasure_Icc_two_six :
    lambdaMeasure
      (Set.Icc ⟨2, zero_lt_two⟩
        ⟨6, Nat.cast_ofNat (R := ℝ) (n := 6) ▸ Nat.cast_pos.mpr (Nat.succ_pos 5)⟩) = 3 := by
  have hab : (⟨2, zero_lt_two⟩ : Set.Ioi (0 : ℝ)) ≤
      ⟨6, Nat.cast_ofNat (R := ℝ) (n := 6) ▸ Nat.cast_pos.mpr (Nat.succ_pos 5)⟩ := by
    change (2 : ℝ) ≤ 6
    norm_num
  rw [← multOuterMeasure_Icc_eq_lambdaMeasure hab, multOuterMeasure_Icc_two_six]

/-- On `{x : Set.Ioi (0 : ℝ) | (x : ℝ) < 1}` corresponding to `(0, 1)`, `lambdaMeasure` equals
`⊤`, matching `multOuterMeasure_Ioo_zero_one`. -/
theorem lambdaMeasure_Ioo_zero_one :
    lambdaMeasure {x : Set.Ioi (0 : ℝ) | (x : ℝ) < 1} = ⊤ := by
  rw [← multOuterMeasure_eq_lambdaMeasure isMultMeasurable_Ioo_zero_one,
    multOuterMeasure_Ioo_zero_one]

/-- On the whole positive real axis `Set.univ : Set (Set.Ioi (0 : ℝ))`, `lambdaMeasure` equals
`⊤`. -/
@[simp]
theorem lambdaMeasure_univ : lambdaMeasure Set.univ = ⊤ := by
  rw [← multOuterMeasure_eq_lambdaMeasure isMultMeasurable_univ, multOuterMeasure_univ]

/-- Every singleton `{a}` in `Set.Ioi (0 : ℝ)` has `lambdaMeasure` equal to `1`. -/
@[simp]
theorem lambdaMeasure_singleton (a : Set.Ioi (0 : ℝ)) :
    lambdaMeasure ({a} : Set (Set.Ioi (0 : ℝ))) = 1 := by
  rw [← multOuterMeasure_eq_lambdaMeasure (isMultMeasurable_singleton a),
    multOuterMeasure_singleton]

private def ratDiffSetoid : Setoid ℝ where
  r x y := ∃ q : ℚ, x - y = q
  iseqv := {
    refl x := ⟨0, by simp⟩
    symm := fun ⟨q, hq⟩ ↦ ⟨-q, by push_cast; linarith⟩
    trans := fun ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ ↦ ⟨q₁ + q₂, by push_cast; linarith⟩
  }

private lemma exists_mem_Ico_one_two_quotientMk (c : Quotient ratDiffSetoid) :
    ∃ y ∈ Set.Ico (1 : ℝ) 2, Quotient.mk ratDiffSetoid y = c := by
  refine Quotient.inductionOn c fun x ↦ ?_
  let y : ℝ := x - (⌊x⌋ : ℝ) + 1
  have hy_mem : y ∈ Set.Ico (1 : ℝ) 2 :=
    ⟨by linarith [Int.floor_le x], by linarith [Int.lt_floor_add_one x]⟩
  have hrel : ratDiffSetoid.r y x := ⟨(-(⌊x⌋ : ℚ) + 1 : ℚ), by
    push_cast
    change x - (⌊x⌋ : ℝ) + 1 - x = -(⌊x⌋ : ℝ) + 1
    ring⟩
  exact ⟨y, hy_mem, Quotient.sound hrel⟩

private noncomputable def vitaliRep (c : Quotient ratDiffSetoid) : ℝ :=
  (exists_mem_Ico_one_two_quotientMk c).choose

private lemma vitaliRep_mem (c : Quotient ratDiffSetoid) :
    vitaliRep c ∈ Set.Ico (1 : ℝ) 2 :=
  (exists_mem_Ico_one_two_quotientMk c).choose_spec.1

private lemma quotientMk_vitaliRep (c : Quotient ratDiffSetoid) :
    Quotient.mk ratDiffSetoid (vitaliRep c) = c :=
  (exists_mem_Ico_one_two_quotientMk c).choose_spec.2

private abbrev RatOpenUnit : Type :=
  {q : ℚ // (-1 : ℝ) < (q : ℝ) ∧ (q : ℝ) < 1}

private instance instInfiniteRatOpenUnit : Infinite RatOpenUnit := by
  refine Infinite.of_injective
    (fun n : ℕ ↦ (⟨((n + 2 : ℕ) : ℚ)⁻¹, ?_, ?_⟩ : RatOpenUnit)) fun m n hmn ↦ ?_
  · push_cast
    have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    linarith
  · push_cast
    have hlt : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact inv_lt_one_of_one_lt₀ hlt
  · have hval : (((m + 2 : ℕ) : ℚ)⁻¹ : ℚ) = (((n + 2 : ℕ) : ℚ)⁻¹ : ℚ) :=
      congrArg Subtype.val hmn
    have hcast : ((m + 2 : ℕ) : ℚ) = ((n + 2 : ℕ) : ℚ) := inv_injective hval
    exact Nat.add_right_cancel (Nat.cast_injective hcast)

/-- Existence of a subset of `Set.Ioi (0 : ℝ)` that is not $\mu$-measurable, constructed as a
Vitali selector on `[1, 2) ⊂ (0, ∞)`. -/
theorem exists_not_isMultMeasurable : ∃ V : Set (Set.Ioi (0 : ℝ)), ¬ IsMultMeasurable V := by
  let W : Set ℝ := Set.range vitaliRep
  have hW_sub_Ico : W ⊆ Set.Ico (1 : ℝ) 2 := by
    rintro _ ⟨c, rfl⟩
    exact vitaliRep_mem c
  have hW_sub_Ioi : W ⊆ Set.Ioi (0 : ℝ) :=
    hW_sub_Ico.trans fun x hx ↦ zero_lt_one.trans_le hx.1
  let V : Set (Set.Ioi (0 : ℝ)) := {x : Set.Ioi (0 : ℝ) | (x : ℝ) ∈ W}
  have himgV : (Subtype.val '' V : Set ℝ) = W := by
    ext x
    refine ⟨?_, fun hx ↦ ⟨⟨x, hW_sub_Ioi hx⟩, hx, rfl⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact hy
  refine ⟨V, fun hV ↦ ?_⟩
  have hW_nullMeas : NullMeasurableSet W volume :=
    himgV ▸ (isMultMeasurable_iff_nullMeasurableSet V).mp hV
  let S : RatOpenUnit → Set ℝ := fun q ↦ ((q.1 : ℝ) + ·) '' W
  have hS_pre : ∀ q : RatOpenUnit, S q = (-(q.1 : ℝ) + ·) ⁻¹' W :=
    fun q ↦ Set.image_add_left
  have hS_nullMeas : ∀ q : RatOpenUnit, NullMeasurableSet (S q) volume := fun q ↦ by
    rw [hS_pre q]
    exact hW_nullMeas.preimage
      (measurePreserving_add_left volume (-(q.1 : ℝ))).quasiMeasurePreserving
  have hS_vol : ∀ q : RatOpenUnit, volume (S q) = volume W := fun q ↦ by
    rw [hS_pre q, measure_preimage_add volume (-(q.1 : ℝ)) W]
  have hS_disj : Pairwise (Disjoint on S) := by
    intro q₁ q₂ hne
    rw [Function.onFun, Set.disjoint_left]
    rintro z ⟨_, ⟨c₁, rfl⟩, rfl⟩ ⟨_, ⟨c₂, rfl⟩, hz⟩
    have hdiff : vitaliRep c₁ - vitaliRep c₂ = ((q₂.1 - q₁.1 : ℚ) : ℝ) := by
      push_cast
      linarith
    have hc_eq : c₁ = c₂ := by
      rw [← quotientMk_vitaliRep c₁, ← quotientMk_vitaliRep c₂]
      exact Quotient.sound ⟨q₂.1 - q₁.1, hdiff⟩
    subst hc_eq
    have hq_real : (q₁.1 : ℝ) = (q₂.1 : ℝ) := by linarith
    exact hne (Subtype.ext (Rat.cast_injective hq_real))
  have hIco_sub : Set.Ico (1 : ℝ) 2 ⊆ ⋃ q : RatOpenUnit, S q := by
    intro x hx
    let c : Quotient ratDiffSetoid := Quotient.mk ratDiffSetoid x
    have hmk : Quotient.mk ratDiffSetoid x = Quotient.mk ratDiffSetoid (vitaliRep c) :=
      (quotientMk_vitaliRep c).symm
    obtain ⟨q, hq⟩ := Quotient.exact hmk
    have hy : vitaliRep c ∈ Set.Ico (1 : ℝ) 2 := vitaliRep_mem c
    have hq_bounds : (-1 : ℝ) < (q : ℝ) ∧ (q : ℝ) < 1 :=
      ⟨by linarith [hx.1, hy.2, hq], by linarith [hx.2, hy.1, hq]⟩
    refine Set.mem_iUnion.mpr ⟨⟨q, hq_bounds⟩, vitaliRep c, ⟨c, rfl⟩, ?_⟩
    linarith
  have hiUnion_sub : (⋃ q : RatOpenUnit, S q) ⊆ Set.Ioo (0 : ℝ) 3 := by
    rintro z hz
    obtain ⟨q, _, ⟨c, rfl⟩, rfl⟩ := Set.mem_iUnion.mp hz
    have hy := vitaliRep_mem c
    exact ⟨by linarith [q.2.1, hy.1], by linarith [q.2.2, hy.2]⟩
  have hvol_union : volume (⋃ q : RatOpenUnit, S q) = ∑' _ : RatOpenUnit, volume W := by
    rw [measure_iUnion₀ (hS_disj.mono fun _ _ h ↦ h.aedisjoint) hS_nullMeas]
    exact tsum_congr hS_vol
  have hW_ne_zero : volume W ≠ 0 := by
    intro hzero
    have h1 : (1 : ℝ≥0∞) ≤ volume (⋃ q : RatOpenUnit, S q) := by
      have hIco_vol : volume (Set.Ico (1 : ℝ) 2) = 1 := by
        rw [Real.volume_Ico]
        norm_num
      exact hIco_vol ▸ measure_mono hIco_sub
    rw [hvol_union, hzero, tsum_zero] at h1
    exact absurd h1 (by norm_num)
  have htop : volume (⋃ q : RatOpenUnit, S q) = ⊤ := by
    rw [hvol_union, ENNReal.tsum_const, ENat.card_eq_top_of_infinite]
    simpa using ENNReal.top_mul hW_ne_zero
  have hle3 : volume (⋃ q : RatOpenUnit, S q) ≤ 3 := by
    calc
      volume (⋃ q : RatOpenUnit, S q) ≤ volume (Set.Ioo (0 : ℝ) 3) := measure_mono hiUnion_sub
      _ = 3 := by
        rw [Real.volume_Ioo]
        norm_num
  rw [htop] at hle3
  exact absurd hle3 (by norm_num)

end ConcreteEvaluationsAndVitali

end Papers.arxiv_2106_02784
