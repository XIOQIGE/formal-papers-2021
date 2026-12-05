module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Veronika Auer-Volkmann, Lisa Beck, Bernd
   Schmidt, "Eigendamage: an Eigendeformation model for the variational approximation of
   cohesive fracture -- a one-dimensional case study", arXiv:2106.06470 (arXiv:2106.06470v2),
   https://arxiv.org/abs/2106.06470, DOI: https://doi.org/10.1007/s10231-022-01196-9. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_06470.Compactness
public import Papers.arxiv_2106_06470.LocalityKInfty

import PaperLib.Analysis.BoundedVariation.Helly.Selection
import PaperLib.Analysis.Variational.WeakStarCompactness
import PaperLib.Topology.UniformSpace.ExtendedRealCompression
import TauCeti.Topology.Algebra.Module.WeakSpace
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Compactness for Unrestricted Displacements (`K = ∞`) (`arXiv:2106.06470v2`)

Sequential compactness for unrestricted displacements (`K = ∞`) under `approxEnergyKInfty ≤ C₀`,
asymptotic jump-count energy lower bound away from partition spikes, and sequential compactness
for minimal approximate energies `minApproxEnergyKInfty ≤ C₀`.
Verified under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2106.06470».approxEnergyKInfty_ge_of_spike_limits`.
- `Papers.«arxiv-2106.06470».exists_subseq_compactness_kInfty_full`.
- `Papers.«arxiv-2106.06470».exists_subseq_compactness_kInfty`.
- `Papers.«arxiv-2106.06470».exists_subseq_compactness_minApproxEnergyKInfty`.

## Source correspondence

- `arXiv:2106.06470v2`: Section `sec: compactness1d`, Theorem `com-K-infty` (lines 708–732) and
  Remark `rmk:en-lb` (lines 736–745); Section `sec: minimal energies 1d` (lines 1557–1573).

## Formalization notes

None.
-/

public section

open ContinuousLinearMap Filter Function MeasureTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2106_06470

private lemma approxEnergyOnKInftyENNReal_eq {a b c₀ ε : ℝ} (u : L0ERealIoo a b)
    (γ : SignedMeasure (Ioo a b)) (A : Set ℝ) :
    approxEnergyOnKInftyENNReal a b c₀ ε u γ A =
      @dite ℝ≥0∞ (IsApproxAdmissibleKInfty a b u γ) (Classical.propDecidable _)
        (fun h ↦
          (∫⁻ x in A ∩ Ioo a b, ENNReal.ofReal
            ((bvACDeriv a b h.choose x - measureACDensity a b γ x) ^ 2)) +
            ENNReal.ofReal ε⁻¹ * ∫⁻ x in A ∩ Ioo a b,
              ENNReal.ofReal (cohesiveF c₀ (ε * nonlocalAvg a b ε (measureACDensity a b γ) x)))
        (fun _ ↦ ⊤) := rfl

private lemma approxEnergyKInfty_ge_two_mul_card_add_on {a b c₀ ε : ℝ}
    (hab : a < b) (hc₀ : 0 ≤ c₀) (hε : 0 < ε)
    (u : L0ERealIoo a b) (γ : SignedMeasure (Ioo a b))
    {A : Set ℝ} {S : Finset ℝ}
    (hdisj : (S : Set ℝ).PairwiseDisjoint fun y ↦ Ioo (y - 2 * ε) (y + 2 * ε))
    (hsep : ∀ y ∈ S, a + 3 * ε ≤ y ∧ y + 3 * ε ≤ b ∧ Disjoint (Ioo (y - 2 * ε) (y + 2 * ε)) A)
    (hlarge : IsApproxAdmissibleKInfty a b u γ →
      ∀ y ∈ S, 2 ≤ ∫ t in Ioo (y - ε) (y + ε), |measureACDensity a b γ t|) :
    ((2 * c₀ * (S.card : ℝ) : ℝ) : EReal) +
      (approxEnergyOnKInftyENNReal a b c₀ ε u γ A).toEReal ≤
        approxEnergyKInfty a b c₀ ε u γ := by
  by_cases hadm : IsApproxAdmissibleKInfty a b u γ
  · let g := measureACDensity a b γ
    have hg : IntegrableOn g (Ioo a b) volume := integrableOn_measureACDensity a b γ
    let elFun : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((bvACDeriv a b hadm.choose x - g x) ^ 2)
    let cohReal : ℝ → ℝ := fun x ↦ cohesiveF c₀ (ε * nonlocalAvg a b ε g x)
    let cohFun : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (cohReal x)
    let B : Set ℝ := ⋃ y ∈ S, Ioo (y - 2 * ε) (y + 2 * ε)
    have hB_meas : MeasurableSet B := S.measurableSet_biUnion fun _ _ ↦ measurableSet_Ioo
    have hB_sub : B ⊆ Ioo a b := iUnion₂_subset fun y hy ↦
      Ioo_subset_Ioo (by linarith [(hsep y hy).1]) (by linarith [(hsep y hy).2.1])
    have hAB_disj : Disjoint (A ∩ Ioo a b) B := Set.disjoint_left.mpr fun x hxA hxB ↦ by
      obtain ⟨y, hyS, hxy⟩ := mem_iUnion₂.mp hxB
      exact Set.disjoint_left.mp (hsep y hyS).2.2 hxy hxA.1
    have hel_le : ∫⁻ x in A ∩ Ioo a b, elFun x ≤ ∫⁻ x in Ioo a b, elFun x :=
      lintegral_mono_set inter_subset_right
    have hcoh_union : (∫⁻ x in A ∩ Ioo a b, cohFun x) + ∫⁻ x in B, cohFun x ≤
        ∫⁻ x in Ioo a b, cohFun x :=
      (lintegral_union hB_meas hAB_disj).symm.trans_le
        (lintegral_mono_set (union_subset inter_subset_right hB_sub))
    have hB_sum : ENNReal.ofReal (2 * c₀ * (S.card : ℝ)) ≤
        ENNReal.ofReal ε⁻¹ * ∫⁻ x in B, cohFun x := by
      rw [lintegral_biUnion_finset hdisj fun _ _ ↦ measurableSet_Ioo, Finset.mul_sum,
        show ENNReal.ofReal (2 * c₀ * (S.card : ℝ)) = ∑ _ ∈ S, ENNReal.ofReal (2 * c₀) by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_comm (2 * c₀)]]
      refine Finset.sum_le_sum fun y hy ↦ ?_
      have hsub_y : Ioo (y - 2 * ε) (y + 2 * ε) ⊆ Icc a b :=
        (Ioo_subset_Ioo (by linarith [(hsep y hy).1]) (by linarith [(hsep y hy).2.1])).trans
          Ioo_subset_Icc_self
      have hint_y : IntegrableOn cohReal (Ioo (y - 2 * ε) (y + 2 * ε)) volume :=
        integrableOn_cohesiveF_nonlocalAvg hab hε hg hsub_y
      have hnn_y : 0 ≤ᵐ[volume.restrict (Ioo (y - 2 * ε) (y + 2 * ε))] cohReal :=
        Filter.Eventually.of_forall fun x ↦
          cohesiveF_nonneg hc₀ (mul_nonneg hε.le (nonlocalAvg_nonneg _ _ _ _ _))
      rw [← ofReal_integral_eq_lintegral_ofReal hint_y hnn_y,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hε.le)]
      exact ENNReal.ofReal_le_ofReal (two_mul_le_nonlocal_on_Ioo_of_large_avg hc₀ hε hg
        (hsep y hy).1 (hsep y hy).2.1 (hlarge hadm y hy))
    have henn : ENNReal.ofReal (2 * c₀ * (S.card : ℝ)) +
        approxEnergyOnKInftyENNReal a b c₀ ε u γ A ≤
        approxEnergyOnKInftyENNReal a b c₀ ε u γ (Ioo a b) := by
      rw [approxEnergyOnKInftyENNReal_eq u γ A, dite_eq_left hadm,
        approxEnergyOnKInftyENNReal_eq u γ (Ioo a b), dite_eq_left hadm, inter_self]
      calc ENNReal.ofReal (2 * c₀ * (S.card : ℝ)) +
            ((∫⁻ x in A ∩ Ioo a b, elFun x) +
              ENNReal.ofReal ε⁻¹ * ∫⁻ x in A ∩ Ioo a b, cohFun x)
        _ = (∫⁻ x in A ∩ Ioo a b, elFun x) +
            ((ENNReal.ofReal ε⁻¹ * ∫⁻ x in A ∩ Ioo a b, cohFun x) +
              ENNReal.ofReal (2 * c₀ * (S.card : ℝ))) := by
          rw [add_comm (ENNReal.ofReal (2 * c₀ * (S.card : ℝ))), add_assoc]
        _ ≤ (∫⁻ x in Ioo a b, elFun x) +
            ((ENNReal.ofReal ε⁻¹ * ∫⁻ x in A ∩ Ioo a b, cohFun x) +
              ENNReal.ofReal ε⁻¹ * ∫⁻ x in B, cohFun x) :=
          add_le_add hel_le (add_le_add le_rfl hB_sum)
        _ = (∫⁻ x in Ioo a b, elFun x) +
            ENNReal.ofReal ε⁻¹ *
              ((∫⁻ x in A ∩ Ioo a b, cohFun x) + ∫⁻ x in B, cohFun x) := by
          rw [mul_add]
        _ ≤ (∫⁻ x in Ioo a b, elFun x) +
            ENNReal.ofReal ε⁻¹ * ∫⁻ x in Ioo a b, cohFun x :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hcoh_union zero_le)
    have hnn_card : 0 ≤ 2 * c₀ * (S.card : ℝ) := by positivity
    have hcoe_card : (ENNReal.ofReal (2 * c₀ * (S.card : ℝ))).toEReal =
        ((2 * c₀ * (S.card : ℝ) : ℝ) : EReal) := by
      change ((ENNReal.ofReal (2 * c₀ * (S.card : ℝ))).toReal : EReal) = _
      rw [ENNReal.toReal_ofReal hnn_card]
    rw [approxEnergyKInfty_def, ← hcoe_card]
    change (ENNReal.ofReal (2 * c₀ * (S.card : ℝ)) : EReal) +
      (approxEnergyOnKInftyENNReal a b c₀ ε u γ A : EReal) ≤
      (approxEnergyOnKInftyENNReal a b c₀ ε u γ (Ioo a b) : EReal)
    rw [← EReal.coe_ennreal_add, EReal.coe_ennreal_le_coe_ennreal_iff]
    exact henn
  · rw [approxEnergyKInfty_def, approxEnergyOnKInftyENNReal_eq u γ (Ioo a b), dite_eq_right hadm]
    exact (le_top : _ ≤ (⊤ : EReal)).trans_eq (EReal.coe_ennreal_top).symm

/-- Asymptotic jump-count energy lower bound away from partition spikes: if each interior point
`x` of `P : IntervalPartition a b` is approached by spike centers `ySeq x k → x` carrying integral
at least `2` of `|measureACDensity a b (γSeq k)|` on `(ySeq x k - ε k, ySeq x k + ε k)` along
`0 < ε k → 0`, then for every open `A` with `closure A ⊆ (a, b) \ P.interiorPts`, eventually
`2 c₀ (P.m - 1) + E_{ε k}(uSeq k, γSeq k, A) ≤ E_{ε k}(uSeq k, γSeq k)`. -/
theorem approxEnergyKInfty_ge_of_spike_limits {a b c₀ : ℝ}
    (hab : a < b) (hc₀ : 0 ≤ c₀) {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k)
    (hε_lim : Tendsto ε atTop (𝓝 0))
    (uSeq : ℕ → L0ERealIoo a b) (γSeq : ℕ → SignedMeasure (Ioo a b))
    (P : IntervalPartition a b) (ySeq : P.interiorPts → ℕ → ℝ)
    (hy_lim : ∀ x : P.interiorPts, Tendsto (ySeq x) atTop (𝓝 x.1))
    (hy_large : ∀ k, IsApproxAdmissibleKInfty a b (uSeq k) (γSeq k) →
      ∀ x : P.interiorPts,
        2 ≤ ∫ t in Ioo (ySeq x k - ε k) (ySeq x k + ε k), |measureACDensity a b (γSeq k) t|)
    {A : Set ℝ} (hA_sub : closure A ⊆ Ioo a b \ P.interiorPts) :
    ∀ᶠ k in atTop,
      ((2 * c₀ * ((P.m : ℝ) - 1) : ℝ) : EReal) +
        (approxEnergyOnKInftyENNReal a b c₀ (ε k) (uSeq k) (γSeq k) A).toEReal ≤
        approxEnergyKInfty a b c₀ (ε k) (uSeq k) (γSeq k) := by
  classical
  let T : Finset ℝ := P.finite_interiorPts.toFinset
  have hT_mem (x : ℝ) : x ∈ T ↔ x ∈ P.interiorPts := Set.Finite.mem_toFinset _
  have hT_card : (T.card : ℝ) = (P.m : ℝ) - 1 := by
    have h1 : T.card = P.m - 1 := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, P.ncard_interiorPts_eq hab]
    rw [h1, Nat.cast_sub (P.one_le_m hab), Nat.cast_one]
  have hopen_compl : IsOpen (Ioo a b \ closure A) := isOpen_Ioo.sdiff isClosed_closure
  have hx_in_compl (x : P.interiorPts) : x.1 ∈ Ioo a b \ closure A :=
    ⟨x.2.1, fun hm ↦ (hA_sub hm).2 x.2⟩
  let rad : P.interiorPts → ℝ := fun x ↦
    (Metric.isOpen_iff.mp hopen_compl x.1 (hx_in_compl x)).choose / 4
  have hrad_pos (x : P.interiorPts) : 0 < rad x :=
    div_pos (Metric.isOpen_iff.mp hopen_compl x.1 (hx_in_compl x)).choose_spec.1 (by norm_num)
  have hrad_ball (x : P.interiorPts) :
      Metric.ball x.1 (4 * rad x) ⊆ Ioo a b \ closure A := by
    dsimp [rad]; rw [mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)]
    exact (Metric.isOpen_iff.mp hopen_compl x.1 (hx_in_compl x)).choose_spec.2
  let R_set : Finset ℝ := insert 1
    ((T.attach.image fun x ↦ rad ⟨x.1, (hT_mem x.1).mp x.2⟩) ∪
      (((T ×ˢ T).filter fun p ↦ p.1 ≠ p.2).image fun p ↦ |p.1 - p.2| / 6))
  let η : ℝ := R_set.min' (Finset.insert_nonempty 1 _)
  have hη_pos : 0 < η := by
    have hm := R_set.min'_mem (Finset.insert_nonempty 1 _)
    simp only [R_set, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists, Finset.mem_filter, Finset.mem_product] at hm
    dsimp only [η]
    rcases hm with hm | ⟨x, hx, heq⟩ | ⟨p, hp, heq⟩
    · rw [hm]; exact zero_lt_one
    · rw [← heq]; exact hrad_pos ⟨x, (hT_mem x).mp hx⟩
    · rw [← heq]; exact div_pos (abs_pos.mpr (sub_ne_zero.mpr hp.2)) (by norm_num)
  have hη_le_rad (x : P.interiorPts) : η ≤ rad x := by
    refine R_set.min'_le _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ ?_))
    exact Finset.mem_image.mpr ⟨⟨x.1, (hT_mem x.1).mpr x.2⟩, Finset.mem_attach _ _, rfl⟩
  have hη_sep {x₁ x₂ : P.interiorPts} (hne : x₁ ≠ x₂) : 6 * η ≤ |x₁.1 - x₂.1| := by
    have hle : η ≤ |x₁.1 - x₂.1| / 6 := R_set.min'_le _ <|
      Finset.mem_insert_of_mem <| Finset.mem_union_right _ <| Finset.mem_image.mpr
        ⟨(x₁.1, x₂.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨(hT_mem x₁.1).mpr x₁.2, (hT_mem x₂.1).mpr x₂.2⟩,
          fun h ↦ hne (Subtype.ext h)⟩, rfl⟩
    linarith
  have hev_ε : ∀ᶠ k in atTop, ε k < η / 2 :=
    hε_lim.eventually (gt_mem_nhds (half_pos hη_pos))
  have hev_y : ∀ᶠ k in atTop, ∀ x ∈ T.attach,
      |ySeq ⟨x.1, (hT_mem x.1).mp x.2⟩ k - x.1| < η / 2 := by
    rw [eventually_all_finset]
    intro x _
    exact (Metric.tendsto_nhds.mp
      (hy_lim ⟨x.1, (hT_mem x.1).mp x.2⟩) (η / 2) (half_pos hη_pos)).mono
      fun k hk ↦ by simpa [Real.dist_eq] using hk
  filter_upwards [hev_ε, hev_y] with k hk_ε hk_y
  let f_k : {x // x ∈ T} → ℝ := fun x ↦ ySeq ⟨x.1, (hT_mem x.1).mp x.2⟩ k
  have hf_sep {x₁ x₂ : {x // x ∈ T}} (hne : x₁ ≠ x₂) : 5 * η < |f_k x₁ - f_k x₂| := by
    have h6 := hη_sep (x₁ := ⟨x₁.1, (hT_mem x₁.1).mp x₁.2⟩)
      (x₂ := ⟨x₂.1, (hT_mem x₂.1).mp x₂.2⟩) fun h ↦ hne (Subtype.ext (congrArg (·.1) h))
    have d1 := hk_y x₁ (Finset.mem_attach _ x₁)
    have d2 := hk_y x₂ (Finset.mem_attach _ x₂)
    have htri : |x₁.1 - x₂.1| ≤ |x₁.1 - f_k x₁| + (|f_k x₁ - f_k x₂| + |f_k x₂ - x₂.1|) :=
      (abs_sub_le x₁.1 (f_k x₁) x₂.1).trans
        (add_le_add le_rfl (abs_sub_le (f_k x₁) (f_k x₂) x₂.1))
    rw [abs_sub_comm x₁.1 (f_k x₁)] at htri
    linarith
  have hf_inj : Injective f_k := fun x₁ x₂ heq ↦ by_contra fun hne ↦ by
    have h := hf_sep hne; rw [heq, sub_self, abs_zero] at h; linarith
  let S_k : Finset ℝ := T.attach.image f_k
  have hSk_card : (S_k.card : ℝ) = (P.m : ℝ) - 1 := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_attach, hT_card]
  rw [← hSk_card]
  refine approxEnergyKInfty_ge_two_mul_card_add_on hab hc₀ (hε_pos k) (uSeq k) (γSeq k) ?_ ?_ ?_
  · intro y₁ hy₁ y₂ hy₂ hne
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy₁)
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy₂)
    have hdist : 4 * ε k < |f_k x₁ - f_k x₂| :=
      (by linarith : 4 * ε k < 5 * η).trans (hf_sep fun h ↦ hne (congrArg f_k h))
    rw [Function.onFun, Set.disjoint_left]
    intro t ht₁ ht₂
    have habs : |f_k x₁ - f_k x₂| ≤ 4 * ε k := abs_le.mpr
      ⟨by linarith [ht₁.2, ht₂.1], by linarith [ht₁.1, ht₂.2]⟩
    exact hdist.not_ge habs
  · intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    let xp : P.interiorPts := ⟨x.1, (hT_mem x.1).mp x.2⟩
    have hsub_ball : Icc (f_k x - 3 * ε k) (f_k x + 3 * ε k) ⊆ Ioo a b \ closure A :=
      fun z hz ↦ by
      refine hrad_ball xp ?_
      rw [Metric.mem_ball, Real.dist_eq]
      have hd := hk_y x (Finset.mem_attach _ x)
      have hz_f : |z - f_k x| ≤ 3 * ε k :=
        abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
      exact ((abs_sub_le z (f_k x) xp.1).trans (add_le_add hz_f hd.le)).trans_lt
        (by linarith [hη_le_rad xp])
    have hl := (hsub_ball ⟨le_rfl, by linarith [hε_pos k]⟩).1.1
    have hr := (hsub_ball ⟨by linarith [hε_pos k], le_rfl⟩).1.2
    refine ⟨by linarith, by linarith, Set.disjoint_left.mpr fun z hz hzA ↦ ?_⟩
    exact (hsub_ball ⟨by linarith [hz.1, hε_pos k], by linarith [hz.2, hε_pos k]⟩).2
      (subset_closure hzA)
  · intro hadm y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact hy_large k hadm ⟨x.1, (hT_mem x.1).mp x.2⟩

private noncomputable def restrictLp2CLM {a b c d : ℝ} (hsub : Ioo c d ⊆ Ioo a b) :
    Lp ℝ 2 (volume.restrict (Ioo a b)) →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo c d)) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        ((Lp.memLp f).mono_measure (Measure.restrict_mono hsub le_rfl)).toLp f
      map_add' := fun f g ↦ Lp.ext_iff.mpr <|
        (((Lp.memLp (f + g)).mono_measure (Measure.restrict_mono hsub le_rfl)).coeFn_toLp.trans
          (ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_add f g))).trans
          ((Lp.coeFn_add _ _).trans <|
            (((Lp.memLp f).mono_measure (Measure.restrict_mono hsub le_rfl)).coeFn_toLp.add
              ((Lp.memLp g).mono_measure (Measure.restrict_mono hsub le_rfl)).coeFn_toLp)).symm
      map_smul' := fun r f ↦ Lp.ext_iff.mpr <|
        (((Lp.memLp (r • f)).mono_measure (Measure.restrict_mono hsub le_rfl)).coeFn_toLp.trans
          (ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_smul r f))).trans
          ((Lp.coeFn_smul r _).trans <|
            ((Lp.memLp f).mono_measure
              (Measure.restrict_mono hsub le_rfl)).coeFn_toLp.const_smul r).symm }
    1 fun f ↦ by
      change ‖((Lp.memLp f).mono_measure (Measure.restrict_mono hsub le_rfl)).toLp f‖ ≤ 1 * ‖f‖
      rw [one_mul, Lp.norm_toLp _ ((Lp.memLp f).mono_measure (Measure.restrict_mono hsub le_rfl)),
        Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f)
        (eLpNorm_mono_measure _ (Measure.restrict_mono hsub le_rfl))

private lemma restrictLp2CLM_coeFn {a b c d : ℝ} (hsub : Ioo c d ⊆ Ioo a b)
    (f : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    (restrictLp2CLM hsub f : ℝ → ℝ) =ᵐ[volume.restrict (Ioo c d)] f :=
  ((Lp.memLp f).mono_measure (Measure.restrict_mono hsub le_rfl)).coeFn_toLp

private lemma exists_diagonal_subseq {P : ℕ → (ℕ → ℕ) → Prop}
    (h_unshift : ∀ l (ψ : ℕ → ℕ) (d : ℕ), P l (fun k ↦ ψ (k + d)) → P l ψ)
    (h_hered : ∀ l (ψ σ : ℕ → ℕ), StrictMono σ → P l ψ → P l (ψ ∘ σ))
    (h_step : ∀ l (ψ : ℕ → ℕ), StrictMono ψ → ∃ σ : ℕ → ℕ, StrictMono σ ∧ P l (ψ ∘ σ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ l, P l φ := by
  let next (l : ℕ) (p : {ψ : ℕ → ℕ // StrictMono ψ}) : {ψ : ℕ → ℕ // StrictMono ψ} :=
    ⟨p.1 ∘ (h_step l p.1 p.2).choose, p.2.comp (h_step l p.1 p.2).choose_spec.1⟩
  let chain : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec (next 0 ⟨id, strictMono_id⟩) fun m prev ↦ next (m + 1) prev
  have hP_chain : ∀ l, P l (chain l).1 := fun l ↦ by
    cases l with
    | zero => exact (h_step 0 id strictMono_id).choose_spec.2
    | succ m => exact (h_step (m + 1) (chain m).1 (chain m).2).choose_spec.2
  let tailFrom (l : ℕ) : ℕ → {σ : ℕ → ℕ // StrictMono σ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun d prev ↦
      ⟨prev.1 ∘ (h_step (l + d + 1) (chain (l + d)).1 (chain (l + d)).2).choose,
        prev.2.comp (h_step (l + d + 1) (chain (l + d)).1 (chain (l + d)).2).choose_spec.1⟩
  have hchain_add : ∀ l d, (chain (l + d)).1 = (chain l).1 ∘ (tailFrom l d).1 := by
    intro l d; induction d with
    | zero => rfl
    | succ d ih =>
      change (chain (l + d)).1 ∘ _ = (chain l).1 ∘ ((tailFrom l d).1 ∘ _)
      exact congrArg (· ∘ _) ih
  let φ : ℕ → ℕ := fun k ↦ (chain k).1 k
  have hφ_sm : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦ by
    have hσ : StrictMono (h_step (k + 1) (chain k).1 (chain k).2).choose :=
      (h_step (k + 1) (chain k).1 (chain k).2).choose_spec.1
    exact (chain k).2 (lt_of_lt_of_le (Nat.lt_succ_self k) (hσ.id_le (k + 1)))
  refine ⟨φ, hφ_sm, fun l ↦ ?_⟩
  let τ : ℕ → ℕ := fun d ↦ (tailFrom l d).1 (l + d)
  have hτ_sm : StrictMono τ := strictMono_nat_of_lt_succ fun d ↦ by
    have hσ : StrictMono (h_step (l + d + 1) (chain (l + d)).1 (chain (l + d)).2).choose :=
      (h_step (l + d + 1) (chain (l + d)).1 (chain (l + d)).2).choose_spec.1
    exact (tailFrom l d).2 (lt_of_lt_of_le (Nat.lt_succ_self (l + d)) (hσ.id_le (l + d + 1)))
  have hφ_shift : (fun d ↦ φ (d + l)) = (chain l).1 ∘ τ := by
    ext d; dsimp only [φ, τ]; rw [Nat.add_comm d l, hchain_add l d]; rfl
  exact h_unshift l φ l (hφ_shift ▸ h_hered l (chain l).1 τ hτ_sm (hP_chain l))

private lemma boundedVariationOn_indicator_Ioo {p q B : ℝ} {V : ℝ≥0∞} {f : ℝ → ℝ}
    (_hB_nn : 0 ≤ B) (hf_le : ∀ x ∈ Ioo p q, |f x| ≤ B)
    (hf_var : eVariationOn f (Ioo p q) ≤ V) (hV_lt : V < ⊤) :
    BoundedVariationOn ((Ioo p q).indicator f) univ := by
  classical
  let g : ℝ → ℝ := (Ioo p q).indicator f
  have htop : V + 2 * ENNReal.ofReal B < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨hV_lt, ENNReal.mul_lt_top (by simp) ENNReal.ofReal_lt_top⟩
  change BoundedVariationOn g univ
  rw [BoundedVariationOn, eVariationOn]
  refine ne_of_lt (lt_of_le_of_lt (iSup_le ?_) htop)
  rintro ⟨r, t, ht_mono, _⟩
  let S : Finset ℕ := (Finset.range (r + 1)).filter fun j ↦ t j ∈ Ioo p q
  by_cases hne : S.Nonempty
  · let j₁ := S.min' hne
    let j₂ := S.max' hne
    have hj₁_mem : t j₁ ∈ Ioo p q := (Finset.mem_filter.mp (S.min'_mem hne)).2
    have hj₂_mem : t j₂ ∈ Ioo p q := (Finset.mem_filter.mp (S.max'_mem hne)).2
    have hj₁₂ : j₁ ≤ j₂ := S.min'_le j₂ (S.max'_mem hne)
    have hmem_iff {j : ℕ} (hj : j ≤ r) : t j ∈ Ioo p q ↔ j₁ ≤ j ∧ j ≤ j₂ :=
      ⟨fun hm ↦
        ⟨S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hm⟩),
          S.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), hm⟩)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨hj₁_mem.1.trans_le (ht_mono h1), (ht_mono h2).trans_lt hj₂_mem.2⟩⟩
    let t' : ℕ → ℝ := fun j ↦ t (max j₁ (min j₂ j))
    have ht'_mono : Monotone t' :=
      fun _ _ hxy ↦ ht_mono (max_le_max_left j₁ (min_le_min_left j₂ hxy))
    have ht'_mem : ∀ j, t' j ∈ Ioo p q := fun j ↦
      ⟨hj₁_mem.1.trans_le (ht_mono (le_max_left _ _)),
        (ht_mono (max_le hj₁₂ (min_le_left _ _))).trans_lt hj₂_mem.2⟩
    let E_bd : Finset ℕ := {j₁ - 1, j₂}
    have hterm : ∀ j ∈ Finset.range r,
        edist (g (t (j + 1))) (g (t j)) ≤
          edist (f (t' (j + 1))) (f (t' j)) +
            if j ∈ E_bd then ENNReal.ofReal B else 0 := fun j hj ↦ by
      have hj_lt : j < r := Finset.mem_range.mp hj
      by_cases htj : t j ∈ Ioo p q <;> by_cases htj1 : t (j + 1) ∈ Ioo p q
      · obtain ⟨h1, h2⟩ := (hmem_iff hj_lt.le).mp htj
        obtain ⟨h3, h4⟩ := (hmem_iff hj_lt).mp htj1
        have heq0 : t' j = t j := by dsimp [t']; rw [min_eq_right h2, max_eq_right h1]
        have heq1 : t' (j + 1) = t (j + 1) := by dsimp [t']; rw [min_eq_right h4, max_eq_right h3]
        dsimp only [g]; rw [indicator_of_mem htj1, indicator_of_mem htj, heq0, heq1]
        exact le_self_add
      · obtain ⟨h1, h2⟩ := (hmem_iff hj_lt.le).mp htj
        have hnot := mt (hmem_iff hj_lt).mpr htj1
        have hj_eq : j = j₂ := by omega
        have hjE : j ∈ E_bd := by simp [E_bd, hj_eq]
        dsimp only [g]
        rw [indicator_of_notMem htj1, indicator_of_mem htj, ite_eq_left hjE, edist_dist,
          Real.dist_eq, zero_sub, abs_neg]
        exact (ENNReal.ofReal_le_ofReal (hf_le _ htj)).trans le_add_self
      · obtain ⟨h3, h4⟩ := (hmem_iff hj_lt).mp htj1
        have hnot := mt (hmem_iff hj_lt.le).mpr htj
        have hj_eq : j = j₁ - 1 := by omega
        have hjE : j ∈ E_bd := by simp [E_bd, hj_eq]
        dsimp only [g]
        rw [indicator_of_mem htj1, indicator_of_notMem htj, ite_eq_left hjE, edist_dist,
          Real.dist_eq, sub_zero]
        exact (ENNReal.ofReal_le_ofReal (hf_le _ htj1)).trans le_add_self
      · dsimp only [g]; rw [indicator_of_notMem htj1, indicator_of_notMem htj, edist_self]
        exact zero_le
    have hE_sum : (∑ j ∈ Finset.range r, if j ∈ E_bd then ENNReal.ofReal B else 0) ≤
        2 * ENNReal.ofReal B := by
      rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      have hcard : ((Finset.range r).filter (· ∈ E_bd)).card ≤ 2 :=
        ((Finset.card_le_card fun x hx ↦ (Finset.mem_filter.mp hx).2).trans
          (Finset.card_insert_le _ _)).trans (by simp)
      gcongr; exact_mod_cast hcard
    exact ((Finset.sum_le_sum hterm).trans (by rw [Finset.sum_add_distrib])).trans
      (add_le_add ((eVariationOn.sum_le ht'_mono ht'_mem).trans hf_var) hE_sum)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hzero : ∀ j ∈ Finset.range r, edist (g (t (j + 1))) (g (t j)) = 0 := fun j hj ↦ by
      have hj_lt : j < r := Finset.mem_range.mp hj
      have hn0 : t j ∉ Ioo p q := fun hm ↦ Finset.notMem_empty j
        (hne ▸ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm⟩)
      have hn1 : t (j + 1) ∉ Ioo p q := fun hm ↦ Finset.notMem_empty (j + 1)
        (hne ▸ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hm⟩)
      dsimp only [g]; rw [indicator_of_notMem hn1, indicator_of_notMem hn0, edist_self]
    rw [Finset.sum_eq_zero hzero]; exact zero_le

private lemma eVariationOn_clamped_le_and_abs_le {a b c d m ε s B_mid M₁ : ℝ}
    {G' : Finset ℝ} {u du : ℝ → ℝ}
    (hac : a ≤ c) (hcd : c ≤ d) (hdb : d ≤ b) (hm : m ∈ Icc c d)
    (hcov : Icc c d ⊆ ⋃ y ∈ G', Icc (y - ε) (y + ε))
    (hu_inc : ∀ p ∈ Icc a b, ∀ q ∈ Icc a b, p ≤ q → |u q - u p| ≤ ∫ r in Ioo p q, |du r|)
    (hdu_int : IntegrableOn (fun r ↦ |du r|) (Ioo a b) volume)
    (hU_sub : (⋃ y ∈ G', Ioo (y - ε) (y + ε)) ⊆ Ioo a b)
    (hU_le : ∫ r in ⋃ y ∈ G', Ioo (y - ε) (y + ε), |du r| ≤ M₁)
    (hB_mid : |u m - s| ≤ B_mid) :
    (∫ r in Ioo c d, |du r| ≤ M₁) ∧
      (∀ x : ℝ, |u (projIcc c d hcd x) - s| ≤ B_mid + M₁) ∧
      eVariationOn (fun x ↦ u (projIcc c d hcd x) - s) univ ≤ ENNReal.ofReal M₁ := by
  let U := ⋃ y ∈ G', Ioo (y - ε) (y + ε)
  have hcd_ioo : Ioo c d ⊆ Ioo a b := Ioo_subset_Ioo hac hdb
  have hdiff_null : volume (Ioo c d \ U) = 0 := by
    let E_pts : Set ℝ := ⋃ y ∈ G', ({y - ε, y + ε} : Set ℝ)
    have hE_fin : E_pts.Finite := G'.finite_toSet.biUnion fun y _ ↦
      (finite_singleton (y - ε)).union (finite_singleton (y + ε))
    refine measure_mono_null (fun x ⟨hx_cd, hx_notU⟩ ↦ ?_) (hE_fin.countable.measure_zero volume)
    obtain ⟨y, hyG', hxy⟩ := mem_iUnion₂.mp (hcov (Ioo_subset_Icc_self hx_cd))
    refine mem_iUnion₂.mpr ⟨y, hyG', ?_⟩
    rcases eq_or_lt_of_le hxy.1 with heq | hlt
    · exact Or.inl heq.symm
    · rcases eq_or_lt_of_le hxy.2 with heq | hgt
      · exact Or.inr heq
      · exact (hx_notU (mem_iUnion₂.mpr ⟨y, hyG', hlt, hgt⟩)).elim
  have hcd_int_le : ∫ r in Ioo c d, |du r| ≤ M₁ := by
    have hae_set : (Ioo c d : Set ℝ) =ᵐ[volume] (Ioo c d ∩ U : Set ℝ) := by
      rw [eventuallyEqSet_iff]
      refine measure_mono_null (fun x hx ↦ ?_) hdiff_null
      rcases em (x ∈ Ioo c d) with hxcd | hxcd
      · exact ⟨hxcd, fun hxU ↦ hx ⟨fun _ ↦ ⟨hxcd, hxU⟩, fun _ ↦ hxcd⟩⟩
      · exact (hx ⟨fun h ↦ (hxcd h).elim, fun h ↦ (hxcd h.1).elim⟩).elim
    rw [setIntegral_congr_set hae_set]
    exact (setIntegral_mono_set (hdu_int.mono_set hU_sub)
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Filter.Eventually.of_forall inter_subset_right)).trans hU_le
  have hpt_inc {p q : ℝ} (hp : p ∈ Icc c d) (hq : q ∈ Icc c d) :
      |u q - u p| ≤ M₁ := by
    rcases le_total p q with hpq | hqp
    · exact (hu_inc p ⟨hac.trans hp.1, hp.2.trans hdb⟩ q ⟨hac.trans hq.1, hq.2.trans hdb⟩
        hpq).trans ((setIntegral_mono_set (hdu_int.mono_set hcd_ioo)
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Filter.Eventually.of_forall (Ioo_subset_Ioo hp.1 hq.2))).trans hcd_int_le)
    · rw [abs_sub_comm]
      exact (hu_inc q ⟨hac.trans hq.1, hq.2.trans hdb⟩ p ⟨hac.trans hp.1, hp.2.trans hdb⟩
        hqp).trans ((setIntegral_mono_set (hdu_int.mono_set hcd_ioo)
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          (Filter.Eventually.of_forall (Ioo_subset_Ioo hq.1 hp.2))).trans hcd_int_le)
  have habs_le (x : ℝ) : |u (projIcc c d hcd x) - s| ≤ B_mid + M₁ := by
    have htri := abs_sub_le (u (projIcc c d hcd x)) (u m) s
    linarith [hpt_inc hm (projIcc c d hcd x).2]
  refine ⟨hcd_int_le, habs_le, iSup_le ?_⟩
  rintro ⟨k, t, ht_mono, _⟩
  let p : ℕ → ℝ := fun j ↦ (projIcc c d hcd (t j)).1
  have hp_mem (j : ℕ) : p j ∈ Icc c d := (projIcc c d hcd (t j)).2
  have hp_mono : Monotone p :=
    fun _ _ hxy ↦ Subtype.coe_le_coe.mpr (monotone_projIcc hcd (ht_mono hxy))
  have hterm (j : ℕ) :
      edist (u (p (j + 1)) - s) (u (p j) - s) ≤
        ENNReal.ofReal (∫ r in Ioo (p j) (p (j + 1)), |du r|) := by
    rw [edist_dist, Real.dist_eq, sub_sub_sub_cancel_right]
    exact ENNReal.ofReal_le_ofReal (hu_inc (p j) ⟨hac.trans (hp_mem j).1, (hp_mem j).2.trans hdb⟩
      (p (j + 1)) ⟨hac.trans (hp_mem (j + 1)).1, (hp_mem (j + 1)).2.trans hdb⟩
      (hp_mono (Nat.le_succ j)))
  refine (Finset.sum_le_sum fun j _ ↦ hterm j).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ ↦
    setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _]
  refine ENNReal.ofReal_le_ofReal ?_
  have hdisj_p : ((Finset.range k : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun j ↦ Ioo (p j) (p (j + 1)) := fun i _ j _ hij ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro r hri hrj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · linarith [hri.2, hrj.1, hp_mono (Nat.succ_le_of_lt hlt)]
    · linarith [hrj.2, hri.1, hp_mono (Nat.succ_le_of_lt hgt)]
  rw [← integral_biUnion_finset (Finset.range k) (fun _ _ ↦ measurableSet_Ioo) hdisj_p
    fun j _ ↦ (hdu_int.mono_set hcd_ioo).mono_set
      (Ioo_subset_Ioo (hp_mem j).1 (hp_mem (j + 1)).2)]
  exact (setIntegral_mono_set (hdu_int.mono_set hcd_ioo)
    (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    (Filter.Eventually.of_forall (iUnion₂_subset fun j _ ↦
      Ioo_subset_Ioo (hp_mem j).1 (hp_mem (j + 1)).2))).trans hcd_int_le

private lemma approxEnergyKInfty_real_bound {a b c₀ ε C₀ : ℝ} (hab : a < b) (hc₀ : 0 < c₀)
    (hε : 0 < ε) {u : L0ERealIoo a b} {γ : SignedMeasure (Ioo a b)} {u₀ : L1Ioo a b}
    (hu : u = L1Ioo.toL0EReal u₀) (hw : MemW11Ioo a b u₀)
    (hγ : γ = lebesgueDensityMeasure a b (measureACDensity a b γ))
    (hl2 : MemLp (fun x ↦ bvACDeriv a b u₀ x - measureACDensity a b γ x) 2
      (volume.restrict (Ioo a b)))
    (hE : approxEnergyKInfty a b c₀ ε u γ ≤ (C₀ : EReal)) :
    (∫ x in Ioo a b, (bvACDeriv a b u₀ x - measureACDensity a b γ x) ^ 2) +
      ε⁻¹ * ∫ x in Ioo a b, cohesiveF c₀ (ε * nonlocalAvg a b ε (measureACDensity a b γ) x) ≤
      C₀ := by
  classical
  let g := measureACDensity a b γ
  have hsq_nn : 0 ≤ ∫ x in Ioo a b, (bvACDeriv a b u₀ x - g x) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hnl_nn : 0 ≤ ε⁻¹ * ∫ x in Ioo a b, cohesiveF c₀ (ε * nonlocalAvg a b ε g x) :=
    mul_nonneg (inv_nonneg.mpr hε.le) (integral_nonneg fun _ ↦
      cohesiveF_nonneg hc₀.le (mul_nonneg hε.le (nonlocalAvg_nonneg _ _ _ _ _)))
  have hadm : IsApproxAdmissibleKInfty a b u γ :=
    ⟨u₀, hu, hw, g, integrableOn_measureACDensity a b γ, hγ, hl2⟩
  have hu_eq : hadm.choose = u₀ :=
    L1Ioo.toL0EReal_injective (hu.symm.trans hadm.choose_spec.1).symm
  have hel_eq : (∫⁻ x in Ioo a b, ENNReal.ofReal ((bvACDeriv a b u₀ x - g x) ^ 2)) =
      ENNReal.ofReal (∫ x in Ioo a b, (bvACDeriv a b u₀ x - g x) ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal hl2.integrable_sq
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).symm
  have hcoh_eq : (∫⁻ x in Ioo a b, ENNReal.ofReal (cohesiveF c₀ (ε * nonlocalAvg a b ε g x))) =
      ENNReal.ofReal (∫ x in Ioo a b, cohesiveF c₀ (ε * nonlocalAvg a b ε g x)) :=
    (ofReal_integral_eq_lintegral_ofReal
      (integrableOn_cohesiveF_nonlocalAvg hab hε (integrableOn_measureACDensity a b γ)
        Ioo_subset_Icc_self)
      (Filter.Eventually.of_forall fun _ ↦
        cohesiveF_nonneg hc₀.le (mul_nonneg hε.le (nonlocalAvg_nonneg _ _ _ _ _)))).symm
  have h := hE
  rw [approxEnergyKInfty_def, approxEnergyOnKInftyENNReal_eq u γ (Ioo a b),
    dite_eq_left hadm, inter_self, hu_eq] at h
  rw [hel_eq, hcoh_eq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hε.le),
    ← ENNReal.ofReal_add hsq_nn hnl_nn,
    show (ENNReal.ofReal ((∫ x in Ioo a b, (bvACDeriv a b u₀ x - g x) ^ 2) +
      ε⁻¹ * ∫ x in Ioo a b, cohesiveF c₀ (ε * nonlocalAvg a b ε g x)) : EReal) =
      (((∫ x in Ioo a b, (bvACDeriv a b u₀ x - g x) ^ 2) +
        ε⁻¹ * ∫ x in Ioo a b, cohesiveF c₀ (ε * nonlocalAvg a b ε g x) : ℝ) : EReal) by
      change ((ENNReal.ofReal _).toReal : EReal) = _
      rw [ENNReal.toReal_ofReal (add_nonneg hsq_nn hnl_nn)],
    EReal.coe_le_coe_iff] at h
  exact h

private lemma deriv_U_norm_le {a b C₀ c₀ : ℝ} (hab : a < b)
    {u₀ : L1Ioo a b} {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo a b) volume)
    (hl2 : MemLp (fun x ↦ bvACDeriv a b u₀ x - g x) 2 (volume.restrict (Ioo a b)))
    {U : Set ℝ} (hU_sub : U ⊆ Ioo a b) (hU_meas : MeasurableSet U)
    (hsq : ∫ x in Ioo a b, (bvACDeriv a b u₀ x - g x) ^ 2 ≤ C₀)
    (hg_U : ∫ t in U, |g t| ≤ C₀ / c₀) :
    ∫ t in U, |bvACDeriv a b u₀ t| ≤ Real.sqrt (b - a) * Real.sqrt C₀ + C₀ / c₀ := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  have hC₀_nn : 0 ≤ C₀ := (integral_nonneg fun _ ↦ sq_nonneg _).trans hsq
  let ξLp : Lp ℝ 2 (volume.restrict (Ioo a b)) := hl2.toLp (fun x ↦ bvACDeriv a b u₀ x - g x)
  have hξ_norm : ‖ξLp‖ ≤ Real.sqrt C₀ := (Real.le_sqrt (norm_nonneg _) hC₀_nn).mpr <| by
    dsimp only [ξLp]; rw [hl2.norm_toLp_sq]
    simpa only [Real.norm_eq_abs, sq_abs] using hsq
  have h1 : IntegrableOn (fun t ↦ |bvACDeriv a b u₀ t - g t|) U volume :=
    (IntegrableOn.mono_set (hl2.integrable one_le_two) hU_sub).norm
  have h2 : IntegrableOn (fun t ↦ |g t|) U volume := (hg.mono_set hU_sub).norm
  have htri : ∫ t in U, |bvACDeriv a b u₀ t| ≤
      (∫ t in U, |bvACDeriv a b u₀ t - g t|) + ∫ t in U, |g t| := by
    rw [← integral_add h1 h2]
    exact setIntegral_mono_on ((integrableOn_bvACDeriv a b u₀).mono_set hU_sub).norm
      (h1.add h2) hU_meas fun t _ ↦ by simpa using abs_add_le (bvACDeriv a b u₀ t - g t) (g t)
  have hsub_ioo : ∫ t in U, |bvACDeriv a b u₀ t - g t| ≤ ∫ t in Ioo a b, ‖ξLp t‖ :=
    (setIntegral_mono_set (hl2.integrable one_le_two).norm (Eventually.of_forall fun _ ↦
      abs_nonneg _) (Eventually.of_forall hU_sub)).trans_eq <|
      integral_congr_ae (hl2.coeFn_toLp.symm.mono fun t ht ↦ by
        dsimp only at ht; change |bvACDeriv a b u₀ t - g t| = ‖ξLp t‖; rw [ht, Real.norm_eq_abs])
  have hlp := Lp.integral_norm_le_mul_norm ξLp
  simp only [Measure.restrict_apply_univ, Real.volume_Ioo] at hlp
  rw [show (ENNReal.ofReal (b - a) ^ (1 - 1 / (2 : ℝ≥0∞).toReal)).toReal = Real.sqrt (b - a) by
    norm_num
    rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), Real.sqrt_eq_rpow]]
    at hlp
  linarith [hsub_ioo.trans (hlp.trans (mul_le_mul_of_nonneg_left hξ_norm (Real.sqrt_nonneg _)))]

private lemma memBV_const_Ioo (c d r : ℝ) : MemBV volume (iooOpens c d) (fun _ ↦ r) := by
  have hc : BoundedVariationOn (fun _ : ℝ ↦ r) univ := by
    rw [BoundedVariationOn]; refine ne_of_lt (lt_of_le_of_lt (iSup_le ?_) ENNReal.zero_lt_top)
    rintro ⟨_, _, _, _⟩; simp
  have : IsFiniteMeasure (volume.restrict (Ioo c d)) := Real.isFiniteMeasure_restrict_Ioo c d
  exact memBV_iff.mpr
    ⟨integrableOn_const
      (by simp [coe_iooOpens, Real.volume_Ioo] : volume (iooOpens c d : Set ℝ) ≠ ⊤),
      hc.totalVariationOn_lt_top _⟩

/-- Full sequential compactness and local shifted `L^∞` / `L^q` bounds for unrestricted
displacements (`K = ∞`): extends `Theorem com-K-infty` (`main.tex:708–732`) and `Remark rmk:en-lb`
by also exposing the subinterval shift sequences `sShift i n → rep.α i` and uniform local `L^∞`
bound `K_bd > 0` together with strong `L^q(c, d)` convergence (`1 ≤ q < ∞`) on every
`[c, d] ⊆ rep.part.subinterval i`. -/
theorem exists_subseq_compactness_kInfty_full {a b c₀ C₀ : ℝ} (hab : a < b) (hc₀ : 0 < c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (uSeq : ℕ → L0ERealIoo a b) (γSeq : ℕ → SignedMeasure (Ioo a b))
    (hE : ∀ n, approxEnergyKInfty a b c₀ (ε n) (uSeq n) (γSeq n) ≤ (C₀ : EReal)) :
    ∃ (φ : ℕ → ℕ) (u : L0ERealIoo a b) (rep : BVInftyRep a b u)
      (γ : SignedMeasure (Ioo a b)) (g : ℝ → ℝ)
      (sShift : Fin rep.part.m → ℕ → ℝ) (K_bd : ℝ),
      StrictMono φ ∧
      0 < K_bd ∧
      (IntegrableOn g (Ioo a b) volume ∧
        γ = bvSingularPart a b rep.w + lebesgueDensityMeasure a b g ∧
        MemLp (fun x ↦ bvACDeriv a b rep.w x - g x) 2 (volume.restrict (Ioo a b))) ∧
      IsLimitAdmissibleKInfty a b u γ ∧
      TendstoAEL0 a b (uSeq ∘ φ) u ∧
      (∀ c d : ℝ, c < d → Icc c d ⊆ finiteLocus a b u \ rep.part.interiorPts →
        Tendsto (fun k ↦ eLpNorm (fun x ↦ finitePartFun a b (uSeq (φ k)) x - rep.w x) 1
          (volume.restrict (Ioo c d))) atTop (𝓝 0)) ∧
      (∀ (c d : ℝ) (hcd : c < d), Icc c d ⊆ Ioo a b \ rep.part.interiorPts →
        (∀ (q q' : ℝ≥0∞) [Fact (1 ≤ q')] [Fact (q' < ⊤)] [q.HolderConjugate q'], q ≠ ⊤ →
          Tendsto (fun k ↦ (NegSobolevMeasureIoo.ofSignedMeasure
            (restrictSignedMeasureIoo a b c d (γSeq (φ k))) : NegSobolevMeasureIoo hcd q'))
            atTop (𝓝 (NegSobolevMeasureIoo.ofSignedMeasure
              (restrictSignedMeasureIoo a b c d γ)))) ∧
        Tendsto (fun k ↦ FlatMeasureIoo.ofSignedMeasure
          (restrictSignedMeasureIoo a b c d (γSeq (φ k))))
          atTop (𝓝 (FlatMeasureIoo.ofSignedMeasure (restrictSignedMeasureIoo a b c d γ))) ∧
        Tendsto (fun k ↦ flatNormOnOpen a b (Ioo c d) (γSeq (φ k) - γ)) atTop (𝓝 0)) ∧
      TendstoL0FlatLoc a b (uSeq ∘ φ) (γSeq ∘ φ) u γ ∧
      (∀ A : Set ℝ, IsOpen A → IsCompact (closure A) →
        closure A ⊆ Ioo a b \ rep.part.interiorPts →
        ∀ᶠ k in atTop,
          ((2 * c₀ * ((rep.part.m : ℝ) - 1) : ℝ) : EReal) +
            (approxEnergyOnKInftyENNReal a b c₀ (ε (φ k)) (uSeq (φ k)) (γSeq (φ k)) A).toEReal ≤
            approxEnergyKInfty a b c₀ (ε (φ k)) (uSeq (φ k)) (γSeq (φ k))) ∧
      (∀ i : Fin rep.part.m,
        (rep.α i = 0 → ∀ k, sShift i k = 0) ∧
        Tendsto (fun k ↦ (sShift i (φ k) : EReal)) atTop (𝓝 (rep.α i))) ∧
      (∀ (i : Fin rep.part.m) (c d : ℝ), c < d → Icc c d ⊆ rep.part.subinterval i →
        (∀ᶠ k in atTop,
          MemLinftyLe c d K_bd (fun x ↦ finitePartFun a b (uSeq (φ k)) x - sShift i (φ k))) ∧
        ∀ q : ℝ≥0∞, 1 ≤ q → q ≠ ⊤ →
          Tendsto (fun k ↦
            eLpNorm (fun x ↦ (finitePartFun a b (uSeq (φ k)) x - sShift i (φ k)) - rep.w x)
              q (volume.restrict (Ioo c d))) atTop (𝓝 0)) := by
  classical
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := Real.isFiniteMeasure_restrict_Ioo a b
  have hadm (n : ℕ) : IsApproxAdmissibleKInfty a b (uSeq n) (γSeq n) := by_contra fun hnot ↦ by
    have htop := hE n
    rw [approxEnergyKInfty_def, approxEnergyOnKInftyENNReal_eq _ _ _, dite_eq_right hnot,
      EReal.coe_ennreal_top] at htop
    exact not_le_of_gt (EReal.coe_lt_top C₀) htop
  let u₀Seq : ℕ → L1Ioo a b := fun n ↦ (hadm n).choose
  have huSeq_eq (n : ℕ) : uSeq n = L1Ioo.toL0EReal (u₀Seq n) := (hadm n).choose_spec.1
  have hw (n : ℕ) : MemW11Ioo a b (u₀Seq n) := (hadm n).choose_spec.2.1
  let gSeq : ℕ → ℝ → ℝ := fun n ↦ measureACDensity a b (γSeq n)
  have hgSeq_int (n : ℕ) : IntegrableOn (gSeq n) (Ioo a b) volume :=
    integrableOn_measureACDensity a b (γSeq n)
  have hγSeq_and_l2 (n : ℕ) :
      γSeq n = lebesgueDensityMeasure a b (gSeq n) ∧
        MemLp (fun x ↦ bvACDeriv a b (u₀Seq n) x - gSeq n x) 2 (volume.restrict (Ioo a b)) := by
    obtain ⟨g_raw, hg_raw, hγ_raw, hl2_raw⟩ := (hadm n).choose_spec.2.2
    have h0_ms : (0 : SignedMeasure (Ioo a b)) ⟂ᵥ (lebesgueIoo a b).toENNRealVectorMeasure :=
      VectorMeasure.MutuallySingular.zero_left
    have hae_g : gSeq n =ᵐ[volume.restrict (Ioo a b)] g_raw := by
      have hp := (singular_add_lebesgueDensityMeasure_props h0_ms hg_raw).2.1
      rw [zero_add, ← hγ_raw] at hp; exact hp
    exact ⟨hγ_raw.trans (lebesgueDensityMeasure_congr_ae hae_g.symm),
      hl2_raw.ae_eq (hae_g.symm.mono fun x hx ↦ by rw [hx])⟩
  have hγSeq_eq (n : ℕ) : γSeq n = lebesgueDensityMeasure a b (gSeq n) := (hγSeq_and_l2 n).1
  have hl2Seq (n : ℕ) :
      MemLp (fun x ↦ bvACDeriv a b (u₀Seq n) x - gSeq n x) 2 (volume.restrict (Ioo a b)) :=
    (hγSeq_and_l2 n).2
  have hsq_nn (n : ℕ) : 0 ≤ ∫ x in Ioo a b, (bvACDeriv a b (u₀Seq n) x - gSeq n x) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hnl_nn (n : ℕ) :
      0 ≤ (ε n)⁻¹ * ∫ x in Ioo a b, cohesiveF c₀ (ε n * nonlocalAvg a b (ε n) (gSeq n) x) :=
    mul_nonneg (inv_nonneg.mpr (hε_pos n).le) (integral_nonneg fun _ ↦
      cohesiveF_nonneg hc₀.le (mul_nonneg (hε_pos n).le (nonlocalAvg_nonneg _ _ _ _ _)))
  have hE_real (n : ℕ) :
      (∫ x in Ioo a b, (bvACDeriv a b (u₀Seq n) x - gSeq n x) ^ 2) +
        (ε n)⁻¹ * ∫ x in Ioo a b, cohesiveF c₀ (ε n * nonlocalAvg a b (ε n) (gSeq n) x) ≤ C₀ :=
    approxEnergyKInfty_real_bound hab hc₀ (hε_pos n) (huSeq_eq n) (hw n) (hγSeq_eq n)
      (hl2Seq n) (hE n)
  have hC₀_nn : 0 ≤ C₀ := (add_nonneg (hsq_nn 0) (hnl_nn 0)).trans (hE_real 0)
  choose uRep huRep_cont huRep_ae _ _ huRep_inc _ using
    fun n ↦ exists_continuous_rep_of_memW11Ioo hab (hw n)
  choose x₀ hG'_sub hG'_est using
    fun n ↦ exists_grid_selection_le_nonlocal hab hc₀ (hε_pos n) (hgSeq_int n)
  let G : ℕ → Finset ℝ := fun n ↦ gridPts a b (ε n) (x₀ n)
  let G' : ℕ → Finset ℝ := fun n ↦ smallGridPts a b (ε n) (x₀ n) (gSeq n)
  let W : ℕ → Set ℝ := fun n ↦ ⋃ y ∈ G' n, Icc (y - ε n) (y + ε n)
  let U : ℕ → Set ℝ := fun n ↦ ⋃ y ∈ G' n, Ioo (y - ε n) (y + ε n)
  let ξLp : ℕ → Lp ℝ 2 (volume.restrict (Ioo a b)) := fun n ↦
    (hl2Seq n).toLp (fun x ↦ bvACDeriv a b (u₀Seq n) x - gSeq n x)
  have hξ_norm (n : ℕ) : ‖ξLp n‖ ≤ Real.sqrt C₀ := (Real.le_sqrt (norm_nonneg _) hC₀_nn).mpr <| by
    dsimp only [ξLp]; rw [(hl2Seq n).norm_toLp_sq]
    simpa only [Real.norm_eq_abs, sq_abs] using (le_add_of_nonneg_right (hnl_nn n)).trans
      (hE_real n)
  have hgrid_sum_le (n : ℕ) :
      (∫ t in U n, |gSeq n t|) + 2 * (((G n \ G' n).card : ℝ)) ≤ C₀ / c₀ := by
    refine (hG'_est n).trans ?_
    rw [mul_inv, mul_assoc, inv_mul_le_iff₀ hc₀, mul_div_cancel₀ _ hc₀.ne']
    exact (le_add_of_nonneg_left (hsq_nn n)).trans (hE_real n)
  have hcard_le (n : ℕ) : ((G n \ G' n).card : ℝ) ≤ C₀ / (2 * c₀) := by
    have h2 : 2 * (((G n \ G' n).card : ℝ)) ≤ C₀ / c₀ :=
      (le_add_of_nonneg_left (setIntegral_nonneg
        ((G' n).measurableSet_biUnion fun _ _ ↦ measurableSet_Ioo) fun _ _ ↦ abs_nonneg _)).trans
        (hgrid_sum_le n)
    rw [le_div_iff₀ (mul_pos zero_lt_two hc₀), ← mul_assoc, mul_comm _ 2]
    exact (le_div_iff₀ hc₀).mp h2
  let M₁ : ℝ := Real.sqrt (b - a) * Real.sqrt C₀ + C₀ / c₀
  have hM₁_nn : 0 ≤ M₁ := by positivity
  have hU_sub (n : ℕ) : U n ⊆ Ioo a b :=
    (iUnion₂_mono fun _ _ ↦ Ioo_subset_Icc_self).trans <|
      iUnion₂_subset fun _ hy ↦ Icc_subset_Ioo_of_mem_gridPts (hG'_sub n hy)
  have hderiv_U_le (n : ℕ) : ∫ t in U n, |bvACDeriv a b (u₀Seq n) t| ≤ M₁ :=
    deriv_U_norm_le hab (hgSeq_int n) (hl2Seq n) (hU_sub n)
      ((G' n).measurableSet_biUnion fun _ _ ↦ measurableSet_Ioo)
      ((le_add_of_nonneg_right (hnl_nn n)).trans (hE_real n))
      ((le_add_of_nonneg_right (mul_nonneg zero_le_two (Nat.cast_nonneg _))).trans
        (hgrid_sum_le n))
  have homit_large (n : ℕ) {y : ℝ} (hy : y ∈ G n \ G' n) :
      2 ≤ ∫ t in Ioo (y - ε n) (y + ε n), |gSeq n t| := by
    obtain ⟨hyG, hy_notG'⟩ := Finset.mem_sdiff.mp hy
    have hge1 : 1 ≤ ε n * nonlocalAvg a b (ε n) (gSeq n) y := not_lt.mp fun hlt ↦
      hy_notG' (Finset.mem_filter.mpr ⟨hyG, hlt⟩)
    rw [nonlocalAvg_of_mem_Ioo_inner (hε_pos n) (mem_gridPts_iff.mp hyG).2.1 (gSeq n)] at hge1
    linarith
  -- Step 1: Constant cardinality and convergent omitted grid points `G \ G'`
  let N_card : ℕ := ⌊C₀ / (2 * c₀)⌋₊
  let cSeq : ℕ → Fin (N_card + 1) := fun n ↦
    ⟨(G n \ G' n).card, Nat.lt_succ_of_le (Nat.le_floor (hcard_le n))⟩
  obtain ⟨c_lim, ψ₀, hψ₀, hc_tend⟩ := CompactSpace.tendsto_subseq cSeq
  have hK₀_ev : ∀ᶠ k in atTop, cSeq (ψ₀ k) = c_lim := by
    simpa only [eq_comm, Function.comp_def] using hc_tend.eventually (mem_nhds_discrete.mpr rfl)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hK₀_ev
  let k₀ : ℕ := c_lim.1
  let ψ₀' : ℕ → ℕ := fun k ↦ ψ₀ (k + K₀)
  have hψ₀' : StrictMono ψ₀' := hψ₀.comp fun _ _ h ↦ Nat.add_lt_add_right h K₀
  have hcard_eq (k : ℕ) : (G (ψ₀' k) \ G' (ψ₀' k)).card = k₀ :=
    congrArg Fin.val (hK₀ (k + K₀) (Nat.le_add_left K₀ k))
  let e_bad (k : ℕ) : Fin k₀ ≃o (G (ψ₀' k) \ G' (ψ₀' k) : Finset ℝ) :=
    (G (ψ₀' k) \ G' (ψ₀' k)).orderIsoOfFin (hcard_eq k)
  have he_mem_icc (k : ℕ) (r : Fin k₀) : ((e_bad k r) : ℝ) ∈ Icc a b :=
    Ioo_subset_Icc_self (Icc_subset_Ioo_of_mem_gridPts
      (Finset.sdiff_subset (e_bad k r).2)
      ⟨by linarith [hε_pos (ψ₀' k)], by linarith [hε_pos (ψ₀' k)]⟩)
  let yVec : ℕ → (Fin k₀ → Icc a b) := fun k r ↦ ⟨(e_bad k r).1, he_mem_icc k r⟩
  obtain ⟨yLim, ψ₁₀, hψ₁₀, hy_tend⟩ := CompactSpace.tendsto_subseq yVec
  let ψ₁ : ℕ → ℕ := ψ₀' ∘ ψ₁₀
  have hψ₁ : StrictMono ψ₁ := hψ₀'.comp hψ₁₀
  let ySeq_bad : ℕ → Fin k₀ → ℝ := fun k r ↦ (e_bad (ψ₁₀ k) r).1
  have hySeq_mem (k : ℕ) (r : Fin k₀) : ySeq_bad k r ∈ G (ψ₁ k) \ G' (ψ₁ k) :=
    (e_bad (ψ₁₀ k) r).2
  have hySeq_surj (k : ℕ) {y : ℝ} (hy : y ∈ G (ψ₁ k) \ G' (ψ₁ k)) :
      ∃ r : Fin k₀, ySeq_bad k r = y :=
    ⟨(e_bad (ψ₁₀ k)).symm ⟨y, hy⟩,
      congrArg Subtype.val ((e_bad (ψ₁₀ k)).apply_symm_apply ⟨y, hy⟩)⟩
  have hySeq_lim (r : Fin k₀) : Tendsto (fun k ↦ ySeq_bad k r) atTop (𝓝 (yLim r).1) :=
    (continuous_subtype_val.tendsto (yLim r)).comp ((tendsto_pi_nhds.mp hy_tend) r)
  let S_bad : Finset ℝ := (Finset.univ.image fun r : Fin k₀ ↦ (yLim r).1).filter (· ∈ Ioo a b)
  have hS_bad : (S_bad : Set ℝ) ⊆ Ioo a b := fun _ hx ↦ (Finset.mem_filter.mp hx).2
  let P : IntervalPartition a b := IntervalPartition.ofFinset hab S_bad hS_bad
  have hP_int : P.interiorPts = (S_bad : Set ℝ) :=
    IntervalPartition.interiorPts_ofFinset hab S_bad hS_bad
  have hcov_subint (i : Fin P.m) {c d : ℝ} (hcd : c ≤ d) (hsub : Icc c d ⊆ P.subinterval i) :
      ∀ᶠ k in atTop, Icc c d ⊆ W (ψ₁ k) := by
    have hc_in := hsub ⟨le_rfl, hcd⟩; have hd_in := hsub ⟨hcd, le_rfl⟩
    have hc_ioo := (P.subinterval_props i).2 hc_in; have hd_ioo := (P.subinterval_props i).2 hd_in
    have hε₁ : Tendsto (ε ∘ ψ₁) atTop (𝓝 0) := hε_lim.comp hψ₁.tendsto_atTop
    have hpos_ca : 0 < c - a := sub_pos.mpr hc_ioo.1
    have hpos_bd : 0 < b - d := sub_pos.mpr hd_ioo.2
    have hε₂ : Tendsto (fun k ↦ 2 * ε (ψ₁ k)) atTop (𝓝 (0 : ℝ)) := by
      simpa using hε₁.const_mul 2
    have hev_in : ∀ᶠ k in atTop, a + 2 * ε (ψ₁ k) < c ∧ d < b - 2 * ε (ψ₁ k) :=
      ((hε₂.eventually (gt_mem_nhds hpos_ca)).and
        (hε₂.eventually (gt_mem_nhds hpos_bd))).mono
        fun k ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩
    have hev_omit : ∀ᶠ k in atTop, ∀ r : Fin k₀,
        Disjoint (Icc c d) (Icc (ySeq_bad k r - ε (ψ₁ k)) (ySeq_bad k r + ε (ψ₁ k))) := by
      rw [eventually_all]; intro r
      have hr_not_sub : (yLim r).1 ∉ P.subinterval i := fun hm ↦
        (P.sdiff_interiorPts_eq_iUnion.symm.subset (mem_iUnion.mpr ⟨i, hm⟩)).2
          (hP_int ▸ Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨r, Finset.mem_univ r, rfl⟩, (P.subinterval_props i).2 hm⟩))
      rcases not_and_or.mp hr_not_sub with hle | hge
      · have hlt_c : (yLim r).1 < c := (not_lt.mp hle).trans_lt hc_in.1
        have hlim_r : Tendsto (fun k ↦ ySeq_bad k r + ε (ψ₁ k)) atTop (𝓝 (yLim r).1) := by
          simpa using (hySeq_lim r).add hε₁
        filter_upwards [hlim_r.eventually (gt_mem_nhds hlt_c)] with k hk
        exact Set.disjoint_left.mpr fun x hxc hxy ↦ by linarith [hxc.1, hxy.2]
      · have hgt_d : d < (yLim r).1 := hd_in.2.trans_le (not_lt.mp hge)
        have hlim_l : Tendsto (fun k ↦ ySeq_bad k r - ε (ψ₁ k)) atTop (𝓝 (yLim r).1) := by
          simpa using (hySeq_lim r).sub hε₁
        filter_upwards [hlim_l.eventually (lt_mem_nhds hgt_d)] with k hk
        exact Set.disjoint_left.mpr fun x hxc hxy ↦ by linarith [hxc.2, hxy.1]
    filter_upwards [hev_in, hev_omit] with k ⟨ha_c, hd_b⟩ hdisj_r x hx
    obtain ⟨y, hyG, hxy⟩ := mem_iUnion₂.mp (Ioo_inner_subset_biUnion_Icc_gridPts
      (hε_pos (ψ₁ k)) ⟨ha_c.trans_le hx.1, hx.2.trans_lt hd_b⟩)
    have hyG' : y ∈ G' (ψ₁ k) := by_contra fun hnot ↦ by
      obtain ⟨r, rfl⟩ := hySeq_surj k (Finset.mem_sdiff.mpr ⟨hyG, hnot⟩)
      exact Set.disjoint_left.mp (hdisj_r r) hx hxy
    exact mem_iUnion₂.mpr ⟨y, hyG', hxy⟩
  -- Step 2: Midpoint limits in `EReal` and shift sequences
  let midPt : Fin P.m → ℝ := fun i ↦ (P.pts i.castSucc + P.pts i.succ) / 2
  let midComp : ℕ → (Fin P.m → Icc (-1 : ℝ) 1) := fun k i ↦
    EReal.homeomorphIccNegOneOne (uRep (ψ₁ k) (midPt i) : EReal)
  obtain ⟨αComp, ψ₂₀, hψ₂₀, hαComp_tend⟩ := CompactSpace.tendsto_subseq midComp
  let α_tilde : Fin P.m → EReal := fun i ↦ EReal.homeomorphIccNegOneOne.symm (αComp i)
  let ψ₂₁ : ℕ → ℕ := ψ₁ ∘ ψ₂₀
  have hψ₂₁ : StrictMono ψ₂₁ := hψ₁.comp hψ₂₀
  have hmid_ereal (i : Fin P.m) :
      Tendsto (fun k ↦ (uRep (ψ₂₁ k) (midPt i) : EReal)) atTop (𝓝 (α_tilde i)) := by
    have hc := (EReal.homeomorphIccNegOneOne.symm.continuous.tendsto (αComp i)).comp
      ((tendsto_pi_nhds.mp hαComp_tend) i)
    simpa [midComp, α_tilde, ψ₂₁, Function.comp_def] using hc
  let α : Fin P.m → EReal := fun i ↦
    if α_tilde i = ⊥ then ⊥ else if α_tilde i = ⊤ then ⊤ else 0
  have hα_mem (i : Fin P.m) : α i ∈ ({⊥, 0, ⊤} : Set EReal) := by
    dsimp only [α]; split_ifs <;> simp
  let sShift : Fin P.m → ℕ → ℝ := fun i n ↦ if α i = 0 then 0 else uRep n (midPt i)
  let B_mid : ℝ := ∑ i : Fin P.m, (|(α_tilde i).toReal| + 1)
  have hB_mid_nn : 0 ≤ B_mid := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hsShift_ereal (i : Fin P.m) :
      Tendsto (fun k ↦ (sShift i (ψ₂₁ k) : EReal)) atTop (𝓝 (α i)) := by
    dsimp only [sShift]
    by_cases hα0 : α i = 0
    · simp_rw [ite_eq_left hα0, hα0, EReal.coe_zero]; exact tendsto_const_nhds
    · simp_rw [ite_eq_right hα0]
      have hα_eq : α i = α_tilde i := by
        by_cases hb : α_tilde i = ⊥
        · simp [α, hb]
        · by_cases ht : α_tilde i = ⊤
          · simp [α, ht]
          · exfalso; apply hα0; dsimp only [α]; rw [ite_eq_right hb, ite_eq_right ht]
      rw [hα_eq]; exact hmid_ereal i
  have hev_mid_bd : ∀ᶠ k in atTop, ∀ i : Fin P.m,
      |uRep (ψ₂₁ k) (midPt i) - sShift i (ψ₂₁ k)| ≤ B_mid := by
    rw [eventually_all]; intro i
    have hi_le : |(α_tilde i).toReal| + 1 ≤ B_mid :=
      Finset.single_le_sum (f := fun j ↦ |(α_tilde j).toReal| + 1)
        (fun _ _ ↦ by positivity) (Finset.mem_univ i)
    by_cases hα0 : α i = 0
    · have hnb : α_tilde i ≠ ⊥ := fun hb ↦
        EReal.bot_ne_zero ((show α i = ⊥ by dsimp [α]; rw [ite_eq_left hb]).symm.trans hα0)
      have hnt : α_tilde i ≠ ⊤ := fun ht ↦
        EReal.top_ne_zero
          ((show α i = ⊤ by dsimp [α]; rw [ite_eq_right hnb, ite_eq_left ht]).symm.trans hα0)
      have hreal_lim : Tendsto (fun k ↦ uRep (ψ₂₁ k) (midPt i)) atTop
          (𝓝 (α_tilde i).toReal) :=
        EReal.tendsto_coe.mp ((EReal.coe_toReal hnt hnb).symm ▸ hmid_ereal i)
      filter_upwards [(Metric.tendsto_nhds.mp hreal_lim 1 zero_lt_one)] with k hk
      dsimp only [sShift]; rw [ite_eq_left hα0, sub_zero]; rw [Real.dist_eq] at hk
      have h1 := abs_add_le (uRep (ψ₂₁ k) (midPt i) - (α_tilde i).toReal) (α_tilde i).toReal
      rw [sub_add_cancel] at h1; exact (h1.trans (by linarith [hk.le])).trans hi_le
    · refine Eventually.of_forall fun k ↦ ?_
      dsimp only [sShift]; rw [ite_eq_right hα0, sub_self, abs_zero]; exact hB_mid_nn
  obtain ⟨K_mid, hK_mid⟩ := eventually_atTop.mp hev_mid_bd
  let ψ₂ : ℕ → ℕ := fun k ↦ ψ₂₁ (k + K_mid)
  have hψ₂ : StrictMono ψ₂ := hψ₂₁.comp fun _ _ h ↦ Nat.add_lt_add_right h K_mid
  have hmid_bd (k : ℕ) (i : Fin P.m) : |uRep (ψ₂ k) (midPt i) - sShift i (ψ₂ k)| ≤ B_mid :=
    hK_mid (k + K_mid) (Nat.le_add_left K_mid k) i
  have hsShift_ereal₂ (i : Fin P.m) :
      Tendsto (fun k ↦ (sShift i (ψ₂ k) : EReal)) atTop (𝓝 (α i)) :=
    (tendsto_add_atTop_iff_nat K_mid).mpr (hsShift_ereal i)
  have hcov_subint₂ (i : Fin P.m) {c d : ℝ} (hcd : c ≤ d) (hsub : Icc c d ⊆ P.subinterval i) :
      ∀ᶠ k in atTop, Icc c d ⊆ W (ψ₂ k) := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hcov_subint i hcd hsub)
    exact eventually_atTop.mpr ⟨N, fun k hk ↦
      hN _ (hk.trans ((hψ₂₀.comp fun _ _ h ↦ Nat.add_lt_add_right h K_mid).id_le k))⟩
  -- Step 3: Exhaustion of subintervals and diagonal Helly selection
  let δ_sub : Fin P.m → ℝ := fun i ↦ (P.pts i.succ - P.pts i.castSucc) / 4
  have hδ_pos (i : Fin P.m) : 0 < δ_sub i :=
    div_pos (sub_pos.mpr (P.subinterval_props i).1) (by norm_num)
  let c_il : Fin P.m → ℕ → ℝ := fun i l ↦ P.pts i.castSucc + δ_sub i / (l + 1 : ℝ)
  let d_il : Fin P.m → ℕ → ℝ := fun i l ↦ P.pts i.succ - δ_sub i / (l + 1 : ℝ)
  have hstep_le_δ (i : Fin P.m) (l : ℕ) : δ_sub i / (l + 1 : ℝ) ≤ δ_sub i :=
    div_le_self (hδ_pos i).le (by linarith [Nat.cast_nonneg (α := ℝ) l])
  have hstep_pos (i : Fin P.m) (l : ℕ) : 0 < δ_sub i / (l + 1 : ℝ) :=
    div_pos (hδ_pos i) (by positivity)
  have hcd_il (i : Fin P.m) (l : ℕ) : c_il i l < d_il i l := by
    have h4 : 4 * δ_sub i = P.pts i.succ - P.pts i.castSucc := by dsimp [δ_sub]; ring
    dsimp only [c_il, d_il]; linarith [hstep_le_δ i l, hδ_pos i]
  have hmid_il (i : Fin P.m) (l : ℕ) : midPt i ∈ Icc (c_il i l) (d_il i l) := by
    have h4 : 4 * δ_sub i = P.pts i.succ - P.pts i.castSucc := by dsimp [δ_sub]; ring
    exact ⟨by dsimp only [midPt, c_il]; linarith [hstep_le_δ i l, hδ_pos i],
      by dsimp only [midPt, d_il]; linarith [hstep_le_δ i l, hδ_pos i]⟩
  have hsub_il (i : Fin P.m) (l : ℕ) : Icc (c_il i l) (d_il i l) ⊆ P.subinterval i :=
    fun x hx ↦ ⟨by dsimp [c_il] at hx; linarith [hstep_pos i l, hx.1],
      by dsimp [d_il] at hx; linarith [hstep_pos i l, hx.2]⟩
  have hev_cov_l (l : ℕ) : ∀ᶠ k in atTop, ∀ i : Fin P.m, Icc (c_il i l) (d_il i l) ⊆ W (ψ₂ k) :=
    eventually_all.mpr fun i ↦ hcov_subint₂ i (hcd_il i l).le (hsub_il i l)
  choose N_l hN_l using fun l ↦ eventually_atTop.mp (hev_cov_l l)
  let F_l : ℕ → ℕ → ℝ → (Fin P.m → ℝ) := fun l k x i ↦
    if N_l l ≤ k then
      uRep (ψ₂ k) (projIcc (c_il i l) (d_il i l) (hcd_il i l).le x) - sShift i (ψ₂ k)
    else 0
  let V_vec : ℝ≥0 := ⟨(P.m : ℝ) * M₁, by positivity⟩
  have hF_bounds (l k : ℕ) :
      ‖F_l l k a‖ ≤ B_mid + M₁ ∧ eVariationOn (F_l l k) univ ≤ V_vec := by
    by_cases hNk : N_l l ≤ k
    · have hcoord (i : Fin P.m) := eVariationOn_clamped_le_and_abs_le
        ((P.subinterval_props i).2 (hsub_il i l ⟨le_rfl, (hcd_il i l).le⟩)).1.le
        (hcd_il i l).le
        ((P.subinterval_props i).2 (hsub_il i l ⟨(hcd_il i l).le, le_rfl⟩)).2.le
        (hmid_il i l) (hN_l l k hNk i) (huRep_inc (ψ₂ k))
        (integrableOn_bvACDeriv a b (u₀Seq (ψ₂ k))).norm (hU_sub (ψ₂ k))
        (hderiv_U_le (ψ₂ k)) (hmid_bd k i)
      refine ⟨(pi_norm_le_iff_of_nonneg (add_nonneg hB_mid_nn hM₁_nn)).mpr fun i ↦ ?_,
        iSup_le ?_⟩
      · dsimp only [F_l]; rw [ite_eq_left hNk, Real.norm_eq_abs]; exact (hcoord i).2.1 a
      · rintro ⟨r, t, ht_mono, _⟩
        have hpt (j : ℕ) : edist (F_l l k (t (j + 1))) (F_l l k (t j)) ≤
            ∑ i : Fin P.m, edist (F_l l k (t (j + 1)) i) (F_l l k (t j) i) := by
          rw [edist_pi_def]
          exact Finset.sup_le fun i hi ↦ Finset.single_le_sum
            (f := fun i : Fin P.m ↦ edist (F_l l k (t (j + 1)) i) (F_l l k (t j) i))
            (fun _ _ ↦ bot_le) hi
        refine ((Finset.sum_le_sum fun j _ ↦ hpt j).trans (Finset.sum_comm.le)).trans ?_
        have hsum_i (i : Fin P.m) :
            (∑ j ∈ Finset.range r, edist (F_l l k (t (j + 1)) i) (F_l l k (t j) i)) ≤
              ENNReal.ofReal M₁ := by
          have heq_fn : (fun x ↦ F_l l k x i) =
              fun x ↦ uRep (ψ₂ k) (projIcc (c_il i l) (d_il i l) (hcd_il i l).le x) -
                sShift i (ψ₂ k) := by ext x; dsimp [F_l]; rw [ite_eq_left hNk]
          exact (eVariationOn.sum_le (f := fun x ↦ F_l l k x i) ht_mono
            fun _ ↦ mem_univ _).trans (heq_fn ▸ (hcoord i).2.2)
        refine (Finset.sum_le_sum fun i _ ↦ hsum_i i).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← ENNReal.ofReal_coe_nnreal]
        rfl
    · have hzero : F_l l k = 0 := by ext x i; dsimp [F_l]; rw [ite_eq_right hNk]
      rw [hzero]
      refine ⟨by rw [Pi.zero_apply, norm_zero]; exact add_nonneg hB_mid_nn hM₁_nn, iSup_le ?_⟩
      rintro ⟨r, _, _, _⟩; simp
  let P_diag : ℕ → (ℕ → ℕ) → Prop := fun l ψ ↦
    ∃ g_l : ℝ → (Fin P.m → ℝ), ∀ x : ℝ, Tendsto (fun k ↦ F_l l (ψ k) x) atTop (𝓝 (g_l x))
  obtain ⟨ψ₃₀, hψ₃₀, hdiag⟩ := exists_diagonal_subseq (P := P_diag)
    (fun l ψ d ⟨g_l, hg_l⟩ ↦ ⟨g_l, fun x ↦ (tendsto_add_atTop_iff_nat d).mp (hg_l x)⟩)
    (fun l ψ σ hσ ⟨g_l, hg_l⟩ ↦ ⟨g_l, fun x ↦ (hg_l x).comp hσ.tendsto_atTop⟩)
    fun l ψ _ ↦ by
      obtain ⟨σ, g_l, hσ, -, hconv, -, -⟩ := BoundedVariationOn.exists_subseq_tendsto_univ
        (f := fun k ↦ F_l l (ψ k)) (x₀ := a) (M := B_mid + M₁) (V := V_vec)
        (fun k ↦ (hF_bounds l (ψ k)).1) (fun k ↦ (hF_bounds l (ψ k)).2)
      exact ⟨σ, hσ, g_l, hconv⟩
  let ψ₃ : ℕ → ℕ := ψ₂ ∘ ψ₃₀
  have hψ₃ : StrictMono ψ₃ := hψ₂.comp hψ₃₀
  -- Step 4: Global weak `L²` extraction for `ξLp`
  obtain ⟨ξ₀, -, ψ₄, hψ₄, hξ_weak⟩ :=
    TauCeti.exists_subseq_tendsto_toWeakSpace_of_bounded (u := fun k ↦ ξLp (ψ₃ k))
      (fun k ↦ hξ_norm (ψ₃ k))
  let φ : ℕ → ℕ := ψ₃ ∘ ψ₄
  have hφ : StrictMono φ := hψ₃.comp hψ₄
  -- Step 5: Construct `w ∈ BV(a, b)`, `u : L0ERealIoo a b`, and `rep : BVInftyRep a b u`
  have hex_l_of_icc (i : Fin P.m) {c d : ℝ} (hcd : c ≤ d) (hsub : Icc c d ⊆ P.subinterval i) :
      ∃ l : ℕ, Icc c d ⊆ Icc (c_il i l) (d_il i l) := by
    have hc_in := hsub ⟨le_rfl, hcd⟩; have hd_in := hsub ⟨hcd, le_rfl⟩
    let η_cd := min (c - P.pts i.castSucc) (P.pts i.succ - d)
    have hη_cd : 0 < η_cd := lt_min (sub_pos.mpr hc_in.1) (sub_pos.mpr hd_in.2)
    obtain ⟨l, hl⟩ := exists_nat_gt (δ_sub i / η_cd)
    have hdiv_le : δ_sub i / (l + 1 : ℝ) ≤ η_cd := by
      rw [div_le_iff₀ (by positivity), ← div_le_iff₀' hη_cd]
      exact hl.le.trans (by linarith)
    exact ⟨l, fun x hx ↦
      ⟨by dsimp [c_il]; linarith [min_le_left (c - P.pts i.castSucc) (P.pts i.succ - d),
          hdiv_le, hx.1],
        by dsimp [d_il]; linarith [min_le_right (c - P.pts i.castSucc) (P.pts i.succ - d),
          hdiv_le, hx.2]⟩⟩
  have hpt_conv_sub (i : Fin P.m) :
      ∀ x ∈ P.subinterval i, ∃ L : ℝ,
        Tendsto (fun k ↦ uRep (φ k) x - sShift i (φ k)) atTop (𝓝 L) := fun x hxi ↦ by
    obtain ⟨l, hl⟩ := hex_l_of_icc i le_rfl (by simpa using hxi)
    obtain ⟨g_l, hg_l⟩ := hdiag l
    refine ⟨g_l x i, ((tendsto_pi_nhds.mp (hg_l x) i).comp hψ₄.tendsto_atTop).congr' ?_⟩
    filter_upwards [(hψ₃₀.comp hψ₄).tendsto_atTop.eventually_ge_atTop (N_l l)] with k hk
    have hk' : N_l l ≤ ψ₃₀ (ψ₄ k) := hk
    change (if N_l l ≤ ψ₃₀ (ψ₄ k) then
        uRep (ψ₂ (ψ₃₀ (ψ₄ k))) (projIcc (c_il i l) (d_il i l) (hcd_il i l).le x) -
          sShift i (ψ₂ (ψ₃₀ (ψ₄ k)))
      else 0) = _
    rw [ite_eq_left hk', projIcc_of_mem (hcd_il i l).le (hl ⟨le_rfl, le_rfl⟩)]
    rfl
  let w_sub : Fin P.m → ℝ → ℝ := fun i x ↦
    if hxi : x ∈ P.subinterval i then (hpt_conv_sub i x hxi).choose else 0
  have hw_sub_lim (i : Fin P.m) {x : ℝ} (hxi : x ∈ P.subinterval i) :
      Tendsto (fun k ↦ uRep (φ k) x - sShift i (φ k)) atTop (𝓝 (w_sub i x)) := by
    dsimp only [w_sub]; rw [dite_eq_left hxi]; exact (hpt_conv_sub i x hxi).choose_spec
  let w : ℝ → ℝ := ∑ i : Fin P.m, (P.subinterval i).indicator (w_sub i)
  have hw_on_sub (i : Fin P.m) {x : ℝ} (hxi : x ∈ P.subinterval i) : w x = w_sub i x := by
    dsimp only [w]; rw [Finset.sum_apply, Finset.sum_eq_single i
      (fun j _ hne ↦ indicator_of_notMem
        (fun hxj ↦ Set.disjoint_left.mp (P.pairwise_disjoint_subinterval hne) hxj hxi) (w_sub j))
      (fun hnot ↦ (hnot (Finset.mem_univ i)).elim), indicator_of_mem hxi]
  have hclamped_of (i : Fin P.m) (l k : ℕ) (hk : N_l l ≤ ψ₃₀ (ψ₄ k)) :
      (∀ x ∈ Icc (c_il i l) (d_il i l), |uRep (φ k) x - sShift i (φ k)| ≤ B_mid + M₁) ∧
      eVariationOn (fun x ↦ uRep (φ k) x - sShift i (φ k)) (Icc (c_il i l) (d_il i l)) ≤
        ENNReal.ofReal M₁ := by
    have hcoord := eVariationOn_clamped_le_and_abs_le
      ((P.subinterval_props i).2 (hsub_il i l ⟨le_rfl, (hcd_il i l).le⟩)).1.le
      (hcd_il i l).le
      ((P.subinterval_props i).2 (hsub_il i l ⟨(hcd_il i l).le, le_rfl⟩)).2.le
      (hmid_il i l) (hN_l l (ψ₃₀ (ψ₄ k)) hk i) (huRep_inc (φ k))
      (integrableOn_bvACDeriv a b (u₀Seq (φ k))).norm (hU_sub (φ k))
      (hderiv_U_le (φ k)) (hmid_bd (ψ₃₀ (ψ₄ k)) i)
    refine ⟨fun x hx ↦ ?_, (iSup_le ?_).trans hcoord.2.2⟩
    · have hp := hcoord.2.1 x; rwa [projIcc_of_mem (hcd_il i l).le hx] at hp
    · rintro ⟨r', t', ht'_mono, ht'_mem⟩
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans_le
        (eVariationOn.sum_le ht'_mono fun _ ↦ mem_univ _)
      change edist (uRep (φ k) (t' (j + 1)) - sShift i (φ k))
          (uRep (φ k) (t' j) - sShift i (φ k)) =
        edist (uRep (φ k) (projIcc (c_il i l) (d_il i l) (hcd_il i l).le (t' (j + 1))) -
            sShift i (φ k))
          (uRep (φ k) (projIcc (c_il i l) (d_il i l) (hcd_il i l).le (t' j)) -
            sShift i (φ k))
      rw [projIcc_of_mem (hcd_il i l).le (ht'_mem (j + 1)),
        projIcc_of_mem (hcd_il i l).le (ht'_mem j)]
  have hw_sub_bd (i : Fin P.m) {x : ℝ} (hxi : x ∈ P.subinterval i) :
      |w_sub i x| ≤ B_mid + M₁ := by
    obtain ⟨l, hl⟩ := hex_l_of_icc i le_rfl (by simpa using hxi)
    refine le_of_tendsto ((continuous_abs.tendsto _).comp (hw_sub_lim i hxi)) ?_
    filter_upwards [(hψ₃₀.comp hψ₄).tendsto_atTop.eventually_ge_atTop (N_l l)] with k hk
    exact (hclamped_of i l k hk).1 x (hl ⟨le_rfl, le_rfl⟩)
  have hw_sub_var (i : Fin P.m) :
      eVariationOn (w_sub i) (P.subinterval i) ≤ ENNReal.ofReal M₁ := by
    refine iSup_le ?_
    rintro ⟨r, t, ht_mono, ht_mem⟩
    obtain ⟨l, hl⟩ := hex_l_of_icc i (ht_mono (Nat.zero_le r))
      fun x hx ↦ ⟨(ht_mem 0).1.trans_le hx.1, hx.2.trans_lt (ht_mem r).2⟩
    have hvar_il : eVariationOn (w_sub i) (Icc (c_il i l) (d_il i l)) ≤ ENNReal.ofReal M₁ :=
      (TauCeti.eVariationOn_le_liminf_of_eventually_le
        (F := fun k x ↦ uRep (φ k) x - sShift i (φ k)) (u := fun _ ↦ ENNReal.ofReal M₁)
        (((hψ₃₀.comp hψ₄).tendsto_atTop.eventually_ge_atTop (N_l l)).mono
          fun k hk ↦ (hclamped_of i l k hk).2)
        (fun x hx ↦ hw_sub_lim i (hsub_il i l hx))).trans_eq (liminf_const _)
    exact (eVariationOn.sum_le_of_monotoneOn_Iic (ht_mono.monotoneOn _) fun j hj ↦
      hl ⟨ht_mono (Nat.zero_le j), ht_mono hj⟩).trans hvar_il
  have hw_bv_univ : BoundedVariationOn w univ := by
    have h0_bv : BoundedVariationOn (0 : ℝ → ℝ) univ := by
      rw [BoundedVariationOn]; refine ne_of_lt (lt_of_le_of_lt (iSup_le ?_) ENNReal.zero_lt_top)
      rintro ⟨r, _, _, _⟩; simp
    have hsum_bv : ∀ F : Finset (Fin P.m),
        BoundedVariationOn (∑ i ∈ F, (P.subinterval i).indicator (w_sub i)) univ :=
      Finset.induction (by simpa only [Finset.sum_empty] using h0_bv) fun i G hiG ih ↦ by
        rw [Finset.sum_insert hiG]
        exact (boundedVariationOn_indicator_Ioo (add_nonneg hB_mid_nn hM₁_nn)
          (fun _ hx ↦ hw_sub_bd i hx) (hw_sub_var i) ENNReal.ofReal_lt_top).add ih
    exact hsum_bv Finset.univ
  have hw_memBV : MemBV volume (iooOpens a b) w :=
    memBV_iff.mpr ⟨((hw_bv_univ.memLp_top.locallyIntegrable le_top).integrableOn_isCompact
      isCompact_Icc).mono_set Ioo_subset_Icc_self, hw_bv_univ.totalVariationOn_lt_top _⟩
  let u_raw : ℝ → EReal := fun x ↦
    (w x : EReal) + ∑ i : Fin P.m, (P.subinterval i).indicator (fun _ ↦ α i) x
  have hu_raw_meas : Measurable u_raw :=
    (continuous_coe_real_ereal.measurable.comp hw_bv_univ.measurable).add
      (Finset.measurable_sum _ fun _ _ ↦ measurable_const.indicator measurableSet_Ioo)
  let u : L0ERealIoo a b := AEEqFun.mk u_raw hu_raw_meas.aestronglyMeasurable
  have hu_ae : (u : ℝ → EReal) =ᵐ[volume.restrict (Ioo a b)] u_raw := AEEqFun.coeFn_mk _ _
  let rep : BVInftyRep a b u :=
    { part := P
      w := w
      memBV_w := hw_memBV
      α := α
      α_mem := hα_mem
      ae_eq := fun i ↦ by
        filter_upwards [ae_restrict_mem measurableSet_Ioo,
          ae_restrict_of_ae_restrict_of_subset (P.subinterval_props i).2 hu_ae] with x hxi hx_u
        rw [hx_u]; dsimp only [u_raw]; congr 1
        rw [Finset.sum_eq_single i
          (fun j _ hne ↦ indicator_of_notMem
            (fun hxj ↦ Set.disjoint_left.mp (P.pairwise_disjoint_subinterval hne) hxj hxi)
            (fun _ ↦ α j))
          (fun hnot ↦ (hnot (Finset.mem_univ i)).elim), indicator_of_mem hxi] }
  have hu_rep_ae_eq (k : ℕ) : (uSeq (φ k) : ℝ → EReal) =ᵐ[volume.restrict (Ioo a b)]
      fun x ↦ (uRep (φ k) x : EReal) :=
    (huSeq_eq (φ k) ▸ L1Ioo.coeFn_toL0EReal (u₀Seq (φ k))).trans
      ((huRep_ae (φ k)).mono fun _ hx ↦ by dsimp only; rw [hx])
  have hu_ae_tend : TendstoAEL0 a b (uSeq ∘ φ) u := by
    have hnot_int : ∀ᵐ x ∂volume.restrict (Ioo a b), x ∉ P.interiorPts := ae_iff.mpr <|
      nonpos_iff_eq_zero.mp <| (Measure.restrict_apply_le _ _).trans
        ((measure_mono fun y hy ↦ by simpa using hy).trans_eq P.volume_interiorPts)
    filter_upwards [ae_restrict_mem measurableSet_Ioo, hnot_int, ae_all_iff.mpr hu_rep_ae_eq,
      hu_ae] with x hxioo hx_nint hx_rep hx_u
    have hx_un : x ∈ ⋃ i, P.subinterval i := P.sdiff_interiorPts_eq_iUnion ▸ ⟨hxioo, hx_nint⟩
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx_un
    have hlim1 : Tendsto (fun k ↦ ((uRep (φ k) x - sShift i (φ k) : ℝ) : EReal)) atTop
        (𝓝 (w x : EReal)) := by
      rw [hw_on_sub i hxi]; exact EReal.tendsto_coe.mpr (hw_sub_lim i hxi)
    have hlim2 : Tendsto (fun k ↦ (sShift i (φ k) : EReal)) atTop (𝓝 (α i)) :=
      (hsShift_ereal₂ i).comp (hψ₃₀.comp hψ₄).tendsto_atTop
    have hsum_lim : Tendsto (fun k ↦ ((uRep (φ k) x - sShift i (φ k) : ℝ) : EReal) +
        (sShift i (φ k) : EReal)) atTop (𝓝 ((w x : EReal) + α i)) :=
      ((EReal.continuousAt_add (Or.inl (EReal.coe_ne_top _))
        (Or.inl (EReal.coe_ne_bot _))).tendsto).comp (hlim1.prodMk_nhds hlim2)
    have heq_fn (k : ℕ) : (uSeq (φ k) : ℝ → EReal) x =
        ((uRep (φ k) x - sShift i (φ k) : ℝ) : EReal) + (sShift i (φ k) : EReal) := by
      rw [hx_rep k, ← EReal.coe_add, sub_add_cancel]
    have hu_val : (u : ℝ → EReal) x = (w x : EReal) + α i := by
      rw [hx_u]; dsimp only [u_raw]; congr 1
      rw [Finset.sum_eq_single i
        (fun j _ hne ↦ indicator_of_notMem
          (fun hxj ↦ Set.disjoint_left.mp (P.pairwise_disjoint_subinterval hne) hxj hxi)
          (fun _ ↦ α j))
        (fun hnot ↦ (hnot (Finset.mem_univ i)).elim), indicator_of_mem hxi]
    simpa only [Function.comp_def, heq_fn, hu_val] using hsum_lim
  have huSub_lq_on : ∀ {i : Fin P.m} {c d : ℝ} (hcd : c < d), Icc c d ⊆ P.subinterval i →
      ∀ q : ℝ≥0∞, 1 ≤ q → q ≠ ⊤ →
        Tendsto (fun k ↦ eLpNorm (fun x ↦ (uRep (φ k) x - sShift i (φ k)) - w x) q
          (volume.restrict (Ioo c d))) atTop (𝓝 0) := by
    intro i c d hcd hi_sub q _ hq_top
    have : IsFiniteMeasure (volume.restrict (Ioo c d)) := Real.isFiniteMeasure_restrict_Ioo c d
    obtain ⟨l, hl⟩ := hex_l_of_icc i hcd.le hi_sub
    let C_bd : ℝ≥0 := ⟨2 * (B_mid + M₁), mul_nonneg zero_le_two (add_nonneg hB_mid_nn hM₁_nn)⟩
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto hq_top
      (Eventually.of_forall fun k ↦
        ((huRep_cont (φ k)).sub continuous_const).aestronglyMeasurable)
      (memLp_const (1 : ℝ)) (C := C_bd) ?_ ?_
    · filter_upwards [(hψ₃₀.comp hψ₄).tendsto_atTop.eventually_ge_atTop (N_l l)] with k hk
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hx_sub : x ∈ P.subinterval i := hi_sub (Ioo_subset_Icc_self hx)
      have hp := (hclamped_of i l k hk).1 x (hl (Ioo_subset_Icc_self hx))
      have hw_bd : |w x| ≤ B_mid + M₁ := hw_on_sub i hx_sub ▸ hw_sub_bd i hx_sub
      rw [eNorm_one, mul_one, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal
        ((abs_sub _ _).trans (by change _ ≤ 2 * (B_mid + M₁); linarith))
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [hw_on_sub i (hi_sub (Ioo_subset_Icc_self hx))]
      exact hw_sub_lim i (hi_sub (Ioo_subset_Icc_self hx))
  have hu_l1_loc : ∀ c d : ℝ, c < d → Icc c d ⊆ finiteLocus a b u \ rep.part.interiorPts →
      Tendsto (fun k ↦ eLpNorm (fun x ↦ finitePartFun a b (uSeq (φ k)) x - rep.w x) 1
        (volume.restrict (Ioo c d))) atTop (𝓝 0) := by
    intro c d hcd hsub
    obtain ⟨i, hi_sub⟩ := P.exists_Icc_subset_subinterval hcd.le
      fun x hx ↦ ⟨finiteLocus_subset_Ioo (hsub hx).1, (hsub hx).2⟩
    have hα0 : α i = 0 := by_contra fun hne ↦
      Set.disjoint_left.mp ((rep.subinterval_finiteLocus_dichotomy i).2 hne)
        (hi_sub ⟨by linarith, by linarith⟩) (hsub ⟨by linarith, by linarith⟩).1
    have hsShift0 (n : ℕ) : sShift i n = 0 := by dsimp [sShift]; rw [ite_eq_left hα0]
    have hsub_ab : Ioo c d ⊆ Ioo a b :=
      Ioo_subset_Icc_self.trans (hi_sub.trans (P.subinterval_props i).2)
    refine (huSub_lq_on hcd hi_sub 1 le_rfl ENNReal.one_ne_top).congr fun k ↦ eLpNorm_congr_ae ?_
    have hF_k : finiteLocus a b (uSeq (φ k)) = Ioo a b := by
      rw [huSeq_eq (φ k)]; exact finiteLocus_toL0EReal _
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset hsub_ab (L1Ioo.coeFn_toL0EReal (u₀Seq (φ k))),
      ae_restrict_of_ae_restrict_of_subset hsub_ab (huRep_ae (φ k))] with x hx h1 h2
    have hxF : x ∈ finiteLocus a b (uSeq (φ k)) := by rw [hF_k]; exact hsub_ab hx
    rw [finitePartFun_of_mem hxF, huSeq_eq (φ k)]
    have h1' : (L1Ioo.toL0EReal (u₀Seq (φ k)) : ℝ → EReal) x =
        ((u₀Seq (φ k) : ℝ → ℝ) x : EReal) := h1
    rw [h1', EReal.toReal_coe, ← h2, hsShift0, sub_zero]
  let g : ℝ → ℝ := fun x ↦ bvACDeriv a b w x - (ξ₀ : ℝ → ℝ) x
  let γ : SignedMeasure (Ioo a b) := bvSingularPart a b w + lebesgueDensityMeasure a b g
  have hg_int : IntegrableOn g (Ioo a b) volume :=
    (integrableOn_bvACDeriv a b w).sub ((Lp.memLp ξ₀).integrable one_le_two)
  have hl2_lim : MemLp (fun x ↦ bvACDeriv a b w x - g x) 2 (volume.restrict (Ioo a b)) :=
    (Lp.memLp ξ₀).ae_eq (Eventually.of_forall fun x ↦ by dsimp only [g]; ring)
  have hadm_lim : IsLimitAdmissibleKInfty a b u γ := by
    refine ⟨⟨rep⟩, g, hg_int.mono_set finiteLocus_subset_Ioo, ?_, ?_⟩
    · let F_sub : Set (Ioo a b) := ((↑) : Ioo a b → ℝ) ⁻¹' finiteLocus a b u
      have hF_meas : MeasurableSet F_sub :=
        isOpen_finiteLocus.measurableSet.preimage measurable_subtype_coe
      have hind_eq :
          (lebesgueDensityMeasure a b ((finiteLocus a b u).indicator g)).restrict F_sub =
            (lebesgueDensityMeasure a b g).restrict F_sub := by
        have hind_int : IntegrableOn ((finiteLocus a b u).indicator g) (Ioo a b) volume :=
          hg_int.indicator isOpen_finiteLocus.measurableSet
        ext E hEm
        rw [VectorMeasure.restrict_apply _ hF_meas hEm,
          VectorMeasure.restrict_apply _ hF_meas hEm,
          lebesgueDensityMeasure_def, lebesgueDensityMeasure_def,
          withDensityᵥ_apply ((integrable_lebesgueIoo_iff_integrableOn a b _).mpr hind_int)
            (hEm.inter hF_meas),
          withDensityᵥ_apply ((integrable_lebesgueIoo_iff_integrableOn a b g).mpr hg_int)
            (hEm.inter hF_meas)]
        refine setIntegral_congr_fun (hEm.inter hF_meas) fun x hx ↦ ?_
        rw [indicator_of_mem (mem_preimage.mp hx.2)]
      rw [VectorMeasure.restrict_add _ _ F_sub, VectorMeasure.restrict_add _ _ F_sub,
        ← rep.bvSingularPart_and_bvACDeriv_on_finiteLocus.2.1, hind_eq]
    · exact ((hl2_lim.mono_measure (Measure.restrict_mono finiteLocus_subset_Ioo le_rfl)).ae_eq
        (rep.bvSingularPart_and_bvACDeriv_on_finiteLocus.2.2.symm.mono fun x hx ↦ by
          dsimp only; rw [hx]))
  have hconv_sub : ∀ (c d : ℝ) (hcd : c < d), Icc c d ⊆ Ioo a b \ rep.part.interiorPts →
      (∀ (q q' : ℝ≥0∞) [Fact (1 ≤ q')] [Fact (q' < ⊤)] [q.HolderConjugate q'], q ≠ ⊤ →
        Tendsto (fun k ↦ (NegSobolevMeasureIoo.ofSignedMeasure
          (restrictSignedMeasureIoo a b c d (γSeq (φ k))) : NegSobolevMeasureIoo hcd q'))
          atTop (𝓝 (NegSobolevMeasureIoo.ofSignedMeasure
            (restrictSignedMeasureIoo a b c d γ)))) ∧
      Tendsto (fun k ↦ FlatMeasureIoo.ofSignedMeasure
        (restrictSignedMeasureIoo a b c d (γSeq (φ k))))
        atTop (𝓝 (FlatMeasureIoo.ofSignedMeasure (restrictSignedMeasureIoo a b c d γ))) ∧
      Tendsto (fun k ↦ flatNormOnOpen a b (Ioo c d) (γSeq (φ k) - γ)) atTop (𝓝 0) := by
    intro c d hcd hsub_cd
    obtain ⟨i, hi_sub⟩ := P.exists_Icc_subset_subinterval hcd.le hsub_cd
    have hcd_ioo : Ioo c d ⊆ Ioo a b :=
      Ioo_subset_Icc_self.trans (hi_sub.trans (P.subinterval_props i).2)
    have hfin_cd : IsFiniteMeasure (volume.restrict (Ioo c d)) :=
      Real.isFiniteMeasure_restrict_Ioo c d
    let uSubSeq : ℕ → ℝ → ℝ := fun k x ↦ uRep (φ k) x - sShift i (φ k)
    have hu₀_cd (k : ℕ) : MemBV volume (iooOpens c d) (u₀Seq (φ k)) :=
      (restrictSignedMeasureIoo_bvDeriv hcd_ioo (hw (φ k)).memBV).1
    have hur_cd (k : ℕ) : MemBV volume (iooOpens c d) (uRep (φ k)) :=
      (memBV_congr_ae (Ω := iooOpens c d)
        (ae_restrict_of_ae_restrict_of_subset hcd_ioo (huRep_ae (φ k)))).mpr (hu₀_cd k)
    have huSub_bv (k : ℕ) : MemBV volume (iooOpens c d) (uSubSeq k) :=
      (hur_cd k).sub (memBV_const_Ioo c d _)
    let ξSubSeq : ℕ → Lp ℝ 2 (volume.restrict (Ioo c d)) := fun k ↦
      restrictLp2CLM hcd_ioo (ξLp (φ k))
    let ξ₀Sub : Lp ℝ 2 (volume.restrict (Ioo c d)) := restrictLp2CLM hcd_ioo ξ₀
    have hξSub_weak : Tendsto (fun k ↦ toWeakSpace ℝ _ (ξSubSeq k)) atTop
        (𝓝 (toWeakSpace ℝ _ ξ₀Sub)) :=
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mpr fun f ↦
        (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hξ_weak)
          (f.comp (restrictLp2CLM hcd_ioo))
    have hγSubSeq_repr (k : ℕ) :
        restrictSignedMeasureIoo a b c d (γSeq (φ k)) =
          bvDeriv c d (uSubSeq k) - lebesgueDensityMeasure c d (ξSubSeq k) := by
      have h1 : restrictSignedMeasureIoo a b c d (γSeq (φ k)) =
          lebesgueDensityMeasure c d (gSeq (φ k)) := by
        rw [hγSeq_eq (φ k)]
        exact restrictSignedMeasureIoo_lebesgueDensityMeasure hcd_ioo (hgSeq_int (φ k))
      have h2 : bvDeriv c d (uSubSeq k) = bvDeriv c d (u₀Seq (φ k)) := by
        have hae_sub : uSubSeq k =ᵐ[volume.restrict (Ioo c d)]
            (u₀Seq (φ k) : ℝ → ℝ) - (fun _ ↦ sShift i (φ k)) :=
          (ae_restrict_of_ae_restrict_of_subset hcd_ioo (huRep_ae (φ k))).mono fun x hx ↦ by
            dsimp only [uSubSeq, Pi.sub_apply]; rw [hx]
        rw [bvDeriv_congr_ae hae_sub, bvDeriv_sub (hu₀_cd k) (memBV_const_Ioo c d _),
          bvDeriv_const_eq_zero hcd _, sub_zero]
      have h3 : bvDeriv c d (u₀Seq (φ k)) =
          lebesgueDensityMeasure c d (bvACDeriv a b (u₀Seq (φ k))) := by
        rw [← (restrictSignedMeasureIoo_bvDeriv hcd_ioo (hw (φ k)).memBV).2,
          bvDeriv_eq_add_singularPart (u₀Seq (φ k)), (hw (φ k)).bvSingularPart_eq_zero, add_zero,
          restrictSignedMeasureIoo_lebesgueDensityMeasure hcd_ioo
            (integrableOn_bvACDeriv a b (u₀Seq (φ k)))]
      have h4 : lebesgueDensityMeasure c d (ξSubSeq k) =
          lebesgueDensityMeasure c d (fun x ↦ bvACDeriv a b (u₀Seq (φ k)) x - gSeq (φ k) x) :=
        lebesgueDensityMeasure_congr_ae ((restrictLp2CLM_coeFn hcd_ioo (ξLp (φ k))).trans
          (ae_restrict_of_ae_restrict_of_subset hcd_ioo (hl2Seq (φ k)).coeFn_toLp))
      rw [h1, h2, h3, h4, ← lebesgueDensityMeasure_sub
        ((integrableOn_bvACDeriv a b (u₀Seq (φ k))).mono_set hcd_ioo)
        (IntegrableOn.mono_set ((hl2Seq (φ k)).integrable one_le_two) hcd_ioo)]
      exact lebesgueDensityMeasure_congr_ae (Eventually.of_forall fun x ↦ by dsimp; ring)
    have hγSub_repr : restrictSignedMeasureIoo a b c d γ =
        bvDeriv c d w - lebesgueDensityMeasure c d ξ₀Sub := by
      obtain ⟨hsing_cd, hbv_ac⟩ := restrictSignedMeasureIoo_bvSingularPart hcd_ioo hw_memBV
      dsimp only [ξ₀Sub]
      rw [show γ = bvSingularPart a b w + lebesgueDensityMeasure a b g from rfl,
        restrictSignedMeasureIoo_add, hsing_cd,
        restrictSignedMeasureIoo_lebesgueDensityMeasure hcd_ioo hg_int,
        show lebesgueDensityMeasure c d g =
          lebesgueDensityMeasure c d (bvACDeriv c d w) - lebesgueDensityMeasure c d ξ₀ by
          rw [← lebesgueDensityMeasure_sub (integrableOn_bvACDeriv c d w)
            (IntegrableOn.mono_set ((Lp.memLp ξ₀).integrable one_le_two) hcd_ioo)]
          exact lebesgueDensityMeasure_congr_ae (hbv_ac.symm.mono fun x hx ↦ by
            dsimp only [g]; rw [hx]),
        lebesgueDensityMeasure_congr_ae (restrictLp2CLM_coeFn hcd_ioo ξ₀),
        bvDeriv_eq_add_singularPart w]
      abel
    obtain ⟨hneg, hflat⟩ := tendsto_negSobolev_and_flat_of_bvDeriv_sub_weakL2 hcd
      huSub_bv (restrictSignedMeasureIoo_bvDeriv hcd_ioo hw_memBV).1 (huSub_lq_on hcd hi_sub)
      hξSub_weak hγSubSeq_repr hγSub_repr
    have hflat_open :
        Tendsto (fun k ↦ flatNormOnOpen a b (Ioo c d) (γSeq (φ k) - γ)) atTop (𝓝 0) := by
      have heq_fn (k : ℕ) : flatNormOnOpen a b (Ioo c d) (γSeq (φ k) - γ) =
          flatNormIoo c d (restrictSignedMeasureIoo a b c d (γSeq (φ k)) -
            restrictSignedMeasureIoo a b c d γ) := by
        rw [flatNormOnOpen_Ioo_sub_eq hcd_ioo, restrictSignedMeasureIoo_sub]
      simp_rw [heq_fn]
      exact tendsto_flatMeasureIoo_iff.mp hflat
    exact ⟨hneg, hflat, hflat_open⟩
  have hloc : TendstoL0FlatLoc a b (uSeq ∘ φ) (γSeq ∘ φ) u γ :=
    ⟨hu_ae_tend, P, fun A _ hA_comp hA_sub ↦ tendsto_flatNormOnOpen_of_subintervals P
      finiteLocus_subset_Ioo
      (fun i ⟨_, hxP, hxF⟩ ↦ (rep.subinterval_finiteLocus_dichotomy i).1 <|
        by_contra fun hne ↦ Set.disjoint_left.mp
          ((rep.subinterval_finiteLocus_dichotomy i).2 hne) hxP hxF)
      (fun c d hcd hcd_sub ↦ (hconv_sub c d hcd fun x hx ↦
        ⟨finiteLocus_subset_Ioo (hcd_sub hx).1, (hcd_sub hx).2⟩).2.2)
      hA_comp hA_sub⟩
  have hrmk : ∀ A : Set ℝ, IsOpen A → IsCompact (closure A) →
      closure A ⊆ Ioo a b \ rep.part.interiorPts →
      ∀ᶠ k in atTop,
        ((2 * c₀ * ((rep.part.m : ℝ) - 1) : ℝ) : EReal) +
          (approxEnergyOnKInftyENNReal a b c₀ (ε (φ k)) (uSeq (φ k)) (γSeq (φ k)) A).toEReal ≤
          approxEnergyKInfty a b c₀ (ε (φ k)) (uSeq (φ k)) (γSeq (φ k)) := by
    intro A _ _ hA_sub
    let P_bad : IntervalPartition a b := P
    let idxOf (x : P_bad.interiorPts) : Fin k₀ :=
      (Finset.mem_image.mp (Finset.mem_filter.mp
        (Finset.mem_coe.mp (show x.1 ∈ (S_bad : Set ℝ) from hP_int ▸ x.2))).1).choose
    let ySpike : P_bad.interiorPts → ℕ → ℝ := fun x k ↦
      ySeq_bad (ψ₂₀ (ψ₃₀ (ψ₄ k) + K_mid)) (idxOf x)
    have hySpike_lim (x : P_bad.interiorPts) : Tendsto (ySpike x) atTop (𝓝 x.1) := by
      have hr₀_eq : (yLim (idxOf x)).1 = x.1 :=
        (Finset.mem_image.mp (Finset.mem_filter.mp
          (Finset.mem_coe.mp (show x.1 ∈ (S_bad : Set ℝ) from hP_int ▸ x.2))).1).choose_spec.2
      have hmono_idx : StrictMono (fun k ↦ ψ₂₀ (ψ₃₀ (ψ₄ k) + K_mid)) :=
        hψ₂₀.comp (strictMono_nat_of_lt_succ fun k ↦
          Nat.add_lt_add_right ((hψ₃₀.comp hψ₄) (Nat.lt_succ_self k)) K_mid)
      exact hr₀_eq ▸ (hySeq_lim (idxOf x)).comp hmono_idx.tendsto_atTop
    have hySpike_large (k : ℕ) (_ : IsApproxAdmissibleKInfty a b (uSeq (φ k)) (γSeq (φ k)))
        (x : P_bad.interiorPts) :
        2 ≤ ∫ t in Ioo (ySpike x k - ε (φ k)) (ySpike x k + ε (φ k)),
          |measureACDensity a b (γSeq (φ k)) t| :=
      homit_large (φ k) (hySeq_mem (ψ₂₀ (ψ₃₀ (ψ₄ k) + K_mid)) (idxOf x))
    exact approxEnergyKInfty_ge_of_spike_limits hab hc₀.le (fun k ↦ hε_pos (φ k))
      (hε_lim.comp hφ.tendsto_atTop) (uSeq ∘ φ) (γSeq ∘ φ) P_bad ySpike
      hySpike_lim hySpike_large hA_sub
  have hfp_ae (k : ℕ) :
      finitePartFun a b (uSeq (φ k)) =ᵐ[volume.restrict (Ioo a b)] uRep (φ k) := by
    have hF_k : finiteLocus a b (uSeq (φ k)) = Ioo a b := by
      rw [huSeq_eq (φ k)]; exact finiteLocus_toL0EReal _
    filter_upwards [ae_restrict_mem measurableSet_Ioo, L1Ioo.coeFn_toL0EReal (u₀Seq (φ k)),
      huRep_ae (φ k)] with x hx h1 h2
    have hxF : x ∈ finiteLocus a b (uSeq (φ k)) := by rw [hF_k]; exact hx
    have h1' : (L1Ioo.toL0EReal (u₀Seq (φ k)) : ℝ → EReal) x =
        ((u₀Seq (φ k) : ℝ → ℝ) x : EReal) := h1
    rw [finitePartFun_of_mem hxF, huSeq_eq (φ k), h1', EReal.toReal_coe, ← h2]
  have hshift_props : ∀ i : Fin rep.part.m,
      (rep.α i = 0 → ∀ k, sShift i k = 0) ∧
      Tendsto (fun k ↦ (sShift i (φ k) : EReal)) atTop (𝓝 (rep.α i)) := fun i ↦
    ⟨fun hα0 k ↦ by dsimp [sShift]; rw [ite_eq_left hα0],
      (hsShift_ereal₂ i).comp (hψ₃₀.comp hψ₄).tendsto_atTop⟩
  have hsub_bd_lq : ∀ (i : Fin rep.part.m) (c d : ℝ), c < d → Icc c d ⊆ rep.part.subinterval i →
      (∀ᶠ k in atTop, MemLinftyLe c d (B_mid + M₁ + 1)
        (fun x ↦ finitePartFun a b (uSeq (φ k)) x - sShift i (φ k))) ∧
      ∀ q : ℝ≥0∞, 1 ≤ q → q ≠ ⊤ →
        Tendsto (fun k ↦
          eLpNorm (fun x ↦ (finitePartFun a b (uSeq (φ k)) x - sShift i (φ k)) - rep.w x)
            q (volume.restrict (Ioo c d))) atTop (𝓝 0) := by
    intro i c d hcd hi_sub
    have hcd_ioo : Ioo c d ⊆ Ioo a b :=
      Ioo_subset_Icc_self.trans (hi_sub.trans (P.subinterval_props i).2)
    obtain ⟨l, hl⟩ := hex_l_of_icc i hcd.le hi_sub
    refine ⟨?_, fun q hq1 hq_top ↦ ?_⟩
    · filter_upwards [(hψ₃₀.comp hψ₄).tendsto_atTop.eventually_ge_atTop (N_l l)] with k hk
      rw [memLinftyLe_iff]
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae_restrict_of_subset hcd_ioo (hfp_ae k)] with x hx hfp
      have hx_bd := (hclamped_of i l k hk).1 x (hl (Ioo_subset_Icc_self hx))
      rw [hfp]
      exact hx_bd.trans (by linarith)
    · refine (huSub_lq_on hcd hi_sub q hq1 hq_top).congr fun k ↦ eLpNorm_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hcd_ioo (hfp_ae k)] with x hfp
      rw [hfp]
  exact ⟨φ, u, rep, γ, g, sShift, B_mid + M₁ + 1, hφ,
    add_pos_of_nonneg_of_pos (add_nonneg hB_mid_nn hM₁_nn) zero_lt_one,
    ⟨hg_int, rfl, hl2_lim⟩, hadm_lim, hu_ae_tend, hu_l1_loc, hconv_sub, hloc, hrmk,
    hshift_props, hsub_bd_lq⟩

/-- Sequential compactness and asymptotic jump-count lower bound for unrestricted displacements
(`K = ∞`): if `approxEnergyKInfty a b c₀ (ε n) (uSeq n) (γSeq n) ≤ C₀` along `0 < ε n → 0`,
there exist a strictly increasing subsequence `φ`, a limit displacement `u ∈ BV_{∞,𝒫}(a, b)`
represented by `rep : BVInftyRep a b u`, and a Radon measure `γ = D^s rep.w + g ℒ¹` with
`rep.w' - g ∈ L²(a, b)` (so `IsLimitAdmissibleKInfty a b u γ`) such that `uSeq (φ k) → u` almost
everywhere on `(a, b)` and strongly in `L¹(c, d)` on every `[c, d] ⊆ 𝓕(u) \ rep.part.interiorPts`
(`c < d`), `γSeq (φ k) → γ` in `W^{-1,q}(c, d)` (`1 < q < ∞`) and in the localized flat norm on
every `[c, d] ⊆ (a, b) \ rep.part.interiorPts` (`c < d`) (hence `TendstoL0FlatLoc`), and for
every open `A` with `closure A` compact and `closure A ⊆ (a, b) \ rep.part.interiorPts`,
eventually
`2 c₀ (rep.part.m - 1) + E_{ε_{φ k}}(u_{φ k}, γ_{φ k}, A) ≤ E_{ε_{φ k}}(u_{φ k}, γ_{φ k})`. -/
theorem exists_subseq_compactness_kInfty {a b c₀ C₀ : ℝ} (hab : a < b) (hc₀ : 0 < c₀)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (uSeq : ℕ → L0ERealIoo a b) (γSeq : ℕ → SignedMeasure (Ioo a b))
    (hE : ∀ n, approxEnergyKInfty a b c₀ (ε n) (uSeq n) (γSeq n) ≤ (C₀ : EReal)) :
    ∃ (φ : ℕ → ℕ) (u : L0ERealIoo a b) (rep : BVInftyRep a b u)
      (γ : SignedMeasure (Ioo a b)) (g : ℝ → ℝ),
      StrictMono φ ∧
      (IntegrableOn g (Ioo a b) volume ∧
        γ = bvSingularPart a b rep.w + lebesgueDensityMeasure a b g ∧
        MemLp (fun x ↦ bvACDeriv a b rep.w x - g x) 2 (volume.restrict (Ioo a b))) ∧
      IsLimitAdmissibleKInfty a b u γ ∧
      TendstoAEL0 a b (uSeq ∘ φ) u ∧
      (∀ c d : ℝ, c < d → Icc c d ⊆ finiteLocus a b u \ rep.part.interiorPts →
        Tendsto (fun k ↦ eLpNorm (fun x ↦ finitePartFun a b (uSeq (φ k)) x - rep.w x) 1
          (volume.restrict (Ioo c d))) atTop (𝓝 0)) ∧
      (∀ (c d : ℝ) (hcd : c < d), Icc c d ⊆ Ioo a b \ rep.part.interiorPts →
        (∀ (q q' : ℝ≥0∞) [Fact (1 ≤ q')] [Fact (q' < ⊤)] [q.HolderConjugate q'], q ≠ ⊤ →
          Tendsto (fun k ↦ (NegSobolevMeasureIoo.ofSignedMeasure
            (restrictSignedMeasureIoo a b c d (γSeq (φ k))) : NegSobolevMeasureIoo hcd q'))
            atTop (𝓝 (NegSobolevMeasureIoo.ofSignedMeasure
              (restrictSignedMeasureIoo a b c d γ)))) ∧
        Tendsto (fun k ↦ FlatMeasureIoo.ofSignedMeasure
          (restrictSignedMeasureIoo a b c d (γSeq (φ k))))
          atTop (𝓝 (FlatMeasureIoo.ofSignedMeasure (restrictSignedMeasureIoo a b c d γ))) ∧
        Tendsto (fun k ↦ flatNormOnOpen a b (Ioo c d) (γSeq (φ k) - γ)) atTop (𝓝 0)) ∧
      TendstoL0FlatLoc a b (uSeq ∘ φ) (γSeq ∘ φ) u γ ∧
      ∀ A : Set ℝ, IsOpen A → IsCompact (closure A) →
        closure A ⊆ Ioo a b \ rep.part.interiorPts →
        ∀ᶠ k in atTop,
          ((2 * c₀ * ((rep.part.m : ℝ) - 1) : ℝ) : EReal) +
            (approxEnergyOnKInftyENNReal a b c₀ (ε (φ k)) (uSeq (φ k)) (γSeq (φ k)) A).toEReal ≤
            approxEnergyKInfty a b c₀ (ε (φ k)) (uSeq (φ k)) (γSeq (φ k)) := by
  obtain ⟨φ, u, rep, γ, g, _, _, hφ, -, hg, hadm, hu_ae, hu_l1, hconv, hloc, hrmk, -⟩ :=
    exists_subseq_compactness_kInfty_full hab hc₀ hε_pos hε_lim uSeq γSeq hE
  exact ⟨φ, u, rep, γ, g, hφ, hg, hadm, hu_ae, hu_l1, hconv, hloc, hrmk⟩

/-- Sequential compactness in `L⁰((a, b); EReal)` for uniformly bounded minimal approximate
fracture energies under `K = ∞`: if `minApproxEnergyKInfty a b c₀ (ε n) (uSeq n) ≤ C₀` along
`0 < ε n → 0`, there exist a strictly increasing subsequence `φ` and `u ∈ BV_{∞,𝒫}(a, b)` such
that `uSeq (φ k) → u` almost everywhere on `(a, b)`. -/
theorem exists_subseq_compactness_minApproxEnergyKInfty {a b c₀ C₀ : ℝ} (hab : a < b)
    (hc₀ : 0 < c₀) {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    (uSeq : ℕ → L0ERealIoo a b)
    (hE : ∀ n, minApproxEnergyKInfty a b c₀ (ε n) (uSeq n) ≤ (C₀ : EReal)) :
    ∃ (φ : ℕ → ℕ) (u : L0ERealIoo a b),
      StrictMono φ ∧ MemBVInftyP a b u ∧ TendstoAEL0 a b (uSeq ∘ φ) u := by
  have hex (n : ℕ) : ∃ γ : SignedMeasure (Ioo a b),
      approxEnergyKInfty a b c₀ (ε n) (uSeq n) γ ≤ ((C₀ + 1 : ℝ) : EReal) := by
    have hlt := (hE n).trans_lt (EReal.coe_lt_coe_iff.mpr (lt_add_one C₀))
    rw [minApproxEnergyKInfty_def, iInf_lt_iff] at hlt
    exact ⟨hlt.choose, hlt.choose_spec.le⟩
  choose γSeq hγSeq using hex
  obtain ⟨φ, u, rep, -, -, hφ, -, -, hu_ae, -⟩ :=
    exists_subseq_compactness_kInfty hab hc₀ hε_pos hε_lim uSeq γSeq hγSeq
  exact ⟨φ, u, hφ, ⟨rep⟩, hu_ae⟩

end Papers.arxiv_2106_06470
