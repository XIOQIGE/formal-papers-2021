module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay S. Rane, "A note on the 2-dual space
   of $L^p[0,1]$", arXiv:2106.04394, https://arxiv.org/abs/2106.04394. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04394.Theorem21

/-!
# Dyadic-Average Impossibility and Non-Surjectivity in Theorem 2.1

This module establishes the dyadic-average impossibility lemma and disproves the surjectivity
claim of Theorem 2.1 in Akshay S. Rane, *A note on the 2-dual space of `L^p[0, 1]`*,
`arXiv:2106.04394v1` (`main.tex`, lines 218--264): for every
`2 ≤ p < ∞` with Hölder conjugate `q` (in particular `p = 2, q = 2`), the canonical inner-product
`2`-functional `f(x, y) = ∫_0^1 x(u) y(u) du` belongs to the `(2, 1)`-dual of `L^p[0, 1]` with
norm `1`, yet admits no measurable integral kernel representation; consequently
`lpKernelSpaceToBilinLI p q hp` is not surjective.

## Main declarations

* `Papers.arxiv_2106_04394.ae_eq_of_forall_indicator_integral_eq`: `L^1`-uniqueness from
  indicator pairings on `[0, 1]`.
* `Papers.arxiv_2106_04394.dyadicUnitSubinterval`,
  `Papers.arxiv_2106_04394.measurableSet_dyadicUnitSubinterval`,
  `Papers.arxiv_2106_04394.not_exists_kernel_dyadic_averages_at`:
  non-existence of an integrable kernel reproducing a Dirac mass on all dyadic subintervals.
* `Papers.arxiv_2106_04394.innerProductCLM`,
  `Papers.arxiv_2106_04394.innerProductTwoFunctional`,
  `Papers.arxiv_2106_04394.innerProductTwoFunctional_apply`,
  `Papers.arxiv_2106_04394.norm_innerProductTwoFunctional`,
  `Papers.arxiv_2106_04394.not_exists_kernel_innerProductTwoFunctional`,
  `Papers.arxiv_2106_04394.not_exists_kernel_innerProductTwoFunctional_two`,
  `Papers.arxiv_2106_04394.not_surjective_lpKernelSpaceToBilinLI`,
  `Papers.arxiv_2106_04394.not_surjective_lpKernelSpaceToBilinLI_two`:
  disproof of surjectivity of `lpKernelSpaceToBilinLI` for `2 ≤ p < ∞` and at `p = 2, q = 2`.

## Source correspondence

* Section 2, Theorem 2.1 (`main.tex`, lines 218--264): counterexample to bijectivity (lines
  249--250) and non-surjectivity of `lpKernelSpaceToBilinLI p q hp` for `2 ≤ p < ∞`.

## Formalization Notes

* Theorem 2.1 (`main.tex`, lines 218--264) asserts that the kernel representation map from
  `Y_{[0,1] \times [0,1]}^q` to the `(2, 1)`-dual space of `(L^p[0, 1], ‖·‖_p)` is bijective for
  `1 < p < ∞` (writing `θ(u, v) = z(x(u))(v)` in line 250). For every `2 ≤ p < ∞` (in particular
  `p = 2, q = 2`), `innerProductTwoFunctional` has norm `1` in the `(2, 1)`-dual yet has no
  measurable kernel representation (`not_exists_kernel_innerProductTwoFunctional`,
  `not_surjective_lpKernelSpaceToBilinLI`, `not_surjective_lpKernelSpaceToBilinLI_two`).
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2106_04394

private lemma unitInterval_volume_univ' : (volume : Measure I) univ = 1 := by
  simp

private lemma norm_unitInterval_one' (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ‖(memLp_const (p := p) (μ := (volume : Measure I)) (1 : ℝ)).toLp (fun _ : I ↦ (1 : ℝ))‖ =
      1 := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hne : (volume : Measure I) ≠ 0 := fun h0 ↦ by
    have h1 := unitInterval_volume_univ'
    rw [h0] at h1
    simp at h1
  rw [Lp.norm_toLp, eLpNorm_const _ hp0 hne]
  simp

/-! ### Dyadic-Average Impossibility and Non-Surjectivity in Theorem 2.1 -/

section CounterexampleTheorem21

/-- If `f` is strongly measurable and `g` is integrable on `I = [0, 1]`, and `∫ v, f v * 1_B v =
∫ v, g v * 1_B v` for every measurable `B ⊆ I`, then `f =ᵐ[volume] g`. -/
theorem ae_eq_of_forall_indicator_integral_eq {f g : I → ℝ}
    (hf : StronglyMeasurable f) (hg : Integrable g volume)
    (heq : ∀ B : Set I, MeasurableSet B →
      ∫ v : I, f v * B.indicator 1 v = ∫ v : I, g v * B.indicator 1 v) :
    f =ᵐ[volume] g := by
  let g' : I → ℝ := hg.aestronglyMeasurable.mk g
  have hg'_sm : StronglyMeasurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk
  have hg'_ae : g =ᵐ[volume] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hg'_int : Integrable g' volume := hg.congr hg'_ae
  have heq' : ∀ B : Set I, MeasurableSet B →
      ∫ v : I, f v * B.indicator 1 v = ∫ v : I, g' v * B.indicator 1 v := by
    intro B hB
    rw [heq B hB]
    refine integral_congr_ae (hg'_ae.mono fun v hv ↦ by dsimp only; rw [hv])
  have hle : ∀ᵐ v ∂(volume : Measure I), f v ≤ g' v := by
    let B : ℕ → Set I := fun n ↦ { v : I | 0 ≤ f v - g' v ∧ f v - g' v ≤ (n : ℝ) }
    have hBm : ∀ n : ℕ, MeasurableSet (B n) := fun n ↦
      (measurableSet_le measurable_const (hf.measurable.sub hg'_sm.measurable)).inter
        (measurableSet_le (hf.measurable.sub hg'_sm.measurable) measurable_const)
    have hBn_ae : ∀ n : ℕ, ∀ᵐ v ∂(volume.restrict (B n)), f v - g' v = 0 := by
      intro n
      have hsub_int : IntegrableOn (f - g') (B n) volume := by
        refine IntegrableOn.of_bound (measure_lt_top volume (B n))
          (hf.sub hg'_sm).aestronglyMeasurable (n : ℝ) ?_
        filter_upwards [ae_restrict_mem (hBm n)] with v hv
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hv.1]
        exact hv.2
      have hf_int : IntegrableOn f (B n) volume :=
        (hsub_int.add hg'_int.integrableOn).congr_fun (fun v _ ↦ by simp) (hBm n)
      have hint0 : ∫ v in B n, (f v - g' v) = 0 := by
        rw [integral_sub hf_int hg'_int.integrableOn,
          ← integral_indicator (hBm n), ← integral_indicator (hBm n)]
        have h1 : (∫ v : I, (B n).indicator f v) = ∫ v : I, f v * (B n).indicator 1 v := by
          refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
          by_cases hv : v ∈ B n <;> simp [hv]
        have h2 : (∫ v : I, (B n).indicator g' v) = ∫ v : I, g' v * (B n).indicator 1 v := by
          refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
          by_cases hv : v ∈ B n <;> simp [hv]
        rw [h1, h2, heq' (B n) (hBm n), sub_self]
      exact (integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem (hBm n) fun v hv ↦ hv.1) hsub_int).mp hint0
    have hunion : ∀ᵐ v ∂(volume.restrict (⋃ n : ℕ, B n)), f v - g' v = 0 :=
      (ae_restrict_iUnion_iff (s := B) (fun v ↦ f v - g' v = 0)).mpr hBn_ae
    filter_upwards [ae_imp_of_ae_restrict hunion] with v hv
    by_contra hlt; push Not at hlt
    obtain ⟨n, hn⟩ := exists_nat_ge (f v - g' v)
    have hvB : v ∈ ⋃ m : ℕ, B m := mem_iUnion.mpr ⟨n, sub_nonneg.mpr hlt.le, hn⟩
    linarith [hv hvB]
  have hge : ∀ᵐ v ∂(volume : Measure I), g' v ≤ f v := by
    let C : ℕ → Set I := fun n ↦ { v : I | 0 ≤ g' v - f v ∧ g' v - f v ≤ (n : ℝ) }
    have hCm : ∀ n : ℕ, MeasurableSet (C n) := fun n ↦
      (measurableSet_le measurable_const (hg'_sm.measurable.sub hf.measurable)).inter
        (measurableSet_le (hg'_sm.measurable.sub hf.measurable) measurable_const)
    have hCn_ae : ∀ n : ℕ, ∀ᵐ v ∂(volume.restrict (C n)), g' v - f v = 0 := by
      intro n
      have hsub_int : IntegrableOn (g' - f) (C n) volume := by
        refine IntegrableOn.of_bound (measure_lt_top volume (C n))
          (hg'_sm.sub hf).aestronglyMeasurable (n : ℝ) ?_
        filter_upwards [ae_restrict_mem (hCm n)] with v hv
        rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg hv.1]
        exact hv.2
      have hf_int : IntegrableOn f (C n) volume :=
        (hg'_int.integrableOn.sub hsub_int).congr_fun (fun v _ ↦ by simp) (hCm n)
      have hint0 : ∫ v in C n, (g' v - f v) = 0 := by
        rw [integral_sub hg'_int.integrableOn hf_int,
          ← integral_indicator (hCm n), ← integral_indicator (hCm n)]
        have h1 : (∫ v : I, (C n).indicator g' v) = ∫ v : I, g' v * (C n).indicator 1 v := by
          refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
          by_cases hv : v ∈ C n <;> simp [hv]
        have h2 : (∫ v : I, (C n).indicator f v) = ∫ v : I, f v * (C n).indicator 1 v := by
          refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
          by_cases hv : v ∈ C n <;> simp [hv]
        rw [h1, h2, heq' (C n) (hCm n), sub_self]
      exact (integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem (hCm n) fun v hv ↦ hv.1) hsub_int).mp hint0
    have hunion : ∀ᵐ v ∂(volume.restrict (⋃ n : ℕ, C n)), g' v - f v = 0 :=
      (ae_restrict_iUnion_iff (s := C) (fun v ↦ g' v - f v = 0)).mpr hCn_ae
    filter_upwards [ae_imp_of_ae_restrict hunion] with v hv
    by_contra hlt; push Not at hlt
    obtain ⟨n, hn⟩ := exists_nat_ge (g' v - f v)
    have hvC : v ∈ ⋃ m : ℕ, C m := mem_iUnion.mpr ⟨n, sub_nonneg.mpr hlt.le, hn⟩
    linarith [hv hvC]
  filter_upwards [hle, hge, hg'_ae] with v h1 h2 h3
  exact (le_antisymm h1 h2).trans h3.symm

/-- Closed dyadic subinterval `[k / 2^m, (k + 1) / 2^m] ∩ [0, 1]` inside `I = [0, 1]`. -/
def dyadicUnitSubinterval (m k : ℕ) : Set I :=
  Subtype.val ⁻¹' Icc ((k : ℝ) / (2 : ℝ) ^ m) (((k : ℝ) + 1) / (2 : ℝ) ^ m)

theorem measurableSet_dyadicUnitSubinterval (m k : ℕ) :
    MeasurableSet (dyadicUnitSubinterval m k) :=
  measurableSet_Icc.preimage measurable_subtype_coe

private lemma volume_dyadicUnitSubinterval_le (m k : ℕ) :
    (volume : Measure I) (dyadicUnitSubinterval m k) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
  have hemb : MeasurableEmbedding (Subtype.val : I → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Icc
  have hcomap : (volume : Measure I) (dyadicUnitSubinterval m k) =
      volume (Subtype.val '' dyadicUnitSubinterval m k) :=
    hemb.comap_apply volume (dyadicUnitSubinterval m k)
  rw [hcomap]
  have hsub : Subtype.val '' dyadicUnitSubinterval m k ⊆
      Icc ((k : ℝ) / (2 : ℝ) ^ m) (((k : ℝ) + 1) / (2 : ℝ) ^ m) := image_preimage_subset _ _
  calc volume (Subtype.val '' dyadicUnitSubinterval m k)
      ≤ volume (Icc ((k : ℝ) / (2 : ℝ) ^ m) (((k : ℝ) + 1) / (2 : ℝ) ^ m)) :=
        measure_mono hsub
    _ = ENNReal.ofReal ((((k : ℝ) + 1) / (2 : ℝ) ^ m) - ((k : ℝ) / (2 : ℝ) ^ m)) :=
        Real.volume_Icc
    _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
        congr 1; ring_nf; rw [one_div, inv_pow]

private lemma iUnion_dyadicUnitSubinterval (m : ℕ) :
    (⋃ k ∈ Finset.range (2 ^ m), dyadicUnitSubinterval m k) = univ := by
  ext u
  simp only [mem_iUnion, Finset.mem_range, mem_univ, iff_true]
  have hu0 : 0 ≤ (u : ℝ) := u.2.1
  have hu1 : (u : ℝ) ≤ 1 := u.2.2
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  let k := min (Nat.floor ((u : ℝ) * (2 : ℝ) ^ m)) (2 ^ m - 1)
  have hk_lt : k < 2 ^ m :=
    Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt (by positivity) one_pos)
  refine ⟨k, hk_lt, ?_, ?_⟩
  · rw [div_le_iff₀ hpow_pos]
    have hmin : (k : ℝ) ≤ (Nat.floor ((u : ℝ) * (2 : ℝ) ^ m) : ℝ) :=
      Nat.cast_le.mpr (Nat.min_le_left _ _)
    exact hmin.trans (Nat.floor_le (mul_nonneg hu0 hpow_pos.le))
  · rw [le_div_iff₀ hpow_pos]
    rcases le_total (Nat.floor ((u : ℝ) * (2 : ℝ) ^ m)) (2 ^ m - 1) with hle | hge
    · have hk_eq : k = Nat.floor ((u : ℝ) * (2 : ℝ) ^ m) := Nat.min_eq_left hle
      rw [hk_eq]
      exact (Nat.lt_floor_add_one _).le
    · have hk_eq : k = 2 ^ m - 1 := Nat.min_eq_right hge
      have hcast : ((2 ^ m - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ m := by
        have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        rw [Nat.cast_sub h1]; push_cast; ring
      rw [hk_eq, hcast]
      exact mul_le_of_le_one_left hpow_pos.le hu1

private lemma aedisjoint_dyadicUnitSubinterval (m : ℕ) {j k : ℕ} (hjk : j ≠ k) :
    AEDisjoint (volume : Measure I) (dyadicUnitSubinterval m j) (dyadicUnitSubinterval m k) := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  by_cases hbound : max j k ≤ 2 ^ m
  · have hsub : (dyadicUnitSubinterval m j ∩ dyadicUnitSubinterval m k : Set I) ⊆
        ({⟨((max j k : ℕ) : ℝ) / (2 : ℝ) ^ m,
          ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hbound) hpow_pos.le⟩⟩} : Set I) := by
      intro u ⟨huj, huk⟩
      simp only [dyadicUnitSubinterval, mem_preimage, mem_Icc] at huj huk
      rw [mem_singleton_iff]; ext; dsimp only
      rcases Nat.lt_or_gt_of_ne hjk with hlt | hgt
      · have hmax : max j k = k := Nat.max_eq_right hlt.le
        have hjk1 : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hlt
        rw [hmax]
        exact le_antisymm (huj.2.trans (div_le_div_of_nonneg_right hjk1 hpow_pos.le)) huk.1
      · have hmax : max j k = j := Nat.max_eq_left hgt.le
        have hkj1 : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
        rw [hmax]
        exact le_antisymm (huk.2.trans (div_le_div_of_nonneg_right hkj1 hpow_pos.le)) huj.1
    exact measure_mono_null hsub (measure_singleton _)
  · push Not at hbound
    have hempty : dyadicUnitSubinterval m j ∩ dyadicUnitSubinterval m k = ∅ := by
      ext u; simp only [dyadicUnitSubinterval, mem_inter_iff, mem_preimage, mem_Icc,
        mem_empty_iff_false, iff_false, not_and, and_imp]
      intro huj1 _ huk1 _
      have hu1 : (u : ℝ) ≤ 1 := u.2.2
      have h1 : 2 ^ m + 1 ≤ max j k := hbound
      have h2 : (2 ^ m : ℝ) + 1 ≤ (max j k : ℕ) := by exact_mod_cast h1
      rcases le_max_iff.mp (le_rfl : max j k ≤ max j k) with hj | hk
      · have hj' : (max j k : ℕ) = j := le_antisymm hj (le_max_left _ _)
        rw [hj'] at h2
        have : (j : ℝ) / (2 : ℝ) ^ m ≤ 1 := huj1.trans hu1
        rw [div_le_one hpow_pos] at this; linarith
      · have hk' : (max j k : ℕ) = k := le_antisymm hk (le_max_right _ _)
        rw [hk'] at h2
        have : (k : ℝ) / (2 : ℝ) ^ m ≤ 1 := huk1.trans hu1
        rw [div_le_one hpow_pos] at this; linarith
    simp [AEDisjoint, hempty]

private lemma card_dyadic_mem_le_two (m : ℕ) (v : I) :
    ((Finset.range (2 ^ m)).filter
      fun k : ℕ ↦ (k : ℝ) / (2 : ℝ) ^ m ≤ (v : ℝ) ∧ (v : ℝ) ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ m).card ≤
      2 := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  let n₀ := Nat.floor ((v : ℝ) * (2 : ℝ) ^ m)
  have hsub : ((Finset.range (2 ^ m)).filter
      fun k : ℕ ↦ (k : ℝ) / (2 : ℝ) ^ m ≤ (v : ℝ) ∧ (v : ℝ) ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ m) ⊆
      {n₀, n₀ - 1} := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨_, hk1, hk2⟩ := hk
    rw [div_le_iff₀ hpow_pos] at hk1
    rw [le_div_iff₀ hpow_pos] at hk2
    have hle_n₀ : k ≤ n₀ := Nat.le_floor hk1
    have hn₀_le : n₀ ≤ k + 1 := by
      by_contra hgt; push Not at hgt
      have h1 : k + 2 ≤ n₀ := hgt
      have h2 : ((k + 2 : ℕ) : ℝ) ≤ (v : ℝ) * (2 : ℝ) ^ m :=
        (Nat.cast_le.mpr h1).trans (Nat.floor_le (mul_nonneg v.2.1 hpow_pos.le))
      push_cast at h2; linarith
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

private lemma setIntegral_union_ae {g : I → ℝ} {s t : Set I}
    (hd : AEDisjoint (volume : Measure I) s t)
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hg : Integrable g volume) :
    ∫ u in s ∪ t, g u = (∫ u in s, g u) + ∫ u in t, g u := by
  have h1 : ∫ u in s ∪ t, g u = (∫ u in s \ t, g u) + ∫ u in t, g u := by
    rw [← Set.sdiff_union_self,
      setIntegral_union disjoint_sdiff_self_left ht hg.integrableOn hg.integrableOn]
  have h2 : ∫ u in s, g u = (∫ u in s \ t, g u) + ∫ u in s ∩ t, g u := by
    conv_lhs => rw [← Set.sdiff_union_inter s t]
    exact setIntegral_union disjoint_sdiff_inter (hs.inter ht) hg.integrableOn hg.integrableOn
  have h3 : ∫ u in s ∩ t, g u = 0 := setIntegral_measure_zero _ hd
  linarith

private lemma setIntegral_biUnion_finset_ae {g : I → ℝ} (S : Finset ℕ) (f : ℕ → Set I)
    (hf : ∀ k ∈ S, MeasurableSet (f k))
    (hd : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → AEDisjoint (volume : Measure I) (f j) (f k))
    (hg : Integrable g volume) :
    ∫ u in ⋃ k ∈ S, f k, g u = ∑ k ∈ S, ∫ u in f k, g u := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      have hdisj : AEDisjoint (volume : Measure I) (f a) (⋃ k ∈ s, f k) := by
        rw [AEDisjoint, Set.inter_iUnion₂]
        refine (measure_biUnion_null_iff (Finset.countable_toSet s)).mpr fun k hk ↦ ?_
        have hak : a ≠ k := fun h ↦ ha (h ▸ hk)
        exact hd a (Finset.mem_insert_self a s) k (Finset.mem_insert_of_mem hk) hak
      rw [setIntegral_union_ae hdisj (hf a (Finset.mem_insert_self a s))
        (Finset.measurableSet_biUnion s fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)) hg,
        ih (fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))
          (fun j hj k hk hjk ↦
            hd j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hjk)]

/-- No function `g : I → ℝ` with `∫ u : I, g u = 1` can reproduce the Dirac mass at `v₀ : I` on
all dyadic subintervals `dyadicUnitSubinterval m k` (`k < 2 ^ m`). -/
theorem not_exists_kernel_dyadic_averages_at (v₀ : I) {g : I → ℝ} (hg_one : ∫ u : I, g u = 1)
    (hg_dyadic : ∀ (m k : ℕ), k < 2 ^ m →
      ∫ u in dyadicUnitSubinterval m k, g u = (dyadicUnitSubinterval m k).indicator 1 v₀) :
    False := by
  classical
  have hint : Integrable g volume := by
    by_contra hnot; rw [integral_undef hnot] at hg_one; exact zero_ne_one hg_one
  let bad : ℕ → Set I := fun m ↦
    ⋃ k ∈ (Finset.range (2 ^ m)).filter (fun k ↦ v₀ ∈ dyadicUnitSubinterval m k),
      dyadicUnitSubinterval m k
  have hbad_meas : ∀ m : ℕ, MeasurableSet (bad m) := fun m ↦
    Finset.measurableSet_biUnion _ fun k _ ↦ measurableSet_dyadicUnitSubinterval m k
  have hbad_int : ∀ m : ℕ, ∫ u in bad m, g u = 1 := by
    intro m
    let goodF := (Finset.range (2 ^ m)).filter (fun k ↦ v₀ ∉ dyadicUnitSubinterval m k)
    let badF := (Finset.range (2 ^ m)).filter (fun k ↦ v₀ ∈ dyadicUnitSubinterval m k)
    let goodS : Set I := ⋃ k ∈ goodF, dyadicUnitSubinterval m k
    have hunion : goodS ∪ bad m = univ := by
      ext u; simp only [goodS, bad, goodF, mem_union, mem_iUnion, Finset.mem_filter,
        mem_univ, iff_true]
      have hu : u ∈ ⋃ k ∈ Finset.range (2 ^ m), dyadicUnitSubinterval m k := by
        rw [iUnion_dyadicUnitSubinterval]; exact mem_univ u
      simp only [mem_iUnion, Finset.mem_range] at hu
      obtain ⟨k, hk, huk⟩ := hu
      by_cases hv : v₀ ∈ dyadicUnitSubinterval m k
      · exact Or.inr ⟨k, ⟨Finset.mem_range.mpr hk, hv⟩, huk⟩
      · exact Or.inl ⟨k, ⟨Finset.mem_range.mpr hk, hv⟩, huk⟩
    have hdisj : AEDisjoint (volume : Measure I) goodS (bad m) := by
      have hsub : goodS ∩ bad m ⊆
          ⋃ j ∈ goodF, ⋃ k ∈ badF, dyadicUnitSubinterval m j ∩ dyadicUnitSubinterval m k := by
        intro u ⟨h1, h2⟩
        simp only [goodS, bad, mem_iUnion] at h1 h2 ⊢
        obtain ⟨j, hj, huj⟩ := h1
        obtain ⟨k, hk, huk⟩ := h2
        exact ⟨j, hj, k, hk, huj, huk⟩
      refine measure_mono_null hsub ?_
      refine (measure_biUnion_null_iff (Finset.countable_toSet goodF)).mpr fun j hj ↦ ?_
      refine (measure_biUnion_null_iff (Finset.countable_toSet badF)).mpr fun k hk ↦ ?_
      have hjk : j ≠ k := by
        intro h; subst h
        exact (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2
      exact aedisjoint_dyadicUnitSubinterval m hjk
    have hgood_zero : ∫ u in goodS, g u = 0 := by
      rw [setIntegral_biUnion_finset_ae goodF (fun k ↦ dyadicUnitSubinterval m k)
        (fun k _ ↦ measurableSet_dyadicUnitSubinterval m k)
        (fun j _ k _ hjk ↦ aedisjoint_dyadicUnitSubinterval m hjk) hint]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk_range : k < 2 ^ m := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
      have hkv : v₀ ∉ dyadicUnitSubinterval m k := (Finset.mem_filter.mp hk).2
      rw [hg_dyadic m k hk_range, indicator_of_notMem hkv]
    have hsplit : ∫ u : I, g u = (∫ u in goodS, g u) + ∫ u in bad m, g u := by
      rw [← setIntegral_univ, ← hunion,
        setIntegral_union_ae hdisj
          (Finset.measurableSet_biUnion goodF fun k _ ↦ measurableSet_dyadicUnitSubinterval m k)
          (hbad_meas m) hint]
    linarith [hg_one, hgood_zero, hsplit]
  have hvol_tendsto : Tendsto (fun m : ℕ ↦ (volume : Measure I) (bad m)) atTop (nhds 0) := by
    have h0 : Tendsto (fun _ : ℕ ↦ (0 : ℝ≥0∞)) atTop (nhds 0) := tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (h := fun m : ℕ ↦ (2 : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ m))
      h0 ?_ (fun _ ↦ bot_le) (fun m ↦ ?_)
    · have hreal : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
      have henn : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ m)) atTop (nhds 0) := by
        simpa using ENNReal.tendsto_ofReal hreal
      simpa using ENNReal.Tendsto.const_mul henn (Or.inr (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
    · let badF := (Finset.range (2 ^ m)).filter (fun k ↦ v₀ ∈ dyadicUnitSubinterval m k)
      have hcard_eq : badF.card = ((Finset.range (2 ^ m)).filter
          fun k : ℕ ↦ (k : ℝ) / (2 : ℝ) ^ m ≤ (v₀ : ℝ) ∧
            (v₀ : ℝ) ≤ ((k : ℝ) + 1) / (2 : ℝ) ^ m).card := by
        congr 1; ext k; simp [badF, dyadicUnitSubinterval]
      calc (volume : Measure I) (bad m)
          ≤ ∑ k ∈ badF, (volume : Measure I) (dyadicUnitSubinterval m k) :=
            measure_biUnion_finset_le _ _
        _ ≤ ∑ _k ∈ badF, ENNReal.ofReal ((1 / 2 : ℝ) ^ m) :=
            Finset.sum_le_sum fun k _ ↦ volume_dyadicUnitSubinterval_le m k
        _ = (badF.card : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by simp
        _ ≤ (2 : ℝ≥0∞) * ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := by
            rw [hcard_eq]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_dyadic_mem_le_two m v₀))
              bot_le
  have hint_tendsto : Tendsto (fun m : ℕ ↦ ∫ u in bad m, g u) atTop (nhds 0) := by
    have hl1 : Tendsto (fun m : ℕ ↦ ∫⁻ u : I, ‖(bad m).indicator g u - 0‖ₑ ∂volume)
        atTop (nhds 0) := by
      have heq : (fun m : ℕ ↦ ∫⁻ u : I, ‖(bad m).indicator g u - 0‖ₑ ∂volume) =
          fun m : ℕ ↦ ∫⁻ u in bad m, ‖g u‖ₑ ∂volume := by
        ext m
        simp_rw [sub_zero, eNorm_indicator_eq_indicator_eNorm]
        exact lintegral_indicator (hbad_meas m) _
      rw [heq]
      exact tendsto_setLIntegral_zero hint.hasFiniteIntegral.ne hvol_tendsto
    have hset := tendsto_setIntegral_of_L1 (fun _ : I ↦ (0 : ℝ)) aestronglyMeasurable_const
      (F := fun m ↦ (bad m).indicator g) (Eventually.of_forall fun m ↦ hint.indicator (hbad_meas m))
      hl1 univ
    simpa [setIntegral_univ, integral_indicator (hbad_meas _)] using hset
  simp_rw [hbad_int] at hint_tendsto
  exact zero_ne_one (tendsto_nhds_unique hint_tendsto tendsto_const_nhds)

private lemma abs_integral_mul_le_of_two_le {p : ℝ≥0∞} (hp2 : 2 ≤ p)
    (x y : Lp ℝ p (volume : Measure I)) :
    |∫ u : I, x u * y u| ≤ ‖x‖ * ‖y‖ := by
  have henorm : ‖∫ u : I, x u * y u‖ₑ ≤ eLpNorm x 2 volume * eLpNorm y 2 volume :=
    TauCeti.enorm_integral_mul_le (p := 2) (q := 2)
  have hx2 : eLpNorm x 2 volume ≤ eLpNorm x p volume := by
    have h := eLpNorm_le_eLpNorm_of_exponent_le (μ := (volume : Measure I))
      (f := (x : I → ℝ)) hp2
    simpa [unitInterval_volume_univ'] using h
  have hy2 : eLpNorm y 2 volume ≤ eLpNorm y p volume := by
    have h := eLpNorm_le_eLpNorm_of_exponent_le (μ := (volume : Measure I))
      (f := (y : I → ℝ)) hp2
    simpa [unitInterval_volume_univ'] using h
  have hfin : eLpNorm x p volume * eLpNorm y p volume ≠ ∞ :=
    ENNReal.mul_ne_top (Lp.eLpNorm_ne_top x) (Lp.eLpNorm_ne_top y)
  have hreal := ENNReal.toReal_mono hfin (henorm.trans (mul_le_mul' hx2 hy2))
  rwa [toReal_eNorm, Real.norm_eq_abs, ENNReal.toReal_mul, ← Lp.norm_def, ← Lp.norm_def] at hreal

/-- Continuous bilinear inner-product form `(x, y) ↦ ∫ u : I, x u * y u` on `L^p[0, 1]`
for `2 ≤ p < ∞`. -/
def innerProductCLM (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p) :
    Lp ℝ p (volume : Measure I) →L[ℝ] Lp ℝ p (volume : Measure I) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (fun x y : Lp ℝ p (volume : Measure I) ↦ ∫ u : I, x u * y u)
      (fun x₁ x₂ y ↦ by
        have h1 : Integrable (fun u : I ↦ x₁ u * y u) volume :=
          ((Lp.memLp x₁).mono_exponent hp2).integrable_mul ((Lp.memLp y).mono_exponent hp2)
        have h2 : Integrable (fun u : I ↦ x₂ u * y u) volume :=
          ((Lp.memLp x₂).mono_exponent hp2).integrable_mul ((Lp.memLp y).mono_exponent hp2)
        rw [← integral_add h1 h2]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add x₁ x₂] with u hu; rw [hu, Pi.add_apply, add_mul])
      (fun c x y ↦ by
        rw [smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c x] with u hu
        rw [hu, Pi.smul_apply, smul_eq_mul, mul_assoc])
      (fun x y₁ y₂ ↦ by
        have h1 : Integrable (fun u : I ↦ x u * y₁ u) volume :=
          ((Lp.memLp x).mono_exponent hp2).integrable_mul ((Lp.memLp y₁).mono_exponent hp2)
        have h2 : Integrable (fun u : I ↦ x u * y₂ u) volume :=
          ((Lp.memLp x).mono_exponent hp2).integrable_mul ((Lp.memLp y₂).mono_exponent hp2)
        rw [← integral_add h1 h2]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add y₁ y₂] with u hu; rw [hu, Pi.add_apply, mul_add])
      (fun c x y ↦ by
        rw [smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c y] with u hu; rw [hu, Pi.smul_apply, smul_eq_mul]; ring))
    1
    (fun x y ↦ by
      rw [LinearMap.mk₂_apply, Real.norm_eq_abs, one_mul]
      exact abs_integral_mul_le_of_two_le hp2 x y)

/-- The canonical inner-product `2`-functional `f(x, y) = ∫ u : I, x u * y u` on `L^p[0, 1]`
for `2 ≤ p < ∞`. -/
def innerProductTwoFunctional (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Lp ℝ p (volume : Measure I)) ℝ :=
  bilinToContinuousMultilinearMap (innerProductCLM p hp2)

@[simp, grind =]
theorem innerProductTwoFunctional_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p)
    (x : Fin 2 → Lp ℝ p (volume : Measure I)) :
    innerProductTwoFunctional p hp2 x = ∫ u : I, (x 0) u * (x 1) u :=
  bilinToContinuousMultilinearMap_apply _ x

/-- The operator norm of `innerProductTwoFunctional p hp2` equals `1` for every `2 ≤ p < ∞`. -/
theorem norm_innerProductTwoFunctional (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p) :
    ‖innerProductTwoFunctional p hp2‖ = 1 := by
  refine le_antisymm
    (ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun x ↦ by
      rw [innerProductTwoFunctional_apply, Real.norm_eq_abs, one_mul, Fin.prod_univ_two]
      exact abs_integral_mul_le_of_two_le hp2 (x 0) (x 1))
    ?_
  let x₁ := (memLp_const (p := p) (μ := (volume : Measure I)) (1 : ℝ)).toLp (fun _ : I ↦ (1 : ℝ))
  have hx₁ : ‖x₁‖ = 1 := norm_unitInterval_one' p
  have hval : innerProductTwoFunctional p hp2 ![x₁, x₁] = 1 := by
    rw [innerProductTwoFunctional_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    have hae : (fun u : I ↦ x₁ u * x₁ u) =ᵐ[volume] fun _ : I ↦ (1 : ℝ) := by
      filter_upwards [(memLp_const (p := p) (μ := (volume : Measure I)) (1 : ℝ)).coeFn_toLp]
        with u hu
      rw [hu, mul_one]
    have hvol1 : Measure.real (volume : Measure I) univ = 1 := by simp [Measure.real]
    rw [integral_congr_ae hae, integral_const, hvol1, smul_eq_mul, mul_one]
  have hle := (innerProductTwoFunctional p hp2).le_opNorm ![x₁, x₁]
  rw [hval, Real.norm_eq_abs, abs_one, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_zero, hx₁, mul_one, mul_one] at hle
  exact hle

/-- **Disproof of kernel representability in Theorem 2.1**: for every `2 ≤ p < ∞` (in particular
`p = 2, q = 2`), the canonical inner-product `2`-functional `innerProductTwoFunctional p hp2` on
`L^p[0, 1]` cannot be represented by any measurable kernel `θ : I × I → ℝ`. -/
theorem not_exists_kernel_innerProductTwoFunctional (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp2 : 2 ≤ p) :
    ¬ ∃ θ : I × I → ℝ, Measurable θ ∧
      ∀ x y : Lp ℝ p (volume : Measure I),
        ∫ v : I, lpKernelIntegral θ x v * y v = innerProductTwoFunctional p hp2 ![x, y] := by
  rintro ⟨θ, hθ_meas, hrep⟩
  have hae_of_lp : ∀ x : Lp ℝ p (volume : Measure I), lpKernelIntegral θ x =ᵐ[volume] x := by
    intro x
    have hf_sm : StronglyMeasurable (lpKernelIntegral θ x) := by
      have hprod : StronglyMeasurable (fun z : I × I ↦ x z.1 * θ (z.1, z.2)) :=
        ((Lp.stronglyMeasurable x).comp_measurable measurable_fst).mul
          (hθ_meas.comp (measurable_fst.prodMk measurable_snd)).stronglyMeasurable
      have heq : lpKernelIntegral θ x = fun v : I ↦ ∫ u : I, x u * θ (u, v) :=
        funext fun v ↦ lpKernelIntegral_def θ x v
      rw [heq]
      exact hprod.integral_prod_left
    refine ae_eq_of_forall_indicator_integral_eq hf_sm ((Lp.memLp x).integrable Fact.out)
      fun B hB ↦ ?_
    let yB := (memLp_indicator_const p hB.nullMeasurableSet (1 : ℝ)
      (Or.inr (measure_ne_top (volume : Measure I) B))).toLp (B.indicator 1)
    have hyB : (yB : I → ℝ) =ᵐ[volume] B.indicator 1 :=
      (memLp_indicator_const p hB.nullMeasurableSet (1 : ℝ)
        (Or.inr (measure_ne_top (volume : Measure I) B))).coeFn_toLp
    have h1 : (∫ v : I, lpKernelIntegral θ x v * B.indicator 1 v) =
        ∫ v : I, lpKernelIntegral θ x v * yB v :=
      integral_congr_ae (hyB.mono fun v hv ↦ by dsimp only; rw [hv])
    have h2 : (∫ v : I, x v * B.indicator 1 v) = ∫ v : I, x v * yB v :=
      integral_congr_ae (hyB.mono fun v hv ↦ by dsimp only; rw [hv])
    rw [h1, h2, hrep x yB, innerProductTwoFunctional_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_zero]
  let x₁ := (memLp_const (p := p) (μ := (volume : Measure I)) (1 : ℝ)).toLp (fun _ : I ↦ (1 : ℝ))
  have hx₁_coe : (x₁ : I → ℝ) =ᵐ[volume] fun _ : I ↦ (1 : ℝ) :=
    (memLp_const (p := p) (μ := (volume : Measure I)) (1 : ℝ)).coeFn_toLp
  have hae_one : ∀ᵐ v ∂(volume : Measure I), ∫ u : I, θ (u, v) = 1 := by
    filter_upwards [hae_of_lp x₁, hx₁_coe] with v hv hv1
    have hcongr : lpKernelIntegral θ x₁ v = ∫ u : I, θ (u, v) := by
      rw [lpKernelIntegral_def]
      refine integral_congr_ae (hx₁_coe.mono fun u hu ↦ by simp [hu])
    rw [← hcongr, hv, hv1]
  have hae_dyad : ∀ (m : ℕ) (k : Fin (2 ^ m)), ∀ᵐ v ∂(volume : Measure I),
      ∫ u in dyadicUnitSubinterval m k.1, θ (u, v) =
        (dyadicUnitSubinterval m k.1).indicator 1 v := by
    intro m k
    have hm := measurableSet_dyadicUnitSubinterval m k.1
    let xmk := (memLp_indicator_const p hm.nullMeasurableSet (1 : ℝ)
      (Or.inr (measure_ne_top (volume : Measure I) _))).toLp
        ((dyadicUnitSubinterval m k.1).indicator 1)
    have hxmk : (xmk : I → ℝ) =ᵐ[volume] (dyadicUnitSubinterval m k.1).indicator 1 :=
      (memLp_indicator_const p hm.nullMeasurableSet (1 : ℝ)
        (Or.inr (measure_ne_top (volume : Measure I) _))).coeFn_toLp
    filter_upwards [hae_of_lp xmk, hxmk] with v hv hvk
    have hcongr : lpKernelIntegral θ xmk v = ∫ u in dyadicUnitSubinterval m k.1, θ (u, v) := by
      rw [lpKernelIntegral_def, ← integral_indicator hm]
      refine integral_congr_ae (hxmk.mono fun u hu ↦ ?_)
      dsimp only; rw [hu]
      by_cases hu' : u ∈ dyadicUnitSubinterval m k.1 <;> simp [hu']
    rw [← hcongr, hv, hvk]
  have hae_all : ∀ᵐ v ∂(volume : Measure I),
      (∫ u : I, θ (u, v) = 1) ∧
        ∀ (m : ℕ) (k : Fin (2 ^ m)),
          ∫ u in dyadicUnitSubinterval m k.1, θ (u, v) =
            (dyadicUnitSubinterval m k.1).indicator 1 v :=
    hae_one.and (ae_all_iff.mpr fun m ↦ ae_all_iff.mpr fun k ↦ hae_dyad m k)
  obtain ⟨v₀, hv₀_one, hv₀_dyad⟩ := hae_all.exists
  exact not_exists_kernel_dyadic_averages_at v₀ hv₀_one fun m k hk ↦ hv₀_dyad m ⟨k, hk⟩

/-- Concrete Hilbert-space specialization (`p = 2, q = 2`) of
`not_exists_kernel_innerProductTwoFunctional`: the `L^2[0, 1]` inner product has `(2, 1)`-dual norm
`1` yet is not induced by any measurable kernel on `[0, 1] × [0, 1]`. -/
theorem not_exists_kernel_innerProductTwoFunctional_two :
    ¬ ∃ θ : I × I → ℝ, Measurable θ ∧
      ∀ x y : Lp ℝ 2 (volume : Measure I),
        ∫ v : I, lpKernelIntegral θ x v * y v = innerProductTwoFunctional 2 le_rfl ![x, y] :=
  not_exists_kernel_innerProductTwoFunctional 2 le_rfl

/-- **Disproof of surjectivity in Theorem 2.1**: for every `2 ≤ p < ∞` with Hölder conjugate `q`,
the canonical isometric linear embedding `lpKernelSpaceToBilinLI p q hp` from
`Y_{[0,1] \times [0,1]}^q` into the `(2, 1)`-dual space of `L^p[0, 1]` is not surjective. -/
theorem not_surjective_lpKernelSpaceToBilinLI (p q : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    [p.HolderConjugate q] (hp2 : 2 ≤ p) (hp : p ≠ ∞) :
    ¬ Function.Surjective (lpKernelSpaceToBilinLI p q hp) := by
  intro hsurj
  obtain ⟨ζ, hζ⟩ := hsurj (innerProductTwoFunctional p hp2)
  obtain ⟨θ, rfl⟩ := Submodule.Quotient.mk_surjective _ ζ
  have hθ : IsLpKernel p q θ.1 := (mem_lpKernelSubmodule_iff p q).mp θ.2
  refine not_exists_kernel_innerProductTwoFunctional p hp2 ⟨θ.1, hθ.1, fun x y ↦ ?_⟩
  have hcoe : (lpKernelOp p q θ.1 hθ x : I → ℝ) =ᵐ[volume] lpKernelIntegral θ.1 x :=
    coeFn_lpKernelOp θ.1 hθ x
  calc (∫ v : I, lpKernelIntegral θ.1 x v * y v)
      = ∫ v : I, (lpKernelOp p q θ.1 hθ x) v * y v :=
        integral_congr_ae (hcoe.mono fun v hv ↦ by dsimp only; rw [hv])
    _ = lpKernelToBilin p q θ.1 hθ ![x, y] := by
        rw [lpKernelToBilin_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_zero]
    _ = (lpKernelSpaceToBilinLI p q hp (Submodule.Quotient.mk θ)) ![x, y] := by
        rw [lpKernelSpaceToBilinLI_mk]
    _ = innerProductTwoFunctional p hp2 ![x, y] := by rw [hζ]

/-- Concrete Hilbert-space specialization (`p = 2, q = 2`) of
`not_surjective_lpKernelSpaceToBilinLI`. -/
theorem not_surjective_lpKernelSpaceToBilinLI_two :
    ¬ Function.Surjective (lpKernelSpaceToBilinLI 2 2 ENNReal.ofNat_ne_top) :=
  not_surjective_lpKernelSpaceToBilinLI 2 2 le_rfl ENNReal.ofNat_ne_top

end CounterexampleTheorem21

end Papers.arxiv_2106_04394

end
