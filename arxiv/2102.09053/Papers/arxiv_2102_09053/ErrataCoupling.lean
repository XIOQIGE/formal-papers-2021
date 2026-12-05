module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: X. Jessie Jeng, "Estimating The Proportion
   of Signal Variables Under Arbitrary Covariance Dependence", arXiv:2102.09053 (v1),
   https://arxiv.org/abs/2102.09053. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_09053.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Uniform Quantile and Stratified Coupling Infrastructure for Counterexamples

Provides the shared `Uniform(0, 1)` measure `μU` (`μU_def`), standard normal quantile map
`stdNormQuantile`, finite uniform measure `unifFin`, stratified block coordinates `stratCoord`
with general margin parameter `η ∈ (0, 1 / 2]`, Gaussian tail bounds, and subset equivalences
used across `ErrataCounterexamples.lean`, `GeneralStrictErratum.lean`, and
`GeneralNegAtomErratum.lean`.

## Source correspondence

* Supporting probability constructions for counterexamples to unguarded literal statements in
  `Proportion.tex` (`arXiv:2102.09053v1`, Theorem 1 and Lemma 1).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2102_09053

/-! ### 1. Uniform Measure on `(0, 1)` and Standard Normal Quantile Transform -/

/-- Lebesgue measure restricted to `(0, 1)`, forming the `Uniform(0, 1)` probability measure. -/
def μU : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

theorem μU_def : μU = volume.restrict (Set.Ioo (0 : ℝ) 1) := by rfl

theorem isProbabilityMeasure_μU : IsProbabilityMeasure μU :=
  ⟨by rw [μU_def, Measure.restrict_apply_univ, Real.volume_Ioo]; norm_num⟩

theorem μU_real_Iic_of_nonpos {q : ℝ} (hq : q ≤ 0) : μU.real (Set.Iic q) = 0 := by
  have hmt : Set.Iic q ∩ Set.Ioo (0 : ℝ) 1 = ∅ := by
    ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
    intro _ _ _; linarith
  rw [Measure.real, μU_def, Measure.restrict_apply measurableSet_Iic, hmt, measure_empty,
    ENNReal.toReal_zero]

theorem μU_real_Iic_of_one_le {q : ℝ} (hq : 1 ≤ q) : μU.real (Set.Iic q) = 1 := by
  have hsub : Set.Ioo (0 : ℝ) 1 ⊆ Set.Iic q := fun _ hx ↦ hx.2.le.trans hq
  rw [Measure.real, μU_def, Measure.restrict_apply measurableSet_Iic,
    Set.inter_eq_right.mpr hsub, Real.volume_Ioo]; norm_num

theorem μU_real_Iic_eq {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) : μU.real (Set.Iic q) = q := by
  rcases eq_or_lt_of_le hq.1 with rfl | hq0; · exact μU_real_Iic_of_nonpos le_rfl
  rcases eq_or_lt_of_le hq.2 with rfl | hq1; · exact μU_real_Iic_of_one_le le_rfl
  have heq : Set.Iic q ∩ Set.Ioo 0 1 = Set.Ioc 0 q := by
    ext x; exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h2, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h1, h2.trans_lt hq1⟩⟩
  rw [Measure.real, μU_def, Measure.restrict_apply measurableSet_Iic, heq,
    Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hq0.le]

theorem μU_real_Ioo {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    μU.real (Set.Ioo a b) = b - a := by
  rw [Measure.real, μU_def, Measure.restrict_apply measurableSet_Ioo,
    Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo ha hb), Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Standard normal quantile transform `Φ⁻¹(v)` on `(0, 1)`, defaulting to `0` outside. -/
def stdNormQuantile (v : ℝ) : ℝ :=
  if v ∈ Set.Ioo (0 : ℝ) 1 then stdGaussianSurvInv (1 - v) else 0

theorem stdNormQuantile_def (v : ℝ) :
    stdNormQuantile v = if v ∈ Set.Ioo (0 : ℝ) 1 then stdGaussianSurvInv (1 - v) else 0 := by
  rfl

theorem stdNormQuantile_eq {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    stdNormQuantile v = stdGaussianSurvInv (1 - v) := by
  rw [stdNormQuantile_def, ite_eq_left_iff]; exact fun h ↦ absurd hv h

theorem stdNormQuantile_le_iff {v x : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    stdNormQuantile v ≤ x ↔ v ≤ cdf (gaussianReal 0 1) x := by
  rw [stdNormQuantile_eq hv, stdGaussianSurvInv_le_iff ⟨by linarith [hv.2], by linarith [hv.1]⟩,
    stdGaussianSurv_def]; constructor <;> intro h <;> linarith

theorem abs_gt_stdNormQuantile_iff {v t : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    t < |stdNormQuantile v| ↔ v < stdGaussianSurv t ∨ 1 - stdGaussianSurv t < v := by
  have h1v : 1 - v ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  rw [stdNormQuantile_eq hv, lt_abs, lt_stdGaussianSurvInv_iff h1v, lt_neg,
    stdGaussianSurvInv_lt_iff h1v, stdGaussianSurv_neg]
  constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith

theorem measurable_stdNormQuantile : Measurable stdNormQuantile := by
  refine measurable_of_Iic fun x ↦ ?_
  let S := Set.Ioo (0 : ℝ) 1 ∩ Set.Iic (cdf (gaussianReal 0 1) x)
  have hS : MeasurableSet S := measurableSet_Ioo.inter measurableSet_Iic
  by_cases hx : 0 ≤ x
  · rw [show stdNormQuantile ⁻¹' Set.Iic x = S ∪ (Set.Ioo (0 : ℝ) 1)ᶜ from by
      ext v; simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_compl_iff, S]
      by_cases hv : v ∈ Set.Ioo (0 : ℝ) 1
      · simp [hv, stdNormQuantile_le_iff hv]
      · simp [stdNormQuantile_def, hv, hx]]
    exact hS.union measurableSet_Ioo.compl
  · push Not at hx
    rw [show stdNormQuantile ⁻¹' Set.Iic x = S from by
      ext v; simp only [mem_preimage, mem_Iic, mem_inter_iff, S]
      by_cases hv : v ∈ Set.Ioo (0 : ℝ) 1
      · simp [hv, stdNormQuantile_le_iff hv]
      · simp [stdNormQuantile_def, hv, not_le.mpr hx]]
    exact hS

theorem map_stdNormQuantile_μU : μU.map stdNormQuantile = gaussianReal 0 1 := by
  have := isProbabilityMeasure_μU
  have : IsProbabilityMeasure (μU.map stdNormQuantile) :=
    ⟨by rw [Measure.map_apply measurable_stdNormQuantile .univ, preimage_univ, measure_univ]⟩
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
  have heq : stdNormQuantile ⁻¹' Set.Iic x ∩ Set.Ioo 0 1 =
      Set.Iic (cdf (gaussianReal 0 1) x) ∩ Set.Ioo 0 1 := by
    ext v; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨(stdNormQuantile_le_iff h2).mp h1, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨(stdNormQuantile_le_iff h2).mpr h1, h2⟩⟩
  rw [cdf_eq_real, Measure.real, Measure.map_apply measurable_stdNormQuantile measurableSet_Iic,
    μU_def, Measure.restrict_apply (measurable_stdNormQuantile measurableSet_Iic), heq,
    ← Measure.restrict_apply measurableSet_Iic, ← μU_def, ← Measure.real,
    μU_real_Iic_eq ⟨cdf_nonneg _ _, cdf_le_one _ _⟩]

/-! ### 2. Discrete Uniform Measure and Stratified Coupling Coordinates -/

/-- Discrete uniform probability measure on `Fin m`. -/
def unifFin (m : ℕ) : Measure (Fin m) := (ENNReal.ofReal (m : ℝ)⁻¹) • Measure.count

theorem unifFin_def (m : ℕ) : unifFin m = (ENNReal.ofReal (m : ℝ)⁻¹) • Measure.count := by rfl

theorem isProbabilityMeasure_unifFin {m : ℕ} (hm : 0 < m) : IsProbabilityMeasure (unifFin m) :=
  ⟨by
    have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    rw [unifFin_def, smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_natCard,
      Nat.card_fin, ENat.toENNReal_coe, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hmR.ne', ENNReal.ofReal_one]⟩

/-- Cyclically shifted stratified coordinate `((k + j) mod m + r) / m` in `(0, 1)`. -/
def stratCoord (m : ℕ) (j k : Fin m) (r : ℝ) : ℝ :=
  ((((k.1 + j.1) % m : ℕ) : ℝ) + r) / m

theorem stratCoord_def (m : ℕ) (j k : Fin m) (r : ℝ) :
    stratCoord m j k r = ((((k.1 + j.1) % m : ℕ) : ℝ) + r) / m := by rfl

theorem measurable_stratCoord (m : ℕ) (j : Fin m) :
    Measurable (fun kr : Fin m × ℝ ↦ stratCoord m j kr.1 kr.2) := by
  simp_rw [stratCoord_def]
  exact (((measurable_of_countable fun k : Fin m ↦ (((k.1 + j.1) % m : ℕ) : ℝ)).comp
    measurable_fst).add measurable_snd).div_const (m : ℝ)

theorem measurable_stratCoord_comp {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (i : Fin m)
    {k : Ω → Fin m} {r : Ω → ℝ} (hk : Measurable k) (hr : Measurable r) :
    Measurable (fun ω ↦ stratCoord m i (k ω) (r ω)) := by
  simp_rw [stratCoord_def]
  exact (((measurable_of_countable fun a : Fin m ↦ (((a.1 + i.1) % m : ℕ) : ℝ)).comp hk).add
    hr).div_const (m : ℝ)

theorem stratCoord_perm {m : ℕ} (hm : 0 < m) (a : ℕ) :
    Function.Bijective (fun x : Fin m ↦ (⟨(a + x.1) % m, Nat.mod_lt _ hm⟩ : Fin m)) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun x₁ x₂ h ↦ ?_, rfl⟩
  have hmEq : x₁.1 % m = x₂.1 % m := Nat.ModEq.add_left_cancel' a (congrArg Fin.val h)
  rwa [Nat.mod_eq_of_lt x₁.2, Nat.mod_eq_of_lt x₂.2, ← Fin.ext_iff] at hmEq

theorem map_stratCoord_unifFin {m : ℕ} (hm : 0 < m) (j : Fin m) :
    ((unifFin m).prod μU).map (fun kr : Fin m × ℝ ↦ stratCoord m j kr.1 kr.2) = μU := by
  have := isProbabilityMeasure_unifFin hm; have := isProbabilityMeasure_μU
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm; have hmeas := measurable_stratCoord m j
  have : IsProbabilityMeasure (((unifFin m).prod μU).map
      (fun kr : Fin m × ℝ ↦ stratCoord m j kr.1 kr.2)) :=
    ⟨by rw [Measure.map_apply hmeas .univ, preimage_univ, measure_univ]⟩
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x ↦ ?_)
  rw [cdf_eq_real, cdf_eq_real, Measure.real, Measure.map_apply hmeas measurableSet_Iic,
    ← Measure.real]
  have hsum : ((unifFin m).prod μU).real
      ((fun kr : Fin m × ℝ ↦ stratCoord m j kr.1 kr.2) ⁻¹' Set.Iic x) =
      (m : ℝ)⁻¹ * ∑ s : Fin m, μU.real (Set.Iic ((m : ℝ) * x - s.1)) := by
    rw [show (fun kr : Fin m × ℝ ↦ stratCoord m j kr.1 kr.2) ⁻¹' Set.Iic x = ⋃ k ∈ Finset.univ,
        ({k} : Set (Fin m)) ×ˢ {r : ℝ | stratCoord m j k r ≤ x} from by ext ⟨k, r⟩; simp,
      measureReal_biUnion_finset]
    · have h1 : (∑ k : Fin m, ((unifFin m).prod μU).real
          (({k} : Set (Fin m)) ×ˢ {r : ℝ | stratCoord m j k r ≤ x})) =
          ∑ k : Fin m, (m : ℝ)⁻¹ * μU.real {r | stratCoord m j k r ≤ x} :=
        Finset.sum_congr rfl fun k _ ↦ by
          rw [measureReal_def, Measure.prod_prod, ENNReal.toReal_mul, unifFin_def, smul_apply,
            smul_eq_mul, Measure.count_singleton, mul_one, ENNReal.toReal_ofReal (by positivity),
            ← measureReal_def]
      rw [h1, ← Finset.mul_sum]; congr 1
      refine Fintype.sum_bijective (fun k : Fin m ↦ (⟨(k.1 + j.1) % m, Nat.mod_lt _ hm⟩ : Fin m))
        (by simpa [Nat.add_comm] using stratCoord_perm hm j.1) _ _ fun k ↦ by
          congr 1; ext r; simp only [mem_ofPred_eq, mem_Iic, stratCoord_def, div_le_iff₀ hmR]
          constructor <;> intro h <;> linarith
    · exact fun _ _ _ _ hne ↦ disjoint_left.mpr fun _ ⟨h1, _⟩ ⟨h2, _⟩ ↦ hne (by simp_all)
    · exact fun k _ ↦ (measurableSet_singleton k).prod (measurableSet_le (by
        have h : stratCoord m j k = fun r ↦ ((((k.1 + j.1) % m : ℕ) : ℝ) + r) / m :=
          funext (stratCoord_def m j k)
        rw [h]; exact (measurable_const.add measurable_id).div_const _) measurable_const)
  rw [hsum]; rcases le_or_gt x 0 with hx0 | hx0
  · have h0 : ∀ s : Fin m, μU.real (Set.Iic ((m : ℝ) * x - s.1)) = 0 := fun s ↦
      μU_real_Iic_of_nonpos (by nlinarith [show (0 : ℝ) ≤ s.1 from Nat.cast_nonneg _])
    simp [h0, μU_real_Iic_of_nonpos hx0]
  · rcases le_or_gt 1 x with hx1 | hx1
    · have h1 : ∀ s : Fin m, μU.real (Set.Iic ((m : ℝ) * x - s.1)) = 1 := fun s ↦
        μU_real_Iic_of_one_le (by nlinarith [show (s.1 : ℝ) + 1 ≤ m from by exact_mod_cast s.2])
      simp [h1, μU_real_Iic_of_one_le hx1, hmR.ne']
    · rw [μU_real_Iic_eq ⟨hx0.le, hx1.le⟩]; set q := Nat.floor ((m : ℝ) * x)
      have hq_lt : q < m := Nat.cast_lt (α := ℝ).mp
        ((Nat.floor_le (by positivity)).trans_lt (by nlinarith))
      have hq_le : (q : ℝ) ≤ (m : ℝ) * x := Nat.floor_le (by positivity)
      have hq_lt1 : (m : ℝ) * x < (q : ℝ) + 1 := Nat.lt_floor_add_one _
      have hterm : ∀ a : ℕ, μU.real (Set.Iic ((m : ℝ) * x - a)) =
          if a < q then 1 else if a = q then (m : ℝ) * x - q else 0 := fun a ↦ by
        split_ifs with h1 h2
        · exact μU_real_Iic_of_one_le (by linarith [show (a : ℝ) + 1 ≤ q from by exact_mod_cast h1])
        · rw [h2]; exact μU_real_Iic_eq ⟨by linarith, by linarith⟩
        · exact μU_real_Iic_of_nonpos (by
            linarith [show (q : ℝ) + 1 ≤ a from by exact_mod_cast (by omega : q + 1 ≤ a)])
      rw [Fin.sum_univ_eq_sum_range (fun a ↦ μU.real (Set.Iic ((m : ℝ) * x - a)))]
      simp_rw [hterm, Finset.sum_ite, Finset.sum_const, smul_zero, add_zero, nsmul_eq_mul, mul_one]
      have hf1 : ((Finset.range m).filter (· < q)).card = q := by
        rw [show (Finset.range m).filter (· < q) = Finset.range q from by
          ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega, Finset.card_range]
      have hf2 : (((Finset.range m).filter (¬ · < q)).filter (· = q)).card = 1 := by
        rw [show ((Finset.range m).filter (¬ · < q)).filter (· = q) = {q} from by
          ext a; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega,
          Finset.card_singleton]
      rw [hf1, hf2, Nat.cast_one, one_mul]; field_simp [hmR.ne']; ring

theorem hasLaw_stratCoord_unifFin {m : ℕ} (hm : 0 < m) (j : Fin m) :
    HasLaw (fun kr : Fin m × ℝ ↦ stdNormQuantile (stratCoord m j kr.1 kr.2))
      (gaussianReal 0 1) ((unifFin m).prod μU) :=
  ⟨(measurable_stdNormQuantile.comp (measurable_stratCoord m j)).aemeasurable, by
    rw [← Function.comp_def stdNormQuantile,
      ← Measure.map_map measurable_stdNormQuantile (measurable_stratCoord m j),
      map_stratCoord_unifFin hm j, map_stdNormQuantile_μU]⟩

/-! ### 3. Counting and Stratified Empirical Tail-Deviation Bounds -/

theorem shiftFrac_count_lt_le {m : ℕ} (hm : 0 < m) {r b : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b) :
    ((Finset.univ.filter fun s : Fin m ↦ ((s.1 : ℝ) + r) / m < b).card : ℝ) ≤ (m : ℝ) * b + 1 := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hle : (Finset.univ.filter fun s : Fin m ↦ ((s.1 : ℝ) + r) / m < b).card ≤
      Nat.floor ((m : ℝ) * b) + 1 := by
    refine (Finset.card_le_card_of_injOn Fin.val (fun s hs ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.ext h)).trans_eq (Finset.card_range _)
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_range] at hs ⊢
    exact_mod_cast (by linarith [(div_lt_iff₀ hmR).mp hs] : (s.1 : ℝ) < (m : ℝ) * b).trans
      (Nat.lt_floor_add_one ((m : ℝ) * b))
  exact (Nat.cast_le.mpr hle).trans (by push_cast; linarith [Nat.floor_le (mul_nonneg hmR.le hb)])

theorem shiftFrac_count_lt_ge {m : ℕ} (hm : 0 < m) {r b : ℝ} (hr : r < 1) (hb : b ≤ 1) :
    (m : ℝ) * b - 1 ≤
      ((Finset.univ.filter fun s : Fin m ↦ ((s.1 : ℝ) + r) / m < b).card : ℝ) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  by_cases hmb : (m : ℝ) * b < 1
  · linarith [show (0 : ℝ) ≤ ((Finset.univ.filter fun s : Fin m ↦
      ((s.1 : ℝ) + r) / m < b).card : ℝ) from Nat.cast_nonneg _]
  · push Not at hmb
    have hfl_le : Nat.floor ((m : ℝ) * b) ≤ m := Nat.cast_le (α := ℝ).mp
      ((Nat.floor_le (by linarith)).trans (by nlinarith [hmR]))
    have hge : Nat.floor ((m : ℝ) * b) ≤
        (Finset.univ.filter fun s : Fin m ↦ ((s.1 : ℝ) + r) / m < b).card := by
      refine (Finset.card_range (Nat.floor ((m : ℝ) * b))).symm.trans_le
        (Finset.card_le_card_of_injOn (fun a ↦ if ha : a < m then ⟨a, ha⟩ else ⟨0, hm⟩)
          (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ h ↦ ?_))
      · simp only [Finset.mem_coe, Finset.mem_range] at ha; have ham : a < m := ha.trans_le hfl_le
        simp only [ham, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          div_lt_iff₀ hmR]
        linarith [show (a : ℝ) + 1 ≤ Nat.floor ((m : ℝ) * b) from by exact_mod_cast ha,
          Nat.floor_le (by linarith : 0 ≤ (m : ℝ) * b)]
      · simp only [Finset.mem_coe, Finset.mem_range] at ha₁ ha₂
        simpa [ha₁.trans_le hfl_le, ha₂.trans_le hfl_le] using congrArg Fin.val h
    exact (Nat.sub_one_lt_floor ((m : ℝ) * b)).le.trans (by exact_mod_cast hge)

theorem shiftFrac_card_rev {m : ℕ} (hm : 0 < m) (r b : ℝ) :
    (Finset.univ.filter fun s : Fin m ↦ 1 - b < ((s.1 : ℝ) + r) / m).card =
      (Finset.univ.filter fun s : Fin m ↦ ((s.1 : ℝ) + (1 - r)) / m < b).card := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hrev : ∀ s : Fin m, 1 - (((Fin.rev s).1 : ℝ) + r) / m = ((s.1 : ℝ) + (1 - r)) / m :=
    fun s ↦ by rw [Fin.val_rev, Nat.cast_sub s.2, Nat.cast_succ]; field_simp [hmR.ne']; ring
  refine Finset.card_bij (fun s _ ↦ Fin.rev s) (fun s hs ↦ ?_)
    (fun _ _ _ _ h ↦ Fin.rev_injective h) (fun s hs ↦ ⟨Fin.rev s, ?_, Fin.rev_rev s⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    have h1 := hrev (Fin.rev s); rw [Fin.rev_rev] at h1; linarith
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢; linarith [hrev s]

theorem stratCoord_filter_card {m : ℕ} (hm : 0 < m) (k : Fin m) (r : ℝ)
    (P : ℝ → Prop) [DecidablePred P] :
    (Finset.univ.filter fun j : Fin m ↦ P (stratCoord m j k r)).card =
      (Finset.univ.filter fun s : Fin m ↦ P (((s.1 : ℝ) + r) / m)).card := by
  let e : Fin m → Fin m := fun j ↦ ⟨(k.1 + j.1) % m, Nat.mod_lt _ hm⟩
  have he := stratCoord_perm hm k.1
  refine Finset.card_bij (fun j _ ↦ e j) (fun j hj ↦ ?_) (fun _ _ _ _ h ↦ he.1 h) fun s hs ↦ ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    simpa [e, stratCoord_def] using hj
  · obtain ⟨j, rfl⟩ := he.2 s; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
    exact ⟨j, by simpa [e, stratCoord_def] using hs, rfl⟩

theorem stratCoord_mem_Ioo {m : ℕ} (hm : 0 < m) (j k : Fin m) {η r : ℝ}
    (hr : r ∈ Set.Ioo η (1 - η)) :
    stratCoord m j k r ∈ Set.Ioo (η / (m : ℝ)) (1 - η / (m : ℝ)) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hs0 : (0 : ℝ) ≤ ((k.1 + j.1) % m : ℕ) := Nat.cast_nonneg _
  have hs1 : (((k.1 + j.1) % m : ℕ) : ℝ) ≤ (m : ℝ) - 1 := by
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm]; simp
    rw [← hcast]; exact_mod_cast Nat.le_pred_of_lt (Nat.mod_lt _ hm)
  rw [stratCoord_def]; refine ⟨(lt_div_iff₀ hmR).mpr ?_, (div_lt_iff₀ hmR).mpr ?_⟩
  · calc (η / (m : ℝ)) * m = η := div_mul_cancel₀ η hmR.ne'
      _ < _ := by linarith [hr.1]
  · calc _ < ((m : ℝ) - 1) + (1 - η) := by linarith [hr.2]
      _ = (1 - η / (m : ℝ)) * m := by field_simp [hmR.ne']; ring

/-! ### 4. Gaussian Tail Density, Lipschitz, and Stratified `nullStat` Bounds -/

theorem empTailProp_eq_card_filter {p : ℕ} (z : Fin p → ℝ) (t : ℝ) :
    empTailProp z t = (p : ℝ)⁻¹ * ((Finset.univ.filter fun j ↦ t < |z j|).card : ℝ) := by
  rw [empTailProp_def, Finset.card_filter]; push_cast; rfl

theorem one_half_lt_log_two : (1 / 2 : ℝ) < Real.log 2 := by
  have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hexp : Real.exp (1 / 2 : ℝ) < 2 := by
    nlinarith [Real.exp_pos (1 / 2 : ℝ), Real.exp_one_lt_d9]
  linarith [Real.log_lt_log (by positivity) hexp, Real.log_exp (1 / 2 : ℝ)]

theorem gaussianPDFReal_zero_one_le_half (x : ℝ) : gaussianPDFReal 0 1 x ≤ 1 / 2 := by
  rw [gaussianPDFReal_zero_one]
  have h2pi : (2 : ℝ) ≤ Real.sqrt (2 * π) := Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_d4])
  have hexp : Real.exp (-(x ^ 2 / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x])
  exact (mul_le_mul (inv_anti₀ (by norm_num) h2pi) hexp (Real.exp_pos _).le (by positivity)).trans
    (by norm_num)

theorem stdGaussianSurv_lipschitz (x y : ℝ) :
    |stdGaussianSurv x - stdGaussianSurv y| ≤ (1 / 2 : ℝ) * |x - y| := by
  wlog hxy : x ≤ y
  · rw [abs_sub_comm x y, abs_sub_comm (stdGaussianSurv x)]; exact this y x (le_of_not_ge hxy)
  rcases eq_or_lt_of_le hxy with rfl | hlt; · simp
  obtain ⟨c, _, hslope⟩ := exists_hasDerivAt_eq_slope stdGaussianSurv (-gaussianPDFReal 0 1 ·) hlt
    (fun _ _ ↦ continuous_stdGaussianSurv.continuousWithinAt)
    (fun z _ ↦ hasDerivAt_stdGaussianSurv z)
  have h2 := congrArg (· * (y - x)) hslope
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hlt.ne')] at h2
  rw [show stdGaussianSurv x - stdGaussianSurv y = gaussianPDFReal 0 1 c * (y - x) by linarith,
    abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 c), abs_sub_comm x y]
  exact mul_le_mul_of_nonneg_right (gaussianPDFReal_zero_one_le_half c) (abs_nonneg _)

theorem stdGaussianSurv_half_bounds :
    1 / 4 ≤ stdGaussianSurv (1 / 2) ∧ 1 / 9 ≤ 1 - 2 * stdGaussianSurv (1 / 2) := by
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope stdGaussianSurv (-gaussianPDFReal 0 1 ·)
    (by norm_num : (0 : ℝ) < 1 / 2) (fun _ _ ↦ continuous_stdGaussianSurv.continuousWithinAt)
    (fun x _ ↦ hasDerivAt_stdGaussianSurv x)
  rw [stdGaussianSurv_zero, sub_zero] at hslope
  have hdiff : 1 / 2 - stdGaussianSurv (1 / 2) = (1 / 2) * gaussianPDFReal 0 1 c := by
    field_simp [hslope]; linarith
  have hpdf_ge : 1 / 9 ≤ gaussianPDFReal 0 1 c := by
    rw [gaussianPDFReal_zero_one]
    have h2pi : Real.sqrt (2 * π) ≤ 3 :=
      Real.sqrt_le_iff.mpr ⟨by positivity, by linarith [Real.pi_lt_d4]⟩
    have hexp : (1 / 3 : ℝ) ≤ Real.exp (-(c ^ 2 / 2)) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos _) ((Real.exp_le_exp.mpr (show c ^ 2 / 2 ≤ 1 by
        nlinarith [hc.1, hc.2])).trans (by linarith [Real.exp_one_lt_d9]))
    exact (by norm_num : (1 / 9 : ℝ) = 3⁻¹ * (1 / 3)) ▸
      mul_le_mul (inv_anti₀ (by positivity) h2pi) hexp (by norm_num) (by positivity)
  exact ⟨by linarith [gaussianPDFReal_zero_one_le_half c], by linarith⟩

theorem stdGaussianSurv_two_le : stdGaussianSurv 2 ≤ 1 / 10 := by
  refine (stdGaussianSurv_le_half_exp (by norm_num)).trans ?_
  have hexp : Real.exp (-2 ^ 2 / 2) ≤ 1 / 5 := by
    rw [show (-2 ^ 2 / 2 : ℝ) = -(2 : ℝ) by norm_num, Real.exp_neg,
      inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have h2 : (5 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_one_gt_d9]
    linarith
  linarith

theorem measureReal_gaussianReal_Icc_neg_two_two :
    (4 / 5 : ℝ) ≤ (gaussianReal 0 1).real (Set.Icc (-2) 2) := by
  have hcc : (gaussianReal 0 1).real (Set.Icc (-2) 2) =
      cdf (gaussianReal 0 1) 2 - cdf (gaussianReal 0 1) (-2) := by
    simpa using measureReal_gaussianReal_eq_cdf_zero_one (m := 0) one_ne_zero (l := -2) (r := 2)
      (by norm_num) Set.Ioo_subset_Icc_self Subset.rfl
  linarith [stdGaussianSurv_two_le, stdGaussianSurv_eq_cdf_neg 2, stdGaussianSurv_def 2]

theorem stratCoord_block_bounds {m : ℕ} (hm : 0 < m) (k : Fin m) {η r : ℝ} (hη0 : 0 < η)
    (hη12 : η ≤ 1 / 2) (hr : r ∈ Set.Ioo η (1 - η)) {t : ℝ} (ht : 0 < t) :
    let w : Fin m → ℝ := fun j ↦ stdNormQuantile (stratCoord m j k r)
    (stdGaussianSurv t < η / (m : ℝ) → empTailProp w t = 0) ∧
      (η / (m : ℝ) ≤ stdGaussianSurv t →
        |empTailProp w t - 2 * stdGaussianSurv t| ≤ 2 / (m : ℝ)) := by
  intro w; have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hv_mem := fun j : Fin m ↦ stratCoord_mem_Ioo hm j k hr
  have hv01 : ∀ j : Fin m, stratCoord m j k r ∈ Set.Ioo (0 : ℝ) 1 := fun j ↦
    ⟨lt_trans (by positivity) (hv_mem j).1,
     (hv_mem j).2.trans (by linarith [show (0 : ℝ) < η / m by positivity])⟩
  have hiff := fun j : Fin m ↦ abs_gt_stdNormQuantile_iff (t := t) (hv01 j)
  constructor
  · intro hlt; rw [empTailProp_def]
    have h0 : ∀ j : Fin m, ¬ (t < |w j|) := fun j ↦ by
      rw [hiff j]; rintro (h1 | h2) <;> linarith [(hv_mem j).1, (hv_mem j).2]
    simp [h0]
  · intro _
    have hb_le : stdGaussianSurv t ≤ 1 / 2 :=
      (stdGaussianSurv_zero ▸ strictAnti_stdGaussianSurv ht).le
    have hdisj : Disjoint
        (Finset.univ.filter fun j : Fin m ↦ stratCoord m j k r < stdGaussianSurv t)
        (Finset.univ.filter fun j : Fin m ↦ 1 - stdGaussianSurv t < stratCoord m j k r) :=
      Finset.disjoint_left.mpr fun j hj1 hj2 ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2; linarith
    have hunion : (Finset.univ.filter fun j : Fin m ↦ t < |w j|) =
        (Finset.univ.filter fun j : Fin m ↦ stratCoord m j k r < stdGaussianSurv t) ∪
          (Finset.univ.filter fun j : Fin m ↦ 1 - stdGaussianSurv t < stratCoord m j k r) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact hiff j
    have hcard : ((Finset.univ.filter fun j : Fin m ↦ t < |w j|).card : ℝ) =
        ((Finset.univ.filter fun j : Fin m ↦ stratCoord m j k r < stdGaussianSurv t).card : ℝ) +
          ((Finset.univ.filter fun j : Fin m ↦
            1 - stdGaussianSurv t < stratCoord m j k r).card : ℝ) := by
      rw [hunion, Finset.card_union_of_disjoint hdisj]; push_cast; rfl
    have h1 : ((Finset.univ.filter fun j : Fin m ↦
        stratCoord m j k r < stdGaussianSurv t).card : ℝ) ≤ (m : ℝ) * stdGaussianSurv t + 1 := by
      rw [stratCoord_filter_card hm k r (· < stdGaussianSurv t)]
      exact shiftFrac_count_lt_le hm (by linarith [hr.1]) (stdGaussianSurv_nonneg t)
    have h2 : ((Finset.univ.filter fun j : Fin m ↦
        1 - stdGaussianSurv t < stratCoord m j k r).card : ℝ) ≤
        (m : ℝ) * stdGaussianSurv t + 1 := by
      rw [stratCoord_filter_card hm k r (1 - stdGaussianSurv t < ·), shiftFrac_card_rev hm]
      exact shiftFrac_count_lt_le hm (by linarith [hr.2]) (stdGaussianSurv_nonneg t)
    have h3 : (m : ℝ) * stdGaussianSurv t - 1 ≤ ((Finset.univ.filter fun j : Fin m ↦
        stratCoord m j k r < stdGaussianSurv t).card : ℝ) := by
      rw [stratCoord_filter_card hm k r (· < stdGaussianSurv t)]
      exact shiftFrac_count_lt_ge hm (by linarith [hr.2]) (by linarith)
    have h4 : (m : ℝ) * stdGaussianSurv t - 1 ≤ ((Finset.univ.filter fun j : Fin m ↦
        1 - stdGaussianSurv t < stratCoord m j k r).card : ℝ) := by
      rw [stratCoord_filter_card hm k r (1 - stdGaussianSurv t < ·), shiftFrac_card_rev hm]
      exact shiftFrac_count_lt_ge hm (by linarith [hr.1]) (by linarith)
    rw [empTailProp_eq_card_filter, abs_le]
    have hlo : 2 * (m : ℝ) * stdGaussianSurv t - 2 ≤
        ((Finset.univ.filter fun j : Fin m ↦ t < |w j|).card : ℝ) := by linarith
    have hhi : ((Finset.univ.filter fun j : Fin m ↦ t < |w j|).card : ℝ) ≤
        2 * (m : ℝ) * stdGaussianSurv t + 2 := by linarith
    constructor
    · calc -(2 / (m : ℝ)) = (m : ℝ)⁻¹ * (2 * (m : ℝ) * stdGaussianSurv t - 2) -
            2 * stdGaussianSurv t := by field_simp [hmR.ne']; ring
        _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hmR.le)]
    · calc (m : ℝ)⁻¹ * _ - 2 * stdGaussianSurv t ≤
            (m : ℝ)⁻¹ * (2 * (m : ℝ) * stdGaussianSurv t + 2) - 2 * stdGaussianSurv t := by
            linarith [mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hmR.le)]
        _ = 2 / (m : ℝ) := by field_simp [hmR.ne']; ring

theorem strat_block_ratio_le {m : ℕ} (hm : 0 < m) (k : Fin m) {η r : ℝ} (hη0 : 0 < η)
    (hη12 : η ≤ 1 / 2) (hr : r ∈ Set.Ioo η (1 - η)) {t : ℝ} (ht : 0 < t) :
    let w : Fin m → ℝ := fun j ↦ stdNormQuantile (stratCoord m j k r)
    |empTailProp w t - 2 * stdGaussianSurv t| / Real.sqrt (stdGaussianSurv t) ≤
      2 / Real.sqrt (η * m) := by
  intro w; have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsqrtη : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη0
  have hsqrtm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmR
  have hsqrt_eq : Real.sqrt (η * m) = Real.sqrt η * Real.sqrt m := Real.sqrt_mul hη0.le m
  obtain ⟨hz, hd⟩ := stratCoord_block_bounds hm k hη0 hη12 hr ht
  rcases lt_or_ge (stdGaussianSurv t) (η / (m : ℝ)) with hlt | hge
  · rw [hz hlt, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg zero_le_two
        (stdGaussianSurv_nonneg t)), mul_div_assoc, Real.div_sqrt]
    have hsq : Real.sqrt (stdGaussianSurv t) ≤ Real.sqrt η / Real.sqrt m :=
      (Real.sqrt_le_sqrt hlt.le).trans_eq (Real.sqrt_div hη0.le _)
    have hη_sq : Real.sqrt η * Real.sqrt η ≤ 1 := by
      rw [Real.mul_self_sqrt hη0.le]; linarith
    calc 2 * Real.sqrt (stdGaussianSurv t) ≤ 2 * (Real.sqrt η / Real.sqrt m) := by gcongr
      _ = 2 * Real.sqrt η / Real.sqrt m := by ring
      _ ≤ (2 / Real.sqrt η) / Real.sqrt m := by
          gcongr; rw [le_div_iff₀ hsqrtη]; nlinarith
      _ = 2 / Real.sqrt (η * m) := by rw [hsqrt_eq]; ring
  · have hrt : Real.sqrt η / Real.sqrt m ≤ Real.sqrt (stdGaussianSurv t) := by
      rw [← Real.sqrt_div hη0.le]; exact Real.sqrt_le_sqrt hge
    calc |empTailProp w t - 2 * stdGaussianSurv t| / Real.sqrt (stdGaussianSurv t)
        ≤ (2 / (m : ℝ)) / (Real.sqrt η / Real.sqrt m) :=
          div_le_div₀ (by positivity) (hd hge) (by positivity) hrt
      _ = 2 / Real.sqrt (η * m) := by
          rw [hsqrt_eq]; field_simp [hmR.ne', hsqrtη.ne', hsqrtm.ne']
          exact Real.sq_sqrt hmR.le

private lemma mul_div_sqrt_eta_le {m p : ℕ} (hm : 0 < m) (hmp : m ≤ p) {η x : ℝ} (hη : 0 < η)
    (hx : x ≤ 2 / Real.sqrt (η * m)) : ((m : ℝ) / p) * x ≤ 2 / Real.sqrt (η * p) := by
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr (hm.trans_le hmp)
  have hsqrtm := Real.sqrt_pos.mpr hmR; have hsqrtp := Real.sqrt_pos.mpr hpR
  have hsqrtη := Real.sqrt_pos.mpr hη
  calc ((m : ℝ) / p) * x ≤ ((m : ℝ) / p) * (2 / Real.sqrt (η * m)) :=
        mul_le_mul_of_nonneg_left hx (by positivity)
    _ = (2 / Real.sqrt η) * (Real.sqrt m / p) := by
        rw [Real.sqrt_mul hη.le]; field_simp [hpR.ne', hsqrtη.ne', hsqrtm.ne']
        exact (Real.sq_sqrt hmR.le).symm
    _ ≤ (2 / Real.sqrt η) * (Real.sqrt p / p) := by gcongr
    _ = 2 / Real.sqrt (η * p) := by
        rw [Real.sqrt_mul hη.le]; field_simp [hpR.ne', hsqrtη.ne', hsqrtp.ne']
        exact Real.sq_sqrt hpR.le

theorem stratCoord_split_nullStat_le {p : ℕ} (hp : 0 < p) {I₁ : Finset (Fin p)}
    (hI1 : 0 < I₁.card) (hI0 : 0 < (I₁ᶜ : Finset (Fin p)).card)
    (k₀ : Fin (I₁ᶜ : Finset (Fin p)).card) (k₁ : Fin I₁.card) {η r : ℝ} (hη0 : 0 < η)
    (hη12 : η ≤ 1 / 2) (hr : r ∈ Set.Ioo η (1 - η)) {w : Fin p → ℝ}
    (hw0 : ∀ i, w (subsetEnum (I₁ᶜ) i) =
      stdNormQuantile (stratCoord (I₁ᶜ : Finset (Fin p)).card i k₀ r))
    (hw1 : ∀ i, w (subsetEnum I₁ i) = stdNormQuantile (stratCoord I₁.card i k₁ r)) :
    nullStat w (thetaBoundingFun (1 / 2)) ≤ ENNReal.ofReal (4 / Real.sqrt (η * p)) := by
  rw [nullStat_le_ofReal_iff (by positivity)]; intro t ht
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hsplit : empTailProp w t - 2 * stdGaussianSurv t =
      (((I₁ᶜ : Finset (Fin p)).card : ℝ) / p) *
        (empTailProp (fun i ↦ w (subsetEnum (I₁ᶜ) i)) t - 2 * stdGaussianSurv t) +
      ((I₁.card : ℝ) / p) *
        (empTailProp (fun i ↦ w (subsetEnum I₁ i)) t - 2 * stdGaussianSurv t) := by
    have hcard : ((I₁ᶜ : Finset (Fin p)).card : ℝ) + I₁.card = p := by
      exact_mod_cast (Finset.card_compl_add_card I₁).trans (Fintype.card_fin p)
    rw [empTailProp_split hp w I₁ t, one_sub_signalProp hp I₁, signalProp_def]
    field_simp [hpR.ne']; linear_combination 2 * stdGaussianSurv t * hcard
  have h0_le : (((I₁ᶜ : Finset (Fin p)).card : ℝ) / p) *
      (|empTailProp (fun i ↦ w (subsetEnum (I₁ᶜ) i)) t - 2 * stdGaussianSurv t| /
        Real.sqrt (stdGaussianSurv t)) ≤ 2 / Real.sqrt (η * p) :=
    mul_div_sqrt_eta_le hI0 (Finset.card_le_univ _ |>.trans_eq (Fintype.card_fin p)) hη0
      (by simpa only [funext hw0] using strat_block_ratio_le hI0 k₀ hη0 hη12 hr ht)
  have h1_le : ((I₁.card : ℝ) / p) *
      (|empTailProp (fun i ↦ w (subsetEnum I₁ i)) t - 2 * stdGaussianSurv t| /
        Real.sqrt (stdGaussianSurv t)) ≤ 2 / Real.sqrt (η * p) :=
    mul_div_sqrt_eta_le hI1 (Finset.card_le_univ _ |>.trans_eq (Fintype.card_fin p)) hη0
      (by simpa only [funext hw1] using strat_block_ratio_le hI1 k₁ hη0 hη12 hr ht)
  rw [thetaBoundingFun_def, ← Real.sqrt_eq_rpow, hsplit]
  have habs := abs_add_le
    ((((I₁ᶜ : Finset (Fin p)).card : ℝ) / p) *
      (empTailProp (fun i ↦ w (subsetEnum (I₁ᶜ) i)) t - 2 * stdGaussianSurv t))
    (((I₁.card : ℝ) / p) * (empTailProp (fun i ↦ w (subsetEnum I₁ i)) t - 2 * stdGaussianSurv t))
  rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hpR.le),
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hpR.le)] at habs
  have hdiv := div_le_div_of_nonneg_right habs (Real.sqrt_nonneg (stdGaussianSurv t))
  rw [add_div, mul_div_assoc, mul_div_assoc] at hdiv
  exact (hdiv.trans (add_le_add h0_le h1_le)).trans_eq (by ring)

/-- Equivalence between `Fin S.card` and the subtype `↥S` induced by `subsetEnum S`. -/
def subsetEquiv {p : ℕ} (S : Finset (Fin p)) : Fin S.card ≃ S :=
  Equiv.ofBijective (fun i ↦ ⟨subsetEnum S i, subsetEnum_mem S i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ (subsetEnum S).injective (congrArg Subtype.val h), by simp⟩)

theorem subsetEquiv_def {p : ℕ} (S : Finset (Fin p)) :
    subsetEquiv S = Equiv.ofBijective (fun i ↦ ⟨subsetEnum S i, subsetEnum_mem S i⟩)
      ((Fintype.bijective_iff_injective_and_card _).mpr
        ⟨fun _ _ h ↦ (subsetEnum S).injective (congrArg Subtype.val h), by simp⟩) := by rfl

theorem subsetEquiv_symm_subsetEnum {p : ℕ} (S : Finset (Fin p)) (i : Fin S.card) :
    (subsetEquiv S).symm ⟨subsetEnum S i, subsetEnum_mem S i⟩ = i :=
  (subsetEquiv S).symm_apply_apply i

end Papers.arxiv_2102_09053
