module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Royi Jacobovic, Or Zuk, "A phase transition
   for the probability of being a maximum among random vectors with general iid coordinates",
   arXiv:2112.15534, https://arxiv.org/abs/2112.15534. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.Geometric
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Order.LeftRightLim

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Geometric.Basic
import TauCeti.Probability.Quantile

/-!
# Survival Function, Critical Phase-Transition Exponent γ, and Geometric Maxima

This file formalizes the survival function `S(x) = P(X ≥ x)`, its generalized inverse `S⁻¹`, the
critical phase-transition functional `γ = -E[log S(X)]`, the Bernoulli benchmark, and Ferguson's
almost-sure asymptotic law for maxima of i.i.d. geometric random variables, in Lean with standard
axioms.

## Main declarations

* `Papers.«arxiv-2112.15534».survivalFun` — the closed upper tail `x ↦ μ.real (Set.Ici x)`, with
  monotonicity, measurability, left-continuity, limits at `±∞`, a.e. positivity, and continuity
  under `NullSingletonClass`.
* `Papers.«arxiv-2112.15534».survivalInv` — the generalized inverse
  `y ↦ sInf {x | survivalFun μ x ≤ y}`.
* `Papers.«arxiv-2112.15534».gammaConst` — the critical exponent
  `- ∫ x, Real.log (survivalFun μ x) ∂μ`, with `[0, 1]` bounds, layer-cake integrability,
  `gammaConst μ = 1` for atomless laws, and the exact characterization
  `gammaConst μ = 0 ↔ ∃ c, μ = Measure.dirac c`.
* `Papers.«arxiv-2112.15534».survivalFun_bernoulliMeasure`,
  `Papers.«arxiv-2112.15534».gammaConst_bernoulliMeasure`,
  `Papers.«arxiv-2112.15534».gammaConst_bernoulliMeasure_le_exp_neg_one`,
  `Papers.«arxiv-2112.15534».gammaConst_bernoulliMeasure_exp_neg_one` — the Bernoulli benchmark and
  its maximum `exp (-1)` at `p = exp (-1)`.
* `Papers.«arxiv-2112.15534».maxGeom`,
  `Papers.«arxiv-2112.15534».tendsto_maxGeom_div_log_ae` — almost-sure convergence
  `maxGeom G n / log n → -(log (1 - α))⁻¹` for i.i.d. geometric variables (Ferguson 1993).

## Source correspondence

* `ParetoPhaseTransition_Revision02.tex` (`arXiv:2112.15534v2`):
  - Section 2.3 ("Main result"): `survivalFun`, `gammaConst`.
  - Section 2.4 ("The factor $\gamma$"): `survivalInv`,
    `measureReal_survivalFun_le_le`, `lintegral_neg_log_survivalFun_le_one`,
    `integrable_log_survivalFun`, `gammaConst_nonneg`, `gammaConst_le_one`,
    `gammaConst_eq_one_of_nullSingletonClass`, `gammaConst_eq_zero_iff_dirac`,
    `gammaConst_pos_iff_not_dirac`, and the Bernoulli example.
  - Section 4 (citing Ferguson 1993): `maxGeom`,
    `tendsto_maxGeom_div_log_ae`.

## Formalization notes

In `ParetoPhaseTransition_Revision02.tex` (`arXiv:2112.15534v2`), Section 2.4 contains two
statements that require qualification for general real distributions with atoms:
1. It states that left-continuity and antitonicity of `S` imply `S(S⁻¹(y)) ≤ y` for `y ∈ (0, 1)`.
   When `μ` has an atom at `S⁻¹(y)`, `S(S⁻¹(y))` can exceed `y` (for instance `μ = Measure.dirac 0`
   at `y = 1/2` gives `S⁻¹(1/2) = 0` and `S(0) = 1 > 1/2`, `survivalFun_survivalInv_dirac_gt`).
   What always holds is `μ.real (Set.Ioi (survivalInv μ y)) ≤ y` and
   `μ.real {x | survivalFun μ x ≤ y} ≤ y` (`measureReal_survivalFun_le_le`), which still implies
   `γ ≤ 1`.
2. It states that `γ = 0` implies `S ≡ 1` and thus `γ ∈ (0, 1]` for every real-valued `X`. In fact
   `γ = 0` holds if and only if `μ = Measure.dirac c` for some `c : ℝ`
   (`gammaConst_eq_zero_iff_dirac`), so `0 < γ` holds for every non-degenerate real law.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2112_15534

/-! ### Survival function and generalized inverse -/

/-- The closed upper-tail survival function `S(x) = μ([x, ∞))` of a real measure `μ`. -/
noncomputable def survivalFun (μ : Measure ℝ) (x : ℝ) : ℝ :=
  μ.real (Set.Ici x)

/-- Definitional unfolding of `survivalFun`. -/
theorem survivalFun_def (μ : Measure ℝ) :
    survivalFun μ = fun x ↦ μ.real (Set.Ici x) := by
  rfl

/-- Pointwise evaluation of `survivalFun`. -/
@[simp, grind =]
theorem survivalFun_apply (μ : Measure ℝ) (x : ℝ) :
    survivalFun μ x = μ.real (Set.Ici x) := by
  rfl

/-- The generalized inverse `S⁻¹(y) = inf {x ∈ ℝ | S(x) ≤ y}` of the survival function of `μ`. -/
noncomputable def survivalInv (μ : Measure ℝ) (y : ℝ) : ℝ :=
  sInf {x : ℝ | survivalFun μ x ≤ y}

/-- Definitional unfolding of `survivalInv`. -/
theorem survivalInv_def (μ : Measure ℝ) :
    survivalInv μ = fun y ↦ sInf {x : ℝ | survivalFun μ x ≤ y} := by
  rfl

/-- Pointwise evaluation of `survivalInv`. -/
@[grind =]
theorem survivalInv_apply (μ : Measure ℝ) (y : ℝ) :
    survivalInv μ y = sInf {x : ℝ | survivalFun μ x ≤ y} := by
  rfl

/-- The critical phase-transition exponent `γ = -∫ log S(x) dμ(x)` of a real measure `μ`. -/
noncomputable def gammaConst (μ : Measure ℝ) : ℝ :=
  - ∫ x, Real.log (survivalFun μ x) ∂μ

/-- Definitional unfolding of `gammaConst`. -/
theorem gammaConst_def :
    gammaConst = fun μ ↦ - ∫ x, Real.log (survivalFun μ x) ∂μ := by
  rfl

/-- Pointwise evaluation of `gammaConst`. -/
@[grind =]
theorem gammaConst_apply (μ : Measure ℝ) :
    gammaConst μ = - ∫ x, Real.log (survivalFun μ x) ∂μ := by
  rfl

/-- The survival function is everywhere nonnegative. -/
theorem survivalFun_nonneg (μ : Measure ℝ) (x : ℝ) : 0 ≤ survivalFun μ x :=
  measureReal_nonneg

/-- For a probability measure, the survival function is bounded above by `1`. -/
theorem survivalFun_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    survivalFun μ x ≤ 1 :=
  measureReal_le_one

/-- For a finite measure, the survival function is antitone. -/
theorem antitone_survivalFun (μ : Measure ℝ) [IsFiniteMeasure μ] : Antitone (survivalFun μ) :=
  fun _ _ hxy ↦ measureReal_mono (Set.Ici_subset_Ici.mpr hxy)

/-- For a finite measure, the survival function is Borel measurable. -/
theorem measurable_survivalFun (μ : Measure ℝ) [IsFiniteMeasure μ] : Measurable (survivalFun μ) :=
  (antitone_survivalFun μ).measurable

/-- Complement identity relating `survivalFun μ x` to the open lower ray `(-∞, x)`. -/
theorem survivalFun_eq_one_sub_measureReal_Iio (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (x : ℝ) : survivalFun μ x = 1 - μ.real (Set.Iio x) := by
  rw [survivalFun_apply, ← Set.compl_Iio, probReal_compl_eq_one_sub measurableSet_Iio]

/-- Relation between `survivalFun` and the left limit of `cdf`. -/
theorem survivalFun_eq_one_sub_leftLim_cdf (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    survivalFun μ x = 1 - Function.leftLim (cdf μ) x := by
  rw [survivalFun_eq_one_sub_measureReal_Iio, Measure.leftLim_cdf]

/-- Left-continuity of the survival function `x ↦ μ.real [x, ∞)` for any finite measure. -/
theorem continuousWithinAt_Iic_survivalFun (μ : Measure ℝ) [IsFiniteMeasure μ] (x : ℝ) :
    ContinuousWithinAt (survivalFun μ) (Set.Iic x) x := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · refine Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ ?_
    exact ha.trans_le (antitone_survivalFun μ hy)
  · let s : ℕ → Set ℝ := fun n ↦ Set.Ici (x - 1 / ((n : ℝ) + 1))
    have hanti : Antitone s := fun m n hmn ↦ Set.Ici_subset_Ici.mpr <| by
      gcongr
    have hmeas : ∀ n, NullMeasurableSet (s n) μ := fun _ ↦ measurableSet_Ici.nullMeasurableSet
    have hfin : ∃ n, μ (s n) ≠ ⊤ := ⟨0, measure_ne_top μ _⟩
    have hinter : ⋂ n : ℕ, s n = Set.Ici x := by
      ext z
      simp only [s, Set.mem_iInter, Set.mem_Ici]
      refine ⟨fun hz ↦ le_of_not_gt fun hzx ↦ ?_, fun hxz n ↦ ?_⟩
      · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hzx)
        have hle := hz n
        linarith
      · exact (sub_le_self x (by positivity)).trans hxz
    have htend : Tendsto (fun n : ℕ ↦ survivalFun μ (x - 1 / ((n : ℝ) + 1))) atTop
        (𝓝 (survivalFun μ x)) := by
      have hmeas_tend := tendsto_measure_iInter_atTop hmeas hanti hfin
      rw [hinter] at hmeas_tend
      have hcomp := (ENNReal.tendsto_toReal (measure_ne_top μ (Set.Ici x))).comp hmeas_tend
      simpa only [survivalFun_apply, measureReal_def, Function.comp_def, s] using hcomp
    obtain ⟨n, hn⟩ := (htend.eventually (eventually_lt_nhds hb)).exists
    have hmem : Set.Ioi (x - 1 / ((n : ℝ) + 1)) ∈ 𝓝 x :=
      Ioi_mem_nhds (sub_lt_self x (one_div_pos.mpr (Nat.cast_add_one_pos n)))
    refine Filter.eventually_of_mem (inter_mem_nhdsWithin (Set.Iic x) hmem) fun y hy ↦ ?_
    exact (antitone_survivalFun μ hy.2.le).trans_lt hn

/-- The survival function tends to `1` at `-∞`. -/
theorem tendsto_survivalFun_atBot (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (survivalFun μ) atBot (𝓝 1) := by
  have hlo : ∀ x : ℝ, 1 - cdf μ x ≤ survivalFun μ x := fun x ↦ by
    rw [survivalFun_eq_one_sub_measureReal_Iio, cdf_eq_real]
    exact sub_le_sub_left (measureReal_mono Set.Iio_subset_Iic_self) 1
  have hhi : ∀ x : ℝ, survivalFun μ x ≤ 1 - cdf μ (x - 1) := fun x ↦ by
    rw [survivalFun_eq_one_sub_measureReal_Iio, cdf_eq_real]
    exact sub_le_sub_left (measureReal_mono fun y hy ↦ lt_of_le_of_lt hy (sub_one_lt x)) 1
  have ht0 : Tendsto (fun x ↦ 1 - cdf μ x) atBot (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_cdf_atBot μ).const_sub 1
  have hsub : Tendsto (fun x : ℝ ↦ x - 1) atBot atBot :=
    tendsto_atBot.mpr fun b ↦ eventually_atBot.mpr ⟨b + 1, fun x hx ↦ by linarith⟩
  have ht1 : Tendsto (fun x ↦ 1 - cdf μ (x - 1)) atBot (𝓝 1) := by
    simpa only [Function.comp_def, sub_zero] using ((tendsto_cdf_atBot μ).comp hsub).const_sub 1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht0 ht1 hlo hhi

/-- The survival function tends to `0` at `+∞`. -/
theorem tendsto_survivalFun_atTop (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Tendsto (survivalFun μ) atTop (𝓝 0) := by
  have hlo : ∀ x : ℝ, 1 - cdf μ x ≤ survivalFun μ x := fun x ↦ by
    rw [survivalFun_eq_one_sub_measureReal_Iio, cdf_eq_real]
    exact sub_le_sub_left (measureReal_mono Set.Iio_subset_Iic_self) 1
  have hhi : ∀ x : ℝ, survivalFun μ x ≤ 1 - cdf μ (x - 1) := fun x ↦ by
    rw [survivalFun_eq_one_sub_measureReal_Iio, cdf_eq_real]
    exact sub_le_sub_left (measureReal_mono fun y hy ↦ lt_of_le_of_lt hy (sub_one_lt x)) 1
  have ht0 : Tendsto (fun x ↦ 1 - cdf μ x) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_cdf_atTop μ).const_sub 1
  have hsub : Tendsto (fun x : ℝ ↦ x - 1) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b + 1, fun x hx ↦ by linarith⟩
  have ht1 : Tendsto (fun x ↦ 1 - cdf μ (x - 1)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self] using ((tendsto_cdf_atTop μ).comp hsub).const_sub 1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ht0 ht1 hlo hhi

/-- For every probability measure on `ℝ`, `0 < survivalFun μ x` holds `μ`-almost everywhere. -/
theorem ae_survivalFun_pos (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∀ᵐ x ∂μ, 0 < survivalFun μ x := by
  rw [ae_iff]
  let Z : Set ℝ := {x : ℝ | survivalFun μ x = 0}
  have hZ_eq : {x : ℝ | ¬ 0 < survivalFun μ x} = Z := by
    ext x
    simp only [Set.mem_ofPred_eq, not_lt, Z]
    exact ⟨fun h ↦ le_antisymm h (survivalFun_nonneg μ x), fun h ↦ h.le⟩
  rw [hZ_eq]
  rcases Z.eq_empty_or_nonempty with hZe | hZne
  · rw [hZe, measure_empty]
  have hZ_up : ∀ {x y : ℝ}, x ∈ Z → x ≤ y → y ∈ Z := fun {x y} hx hxy ↦
    le_antisymm ((antitone_survivalFun μ hxy).trans hx.le) (survivalFun_nonneg μ y)
  have hZ_bdd : BddBelow Z := by
    obtain ⟨a, ha⟩ := eventually_atBot.mp ((tendsto_survivalFun_atBot μ).eventually
      (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
    refine ⟨a, fun x hx ↦ le_of_not_gt fun hxa ↦ ?_⟩
    have hlt := ha x hxa.le
    rw [show survivalFun μ x = 0 from hx] at hlt
    linarith
  let b := sInf Z
  by_cases hb : b ∈ Z
  · refine measure_mono_null (fun x hx ↦ Set.mem_Ici.mpr (csInf_le hZ_bdd hx)) ?_
    have hb0 : μ.real (Set.Ici b) = 0 := hb
    rwa [← measureReal_eq_zero_iff]
  · have hZ_sub : Z ⊆ ⋃ n : ℕ, Set.Ici (b + 1 / ((n : ℝ) + 1)) := by
      intro x hx
      have hbx : b < x := lt_of_le_of_ne (csInf_le hZ_bdd hx) fun h ↦ hb (h ▸ hx)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hbx)
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      change b + 1 / ((n : ℝ) + 1) ≤ x
      linarith
    refine measure_mono_null hZ_sub (measure_iUnion_null fun n ↦ ?_)
    have hlt : b < b + 1 / ((n : ℝ) + 1) :=
      lt_add_of_pos_right b (one_div_pos.mpr (Nat.cast_add_one_pos n))
    obtain ⟨z, hz, hzb⟩ := exists_lt_of_csInf_lt hZne hlt
    have hmem : b + 1 / ((n : ℝ) + 1) ∈ Z := hZ_up hz hzb.le
    have h0 : μ.real (Set.Ici (b + 1 / ((n : ℝ) + 1))) = 0 := hmem
    rwa [← measureReal_eq_zero_iff]

/-- For a probability measure with null singletons, `survivalFun μ x = 1 - cdf μ x`. -/
theorem survivalFun_eq_one_sub_cdf_of_nullSingletonClass (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] (x : ℝ) :
    survivalFun μ x = 1 - cdf μ x := by
  rw [survivalFun_eq_one_sub_measureReal_Iio, cdf_eq_real, measureReal_congr Iio_ae_eq_Iic]

/-- For a probability measure with null singletons, `survivalFun μ` is continuous. -/
theorem continuous_survivalFun_of_nullSingletonClass (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    Continuous (survivalFun μ) := by
  have heq : survivalFun μ = fun x ↦ 1 - cdf μ x :=
    funext (survivalFun_eq_one_sub_cdf_of_nullSingletonClass μ)
  rw [heq]
  exact continuous_const.sub (Measure.continuous_cdf_of_noAtoms μ)

/-- Survival function of a Dirac measure `Measure.dirac c`. -/
theorem survivalFun_dirac (c x : ℝ) :
    survivalFun (Measure.dirac c) x = if x ≤ c then 1 else 0 := by
  rw [survivalFun_apply, measureReal_def, Measure.dirac_apply' _ measurableSet_Ici]
  split_ifs with h <;> simp [Set.mem_Ici, h]

/-- Point-mass witness showing `survivalFun μ (survivalInv μ y)` can exceed `y` for
`y ∈ (0, 1)`. -/
theorem survivalFun_survivalInv_dirac_gt :
    survivalFun (Measure.dirac (0 : ℝ)) (survivalInv (Measure.dirac (0 : ℝ)) (1 / 2)) = 1 := by
  have hinv : survivalInv (Measure.dirac (0 : ℝ)) (1 / 2) = 0 := by
    rw [survivalInv_apply]
    have hset : {x : ℝ | survivalFun (Measure.dirac (0 : ℝ)) x ≤ 1 / 2} = Set.Ioi 0 := by
      ext x
      rw [Set.mem_ofPred_eq, survivalFun_dirac]
      rcases le_or_gt x 0 with hx | hx
      · rw [ite_eq_left hx]
        simp only [Set.mem_Ioi, not_lt.mpr hx, iff_false, not_le]
        norm_num
      · rw [ite_eq_right (not_le.mpr hx)]
        simp only [Set.mem_Ioi, hx, iff_true]
        norm_num
    rw [hset]
    exact csInf_Ioi
  rw [hinv, survivalFun_dirac]
  simp

/-! ### Bounds and characterization of `gammaConst` -/

/-- For every probability measure `μ` on `ℝ` and `y ∈ [0, 1]`, the sublevel set
`{x | survivalFun μ x ≤ y}` has `μ`-measure at most `y`. -/
theorem measureReal_survivalFun_le_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    μ.real {x : ℝ | survivalFun μ x ≤ y} ≤ y := by
  rcases eq_or_lt_of_le hy.2 with rfl | hy1
  · exact measureReal_le_one
  let S : Set ℝ := {x : ℝ | survivalFun μ x ≤ y}
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · rw [show {x : ℝ | survivalFun μ x ≤ y} = S from rfl, hSe, measureReal_empty]
    exact hy.1
  have hS_up : ∀ {x z : ℝ}, x ∈ S → x ≤ z → z ∈ S := fun {x z} hx hxz ↦
    (antitone_survivalFun μ hxz).trans hx
  have hS_bdd : BddBelow S := by
    obtain ⟨a₀, ha₀⟩ := eventually_atBot.mp
      ((tendsto_survivalFun_atBot μ).eventually (eventually_gt_nhds hy1))
    refine ⟨a₀, fun x hx ↦ le_of_not_gt fun hxa ↦ ?_⟩
    exact absurd (ha₀ x hxa.le) (not_lt.mpr hx)
  let a := sInf S
  by_cases ha : a ∈ S
  · have hsub : S ⊆ Set.Ici a := fun x hx ↦ csInf_le hS_bdd hx
    exact (measureReal_mono hsub).trans ha
  · have hSeq : S = Set.Ioi a := by
      ext z
      refine ⟨fun hz ↦ lt_of_le_of_ne (csInf_le hS_bdd hz) fun h ↦ ha (h ▸ hz), fun hza ↦ ?_⟩
      obtain ⟨x, hx, hxz⟩ := exists_lt_of_csInf_lt hSne hza
      exact hS_up hx hxz.le
    let U : ℕ → Set ℝ := fun n ↦ Set.Ici (a + 1 / ((n : ℝ) + 1))
    have hU_mono : Monotone U := fun m n hmn ↦ Set.Ici_subset_Ici.mpr <| by
      gcongr
    have hU_union : ⋃ n : ℕ, U n = Set.Ioi a := by
      ext z
      simp only [U, Set.mem_iUnion, Set.mem_Ici, Set.mem_Ioi]
      refine ⟨fun ⟨n, hn⟩ ↦ lt_of_lt_of_le (lt_add_of_pos_right a (by positivity)) hn,
        fun haz ↦ ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr haz)
      exact ⟨n, by linarith⟩
    have htend_meas := tendsto_measure_iUnion_atTop (μ := μ) hU_mono
    rw [hU_union] at htend_meas
    have htend : Tendsto (fun n ↦ μ.real (U n)) atTop (𝓝 (μ.real (Set.Ioi a))) :=
      (ENNReal.tendsto_toReal (measure_ne_top μ (Set.Ioi a))).comp htend_meas
    have hU_le : ∀ n : ℕ, μ.real (U n) ≤ y := fun n ↦ by
      obtain ⟨x, hx, hxn⟩ := exists_lt_of_csInf_lt hSne
        (lt_add_of_pos_right a (one_div_pos.mpr (Nat.cast_add_one_pos n)))
      exact hS_up hx hxn.le
    rw [show {x : ℝ | survivalFun μ x ≤ y} = S from rfl, hSeq]
    exact le_of_tendsto htend (Eventually.of_forall hU_le)

/-- For `y ∈ (0, 1]`, the open upper ray `(survivalInv μ y, ∞)` has `μ`-measure at most `y`. -/
theorem measureReal_Ioi_survivalInv_le (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {y : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1) :
    μ.real (Set.Ioi (survivalInv μ y)) ≤ y := by
  have hne : {x : ℝ | survivalFun μ x ≤ y}.Nonempty := by
    obtain ⟨x, hx⟩ := ((tendsto_survivalFun_atTop μ).eventually (eventually_lt_nhds hy0)).exists
    exact ⟨x, hx.le⟩
  have hsub : Set.Ioi (survivalInv μ y) ⊆ {x : ℝ | survivalFun μ x ≤ y} := fun z hz ↦ by
    obtain ⟨w, hw, hwz⟩ := exists_lt_of_csInf_lt hne hz
    exact (antitone_survivalFun μ hwz.le).trans hw
  exact (measureReal_mono hsub).trans (measureReal_survivalFun_le_le μ ⟨hy0.le, hy1⟩)

private theorem neg_log_survivalFun_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] (x : ℝ) :
    0 ≤ - Real.log (survivalFun μ x) := by
  rcases (survivalFun_nonneg μ x).eq_or_lt with h0 | hpos
  · rw [← h0, Real.log_zero, neg_zero]
  · exact neg_nonneg.mpr (Real.log_nonpos hpos.le (survivalFun_le_one μ x))

/-- The lower Lebesgue integral of `-log (survivalFun μ x)` is at most `1`. -/
theorem lintegral_neg_log_survivalFun_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    ∫⁻ x, ENNReal.ofReal (- Real.log (survivalFun μ x)) ∂μ ≤ 1 := by
  let g : ℝ → ℝ := fun x ↦ - Real.log (survivalFun μ x)
  have hg_nn : ∀ x, 0 ≤ g x := neg_log_survivalFun_nonneg μ
  have hg_meas : Measurable g := ((measurable_survivalFun μ).log).neg
  rw [lintegral_eq_lintegral_meas_lt μ (.of_forall hg_nn) hg_meas.aemeasurable]
  have hlevel : ∀ t ∈ Set.Ioi (0 : ℝ), μ {x | t < g x} ≤ ENNReal.ofReal (Real.exp (-t)) := by
    intro t ht
    have hsub : {x : ℝ | t < g x} ⊆ {x : ℝ | survivalFun μ x ≤ Real.exp (-t)} := by
      intro x hx
      rcases (survivalFun_nonneg μ x).eq_or_lt with h0 | hpos
      · have : g x = 0 := by
          dsimp [g]
          rw [← h0, Real.log_zero, neg_zero]
        linarith [Set.mem_Ioi.mp ht, Set.mem_ofPred_eq.mp hx]
      · have hlt : Real.log (survivalFun μ x) < -t := by
          change t < - Real.log (survivalFun μ x) at hx
          linarith
        exact ((Real.log_lt_iff_lt_exp hpos).mp hlt).le
    have hexp_mem : Real.exp (-t) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Set.mem_Ioi.mp ht).le)⟩
    calc μ {x | t < g x}
        ≤ μ {x | survivalFun μ x ≤ Real.exp (-t)} := measure_mono hsub
      _ = ENNReal.ofReal (μ.real {x | survivalFun μ x ≤ Real.exp (-t)}) := by
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
      _ ≤ ENNReal.ofReal (Real.exp (-t)) :=
          ENNReal.ofReal_le_ofReal (measureReal_survivalFun_le_le μ hexp_mem)
  have hexp : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_neg_Ioi 0)
      (ae_of_all _ fun t ↦ (Real.exp_pos _).le), integral_exp_neg_Ioi_zero, ENNReal.ofReal_one]
  calc ∫⁻ t in Set.Ioi (0 : ℝ), μ {x | t < g x}
      ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-t)) :=
        setLIntegral_mono' measurableSet_Ioi hlevel
    _ = 1 := hexp

/-- For every probability measure `μ` on `ℝ`, `x ↦ Real.log (survivalFun μ x)` is `μ`-integrable. -/
theorem integrable_log_survivalFun (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (fun x ↦ Real.log (survivalFun μ x)) μ := by
  let g : ℝ → ℝ := fun x ↦ - Real.log (survivalFun μ x)
  have hg_meas : Measurable g := ((measurable_survivalFun μ).log).neg
  have hg_fin : HasFiniteIntegral g μ := by
    rw [HasFiniteIntegral]
    have heq : (fun x ↦ ‖g x‖ₑ) = fun x ↦ ENNReal.ofReal (g x) :=
      funext fun x ↦ Real.eNorm_eq_ofReal (neg_log_survivalFun_nonneg μ x)
    rw [heq]
    exact (lintegral_neg_log_survivalFun_le_one μ).trans_lt ENNReal.one_lt_top
  have hg_int : Integrable g μ := ⟨hg_meas.aestronglyMeasurable, hg_fin⟩
  exact hg_int.neg.congr (Eventually.of_forall fun x ↦ by simp only [Pi.neg_apply, g, neg_neg])

/-- For every probability measure on `ℝ`, `0 ≤ gammaConst μ`. -/
theorem gammaConst_nonneg (μ : Measure ℝ) [IsProbabilityMeasure μ] : 0 ≤ gammaConst μ := by
  rw [gammaConst_apply, ← integral_neg]
  exact integral_nonneg (neg_log_survivalFun_nonneg μ)

/-- For every probability measure on `ℝ`, `gammaConst μ ≤ 1`. -/
theorem gammaConst_le_one (μ : Measure ℝ) [IsProbabilityMeasure μ] : gammaConst μ ≤ 1 := by
  rw [gammaConst_apply, ← integral_neg,
    integral_eq_lintegral_of_nonneg_ae (.of_forall (neg_log_survivalFun_nonneg μ))
      (((measurable_survivalFun μ).log).neg.aestronglyMeasurable)]
  simpa only [ENNReal.toReal_one] using
    ENNReal.toReal_mono ENNReal.one_ne_top (lintegral_neg_log_survivalFun_le_one μ)

/-- For every atomless probability measure on `ℝ`, `gammaConst μ = 1`. -/
theorem gammaConst_eq_one_of_nullSingletonClass (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ] :
    gammaConst μ = 1 := by
  have heq : (fun x ↦ - Real.log (survivalFun μ x)) = fun x ↦ - Real.log (1 - cdf μ x) :=
    funext fun x ↦ by rw [survivalFun_eq_one_sub_cdf_of_nullSingletonClass]
  have hg_meas : AEStronglyMeasurable (fun u : ℝ ↦ - Real.log (1 - u)) (μ.map (cdf μ)) :=
    ((Real.measurable_log.comp (measurable_const.sub measurable_id)).neg).aestronglyMeasurable
  rw [gammaConst_apply, ← integral_neg, heq,
    ← integral_map (monotone_cdf μ).measurable.aemeasurable hg_meas,
    Measure.cdf_map_eq_volume_restrict μ, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_neg,
    intervalIntegral.integral_comp_sub_left (f := Real.log) 1, sub_self, sub_zero,
    integral_log]
  norm_num

/-- A Dirac probability measure has `gammaConst (Measure.dirac c) = 0`. -/
theorem gammaConst_dirac (c : ℝ) : gammaConst (Measure.dirac c) = 0 := by
  rw [gammaConst_apply, integral_dirac, survivalFun_dirac]
  simp

private theorem exists_cdf_mem_Ioo_of_forall_ne_dirac (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hnd : ∀ c : ℝ, μ ≠ Measure.dirac c) :
    ∃ x₀ : ℝ, 0 < cdf μ x₀ ∧ cdf μ x₀ < 1 := by
  by_contra! h
  have h01 : ∀ x : ℝ, cdf μ x = 0 ∨ cdf μ x = 1 := fun x ↦ by
    rcases (cdf_nonneg μ x).eq_or_lt with hx0 | hx0
    · exact Or.inl hx0.symm
    · exact Or.inr (le_antisymm (cdf_le_one μ x) (h x hx0))
  let S : Set ℝ := {x : ℝ | cdf μ x = 1}
  have hSne : S.Nonempty := by
    obtain ⟨M, hM⟩ := ((tendsto_cdf_atTop μ).eventually
      (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
    rcases h01 M with h0 | h1
    · exfalso; linarith
    · exact ⟨M, h1⟩
  have hSbdd : BddBelow S := by
    obtain ⟨m, hm⟩ := eventually_atBot.mp ((tendsto_cdf_atBot μ).eventually
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
    refine ⟨m, fun x hx ↦ le_of_not_gt fun hxm ↦ ?_⟩
    have hlt := hm x hxm.le
    rw [show cdf μ x = 1 from hx] at hlt
    linarith
  let c := sInf S
  have hc_one : cdf μ c = 1 := by
    have hrc : Tendsto (cdf μ) (𝓝[>] c) (𝓝 (cdf μ c)) :=
      ((cdf μ).right_continuous c).mono_left (nhdsWithin_mono c Set.Ioi_subset_Ici_self)
    have hev : ∀ᶠ x in 𝓝[>] c, cdf μ x = 1 := by
      refine Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ ?_
      obtain ⟨y, hy, hyx⟩ := exists_lt_of_csInf_lt hSne hx
      exact le_antisymm (cdf_le_one μ x) ((show cdf μ y = 1 from hy) ▸ monotone_cdf μ hyx.le)
    exact tendsto_nhds_unique hrc (tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm))
  have hcdf_eq : ∀ x : ℝ, cdf μ x = if c ≤ x then 1 else 0 := fun x ↦ by
    split_ifs with hcx
    · exact le_antisymm (cdf_le_one μ x) (hc_one ▸ monotone_cdf μ hcx)
    · have hxS : x ∉ S := fun hx ↦ hcx (csInf_le hSbdd hx)
      exact (h01 x).resolve_right hxS
  apply hnd c
  refine Measure.ext_of_Iic _ _ fun x ↦ ?_
  rw [← ofReal_cdf μ x, hcdf_eq x, Measure.dirac_apply' _ measurableSet_Iic]
  split_ifs with hcx <;> simp [Set.mem_Iic, hcx]

/-- `gammaConst μ = 0` if and only if `μ` is a Dirac point mass. -/
theorem gammaConst_eq_zero_iff_dirac (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    gammaConst μ = 0 ↔ ∃ c : ℝ, μ = Measure.dirac c := by
  refine ⟨fun h0 ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ gammaConst_dirac c⟩
  by_contra! hnd
  obtain ⟨x₀, hx0_pos, hx0_lt⟩ := exists_cdf_mem_Ioo_of_forall_ne_dirac μ hnd
  let q : ℝ := 1 - cdf μ x₀
  have hq0 : 0 < q := sub_pos.mpr hx0_lt
  have hq1 : q < 1 := sub_lt_self 1 hx0_pos
  have hlog_pos : 0 < - Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  let f : ℝ → ℝ := fun x ↦ - Real.log (survivalFun μ x)
  let h : ℝ → ℝ := (Set.Ioi x₀).indicator (fun _ ↦ - Real.log q)
  have hle_ae : h ≤ᵐ[μ] f := by
    filter_upwards [ae_survivalFun_pos μ] with x hx_pos
    by_cases hx : x ∈ Set.Ioi x₀
    · simp only [h, Set.indicator_of_mem hx, f]
      have hSq : survivalFun μ x ≤ q := by
        dsimp only [q]
        rw [survivalFun_apply, ← Measure.measureReal_Ioi_eq_one_sub_cdf μ x₀]
        exact measureReal_mono fun z hz ↦ lt_of_lt_of_le (Set.mem_Ioi.mp hx) hz
      exact neg_le_neg (Real.log_le_log hx_pos hSq)
    · simp only [h, Set.indicator_of_notMem hx, f]
      exact neg_log_survivalFun_nonneg μ x
  have hint_h : Integrable h μ := (integrable_const _).indicator measurableSet_Ioi
  have hint_f : Integrable f μ := (integrable_log_survivalFun μ).neg
  have hmono := integral_mono_ae hint_h hint_f hle_ae
  have hint_h_eq : ∫ x, h x ∂μ = q * (- Real.log q) := by
    simp only [h, integral_indicator_const _ measurableSet_Ioi, smul_eq_mul,
      Measure.measureReal_Ioi_eq_one_sub_cdf, q]
  have hgamma_eq : ∫ x, f x ∂μ = gammaConst μ := by
    rw [gammaConst_apply, ← integral_neg]
  rw [hint_h_eq, hgamma_eq, h0] at hmono
  exact absurd (mul_pos hq0 hlog_pos) (not_lt.mpr hmono)

/-- `0 < gammaConst μ` if and only if `μ` is not a Dirac point mass. -/
theorem gammaConst_pos_iff_not_dirac (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    0 < gammaConst μ ↔ ¬ ∃ c : ℝ, μ = Measure.dirac c := by
  rw [← gammaConst_eq_zero_iff_dirac μ]
  exact ⟨fun h h0 ↦ h.ne' h0, fun h0 ↦ (gammaConst_nonneg μ).lt_of_ne' h0⟩

/-! ### Bernoulli example -/

/-- Exact piecewise formula for the survival function of `Ber((1 : ℝ), 0, p)`. -/
theorem survivalFun_bernoulliMeasure (p : unitInterval) (x : ℝ) :
    survivalFun (bernoulliMeasure (1 : ℝ) 0 p) x =
      if x ≤ 0 then 1 else if x ≤ 1 then (p : ℝ) else 0 := by
  rw [survivalFun_apply]
  split_ifs with hx0 hx1
  · exact bernoulliMeasure_real_apply_of_mem_of_mem p measurableSet_Ici (hx0.trans zero_le_one) hx0
  · exact bernoulliMeasure_real_apply_of_mem_of_notMem p measurableSet_Ici hx1 hx0
  · exact bernoulliMeasure_real_apply_of_notMem_of_notMem p measurableSet_Ici hx1 hx0

/-- Critical exponent `γ = -p log p` for the Bernoulli distribution `Ber((1 : ℝ), 0, p)`. -/
theorem gammaConst_bernoulliMeasure (p : unitInterval) :
    gammaConst (bernoulliMeasure (1 : ℝ) 0 p) = - (p : ℝ) * Real.log (p : ℝ) := by
  rw [gammaConst_apply, integral_bernoulliMeasure]
  simp only [survivalFun_bernoulliMeasure, smul_eq_mul]
  have h0 : ¬ (1 : ℝ) ≤ 0 := by norm_num
  have h1 : (1 : ℝ) ≤ 1 := le_rfl
  have hz : (0 : ℝ) ≤ 0 := le_rfl
  simp only [h0, h1, hz, ↓reduceIte, Real.log_one, mul_zero, add_zero]
  ring

/-- Universal Bernoulli bound `γ ≤ exp (-1)`. -/
theorem gammaConst_bernoulliMeasure_le_exp_neg_one (p : unitInterval) :
    gammaConst (bernoulliMeasure (1 : ℝ) 0 p) ≤ Real.exp (-1) := by
  rw [gammaConst_bernoulliMeasure]
  rcases p.2.1.eq_or_lt with hp0 | hp0
  · rw [← hp0, neg_zero, zero_mul]
    exact (Real.exp_pos (-1)).le
  · have hy : 0 < Real.exp (-1) / (p : ℝ) := div_pos (Real.exp_pos (-1)) hp0
    have hlog := Real.log_le_sub_one_of_pos hy
    rw [Real.log_div (Real.exp_pos (-1)).ne' hp0.ne', Real.log_exp] at hlog
    have hle : - Real.log (p : ℝ) ≤ Real.exp (-1) / (p : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hle hp0.le
    rw [mul_div_cancel₀ _ hp0.ne'] at hmul
    linarith

/-- The Bernoulli maximum `γ = exp (-1)` is attained when `(p : ℝ) = exp (-1)`. -/
theorem gammaConst_bernoulliMeasure_exp_neg_one (p : unitInterval)
    (hp : (p : ℝ) = Real.exp (-1)) :
    gammaConst (bernoulliMeasure (1 : ℝ) 0 p) = Real.exp (-1) := by
  rw [gammaConst_bernoulliMeasure, hp, Real.log_exp]
  ring

/-! ### Ferguson (1993) Theorem 2 for Geometric maxima -/

/-- Running maximum `max_{1 ≤ i < n} G i ω` of geometric random variables (equal to `0` for
`n ≤ 1`). -/
def maxGeom {Ω : Type*} (G : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) : ℕ :=
  (Finset.Ico 1 n).sup (fun i ↦ G i ω)

/-- Function-level unfolding of `maxGeom`. -/
theorem maxGeom_def {Ω : Type*} (G : ℕ → Ω → ℕ) (n : ℕ) :
    maxGeom G n = fun ω ↦ (Finset.Ico 1 n).sup (fun i ↦ G i ω) := by
  rfl

/-- Pointwise evaluation of `maxGeom`. -/
@[simp, grind =]
theorem maxGeom_apply {Ω : Type*} (G : ℕ → Ω → ℕ) (n : ℕ) (ω : Ω) :
    maxGeom G n ω = (Finset.Ico 1 n).sup (fun i ↦ G i ω) := by
  rfl

private theorem summable_exp_neg_mul_rpow {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    Summable (fun n : ℕ ↦ Real.exp (-a * (n : ℝ) ^ δ)) := by
  let k : ℕ := ⌈2 / δ⌉₊
  have hkδ : 2 ≤ (k : ℝ) * δ := by
    have hk := Nat.le_ceil (2 / δ)
    exact (div_le_iff₀ hδ).mp hk
  have hbase : Summable (fun n : ℕ ↦ ((k.factorial : ℝ) / a ^ k) * ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr one_lt_two).mul_left _
  refine (summable_nat_add_iff 1).mp ?_
  refine Summable.of_nonneg_of_le (fun n ↦ (Real.exp_pos _).le) (fun n ↦ ?_)
    ((summable_nat_add_iff 1).mpr hbase)
  have hn1 : 1 ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hn0 : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  let u : ℝ := a * ((n + 1 : ℕ) : ℝ) ^ δ
  have hu : 0 < u := mul_pos ha (Real.rpow_pos_of_pos hn0 δ)
  have hpow := Real.pow_div_factorial_le_exp u hu.le k
  have hpow_pos : 0 < u ^ k / (k.factorial : ℝ) := by positivity
  have hexp_inv : Real.exp (-u) ≤ (k.factorial : ℝ) / u ^ k := by
    rw [Real.exp_neg, ← inv_div]
    exact inv_anti₀ hpow_pos hpow
  have hu_pow : a ^ k * ((n + 1 : ℕ) : ℝ) ^ (2 : ℝ) ≤ u ^ k := by
    simp only [u, mul_pow, ← Real.rpow_natCast (((n + 1 : ℕ) : ℝ) ^ δ) k,
      ← Real.rpow_mul hn0.le]
    gcongr
    exact hkδ.trans_eq (mul_comm _ _)
  have hdiv : (k.factorial : ℝ) / u ^ k ≤
      (k.factorial : ℝ) / (a ^ k * ((n + 1 : ℕ) : ℝ) ^ (2 : ℝ)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) hu_pow
  have hneg : -a * ((n + 1 : ℕ) : ℝ) ^ δ = -u := by simp only [u, neg_mul]
  rw [hneg]
  refine hexp_inv.trans (hdiv.trans_eq ?_)
  ring

private theorem eventually_maxGeom_le_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {G : ℕ → Ω → ℕ} (hG_law : ∀ i, HasLaw (G i) (geometricMeasure α) P)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      (maxGeom G n ω : ℝ) ≤ (-(Real.log (1 - (α : ℝ)))⁻¹ + ε) * Real.log n := by
  let q : ℝ := 1 - (α : ℝ)
  have hq0 : 0 < q := sub_pos.mpr hα1
  have hq1 : q < 1 := sub_lt_self 1 hα0
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  let c : ℝ := -(Real.log q)⁻¹
  have hc0 : 0 < c := neg_pos.mpr (inv_lt_zero.mpr hlogq)
  have hα_ne : α ≠ 0 := fun h ↦ by simp [h] at hα0
  let p : ℝ := 1 + ε / c
  have hp1 : 1 < p := lt_add_of_pos_right 1 (div_pos hε hc0)
  let A : ℕ → Set Ω := fun n ↦ {ω : Ω | (c + ε) * Real.log n ≤ (G n ω : ℝ)}
  have hA_le : ∀ n ≥ 2, P.real (A n) ≤ ((n : ℝ) ^ p)⁻¹ := fun n hn ↦ by
    have hn0 : 0 < (n : ℝ) := by positivity
    have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hce_nn : 0 ≤ (c + ε) * Real.log n := mul_nonneg (add_pos hc0 hε).le hlogn.le
    let m : ℕ := ⌈(c + ε) * Real.log n⌉₊
    have hA_eq : A n = {ω : Ω | m ≤ G n ω} := by
      ext ω
      simp only [A, Set.mem_ofPred_eq, m]
      exact Nat.ceil_le.symm
    rw [hA_eq, (hG_law n).measureReal_eq
        (MeasurableSet.of_discrete : MeasurableSet {k : ℕ | m ≤ k}),
      TauCeti.Probability.geometricMeasure_real_Ici hα_ne]
    have hle_exp : q ^ m ≤ q ^ ((c + ε) * Real.log n) := by
      rw [← Real.rpow_natCast q m]
      exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le (Nat.le_ceil _)
    have hpow_eq : q ^ ((c + ε) * Real.log n) = ((n : ℝ) ^ p)⁻¹ := by
      rw [Real.rpow_def_of_pos hq0]
      have hexp_eq : Real.log q * ((c + ε) * Real.log n) = -p * Real.log n := by
        have hc_mul : c * Real.log q = -1 := by simp [c, hlogq.ne]
        have hdiv_c : ε * Real.log q = -(ε / c) := by
          simp only [c, div_neg, div_inv_eq_mul, neg_neg]
        calc Real.log q * ((c + ε) * Real.log n)
            = (c * Real.log q + ε * Real.log q) * Real.log n := by ring
          _ = (-1 + -(ε / c)) * Real.log n := by rw [hc_mul, hdiv_c]
          _ = -p * Real.log n := by simp only [p]; ring
      rw [hexp_eq, show -p * Real.log n = Real.log n * (-p) by ring,
        ← Real.rpow_def_of_pos hn0, Real.rpow_neg hn0.le]
    exact hle_exp.trans_eq hpow_eq
  have hsum_real : Summable (fun n : ℕ ↦ P.real (A n)) := by
    refine (summable_nat_add_iff 2).mp ?_
    exact Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun n ↦ hA_le (n + 2) (by omega))
      ((summable_nat_add_iff 2).mpr (Real.summable_nat_rpow_inv.mpr hp1))
  have hsum_enn : ∑' n : ℕ, P (A n) ≠ ∞ := by
    have hcongr : (fun n : ℕ ↦ P (A n)) = fun n ↦ ENNReal.ofReal (P.real (A n)) :=
      funext fun n ↦ by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    rw [hcongr, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_real]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum_enn] with ω hω
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hω
  let N : ℕ := max N0 2
  let M : ℕ := (Finset.Ico 1 N).sup (fun i ↦ G i ω)
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop ((M : ℝ) / (c + ε))))
  refine eventually_atTop.mpr ⟨max N N1, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_right N0 2).trans ((le_max_left N N1).trans hn)
  have hnN : N ≤ n := (le_max_left N N1).trans hn
  have hnN1 : N1 ≤ n := (le_max_right N N1).trans hn
  have hce_pos : 0 < c + ε := add_pos hc0 hε
  have hlogn_pos : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hR_nn : 0 ≤ (c + ε) * Real.log n := mul_nonneg hce_pos.le hlogn_pos.le
  rw [maxGeom_apply]
  suffices hsup : (Finset.Ico 1 n).sup (fun i ↦ G i ω) ≤ ⌊(c + ε) * Real.log n⌋₊ from
    (Nat.cast_le.mpr hsup).trans (Nat.floor_le hR_nn)
  refine Finset.sup_le fun i hi ↦ ?_
  rw [Finset.mem_Ico] at hi
  refine Nat.le_floor ?_
  by_cases hiN : i < N
  · have hi_le_M : G i ω ≤ M := Finset.le_sup (f := fun j ↦ G j ω) (Finset.mem_Ico.mpr ⟨hi.1, hiN⟩)
    have hM_le : (M : ℝ) ≤ (c + ε) * Real.log n :=
      (div_le_iff₀' hce_pos).mp (hN1 n hnN1)
    exact (Nat.cast_le.mpr hi_le_M).trans hM_le
  · push Not at hiN
    have hiN0 : N0 ≤ i := (le_max_left N0 2).trans hiN
    have hGi : (G i ω : ℝ) < (c + ε) * Real.log i := by
      have hnot := hN0 i hiN0
      simpa [A] using hnot
    have hi_pos : (0 : ℝ) < i := by exact_mod_cast (by omega : 0 < i)
    have hin : (i : ℝ) ≤ (n : ℝ) := by exact_mod_cast hi.2.le
    exact hGi.le.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hi_pos hin) hce_pos.le)

private theorem eventually_le_maxGeom_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {G : ℕ → Ω → ℕ} (hG_indep : iIndepFun G P)
    (hG_law : ∀ i, HasLaw (G i) (geometricMeasure α) P)
    {ε : ℝ} (hε : 0 < ε) (hε_lt : ε < -(Real.log (1 - (α : ℝ)))⁻¹) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
      (-(Real.log (1 - (α : ℝ)))⁻¹ - ε) * Real.log n ≤ (maxGeom G n ω : ℝ) := by
  let q : ℝ := 1 - (α : ℝ)
  have hq0 : 0 < q := sub_pos.mpr hα1
  have hq1 : q < 1 := sub_lt_self 1 hα0
  have hlogq : Real.log q < 0 := Real.log_neg hq0 hq1
  let c : ℝ := -(Real.log q)⁻¹
  have hc0 : 0 < c := neg_pos.mpr (inv_lt_zero.mpr hlogq)
  have hce_pos : 0 < c - ε := sub_pos.mpr hε_lt
  have hα_ne : α ≠ 0 := fun h ↦ by simp [h] at hα0
  let m : ℕ → ℕ := fun n ↦ ⌈(c - ε) * Real.log n⌉₊
  let B : ℕ → Set Ω := fun n ↦ {ω : Ω | maxGeom G n ω < m n}
  have hB_le : ∀ n ≥ 2, P.real (B n) ≤ Real.exp (-(q / 2) * (n : ℝ) ^ (ε / c)) := fun n hn ↦ by
    have hn0 : 0 < (n : ℝ) := by positivity
    have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hm_pos : 0 < m n := Nat.ceil_pos.mpr (mul_pos hce_pos hlogn)
    have hB_eq : B n = ⋂ i ∈ Finset.Ico 1 n, {ω : Ω | G i ω < m n} := by
      ext ω
      rw [Set.mem_ofPred_eq, maxGeom_apply, Finset.sup_lt_iff hm_pos]
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_Ico]
    have hmeas : ∀ i, i ∈ Finset.Ico 1 n →
        MeasurableSet[(inferInstance : MeasurableSpace ℕ).comap (G i)] {ω : Ω | G i ω < m n} :=
      fun i _ ↦ ⟨{k : ℕ | k < m n}, MeasurableSet.of_discrete, rfl⟩
    have hP_B : P (B n) = ∏ i ∈ Finset.Ico 1 n, P {ω : Ω | G i ω < m n} := by
      rw [hB_eq]
      exact hG_indep.meas_biInter hmeas
    have hP_single : ∀ i, P.real {ω : Ω | G i ω < m n} = 1 - q ^ (m n) := fun i ↦ by
      have hset : {ω : Ω | G i ω < m n} = {ω : Ω | G i ω ≤ m n - 1} := by
        ext ω
        simp only [Set.mem_ofPred_eq]
        omega
      rw [hset, (hG_law i).measureReal_eq
        (MeasurableSet.of_discrete : MeasurableSet {k : ℕ | k ≤ m n - 1}),
        TauCeti.Probability.geometricMeasure_real_Iic hα_ne, Nat.sub_add_cancel hm_pos]
    have hP_real : P.real (B n) = (1 - q ^ (m n)) ^ (n - 1) := by
      rw [measureReal_def, hP_B, ENNReal.toReal_prod]
      simp only [← measureReal_def, hP_single, Finset.prod_const, Nat.card_Ico]
    have h1q_nn : 0 ≤ 1 - q ^ (m n) := sub_nonneg.mpr (pow_le_one₀ hq0.le hq1.le)
    have hexp_step : (1 - q ^ (m n)) ^ (n - 1) ≤
        Real.exp (-(((n - 1 : ℕ) : ℝ) * q ^ (m n))) := by
      have h1e : 1 - q ^ (m n) ≤ Real.exp (-q ^ (m n)) := by
        linarith [Real.add_one_le_exp (-q ^ (m n))]
      calc (1 - q ^ (m n)) ^ (n - 1)
          ≤ (Real.exp (-q ^ (m n))) ^ (n - 1) := pow_le_pow_left₀ h1q_nn h1e _
        _ = Real.exp (((n - 1 : ℕ) : ℝ) * (-q ^ (m n))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (-(((n - 1 : ℕ) : ℝ) * q ^ (m n))) := by ring_nf
    have hn_half : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hm_lt : (m n : ℝ) < (c - ε) * Real.log n + 1 :=
      Nat.ceil_lt_add_one (mul_pos hce_pos hlogn).le
    have hqm_ge : q * (n : ℝ) ^ (-(1 - ε / c)) ≤ q ^ (m n) := by
      have hge1 : q ^ ((c - ε) * Real.log n + 1) ≤ q ^ (m n) := by
        rw [← Real.rpow_natCast q (m n)]
        exact Real.rpow_le_rpow_of_exponent_ge hq0 hq1.le hm_lt.le
      have hpow_eq : q ^ ((c - ε) * Real.log n + 1) = q * (n : ℝ) ^ (-(1 - ε / c)) := by
        rw [Real.rpow_add hq0, Real.rpow_one, mul_comm _ q, Real.rpow_def_of_pos hq0]
        have hc_mul : c * Real.log q = -1 := by simp [c, hlogq.ne]
        have hdiv_c : ε * Real.log q = -(ε / c) := by
          simp only [c, div_neg, div_inv_eq_mul, neg_neg]
        have hexp_eq : Real.log q * ((c - ε) * Real.log n) = -(1 - ε / c) * Real.log n := by
          calc Real.log q * ((c - ε) * Real.log n)
              = (c * Real.log q - ε * Real.log q) * Real.log n := by ring
            _ = (-1 - -(ε / c)) * Real.log n := by rw [hc_mul, hdiv_c]
            _ = -(1 - ε / c) * Real.log n := by ring
        rw [hexp_eq, show -(1 - ε / c) * Real.log n = Real.log n * (-(1 - ε / c)) by ring,
          ← Real.rpow_def_of_pos hn0]
      exact hpow_eq.symm.le.trans hge1
    have hprod_ge : (q / 2) * (n : ℝ) ^ (ε / c) ≤ ((n - 1 : ℕ) : ℝ) * q ^ (m n) := by
      have h1 : (n : ℝ) / 2 * (q * (n : ℝ) ^ (-(1 - ε / c))) ≤ ((n - 1 : ℕ) : ℝ) * q ^ (m n) :=
        mul_le_mul hn_half hqm_ge (by positivity) (by positivity)
      have h2 : (n : ℝ) / 2 * (q * (n : ℝ) ^ (-(1 - ε / c))) = (q / 2) * (n : ℝ) ^ (ε / c) := by
        have hrpow : (n : ℝ) * (n : ℝ) ^ (-(1 - ε / c)) = (n : ℝ) ^ (ε / c) := by
          conv_lhs => lhs; rw [← Real.rpow_one (n : ℝ)]
          rw [← Real.rpow_add hn0]
          congr 1
          ring
        calc (n : ℝ) / 2 * (q * (n : ℝ) ^ (-(1 - ε / c)))
            = (q / 2) * ((n : ℝ) * (n : ℝ) ^ (-(1 - ε / c))) := by ring
          _ = (q / 2) * (n : ℝ) ^ (ε / c) := by rw [hrpow]
      exact h2.symm.trans_le h1
    rw [hP_real]
    refine hexp_step.trans (Real.exp_le_exp.mpr ?_)
    linarith
  have hsum_real : Summable (fun n : ℕ ↦ P.real (B n)) := by
    refine (summable_nat_add_iff 2).mp ?_
    exact Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun n ↦ hB_le (n + 2) (by omega))
      ((summable_nat_add_iff 2).mpr (summable_exp_neg_mul_rpow (half_pos hq0) (div_pos hε hc0)))
  have hsum_enn : ∑' n : ℕ, P (B n) ≠ ∞ := by
    have hcongr : (fun n : ℕ ↦ P (B n)) = fun n ↦ ENNReal.ofReal (P.real (B n)) :=
      funext fun n ↦ by rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
    rw [hcongr, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_real]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem hsum_enn] with ω hω
  refine hω.mono fun n hn ↦ ?_
  have hn' : m n ≤ maxGeom G n ω := by
    simpa [B] using hn
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hn')

/-- Ferguson's asymptotic law: for an i.i.d. sequence `G` of geometric random variables with
success probability `α ∈ (0, 1)`, `maxGeom G n / log n → -(log (1 - α))⁻¹` almost surely. -/
theorem tendsto_maxGeom_div_log_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {α : unitInterval} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1)
    {G : ℕ → Ω → ℕ} (hG_indep : iIndepFun G P)
    (hG_law : ∀ i, HasLaw (G i) (geometricMeasure α) P) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ (maxGeom G n ω : ℝ) / Real.log n) atTop
      (𝓝 (-(Real.log (1 - (α : ℝ)))⁻¹)) := by
  let c : ℝ := -(Real.log (1 - (α : ℝ)))⁻¹
  have hc0 : 0 < c :=
    neg_pos.mpr (inv_lt_zero.mpr (Real.log_neg (sub_pos.mpr hα1) (sub_lt_self 1 hα0)))
  have hup : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      (maxGeom G n ω : ℝ) ≤ (c + 1 / ((k : ℝ) + 1)) * Real.log n :=
    ae_all_iff.mpr fun k ↦ eventually_maxGeom_le_ae hα0 hα1 hG_law (by positivity)
  have hlo : ∀ᵐ ω ∂P, ∀ k : ℕ, ∀ᶠ n : ℕ in atTop,
      (c - 1 / ((k : ℝ) + 1)) * Real.log n ≤ (maxGeom G n ω : ℝ) := by
    refine ae_all_iff.mpr fun k ↦ ?_
    by_cases hk : 1 / ((k : ℝ) + 1) < c
    · exact eventually_le_maxGeom_ae hα0 hα1 hG_indep hG_law (by positivity) hk
    · push Not at hk
      refine Eventually.of_forall fun _ ↦ ?_
      refine eventually_atTop.mpr ⟨2, fun n hn ↦ ?_⟩
      have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      have hnonpos : (c - 1 / ((k : ℝ) + 1)) * Real.log n ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hk) hlogn.le
      exact hnonpos.trans (Nat.cast_nonneg _)
  filter_upwards [hup, hlo] with ω hω_up hω_lo
  refine Metric.tendsto_atTop.mpr fun δ hδ ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  have h2 : ∀ᶠ n : ℕ in atTop, (2 : ℕ) ≤ n := eventually_ge_atTop 2
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h2.and ((hω_up k).and (hω_lo k)))
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn2, h_le, h_ge⟩ := hN n hn
  have hlogn : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hdiv_le : (maxGeom G n ω : ℝ) / Real.log n ≤ c + 1 / ((k : ℝ) + 1) :=
    (div_le_iff₀ hlogn).mpr h_le
  have hdiv_ge : c - 1 / ((k : ℝ) + 1) ≤ (maxGeom G n ω : ℝ) / Real.log n :=
    (le_div_iff₀ hlogn).mpr h_ge
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

end Papers.arxiv_2112_15534
