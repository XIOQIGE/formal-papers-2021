module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoming Duan, Zhe Xu, Rui Yan, Ufuk Topcu,
   "Privacy-Utility Trade-Offs Against Limited Adversaries", arXiv:2106.14643 (v1),
   https://arxiv.org/abs/2106.14643. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14643.KnownPrior

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.InformationTheory.KullbackLeibler.Basic

/-!
# Remark 1, Example 1, Table 1 Errata, and Multiplicative Prior Perturbations

Formalization of Remark 1 (direct-release modification achieving `-\infty` leakage without
Assumption 2(c)), Example 1 (`\eqref{eq:diff_info_leak}`), rigorous
lean counterexample witnesses for the miscomputed `\hat{c}_0` and `\hat{L}` entries in Table 1,
and Section 6.2 multiplicative-perturbation support preservation
of Duan–Xu–Yan–Topcu (`arXiv:2106.14643v1`) under standard Lean axioms.

## Main declarations

- Direct-release modification achieving negative infinite leakage (Remark 1):
  `remark1ModifiedChannel`, `expectedDistortion_remark1ModifiedChannel_le`,
  `adLeakageEReal_remark1ModifiedChannel_eq_bot`.
- Leakage comparison (`\eqref{eq:diff_info_leak}`): `infoLeakage_sub_adLeakageReal_eq`.
- Example 1 numerical benchmark and Table 1 erratum witnesses: `pmf2`, `ex1TrueJoint`, `ex1Channel`,
  `ex1AdPrior1`, `ex1AdPrior2`, `ex1AdPriorHigherLeak`, `ex1TrueJoint_infoLeakage`,
  `ex1_negative_leakage`, `ex1_table1_phat1_erratum`, `ex1_table1_phat2_erratum`,
  `ex1_higher_leakage`.
- Multiplicative perturbation support preservation (Section 6.2): `multiplicativePerturbPMF`,
  `assump2c_multiplicativePerturbPMF`, `census_multiplicativePerturb_assump2c`.

## Source correspondence

In `main.tex` (`arXiv:2106.14643v1`):
- Section 4.1, Remark 1 (lines 508–517): `remark1ModifiedChannel`,
  `expectedDistortion_remark1ModifiedChannel_le`,
  `adLeakageEReal_remark1ModifiedChannel_eq_bot`.
- Section 4.1, Example 1 (`\label{exam:infoleak}`, `\eqref{eq:diff_info_leak}`):
  `infoLeakage_sub_adLeakageReal_eq`, `ex1TrueJoint`, `ex1Channel`,
  `ex1AdPrior1`, `ex1AdPrior2`, `ex1AdPriorHigherLeak`, `ex1TrueJoint_infoLeakage`,
  `ex1_negative_leakage`, `ex1_table1_phat1_erratum`, `ex1_table1_phat2_erratum`,
  `ex1_higher_leakage`.
- Section 6.2 (lines 824–837): `multiplicativePerturbPMF`, `assump2c_multiplicativePerturbPMF`,
  `census_multiplicativePerturb_assump2c`.

## Formalization Notes

See `README.md#formalization-notes` for Table 1 in
`arXiv:2106.14643v1`: `\hat{c}_0` is miscomputed as `0.693` for `\hat{p}_{X,Y}^1` (true
`-(1/2) \log(21/100) \approx 0.780`) and as `0.916` for `\hat{p}_{X,Y}^2` (true
`-(1/2) \log(6/25) \approx 0.714`), flipping the sign of `\hat{L}` for `\hat{p}_{X,Y}^2` from
negative (`\approx -0.018`) to positive (`+0.184`). These exact inequalities are verified in
`ex1_table1_phat1_erratum` and `ex1_table1_phat2_erratum`, while the intended qualitative
phenomenon `\hat{L} > L > 0` is verified for `ex1AdPriorHigherLeak` in `ex1_higher_leakage`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory

namespace Papers.arxiv_2106_14643

noncomputable section

/-! ### Direct-release modification achieving negative infinite leakage -/

section Remark1

variable {X Y Z : Type*}

/-- Modified privacy mapping concentrating `y'` on its direct release `ι y'` and transferring
probability mass from `ι y'` to `ι y` for every `y ≠ y'`. -/
def remark1ModifiedChannel (ι : Y ↪ Z) (m : DiscreteChannel Y Z) (y' : Y) :
    DiscreteChannel Y Z := by
  classical
  exact fun y ↦ if y = y' then PMF.pure (ι y')
    else (m y).map fun z ↦ if z = ι y' then ι y else z

/-- Definitional unfolding of `remark1ModifiedChannel`. -/
lemma remark1ModifiedChannel_def (ι : Y ↪ Z) (m : DiscreteChannel Y Z) (y' : Y) :
    remark1ModifiedChannel ι m y' = by
      classical
      exact fun y ↦ if y = y' then PMF.pure (ι y')
        else (m y).map fun z ↦ if z = ι y' then ι y else z := rfl

/-- Evaluation of `remark1ModifiedChannel ι m y'` at `y'`. -/
@[simp, grind =]
theorem remark1ModifiedChannel_apply_self (ι : Y ↪ Z) (m : DiscreteChannel Y Z) (y' : Y) :
    remark1ModifiedChannel ι m y' y' = PMF.pure (ι y') := by
  classical
  rw [remark1ModifiedChannel_def]; simp

/-- For `y ≠ y'`, `remark1ModifiedChannel ι m y' y` assigns zero mass to `ι y'`. -/
@[simp, grind =]
theorem remark1ModifiedChannel_apply_ne_target (ι : Y ↪ Z) (m : DiscreteChannel Y Z)
    {y' y : Y} (hy : y ≠ y') :
    remark1ModifiedChannel ι m y' y (ι y') = 0 := by
  classical
  rw [remark1ModifiedChannel_def]; dsimp only
  rw [ite_eq_right hy, PMF.map_apply]
  refine tsum_eq_zero_iff.mpr fun z ↦ ?_
  by_cases hz : z = ι y'
  · subst hz
    have hinj : ι y' ≠ ι y := fun h ↦ hy (ι.injective h).symm
    simp [hinj]
  · simp [hz, Ne.symm hz]

/-- For `y ≠ y'` on a finite output alphabet `Z`, `remark1ModifiedChannel ι m y' y` adds the mass
`m y (ι y')` onto `ι y`. -/
theorem remark1ModifiedChannel_apply_ne_self [Finite Z] (ι : Y ↪ Z) (m : DiscreteChannel Y Z)
    {y' y : Y} (hy : y ≠ y') :
    remark1ModifiedChannel ι m y' y (ι y) = m y (ι y) + m y (ι y') := by
  classical
  let _ : Fintype Z := Fintype.ofFinite Z
  rw [remark1ModifiedChannel_def]; dsimp only
  rw [ite_eq_right hy, PMF.map_apply, tsum_fintype]
  have hinj : ι y ≠ ι y' := fun h ↦ hy (ι.injective h)
  have hsum : (∑ z : Z, if ι y = if z = ι y' then ι y else z then m y z else 0) =
      ∑ z : Z, ((if z = ι y then m y z else 0) + (if z = ι y' then m y z else 0)) := by
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases h1 : z = ι y'
    · subst h1; simp [hinj.symm]
    · by_cases h2 : z = ι y
      · subst h2; simp [h1]
      · simp [h1, h2, Ne.symm h2]
  rw [hsum, Finset.sum_add_distrib]
  simp

/-- For `y ≠ y'` and `z ∉ {ι y', ι y}`, `remark1ModifiedChannel ι m y' y z` agrees with `m y z`. -/
theorem remark1ModifiedChannel_apply_ne_other [Finite Z] (ι : Y ↪ Z) (m : DiscreteChannel Y Z)
    {y' y : Y} (hy : y ≠ y') {z : Z} (hz1 : z ≠ ι y') (hz2 : z ≠ ι y) :
    remark1ModifiedChannel ι m y' y z = m y z := by
  classical
  let _ : Fintype Z := Fintype.ofFinite Z
  rw [remark1ModifiedChannel_def]
  dsimp only
  rw [ite_eq_right hy, PMF.map_apply, tsum_fintype]
  rw [Finset.sum_eq_single z]
  · have hne : (if z = ι y' then ι y else z) = z := ite_eq_right hz1
    simp [hne]
  · intro w _ hw
    by_cases hw1 : w = ι y'
    · simp [hw1, hz2]
    · simp [hw1, hw.symm]
  · intro hz_univ
    exact False.elim (hz_univ (Finset.mem_univ z))

/-- Modifying `m` via `remark1ModifiedChannel ι m y'` does not increase expected distortion when `d`
is a valid distortion relative to `ι`. -/
theorem expectedDistortion_remark1ModifiedChannel_le [Fintype Y] [Fintype Z] (pXY : PMF (X × Y))
    {ι : Y ↪ Z} {d : Y → Z → ℝ} (hd : IsValidDistortion ι d) (m : DiscreteChannel Y Z) (y' : Y) :
    expectedDistortion pXY d (remark1ModifiedChannel ι m y') ≤ expectedDistortion pXY d m := by
  classical
  rw [expectedDistortion_def, expectedDistortion_def]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hy : y = y'
  · subst hy
    have hlhs0 : ∑ z : Z, (margY pXY y).toReal *
        (remark1ModifiedChannel ι m y y z).toReal * d y z = 0 := by
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      rw [remark1ModifiedChannel_apply_self]
      by_cases hz : z = ι y
      · subst hz; simp [hd.2 y]
      · simp [PMF.pure_apply, hz]
    rw [hlhs0]
    exact Finset.sum_nonneg fun z _ ↦
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hd.1 y z)
  · have hinj : ι y ≠ ι y' := fun h ↦ hy (ι.injective h)
    have hsplit : ∑ z : Z, (margY pXY y).toReal *
        (remark1ModifiedChannel ι m y' y z).toReal * d y z =
        (margY pXY y).toReal * (m y (ι y) + m y (ι y')).toReal * d y (ι y) +
          ∑ z ∈ (Finset.univ.erase (ι y')).erase (ι y),
            (margY pXY y).toReal * (m y z).toReal * d y z := by
      have h1 : ∑ z : Z, (margY pXY y).toReal *
          (remark1ModifiedChannel ι m y' y z).toReal * d y z =
          (margY pXY y).toReal * (remark1ModifiedChannel ι m y' y (ι y')).toReal * d y (ι y') +
            ∑ z ∈ Finset.univ.erase (ι y'),
              (margY pXY y).toReal * (remark1ModifiedChannel ι m y' y z).toReal * d y z := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (ι y'))]
      rw [h1, remark1ModifiedChannel_apply_ne_target ι m hy]
      simp only [ENNReal.toReal_zero, mul_zero, zero_mul, zero_add]
      have hmem : ι y ∈ Finset.univ.erase (ι y') := Finset.mem_erase.mpr ⟨hinj, Finset.mem_univ _⟩
      rw [← Finset.add_sum_erase _ _ hmem, remark1ModifiedChannel_apply_ne_self ι m hy]
      congr 1
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      rw [remark1ModifiedChannel_apply_ne_other ι m hy
        (Finset.mem_erase.mp (Finset.mem_erase.mp hz).2).1 (Finset.mem_erase.mp hz).1]
    have hsplit_rhs : ∑ z : Z, (margY pXY y).toReal * (m y z).toReal * d y z =
        (margY pXY y).toReal * (m y (ι y')).toReal * d y (ι y') +
          ((margY pXY y).toReal * (m y (ι y)).toReal * d y (ι y) +
            ∑ z ∈ (Finset.univ.erase (ι y')).erase (ι y),
              (margY pXY y).toReal * (m y z).toReal * d y z) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (ι y'))]
      congr 1
      exact (Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hinj, Finset.mem_univ _⟩)).symm
    rw [hsplit, hsplit_rhs, hd.2 y]
    simp only [mul_zero, zero_add]
    have hnn : 0 ≤ (margY pXY y).toReal * (m y (ι y')).toReal * d y (ι y') :=
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hd.1 y (ι y'))
    linarith

/-- Whenever `Assump1 pXY`, `Assump2a phatXY`, `Assump2b phatXY`, and a witness
`pXY (x', y') ≠ 0 ∧ phatXY (x', y') = 0` hold, the modified channel `remark1ModifiedChannel ι m y'`
yields negative infinite leakage `adLeakageEReal pXY phatXY (remark1ModifiedChannel ι m y') = ⊥`.
-/
theorem adLeakageEReal_remark1ModifiedChannel_eq_bot [Finite X] [Finite Z]
    (ι : Y ↪ Z) {pXY phatXY : PMF (X × Y)} (h1 : Assump1 pXY) (h2a : Assump2a phatXY)
    (h2b : Assump2b phatXY) (m : DiscreteChannel Y Z) {x' : X} {y' : Y}
    (hp : pXY (x', y') ≠ 0) (hhat : phatXY (x', y') = 0) :
    adLeakageEReal pXY phatXY (remark1ModifiedChannel ι m y') = ⊥ := by
  classical
  let m' := remark1ModifiedChannel ι m y'
  have hm1 : m' y' (ι y') = 1 := by simp [m']
  have hxzh : jointXZ phatXY m' (x', ι y') = 0 := by
    rw [jointXZ_apply_tsum]
    refine tsum_eq_zero_iff.mpr fun y ↦ ?_
    by_cases hy : y = y'
    · subst hy; simp [hhat]
    · simp [m', remark1ModifiedChannel_apply_ne_target ι m hy]
  have hpost : adPostCost pXY phatXY m' = ⊤ := adPostCost_eq_top_of_witness
    (margZ_ne_zero_of_pure ((assump1_def pXY |>.1 h1).2 y') hm1)
    (margZ_ne_zero_of_pure ((assump2a_def phatXY |>.1 h2a) y') hm1)
    (jointXZ_ne_zero_of_pure hp hm1) hxzh
  have hprior : adOptPriorCost pXY phatXY ≠ ⊤ := (adOptPriorCost_ne_top_iff h1).2 h2b
  rw [adLeakageEReal_def, hpost, EReal.coe_ennreal_top, ← ENNReal.coe_toNNReal hprior]
  simp

end Remark1

/-! ### Leakage comparison, numerical benchmark, and Table 1 erratum witnesses -/

section Example1AndErrata

section LeakageComparison

variable {X Y Z : Type*}

private lemma toMeasure_ac_of_supp [MeasurableSpace X]
    {p q : PMF X} (hsub : p.support ⊆ q.support) : p.toMeasure ≪ q.toMeasure :=
  Measure.AbsolutelyContinuous.mk fun s hs hq0 ↦ by
    rw [p.toMeasure_apply hs]
    rw [q.toMeasure_apply hs, tsum_eq_zero_iff] at hq0
    refine tsum_eq_zero_iff.mpr fun x ↦ ?_
    by_cases hxs : x ∈ s
    · have hqx : q x = 0 := by simpa [hxs] using hq0 x
      have hpx : p x = 0 := by
        by_contra hne
        exact (hsub ((p.mem_support_iff x).2 hne)) hqx
      simp [hxs, hpx]
    · simp [hxs]

private lemma klDiv_pmf_finite [Finite X] [MeasurableSpace X] [MeasurableSingletonClass X]
    {p q : PMF X} (hsub : p.support ⊆ q.support) : klDiv p.toMeasure q.toMeasure ≠ ⊤ :=
  klDiv_ne_top (toMeasure_ac_of_supp hsub) Integrable.of_finite

/-- Difference between true mutual information leakage and biased adversary leakage in terms of
joint and marginal Kullback–Leibler divergences under `Assump1 pXY` and `Assump2c pXY phatXY`. -/
theorem infoLeakage_sub_adLeakageReal_eq [Fintype X] [Fintype Z]
    [MeasurableSpace X] [MeasurableSingletonClass X]
    [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {pXY phatXY : PMF (X × Y)} (h1 : Assump1 pXY) (h2c : Assump2c pXY phatXY)
    (m : DiscreteChannel Y Z) :
    infoLeakage pXY m - adLeakageReal pXY phatXY m =
      (klDiv (jointXZ pXY m).toMeasure (jointXZ phatXY m).toMeasure).toReal -
        (klDiv (margX pXY).toMeasure (margX phatXY).toMeasure).toReal -
        (klDiv (margZ pXY m).toMeasure (margZ phatXY m).toMeasure).toReal := by
  have hprod : (jointProdXZ phatXY phatXY m).toMeasure =
      (margX phatXY).toMeasure.prod (margZ phatXY m).toMeasure := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [(jointProdXZ phatXY phatXY m).toMeasure_apply (hs.prod ht),
      (margX phatXY).toMeasure_apply hs, (margZ phatXY m).toMeasure_apply ht,
      tsum_fintype, tsum_fintype, tsum_fintype, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hx : x ∈ s <;> by_cases hz : z ∈ t <;>
      simp [Set.mem_prod, hx, hz, jointProdXZ_apply]
  have hfst : (jointXZ pXY m).toMeasure.fst = (margX pXY).toMeasure := by
    rw [Measure.fst, PMF.toMeasure_map _ _ measurable_fst, map_fst_jointXZ]
  have hsnd : (jointXZ pXY m).toMeasure.snd = (margZ pXY m).toMeasure := by
    rw [Measure.snd, PMF.toMeasure_map _ _ measurable_snd, map_snd_jointXZ]
  have hkl := klDiv_prod_eq_mutualInfo_add (jointXZ pXY m).toMeasure
    (margX phatXY).toMeasure (margZ phatXY m).toMeasure
  rw [← hprod, hfst, hsnd] at hkl
  have hmi_fin : mutualInfo (jointXZ pXY m).toMeasure ≠ ⊤ :=
    mutualInfo_ne_top_of_fintype (jointXZ pXY m).toMeasure
  obtain ⟨h2a, h2b⟩ := assump2c_implies_assump2a_and_assump2b h1 h2c
  have hsub_x : (margX pXY).support ⊆ (margX phatXY).support := fun x _ ↦
    ((margX phatXY).mem_support_iff x).2 ((assump2b_def phatXY |>.1 h2b) x)
  have hsub_z : (margZ pXY m).support ⊆ (margZ phatXY m).support := fun z hz ↦
    ((margZ phatXY m).mem_support_iff z).2
      (posteriorWellDefined_of_assump2a h2a m z (((margZ pXY m).mem_support_iff z).1 hz))
  have hx_fin : klDiv (margX pXY).toMeasure (margX phatXY).toMeasure ≠ ⊤ :=
    klDiv_pmf_finite hsub_x
  have hz_fin : klDiv (margZ pXY m).toMeasure (margZ phatXY m).toMeasure ≠ ⊤ :=
    klDiv_pmf_finite hsub_z
  have hkl_toReal := congrArg ENNReal.toReal hkl
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hmi_fin, hx_fin⟩) hz_fin,
    ENNReal.toReal_add hmi_fin hx_fin, ← infoLeakage_eq_toReal_mutualInfo pXY m] at hkl_toReal
  have had := adLeakageReal_eq_klDiv_sub_klDiv h1 h2c m
  linarith

end LeakageComparison

private lemma log_bounds_of_Icc_one_two {r : ℝ} (h1 : 1 ≤ r) :
    2 * ((r - 1) / (r + 1) + ((r - 1) / (r + 1)) ^ 3 / 3 +
      ((r - 1) / (r + 1)) ^ 5 / 5 + ((r - 1) / (r + 1)) ^ 7 / 7) ≤ Real.log r ∧
    Real.log r ≤ 2 * ((r - 1) / (r + 1) + ((r - 1) / (r + 1)) ^ 3 / 3 +
      ((r - 1) / (r + 1)) ^ 5 / 5 +
      ((r - 1) / (r + 1)) ^ 7 / (7 * (1 - ((r - 1) / (r + 1)) ^ 2))) := by
  let u := (r - 1) / (r + 1)
  change 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7) ≤ Real.log r ∧
    Real.log r ≤ 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / (7 * (1 - u ^ 2)))
  have hr_pos : 0 < r := by linarith
  have hu0 : 0 ≤ u := div_nonneg (by linarith) (by linarith)
  have hu1 : u < 1 := by dsimp [u]; rw [div_lt_one (by linarith)]; linarith
  have hdiv : (1 + u) / (1 - u) = r := by dsimp [u]; field_simp [show r + 1 ≠ 0 by linarith]; ring
  have hr_eq : Real.log r = Real.log (1 + u) - Real.log (1 - u) := by
    rw [← hdiv, Real.log_div (by linarith) (by linarith)]
  have hlog_cont : ContinuousOn (fun t : ℝ ↦ Real.log (1 + t) - Real.log (1 - t))
      (Set.Icc 0 u) :=
    (ContinuousOn.log (continuousOn_const.add continuousOn_id) fun t ht ↦ by
      change 1 + t ≠ 0; linarith [ht.1]).sub
      (ContinuousOn.log (continuousOn_const.sub continuousOn_id) fun t ht ↦ by linarith [ht.2])
  have h1add : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ 1 + x) 1 t := fun t ↦ by
    simpa using (hasDerivAt_id t).const_add (1 : ℝ)
  have h1sub : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := fun t ↦ by
    simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
  have hlog_deriv : ∀ t ∈ Set.Ioo 0 u,
      HasDerivAt (fun x : ℝ ↦ Real.log (1 + x) - Real.log (1 - x)) (1 / (1 + t) - (-1) / (1 - t))
        t := fun t ht ↦
    ((h1add t).log (by linarith [ht.1])).sub ((h1sub t).log (by linarith [ht.2]))
  have hp_deriv : ∀ c : ℝ, c ≠ 0 → ∀ t : ℝ, HasDerivAt
      (fun x : ℝ ↦ 2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / (7 * c)))
      (2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 / c)) t := fun c hc t ↦ by
    have hsum := ((((hasDerivAt_id t).add ((hasDerivAt_pow 3 t).div_const 3)).add
      ((hasDerivAt_pow 5 t).div_const 5)).add ((hasDerivAt_pow 7 t).div_const (7 * c))).const_mul 2
    refine hsum.congr_deriv ?_
    norm_num; field_simp
  let f : ℝ → ℝ := fun t ↦
    Real.log (1 + t) - Real.log (1 - t) - 2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * 1))
  have hf_deriv : ∀ t ∈ Set.Ioo 0 u,
      HasDerivAt f (1 / (1 + t) - (-1) / (1 - t) - 2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 / 1)) t :=
    fun t ht ↦ (hlog_deriv t ht).sub (hp_deriv 1 one_ne_zero t)
  have hf_mono : MonotoneOn f (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) (hlog_cont.sub (by fun_prop))
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hf_deriv t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hf_deriv t ht).deriv]
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have ht2 : 0 < 1 - t := by linarith [ht.2]
    have hdiff : 1 / (1 + t) - (-1) / (1 - t) - 2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 / 1) =
        2 * t ^ 8 / ((1 + t) * (1 - t)) := by field_simp; ring
    rw [hdiff]; positivity
  let g : ℝ → ℝ := fun t ↦
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - u ^ 2))) -
      (Real.log (1 + t) - Real.log (1 - t))
  have hg_deriv : ∀ t ∈ Set.Ioo 0 u, HasDerivAt g
      (2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 / (1 - u ^ 2)) - (1 / (1 + t) - (-1) / (1 - t))) t :=
    fun t ht ↦ (hp_deriv (1 - u ^ 2) (by nlinarith [hu0, hu1]) t).sub (hlog_deriv t ht)
  have hg_mono : MonotoneOn g (Set.Icc 0 u) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) (ContinuousOn.sub (by fun_prop) hlog_cont)
      (fun t ht ↦ by
        rw [interior_Icc] at ht
        exact (hg_deriv t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [interior_Icc] at ht; rw [(hg_deriv t ht).deriv]
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have ht2 : 0 < 1 - t := by linarith [ht.2]
    have hu2 : 0 < 1 - u ^ 2 := by nlinarith [hu0, hu1]
    have hnum : 0 ≤ u ^ 2 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hdiff : 2 * (1 + t ^ 2 + t ^ 4 + t ^ 6 / (1 - u ^ 2)) - (1 / (1 + t) - (-1) / (1 - t)) =
        2 * t ^ 6 * (u ^ 2 - t ^ 2) / ((1 - u ^ 2) * (1 + t) * (1 - t)) := by
      field_simp; ring
    rw [hdiff]; positivity
  have hlow := hf_mono (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
  have hup := hg_mono (Set.left_mem_Icc.mpr hu0) (Set.right_mem_Icc.mpr hu0) hu0
  have hf0 : f 0 = 0 := by simp [f]
  have hg0 : g 0 = 0 := by simp [g]
  rw [hf0] at hlow; rw [hg0] at hup
  dsimp only [f] at hlow; dsimp only [g] at hup
  rw [← hr_eq] at hlow hup
  simp only [mul_one] at hlow
  exact ⟨by linarith, by linarith⟩

private lemma lfb (k : ℕ) (a b r : ℝ) (h1 : 1 ≤ r := by norm_num)
    (heq : (2 : ℝ) ^ k * r = b / a := by norm_num) :
    -(k : ℝ) * Real.log 2 - 2 * ((r - 1) / (r + 1) + ((r - 1) / (r + 1)) ^ 3 / 3 +
      ((r - 1) / (r + 1)) ^ 5 / 5 +
      ((r - 1) / (r + 1)) ^ 7 / (7 * (1 - ((r - 1) / (r + 1)) ^ 2))) ≤ Real.log (a / b) ∧
    Real.log (a / b) ≤ -(k : ℝ) * Real.log 2 - 2 * ((r - 1) / (r + 1) +
      ((r - 1) / (r + 1)) ^ 3 / 3 + ((r - 1) / (r + 1)) ^ 5 / 5 +
      ((r - 1) / (r + 1)) ^ 7 / 7) := by
  have hlog : Real.log (a / b) = -(k : ℝ) * Real.log 2 - Real.log r := by
    have hr_pos : 0 < r := by linarith
    have hinv : Real.log (a / b) = -Real.log (b / a) := by rw [← Real.log_inv, inv_div]
    rw [hinv, ← heq, Real.log_mul (by positivity) hr_pos.ne', Real.log_pow]; ring
  obtain ⟨hl, hu⟩ := log_bounds_of_Icc_one_two h1
  rw [hlog]; exact ⟨by linarith, by linarith⟩

/-- Helper turning four nonnegative reals `(a, b, c, d)` summing to `1` into a
`PMF (Fin 2 × Fin 2)`. -/
def pmf2 (a b c d : ℝ) (ha : 0 ≤ a := by norm_num) (hb : 0 ≤ b := by norm_num)
    (hc : 0 ≤ c := by norm_num) (hd : 0 ≤ d := by norm_num)
    (hs : a + b + c + d = 1 := by norm_num) : PMF (Fin 2 × Fin 2) :=
  PMF.ofFintype (fun ij ↦ ENNReal.ofReal (if ij.1 = 0 then (if ij.2 = 0 then a else b)
    else (if ij.2 = 0 then c else d))) (by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false]
    rw [← ENNReal.ofReal_add ha hb, ← ENNReal.ofReal_add hc hd,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      show a + b + (c + d) = a + b + c + d by ring, hs, ENNReal.ofReal_one])

private lemma toReal_pmf2 (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a + b + c + d = 1) (ij : Fin 2 × Fin 2) :
    (pmf2 a b c d ha hb hc hd hs ij).toReal =
      if ij.1 = 0 then (if ij.2 = 0 then a else b) else (if ij.2 = 0 then c else d) := by
  simp only [pmf2, PMF.ofFintype_apply]
  split_ifs
  · exact ENNReal.toReal_ofReal ha
  · exact ENNReal.toReal_ofReal hb
  · exact ENNReal.toReal_ofReal hc
  · exact ENNReal.toReal_ofReal hd

/-- Benchmark true joint distribution `p_{X,Y}` on `Fin 2 × Fin 2` with entries
`((2 / 5, 1 / 10), (1 / 10, 2 / 5))`. -/
def ex1TrueJoint : PMF (Fin 2 × Fin 2) := pmf2 (2 / 5) (1 / 10) (1 / 10) (2 / 5)

/-- Benchmark privacy mapping `p_{Z|Y}` on `Fin 2 → PMF (Fin 2)` with rows `(4/5, 1/5)` and
`(1/5, 4/5)`. -/
def ex1Channel : DiscreteChannel (Fin 2) (Fin 2) :=
  channelOfMatrix (fun i j ↦ if i = 0 then (if j = 0 then 4 / 5 else 1 / 5)
    else (if j = 0 then 1 / 5 else 4 / 5))
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num,
     fun i ↦ by fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num⟩

/-- First biased adversary joint prior `\hat{p}_{X,Y}^1` with entries
`((3 / 10, 2 / 5), (1 / 5, 1 / 10))`. -/
def ex1AdPrior1 : PMF (Fin 2 × Fin 2) := pmf2 (3 / 10) (2 / 5) (1 / 5) (1 / 10)

/-- Second biased adversary joint prior `\hat{p}_{X,Y}^2` with entries
`((3 / 10, 1 / 10), (1 / 2, 1 / 10))`. -/
def ex1AdPrior2 : PMF (Fin 2 × Fin 2) := pmf2 (3 / 10) (1 / 10) (1 / 2) (1 / 10)

/-- Biased adversary joint prior `((1 / 10, 1 / 20), (1 / 20, 4 / 5))` witnessing higher perceived
leakage than true leakage under the benchmark channel. -/
def ex1AdPriorHigherLeak : PMF (Fin 2 × Fin 2) := pmf2 (1 / 10) (1 / 20) (1 / 20) (4 / 5)

private lemma toReal_ex1Channel (y z : Fin 2) :
    (ex1Channel y z).toReal =
      if y = 0 then (if z = 0 then 4 / 5 else 1 / 5) else (if z = 0 then 1 / 5 else 4 / 5) :=
  toReal_channelOfMatrix_apply _ _ y z

private lemma toReal_margX_pmf2 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a + b + c + d = 1) :
    (margX (pmf2 a b c d ha hb hc hd hs) 0).toReal = a + b ∧
      (margX (pmf2 a b c d ha hb hc hd hs) 1).toReal = c + d := by
  constructor <;> (rw [toReal_margX_apply, Fin.sum_univ_two, toReal_pmf2, toReal_pmf2]; simp)

private lemma toReal_jointXZ_pmf2 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hs : a + b + c + d = 1) :
    (jointXZ (pmf2 a b c d ha hb hc hd hs) ex1Channel (0, 0)).toReal = 4 / 5 * a + 1 / 5 * b ∧
      (jointXZ (pmf2 a b c d ha hb hc hd hs) ex1Channel (0, 1)).toReal = 1 / 5 * a + 4 / 5 * b ∧
      (jointXZ (pmf2 a b c d ha hb hc hd hs) ex1Channel (1, 0)).toReal = 4 / 5 * c + 1 / 5 * d ∧
      (jointXZ (pmf2 a b c d ha hb hc hd hs) ex1Channel (1, 1)).toReal = 1 / 5 * c + 4 / 5 * d := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [toReal_jointXZ_apply, Fin.sum_univ_two, toReal_pmf2, toReal_pmf2,
      toReal_ex1Channel, toReal_ex1Channel]; simp; ring)

private lemma toReal_margZ_pmf2 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hs : a + b + c + d = 1) :
    (margZ (pmf2 a b c d ha hb hc hd hs) ex1Channel 0).toReal =
        4 / 5 * (a + c) + 1 / 5 * (b + d) ∧
      (margZ (pmf2 a b c d ha hb hc hd hs) ex1Channel 1).toReal =
        1 / 5 * (a + c) + 4 / 5 * (b + d) := by
  constructor <;>
    (rw [toReal_margZ_apply, Fin.sum_univ_two, toReal_margY_apply, toReal_margY_apply,
      Fin.sum_univ_two, Fin.sum_univ_two, toReal_pmf2, toReal_pmf2, toReal_pmf2, toReal_pmf2,
      toReal_ex1Channel, toReal_ex1Channel]; simp; ring)

private lemma ex1_adOptPriorCostReal_pmf2 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hs : a + b + c + d = 1) (hr0 : 0 < a + b) (hr1 : 0 < c + d) :
    adOptPriorCostReal ex1TrueJoint (pmf2 a b c d ha hb hc hd hs) =
      -(1 / 2) * Real.log ((a + b) * (c + d)) := by
  have hx_t := toReal_margX_pmf2 (a := 2 / 5) (b := 1 / 10) (c := 1 / 10) (d := 2 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hx_h := toReal_margX_pmf2 ha hb hc hd hs
  rw [adOptPriorCostReal_def, priorCostReal_def, Fin.sum_univ_two, ex1TrueJoint, hx_t.1, hx_t.2,
    hx_h.1, hx_h.2, Real.log_mul hr0.ne' hr1.ne']
  norm_num; ring

private lemma ex1_adPostCostReal_pmf2 {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hs : a + b + c + d = 1) (hj00 : 0 < 4 / 5 * a + 1 / 5 * b)
    (hj01 : 0 < 1 / 5 * a + 4 / 5 * b) (hj10 : 0 < 4 / 5 * c + 1 / 5 * d)
    (hj11 : 0 < 1 / 5 * c + 4 / 5 * d) (hz0 : 0 < 4 / 5 * (a + c) + 1 / 5 * (b + d))
    (hz1 : 0 < 1 / 5 * (a + c) + 4 / 5 * (b + d)) :
    adPostCostReal ex1TrueJoint (pmf2 a b c d ha hb hc hd hs) ex1Channel =
      -(17 / 50) * Real.log ((4 / 5 * a + 1 / 5 * b) / (4 / 5 * (a + c) + 1 / 5 * (b + d))) -
        (8 / 50) * Real.log ((1 / 5 * a + 4 / 5 * b) / (1 / 5 * (a + c) + 4 / 5 * (b + d))) -
        (8 / 50) * Real.log ((4 / 5 * c + 1 / 5 * d) / (4 / 5 * (a + c) + 1 / 5 * (b + d))) -
        (17 / 50) * Real.log ((1 / 5 * c + 4 / 5 * d) / (1 / 5 * (a + c) + 4 / 5 * (b + d))) := by
  have hj_t := toReal_jointXZ_pmf2 (a := 2 / 5) (b := 1 / 10) (c := 1 / 10) (d := 2 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hj_h := toReal_jointXZ_pmf2 ha hb hc hd hs
  have hz_h := toReal_margZ_pmf2 ha hb hc hd hs
  have hflip : ∀ u v : ℝ, 0 < u → 0 < v → -Real.log (v / u) = Real.log (u / v) := fun u v _ _ ↦ by
    rw [← Real.log_inv, inv_div]
  rw [adPostCostReal_def, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, ex1TrueJoint,
    hj_t.1, hj_t.2.1, hj_t.2.2.1, hj_t.2.2.2, hj_h.1, hj_h.2.1, hj_h.2.2.1, hj_h.2.2.2,
    hz_h.1, hz_h.2]
  have hf1 := hflip _ _ hj00 hz0
  have hf2 := hflip _ _ hj01 hz1
  have hf3 := hflip _ _ hj10 hz0
  have hf4 := hflip _ _ hj11 hz1
  linarith

/-- Exact logarithmic formula for the true mutual information leakage of the numerical benchmark.
-/
theorem ex1TrueJoint_infoLeakage :
    infoLeakage ex1TrueJoint ex1Channel =
      Real.log 2 + (17 / 25) * Real.log (17 / 25) + (8 / 25) * Real.log (8 / 25) := by
  have hp : optPriorCostReal (margX ex1TrueJoint) = Real.log 2 := by
    have hx := toReal_margX_pmf2 (a := 2 / 5) (b := 1 / 10) (c := 1 / 10) (d := 2 / 5)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [optPriorCostReal_def, pmfShannonEntropyReal_def, Fin.sum_univ_two, ex1TrueJoint,
      hx.1, hx.2]
    norm_num [Real.negMulLog_def]
    rw [one_div, Real.log_inv]; ring
  have hq : postCostReal ex1TrueJoint ex1Channel =
      -(17 / 25) * Real.log (17 / 25) - (8 / 25) * Real.log (8 / 25) := by
    rw [← adPostCostReal_self]
    nth_rw 2 [ex1TrueJoint]
    rw [ex1_adPostCostReal_pmf2 _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)]
    norm_num; ring
  rw [infoLeakage_def, hp, hq]; ring

private lemma ex1TrueJoint_infoLeakage_bounds :
    66 / 1000 < infoLeakage ex1TrueJoint ex1Channel ∧
      infoLeakage ex1TrueJoint ex1Channel < 67 / 1000 := by
  rw [ex1TrueJoint_infoLeakage]
  have hl := Real.log_two_gt_d9; have hu := Real.log_two_lt_d9
  have h17 := lfb 0 17 25 (25 / 17); have h8 := lfb 1 8 25 (25 / 16)
  norm_num at h17 h8; constructor <;> linarith

private lemma adPrior1_leakage_bounds :
    -(1 / 10 : ℝ) < adLeakageReal ex1TrueJoint ex1AdPrior1 ex1Channel ∧
      adLeakageReal ex1TrueJoint ex1AdPrior1 ex1Channel < 0 := by
  have hp : adOptPriorCostReal ex1TrueJoint ex1AdPrior1 = -(1 / 2) * Real.log (21 / 100) := by
    rw [ex1AdPrior1, ex1_adOptPriorCostReal_pmf2 _ _ _ _ _ (by norm_num) (by norm_num)]; norm_num
  have hq : adPostCostReal ex1TrueJoint ex1AdPrior1 ex1Channel =
      -(17 / 50) * Real.log (16 / 25) - (8 / 50) * Real.log (19 / 25) -
        (8 / 50) * Real.log (9 / 25) - (17 / 50) * Real.log (6 / 25) := by
    rw [ex1AdPrior1, ex1_adPostCostReal_pmf2 _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)]; norm_num
  rw [adLeakageReal_def, hp, hq]
  have hl := Real.log_two_gt_d9; have hu := Real.log_two_lt_d9
  have h21 := lfb 2 21 100 (25 / 21); have h16 := lfb 0 16 25 (25 / 16)
  have h19 := lfb 0 19 25 (25 / 19); have h9 := lfb 1 9 25 (25 / 18)
  have h6 := lfb 2 6 25 (25 / 24)
  norm_num at h21 h16 h19 h9 h6; constructor <;> linarith

/-- The benchmark true leakage is strictly positive while the first biased prior produces strictly
negative perceived leakage. -/
theorem ex1_negative_leakage :
    0 < infoLeakage ex1TrueJoint ex1Channel ∧
      adLeakageReal ex1TrueJoint ex1AdPrior1 ex1Channel < 0 :=
  ⟨by linarith [ex1TrueJoint_infoLeakage_bounds.1], adPrior1_leakage_bounds.2⟩

/-- Witness for the first biased prior `\hat{p}_{X,Y}^1`: its exact biased prior cost equals
`-(1 / 2) * Real.log (21 / 100) > 77 / 100`, and its biased leakage exceeds `-(1 / 10)`. -/
theorem ex1_table1_phat1_erratum :
    adOptPriorCostReal ex1TrueJoint ex1AdPrior1 = -(1 / 2) * Real.log (21 / 100) ∧
      (77 / 100 : ℝ) < adOptPriorCostReal ex1TrueJoint ex1AdPrior1 ∧
      -(1 / 10 : ℝ) < adLeakageReal ex1TrueJoint ex1AdPrior1 ex1Channel := by
  have hp : adOptPriorCostReal ex1TrueJoint ex1AdPrior1 = -(1 / 2) * Real.log (21 / 100) := by
    rw [ex1AdPrior1, ex1_adOptPriorCostReal_pmf2 _ _ _ _ _ (by norm_num) (by norm_num)]; norm_num
  refine ⟨hp, ?_, adPrior1_leakage_bounds.1⟩
  rw [hp]; have hl := Real.log_two_gt_d9; have h21 := lfb 2 21 100 (25 / 21)
  norm_num at h21; linarith

/-- Witness for the second biased prior `\hat{p}_{X,Y}^2`: its exact biased prior cost equals
`-(1 / 2) * Real.log (6 / 25) < 72 / 100`, and its biased leakage is strictly negative. -/
theorem ex1_table1_phat2_erratum :
    adOptPriorCostReal ex1TrueJoint ex1AdPrior2 = -(1 / 2) * Real.log (6 / 25) ∧
      adOptPriorCostReal ex1TrueJoint ex1AdPrior2 < (72 / 100 : ℝ) ∧
      adLeakageReal ex1TrueJoint ex1AdPrior2 ex1Channel < 0 := by
  have hp : adOptPriorCostReal ex1TrueJoint ex1AdPrior2 = -(1 / 2) * Real.log (6 / 25) := by
    rw [ex1AdPrior2, ex1_adOptPriorCostReal_pmf2 _ _ _ _ _ (by norm_num) (by norm_num)]; norm_num
  have hq : adPostCostReal ex1TrueJoint ex1AdPrior2 ex1Channel =
      -(17 / 50) * Real.log (13 / 34) - (8 / 50) * Real.log (7 / 16) -
        (8 / 50) * Real.log (21 / 34) - (17 / 50) * Real.log (9 / 16) := by
    rw [ex1AdPrior2, ex1_adPostCostReal_pmf2 _ _ _ _ _ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)]; norm_num
  refine ⟨hp, ?_, ?_⟩
  · rw [hp]; have hu := Real.log_two_lt_d9; have h6 := lfb 2 6 25 (25 / 24)
    norm_num at h6; linarith
  · rw [adLeakageReal_def, hp, hq]
    have hl := Real.log_two_gt_d9; have hu := Real.log_two_lt_d9
    have h6 := lfb 2 6 25 (25 / 24); have h13 := lfb 1 13 34 (17 / 13)
    have h7 := lfb 1 7 16 (8 / 7); have h21 := lfb 0 21 34 (34 / 21)
    have h9 := lfb 0 9 16 (16 / 9)
    norm_num at h6 h13 h7 h21 h9; linarith

/-- Non-vacuous witness that a biased prior satisfying all standing assumptions can exhibit
strictly higher perceived leakage than true leakage: `0 < infoLeakage ex1TrueJoint ex1Channel`
and `infoLeakage ex1TrueJoint ex1Channel < adLeakageReal ex1TrueJoint ex1AdPriorHigherLeak
ex1Channel`. -/
theorem ex1_higher_leakage :
    Assump1 ex1TrueJoint ∧ Assump2c ex1TrueJoint ex1AdPriorHigherLeak ∧
      0 < infoLeakage ex1TrueJoint ex1Channel ∧
      infoLeakage ex1TrueJoint ex1Channel <
        adLeakageReal ex1TrueJoint ex1AdPriorHigherLeak ex1Channel := by
  have h1 : Assump1 ex1TrueJoint := by
    refine ⟨fun x h0 ↦ ?_, fun y h0 ↦ ?_⟩
    · have htr := congrArg ENNReal.toReal h0
      rw [margX_apply, Fin.sum_univ_two, ENNReal.toReal_add (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _)] at htr
      fin_cases x <;> simp only [ex1TrueJoint, toReal_pmf2] at htr <;> norm_num at htr
    · have htr := congrArg ENNReal.toReal h0
      rw [margY_apply, Fin.sum_univ_two, ENNReal.toReal_add (PMF.apply_ne_top _ _)
        (PMF.apply_ne_top _ _)] at htr
      fin_cases y <;> simp only [ex1TrueJoint, toReal_pmf2] at htr <;> norm_num at htr
  have h2c : Assump2c ex1TrueJoint ex1AdPriorHigherLeak := fun x y _ h0 ↦ by
    have htr := congrArg ENNReal.toReal h0
    simp only [ex1AdPriorHigherLeak, toReal_pmf2] at htr
    fin_cases x <;> fin_cases y <;> norm_num at htr
  refine ⟨h1, h2c, by linarith [ex1TrueJoint_infoLeakage_bounds.1], ?_⟩
  have htrue := ex1TrueJoint_infoLeakage_bounds.2
  suffices hhigh : 14 / 100 < adLeakageReal ex1TrueJoint ex1AdPriorHigherLeak ex1Channel by
    linarith
  have hp : adOptPriorCostReal ex1TrueJoint ex1AdPriorHigherLeak =
      -(1 / 2) * Real.log (51 / 400) := by
    rw [ex1AdPriorHigherLeak, ex1_adOptPriorCostReal_pmf2 _ _ _ _ _ (by norm_num) (by norm_num)]
    norm_num
  have hq : adPostCostReal ex1TrueJoint ex1AdPriorHigherLeak ex1Channel =
      -(17 / 50) * Real.log (9 / 29) - (8 / 50) * Real.log (6 / 71) -
        (8 / 50) * Real.log (20 / 29) - (17 / 50) * Real.log (65 / 71) := by
    rw [ex1AdPriorHigherLeak, ex1_adPostCostReal_pmf2 _ _ _ _ _ (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num
  rw [adLeakageReal_def, hp, hq]
  have hl := Real.log_two_gt_d9; have hu := Real.log_two_lt_d9
  have h51 := lfb 2 51 400 (100 / 51); have h9 := lfb 1 9 29 (29 / 18)
  have h6 := lfb 3 6 71 (71 / 48); have h20 := lfb 0 20 29 (29 / 20)
  have h65 := lfb 0 65 71 (71 / 65)
  norm_num at h51 h9 h6 h20 h65; linarith

end Example1AndErrata

/-! ### Multiplicative prior perturbations and support preservation (Section 6.2) -/

section MultiplicativePerturbation

variable {X Y : Type*}

private lemma sum_mul_pos_of_pos_factors [Fintype X] [Fintype Y] (pXY : PMF (X × Y))
    {w : X × Y → ℝ} (hw : ∀ xy, 0 < w xy) :
    0 < ∑ xy : X × Y, w xy * (pXY xy).toReal := by
  obtain ⟨xy₀, hxy₀⟩ := pXY.support_nonempty
  have hp₀ : 0 < (pXY xy₀).toReal :=
    ENNReal.toReal_pos ((pXY.mem_support_iff xy₀).1 hxy₀) (pXY.apply_ne_top xy₀)
  exact lt_of_lt_of_le (mul_pos (hw xy₀) hp₀) (Finset.single_le_sum
    (fun xy _ ↦ mul_nonneg (hw xy).le ENNReal.toReal_nonneg) (Finset.mem_univ xy₀))

/-- Normalized joint PMF obtained by multiplying each entry of `pXY` by a strictly positive
perturbation factor `w (x, y) > 0` (such as `w (x, y) ∈ [1 - γ, 1 + γ]` for `γ ∈ (0, 1)`). -/
def multiplicativePerturbPMF [Fintype X] [Fintype Y] (pXY : PMF (X × Y))
    (w : X × Y → ℝ) (hw : ∀ xy, 0 < w xy) : PMF (X × Y) :=
  PMF.ofFintype (fun xy ↦
    ENNReal.ofReal ((w xy * (pXY xy).toReal) / ∑ uv : X × Y, w uv * (pXY uv).toReal)) (by
    have hZ : 0 < ∑ uv : X × Y, w uv * (pXY uv).toReal := sum_mul_pos_of_pos_factors pXY hw
    rw [← ENNReal.ofReal_sum_of_nonneg fun xy _ ↦
      div_nonneg (mul_nonneg (hw xy).le ENNReal.toReal_nonneg) hZ.le,
      ← Finset.sum_div, div_self hZ.ne', ENNReal.ofReal_one])

/-- Definitional unfolding of `multiplicativePerturbPMF`. -/
lemma multiplicativePerturbPMF_def [Fintype X] [Fintype Y] (pXY : PMF (X × Y))
    (w : X × Y → ℝ) (hw : ∀ xy, 0 < w xy) :
    multiplicativePerturbPMF pXY w hw = PMF.ofFintype (fun xy ↦
      ENNReal.ofReal ((w xy * (pXY xy).toReal) / ∑ uv : X × Y, w uv * (pXY uv).toReal)) (by
      have hZ : 0 < ∑ uv : X × Y, w uv * (pXY uv).toReal := sum_mul_pos_of_pos_factors pXY hw
      rw [← ENNReal.ofReal_sum_of_nonneg fun xy _ ↦
        div_nonneg (mul_nonneg (hw xy).le ENNReal.toReal_nonneg) hZ.le,
        ← Finset.sum_div, div_self hZ.ne', ENNReal.ofReal_one]) := rfl

/-- Real-valued entry evaluation of `multiplicativePerturbPMF`. -/
@[simp, grind =]
theorem toReal_multiplicativePerturbPMF_apply [Fintype X] [Fintype Y] (pXY : PMF (X × Y))
    (w : X × Y → ℝ) (hw : ∀ xy, 0 < w xy) (xy : X × Y) :
    (multiplicativePerturbPMF pXY w hw xy).toReal =
      (w xy * (pXY xy).toReal) / ∑ uv : X × Y, w uv * (pXY uv).toReal := by
  have hZ : 0 < ∑ uv : X × Y, w uv * (pXY uv).toReal := sum_mul_pos_of_pos_factors pXY hw
  rw [multiplicativePerturbPMF_def, PMF.ofFintype_apply,
    ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (hw xy).le ENNReal.toReal_nonneg) hZ.le)]

/-- Any strictly positive multiplicative perturbation `w` preserves `Assump2c` (and therefore
`Assump2a` and `Assump2b` under `Assump1 pXY`), covering all `γ ∈ (0, 1)` perturbations
`w (x, y) ∈ [1 - γ, 1 + γ]` in Section 6.2. -/
theorem assump2c_multiplicativePerturbPMF [Fintype X] [Fintype Y] (pXY : PMF (X × Y))
    (w : X × Y → ℝ) (hw : ∀ xy, 0 < w xy) :
    Assump2c pXY (multiplicativePerturbPMF pXY w hw) := by
  rw [assump2c_iff]
  intro x y hpxy
  rw [toReal_multiplicativePerturbPMF_apply]
  exact div_pos (mul_pos (hw (x, y)) hpxy) (sum_mul_pos_of_pos_factors pXY hw)

/-- Census specialization of Section 6.2: for any empirical census table `counts` with positive
total count, percentage level `γ ∈ (0, 1)`, and multiplicative weights `w (x, y) ∈ [1 - γ, 1 + γ]`,
the normalized perturbed belief satisfies `Assump2c` relative to `pmfOfCounts counts hpos`. -/
theorem census_multiplicativePerturb_assump2c
    (counts : CensusPrivate × CensusPublic → ℕ)
    (hpos : 0 < ∑ xy : CensusPrivate × CensusPublic, counts xy)
    {γ : ℝ} (hγ : γ < 1) (w : CensusPrivate × CensusPublic → ℝ)
    (hw : ∀ xy, w xy ∈ Set.Icc (1 - γ) (1 + γ)) :
    Assump2c (pmfOfCounts counts hpos)
      (multiplicativePerturbPMF (pmfOfCounts counts hpos) w fun xy ↦ by linarith [(hw xy).1]) :=
  assump2c_multiplicativePerturbPMF (pmfOfCounts counts hpos) w fun xy ↦ by linarith [(hw xy).1]

end MultiplicativePerturbation

end

end Papers.arxiv_2106_14643
