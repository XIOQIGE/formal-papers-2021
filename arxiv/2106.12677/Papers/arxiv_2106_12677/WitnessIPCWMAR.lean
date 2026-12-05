module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Judith J. Lok, Department of Mathematics,
   Statistics, Boston University, "Optimal estimation of coarse structural nested mean models
   with application to initiating ART in HIV infected patients", arXiv:2106.12677,
   https://arxiv.org/abs/2106.12677. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_12677.WitnessProcess
public import Papers.arxiv_2106_12677.CensoringIPCW

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import TauCeti.Probability.Independence.Conditional

/-!
# Monotone MAR Censoring and IPCW Double-Robustness Witness (`sysCW`, `CW`, `cModW`)

Construction of an explicit `512`-point finite longitudinal process `sysCW` on `ΩCW = ΩW × Fin 4`
with monotone dropout censoring `CW` (`C_0 = 0`, `C_1 = 1_{r=0}`, `C_2 = 1_{r ≤ 1}`) and exact
survival model `cModW` (`1`, `3/4`, `2/3`), verifying simultaneous joint non-vacuity of:

* `IsMonotoneCensoring`, `IsConsistent`, `IsNoUnmeasuredConfounding`, `IsCorrectSNMMModel`, and
  `IsCorrectPropensityModel`.
* Missing-at-random censoring `IsCensoringMAR` and `IsCorrectCensoringModel`.
* Full instantiation of `theorem_IPCW_DR_unbiased` (`sysCW_ipcw_dr_witness`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Topology Matrix

namespace Papers.arxiv_2106_12677

section MonotoneMARIPCWWitness

/-- Product sample space `ΩW × Fin 4` (`512` atoms) for independent monotone MAR dropout. -/
abbrev ΩCW := ΩW × Fin 4

/-- Uniform `512`-point probability measure on `ΩCW`. -/
def PCW : Measure ΩCW := uniformFinMeasure ΩCW

instance : IsProbabilityMeasure PCW := isProbabilityMeasure_uniformFinMeasure ΩCW

/-- Lift of `sysW` to `ΩCW = ΩW × Fin 4`. -/
def sysCW : CoarseSNMMProcess 1 ΩCW ℝ where
  L k ω := sysW.L k ω.1
  outcomeOfCov := id
  A k ω := sysW.A k ω.1
  L0 k ω := sysW.L0 k ω.1
  Y0 k ω := sysW.Y0 k ω.1
  Ym m k ω := sysW.Ym m k ω.1
  measurable_L _ := Measurable.of_discrete
  measurable_outcomeOfCov := measurable_id
  measurable_A _ := Measurable.of_discrete
  measurable_L0 _ := Measurable.of_discrete
  measurable_Y0 _ := Measurable.of_discrete
  measurable_Ym _ _ := Measurable.of_discrete
  monotone_A k hk ω ha := sysW.monotone_A k hk ω.1 ha

/-- Monotone dropout indicator `C_0 = 0`, `C_1 = 1_{r=0}`, `C_2 = 1_{r ≤ 1}`. -/
def CW : ℕ → ΩCW → Bool
  | 0, _ => false
  | 1, (_, r) => decide (r.1 = 0)
  | _ + 2, (_, r) => decide (r.1 ≤ 1)

/-- Exact censoring survival model `cModW 0 = 1`, `cModW 1 = 3/4`, `cModW 2 = 2/3`. -/
def cModW (p : ℕ) (_ : Fin p → ℝ × Bool) : ℝ :=
  match p with
  | 0 => 1
  | 1 => 3 / 4
  | _ + 2 => 2 / 3

private lemma sum_omegaCW (f : ΩCW → ℝ) :
    ∑ ωr : ΩCW, f ωr = ∑ ω : ΩW, ∑ r : Fin 4, f (ω, r) := by
  simp only [Fintype.sum_prod_type]

private lemma fiberAvgOn_fst_lift {α : Type} (EW : Set ΩW) (φW : ΩW → α) (fW : ΩW → ℝ)
    (ωr : ΩCW) :
    fiberAvgOn (Prod.fst ⁻¹' EW) (fun x : ΩCW ↦ φW x.1) (fun x : ΩCW ↦ fW x.1) ωr =
      fiberAvgOn EW φW fW ωr.1 := by
  classical
  rw [fiberAvgOn_eq_sum_filter, fiberAvgOn_eq_sum_filter]
  have hs : ∀ g : ΩW → ℝ,
      (∑ x : ΩCW, if x ∈ Prod.fst ⁻¹' EW ∧ φW x.1 = φW ωr.1 then g x.1 else 0) =
      (∑ ω' : ΩW, if ω' ∈ EW ∧ φW ω' = φW ωr.1 then g ω' else 0) * 4 := fun g ↦ by
    rw [sum_omegaCW]
    simp only [Set.mem_preimage, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hs fW, hs (fun _ ↦ 1), mul_div_mul_right _ _ (by norm_num)]

private lemma fiberAvgOn_snd_indep_cond {α : Type} (ER : Set (Fin 4)) (φW : ΩW → α)
    (b : Fin 4 → Bool) (fW : ΩW → ℝ) {ωr : ΩCW} (hωr : ωr.2 ∈ ER) :
    fiberAvgOn (Prod.snd ⁻¹' ER) (fun x : ΩCW ↦ (φW x.1, b x.2)) (fun x : ΩCW ↦ fW x.1) ωr =
      fiberAvgOn Set.univ φW fW ωr.1 := by
  classical
  rw [fiberAvgOn_eq_sum_filter, fiberAvgOn_eq_sum_filter]
  have hs : ∀ g : ΩW → ℝ,
      (∑ x : ΩCW, if x ∈ Prod.snd ⁻¹' ER ∧ (φW x.1, b x.2) = (φW ωr.1, b ωr.2)
        then g x.1 else 0) =
      (∑ r' : Fin 4, if r' ∈ ER ∧ b r' = b ωr.2 then (1 : ℝ) else 0) *
        (∑ ω' : ΩW, if ω' ∈ Set.univ ∧ φW ω' = φW ωr.1 then g ω' else 0) := fun g ↦ by
    rw [sum_omegaCW, Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r' _ ↦ ?_
    by_cases hr' : r' ∈ ER ∧ b r' = b ωr.2
    · have hite : (if r' ∈ ER ∧ b r' = b ωr.2 then (1 : ℝ) else 0) = 1 := ite_eq_left hr'
      rw [hite, one_mul]
      refine Finset.sum_congr rfl fun ω' _ ↦ by
        simp only [Set.mem_preimage, Prod.ext_iff, Set.mem_univ, true_and]
        by_cases hφ : φW ω' = φW ωr.1 <;> simp [hr', hφ]
    · have hite : (if r' ∈ ER ∧ b r' = b ωr.2 then (1 : ℝ) else 0) = 0 := ite_eq_right hr'
      rw [hite, zero_mul]
      exact Finset.sum_eq_zero fun ω' _ ↦ by
        simp only [Set.mem_preimage, Prod.ext_iff]
        split_ifs with h
        · exact absurd ⟨h.1, h.2.2⟩ hr'
        · rfl
  have hden0 : (∑ r' : Fin 4, if r' ∈ ER ∧ b r' = b ωr.2 then (1 : ℝ) else 0) ≠ 0 := by
    have hpos : 0 < ∑ r' : Fin 4, if r' ∈ ER ∧ b r' = b ωr.2 then (1 : ℝ) else 0 :=
      Finset.sum_pos' (fun _ _ ↦ by split_ifs <;> norm_num)
        ⟨ωr.2, Finset.mem_univ _, by simp [hωr]⟩
    exact hpos.ne'
  rw [hs fW, hs (fun _ ↦ 1), mul_div_mul_left _ _ hden0]

private lemma sysCW_overlineAZero (m : ℕ) :
    sysCW.overlineAZero m = Prod.fst ⁻¹' sysW.overlineAZero m := rfl
private lemma sysCW_initTimeEq (m : ℕ) : sysCW.initTimeEq m = Prod.fst ⁻¹' sysW.initTimeEq m := rfl
private lemma sysCW_sigmaL_eq (m : ℕ) :
    sysCW.sigmaL m = MeasurableSpace.comap (sysCW.histL m) inferInstance := rfl
private lemma sysCW_sigmaL0_eq (m : ℕ) :
    sysCW.sigmaL0 m = MeasurableSpace.comap (sysCW.histL0 m) inferInstance := rfl
private lemma sysCW_sigmaABefore_eq (m : ℕ) :
    sysCW.sigmaABefore m = ⨆ j ∈ Finset.range m, MeasurableSpace.comap (sysCW.A j) inferInstance :=
  rfl

lemma CW_monotone : IsMonotoneCensoring 1 CW := by
  intro p hp ωr hC
  interval_cases p
  · simp [CW] at hC
  · simp only [CW, decide_eq_true_eq] at hC ⊢; omega

lemma sysCW_consistent : IsConsistent sysCW := by
  rw [isConsistent_iff]
  refine ⟨fun k hk ωr hkT ↦ ?_, fun m hm k hk ωr hmT ↦ ?_⟩
  · exact ((isConsistent_iff sysW).mp sysW_consistent).1 k hk ωr.1 hkT
  · exact ((isConsistent_iff sysW).mp sysW_consistent).2 m hm k hk ωr.1 hmT

lemma sysCW_nuc : IsNoUnmeasuredConfounding sysCW PCW := by
  rw [isNoUnmeasuredConfounding_iff]
  intro m hm k hmk hk
  have hnucW := (isNoUnmeasuredConfounding_iff sysW).mp sysW_nuc m hm k hmk hk
  refine TauCeti.Probability.condIndep_of_indicator_condExp_eq
    (sysCW.measurable_A m).comap_le (sysCW.sigmaG_le m) (sysCW.measurable_Y0 k).comap_le
    fun H hH ↦ ?_
  rcases hH with ⟨U, hU, rfl⟩
  let hIndW : ΩW → ℝ := ((sysW.Y0 k) ⁻¹' U).indicator (fun _ ↦ (1 : ℝ))
  let hInd : ΩCW → ℝ := ((sysCW.Y0 k) ⁻¹' U).indicator (fun _ ↦ (1 : ℝ))
  have hInd_eq : hInd = fun x : ΩCW ↦ hIndW x.1 := rfl
  have hm_eq : MeasurableSpace.comap (sysCW.A m) inferInstance ⊔ sysCW.sigmaG m =
      sysCW.sigmaH m := (sysCW.sigmaH_eq_comap_A_sup_sigmaG m).symm
  have hG0 : sysCW.sigmaG 0 = MeasurableSpace.comap (sysCW.histL 0) inferInstance := by
    have hb : sysCW.sigmaABefore 0 = ⊥ :=
      le_antisymm (iSup₂_le fun _ hj ↦ absurd (Finset.mem_range.mp hj) (Nat.not_lt_zero _)) bot_le
    rw [CoarseSNMMProcess.sigmaG_def, hb, sup_bot_eq]; rfl
  have hG1 : sysCW.sigmaG 1 =
      MeasurableSpace.comap (fun x : ΩCW ↦ (sysW.histL 1 x.1, sysW.A 0 x.1)) inferInstance := by
    have hab : sysCW.sigmaABefore 1 = MeasurableSpace.comap (sysCW.A 0) inferInstance := by
      refine le_antisymm (iSup₂_le fun j hj ↦ ?_)
        (le_iSup₂_of_le 0 (Finset.mem_range.mpr (by omega)) le_rfl)
      have hj0 : j = 0 := by simpa using Finset.mem_range.mp hj
      subst hj0; exact le_rfl
    rw [CoarseSNMMProcess.sigmaG_def, hab, comap_pair_bool]; rfl
  have hH0 : sysCW.sigmaH 0 =
      MeasurableSpace.comap (fun x : ΩCW ↦ (sysW.histL 0 x.1, sysW.A 0 x.1)) inferInstance := by
    rw [sysCW.sigmaH_eq_comap_A_sup_sigmaG 0, hG0, sup_comm, ← comap_pair_bool]; rfl
  have hH1 : sysCW.sigmaH 1 = MeasurableSpace.comap (fun x : ΩCW ↦
      ((sysW.histL 1 x.1, sysW.A 0 x.1), sysW.A 1 x.1)) inferInstance := by
    rw [sysCW.sigmaH_eq_comap_A_sup_sigmaG 1, hG1, sup_comm, ← comap_pair_bool]; rfl
  have hW_ce := TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
    (sysW.measurable_A m).comap_le (sysW.sigmaG_le m) (sysW.measurable_Y0 k).comap_le
    hnucW (H := (sysW.Y0 k) ⁻¹' U) ⟨U, hU, rfl⟩
  have hW_G0 : sysW.sigmaG 0 = MeasurableSpace.comap (sysW.histL 0) inferInstance := by
    have hb : sysW.sigmaABefore 0 = ⊥ :=
      le_antisymm (iSup₂_le fun _ hj ↦ absurd (Finset.mem_range.mp hj) (Nat.not_lt_zero _)) bot_le
    rw [CoarseSNMMProcess.sigmaG_def, hb, sup_bot_eq]; rfl
  have hW_G1 : sysW.sigmaG 1 =
      MeasurableSpace.comap (fun ω : ΩW ↦ (sysW.histL 1 ω, sysW.A 0 ω)) inferInstance := by
    have hab : sysW.sigmaABefore 1 = MeasurableSpace.comap (sysW.A 0) inferInstance := by
      refine le_antisymm (iSup₂_le fun j hj ↦ ?_)
        (le_iSup₂_of_le 0 (Finset.mem_range.mpr (by omega)) le_rfl)
      have hj0 : j = 0 := by simpa using Finset.mem_range.mp hj
      subst hj0; exact le_rfl
    rw [CoarseSNMMProcess.sigmaG_def, hab, comap_pair_bool]; rfl
  have hW_H0 : sysW.sigmaH 0 =
      MeasurableSpace.comap (fun ω : ΩW ↦ (sysW.histL 0 ω, sysW.A 0 ω)) inferInstance := by
    rw [sysW.sigmaH_eq_comap_A_sup_sigmaG 0, hW_G0, sup_comm, ← comap_pair_bool]
  have hW_H1 : sysW.sigmaH 1 = MeasurableSpace.comap (fun ω : ΩW ↦
      ((sysW.histL 1 ω, sysW.A 0 ω), sysW.A 1 ω)) inferInstance := by
    rw [sysW.sigmaH_eq_comap_A_sup_sigmaG 1, hW_G1, sup_comm, ← comap_pair_bool]
  rw [hm_eq]; interval_cases m
  · rw [hH0, hG0]
    dsimp only [PCW]
    refine (condExp_comap_eq_fiberAvg _ hInd).trans ?_
    refine EventuallyEq.trans ?_ (condExp_comap_eq_fiberAvg (sysCW.histL 0) hInd).symm
    refine Eventually.of_forall fun ωr ↦ ?_
    rw [hInd_eq, show (Set.univ : Set ΩCW) = Prod.fst ⁻¹' Set.univ from rfl,
      show sysCW.histL 0 = fun x : ΩCW ↦ sysW.histL 0 x.1 from rfl,
      fiberAvgOn_fst_lift Set.univ (fun ω ↦ (sysW.histL 0 ω, sysW.A 0 ω)) hIndW ωr,
      fiberAvgOn_fst_lift Set.univ (sysW.histL 0) hIndW ωr]
    have ha := (condExp_comap_eq_fiberAvg (fun ω ↦ (sysW.histL 0 ω, sysW.A 0 ω)) hIndW).symm
    have hb := condExp_comap_eq_fiberAvg (sysW.histL 0) hIndW
    rw [← hW_H0, sysW.sigmaH_eq_comap_A_sup_sigmaG 0] at ha
    rw [← hW_G0] at hb
    have hW1 := ha.trans (hW_ce.trans hb)
    rw [← Measure.restrict_univ (μ := uniformFinMeasure ΩW)] at hW1
    exact ae_iff_forall_uniformFinMeasure.mp hW1 ωr.1 (Set.mem_univ _)
  · rw [hH1, hG1]
    dsimp only [PCW]
    refine (condExp_comap_eq_fiberAvg _ hInd).trans ?_
    refine EventuallyEq.trans ?_ (condExp_comap_eq_fiberAvg _ hInd).symm
    refine Eventually.of_forall fun ωr ↦ ?_
    rw [hInd_eq, show (Set.univ : Set ΩCW) = Prod.fst ⁻¹' Set.univ from rfl,
      fiberAvgOn_fst_lift Set.univ (fun ω ↦ ((sysW.histL 1 ω, sysW.A 0 ω), sysW.A 1 ω)) hIndW ωr,
      fiberAvgOn_fst_lift Set.univ (fun ω ↦ (sysW.histL 1 ω, sysW.A 0 ω)) hIndW ωr]
    have ha := (condExp_comap_eq_fiberAvg (fun ω ↦ ((sysW.histL 1 ω, sysW.A 0 ω), sysW.A 1 ω))
      hIndW).symm
    have hb := condExp_comap_eq_fiberAvg (fun ω ↦ (sysW.histL 1 ω, sysW.A 0 ω)) hIndW
    rw [← hW_H1, sysW.sigmaH_eq_comap_A_sup_sigmaG 1] at ha
    rw [← hW_G1] at hb
    have hW1 := ha.trans (hW_ce.trans hb)
    rw [← Measure.restrict_univ (μ := uniformFinMeasure ΩW)] at hW1
    exact ae_iff_forall_uniformFinMeasure.mp hW1 ωr.1 (Set.mem_univ _)

lemma sysCW_correctSNMM : IsCorrectSNMMModel sysCW PCW (linearGamma ϕW) ψWStar := by
  intro m hm k hmk hk
  rw [coarseSNMMCondExp_def, condExpOn_def, sysCW_sigmaL0_eq]
  dsimp only [PCW]
  refine EventuallyEq.trans ?_
    (condExpOn_comap_eq_fiberAvgOn (sysCW.initTimeEq m) (sysCW.histL0 m) _).symm
  refine ae_restrict_of_forall_mem MeasurableSet.of_discrete fun ωr hωr ↦ ?_
  dsimp only
  have hW_snmm := sysW_correctSNMM m hm k hmk hk
  rw [coarseSNMMCondExp_def, condExpOn_def, sysW_sigmaL0_eq] at hW_snmm
  have hW_fa := condExpOn_comap_eq_fiberAvgOn (sysW.initTimeEq m) (sysW.histL0 m)
    (fun ω ↦ sysW.Ym m k ω - sysW.Y0 k ω)
  have hW_eq : (fun ω ↦ linearGamma ϕW ψWStar m k (sysW.histL0 m ω))
      =ᵐ[PW.restrict (sysW.initTimeEq m)]
      fiberAvgOn (sysW.initTimeEq m) (sysW.histL0 m) (fun ω ↦ sysW.Ym m k ω - sysW.Y0 k ω) :=
    hW_snmm.trans hW_fa
  have hω_mem : ωr.1 ∈ sysW.initTimeEq m := hωr
  have hpt := (ae_iff_forall_uniformFinMeasure.mp hW_eq) ωr.1 hω_mem
  have heq : (fun x : ΩCW ↦ sysCW.Ym m k x - sysCW.Y0 k x) =
      fun x : ΩCW ↦ sysW.Ym m k x.1 - sysW.Y0 k x.1 := rfl
  rw [sysCW_initTimeEq, show sysCW.histL0 m = fun x : ΩCW ↦ sysW.histL0 m x.1 from rfl, heq,
    fiberAvgOn_fst_lift (sysW.initTimeEq m) (sysW.histL0 m)
      (fun ω ↦ sysW.Ym m k ω - sysW.Y0 k ω) ωr]
  exact hpt

lemma sysCW_correctPropensity : IsCorrectPropensityModel sysCW PCW pModW := by
  intro m hm
  rw [propensityCondExp_def, condExpOn_def, sysCW_sigmaL_eq]
  dsimp only [PCW]
  refine EventuallyEq.trans ?_
    (condExpOn_comap_eq_fiberAvgOn (sysCW.overlineAZero m) (sysCW.histL m) _).symm
  refine ae_restrict_of_forall_mem MeasurableSet.of_discrete fun ωr hωr ↦ ?_
  dsimp only
  have hpW := sysW_propensity_eq m hm
  rw [propensityCondExp_def, condExpOn_def, sysW_sigmaL_eq] at hpW
  have hfa : (fun ω ↦ pModW m (sysW.histL m ω)) =ᵐ[PW.restrict (sysW.overlineAZero m)]
      fiberAvgOn (sysW.overlineAZero m) (sysW.histL m) (fun ω ↦ boolInd (sysW.A m ω)) :=
    hpW.symm.trans (condExpOn_comap_eq_fiberAvgOn (sysW.overlineAZero m) (sysW.histL m)
      (fun ω ↦ boolInd (sysW.A m ω)))
  have hpt := ae_iff_forall_uniformFinMeasure.mp hfa ωr.1 hωr
  rw [sysCW_overlineAZero, show sysCW.histL m = fun x : ΩCW ↦ sysW.histL m x.1 from rfl,
    show (fun x : ΩCW ↦ boolInd (sysCW.A m x)) = fun x : ΩCW ↦ boolInd (sysW.A m x.1) from rfl,
    fiberAvgOn_fst_lift (sysW.overlineAZero m) (sysW.histL m) (fun ω ↦ boolInd (sysW.A m ω)) ωr]
  exact hpt

lemma sysCW_censoringMAR : IsCensoringMAR sysCW CW PCW := by
  rw [isCensoringMAR_iff]
  intro p hp
  rcases p with _ | p
  · exact (censoringMAR_zero_of_C_zero_false sysCW (C := CW) PCW fun _ ↦ rfl).1
  · have hp_le : p = 0 ∨ p = 1 := by omega
    let ER : Set (Fin 4) := if p = 0 then Set.univ else {r : Fin 4 | r.1 ≠ 0}
    have huncens : uncensoredBefore CW (p + 1) = Prod.snd ⁻¹' ER := by
      ext ⟨ω, r⟩
      rcases hp_le with rfl | rfl
      · simp [ER, mem_uncensoredBefore, CW]
      · simp only [ER, one_ne_zero, ↓reduceIte, Set.mem_preimage, Set.mem_ofPred_eq,
          mem_uncensoredBefore]
        refine ⟨fun h ↦ by simpa [CW] using h 1 (by omega), fun hr j hj ↦ ?_⟩
        interval_cases j
        · rfl
        · simpa [CW] using hr
    have hcomp_le : sigmaCompleteData sysCW ≤ MeasurableSpace.comap Prod.fst inferInstance := by
      rw [sigmaCompleteData_def, sysCW_sigmaL_eq, sysCW_sigmaABefore_eq]
      refine sup_le ?_ (iSup₂_le fun j _ ↦ ?_)
      · rw [show sysCW.histL (1 + 1) = sysW.histL (1 + 1) ∘ Prod.fst from rfl,
          ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (sysW.measurable_histL (1 + 1)).comap_le
      · rw [show sysCW.A j = sysW.A j ∘ Prod.fst from rfl, ← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (sysW.measurable_A j).comap_le
    refine TauCeti.Probability.condIndep_of_indicator_condExp_eq
      (Measurable.of_discrete.comap_le) (sigmaCompletePast_le sysCW (p + 1))
      (hcomp_le.trans (measurable_fst : Measurable (Prod.fst : ΩCW → ΩW)).comap_le) fun H hH ↦ ?_
    obtain ⟨U, _, rfl⟩ := hcomp_le _ hH
    let hIndW : ΩW → ℝ := U.indicator (fun _ ↦ (1 : ℝ))
    let hInd : ΩCW → ℝ := (Prod.fst ⁻¹' U).indicator (fun _ ↦ (1 : ℝ))
    have hInd_eq : hInd = fun x : ΩCW ↦ hIndW x.1 := funext fun ⟨ω, r⟩ ↦ by
      by_cases h : ω ∈ U <;> simp [hInd, hIndW, h]
    have hsup_eq : MeasurableSpace.comap (CW (p + 1)) inferInstance ⊔
        sigmaCompletePast sysCW (p + 1) =
        MeasurableSpace.comap (fun x : ΩCW ↦ (histLA sysW (p + 1) x.1, CW (p + 1) x))
          inferInstance := by
      rw [← comap_histLA_eq_sigmaCompletePast sysCW (p + 1), sup_comm, ← comap_pair_bool]; rfl
    have hpast_eq : sigmaCompletePast sysCW (p + 1) =
        MeasurableSpace.comap (fun x : ΩCW ↦ histLA sysW (p + 1) x.1) inferInstance := by
      rw [← comap_histLA_eq_sigmaCompletePast sysCW (p + 1)]; rfl
    rw [hsup_eq, hpast_eq, huncens]
    dsimp only [PCW]
    refine (condExpOn_comap_eq_fiberAvgOn (Prod.snd ⁻¹' ER) _ hInd).trans ?_
    refine EventuallyEq.trans ?_
      (condExpOn_comap_eq_fiberAvgOn (Prod.snd ⁻¹' ER) _ hInd).symm
    refine ae_restrict_of_forall_mem MeasurableSet.of_discrete fun ωr hωr ↦ ?_
    have hωr' : ωr.2 ∈ ER := hωr
    rw [hInd_eq]
    have hL := fiberAvgOn_snd_indep_cond ER (histLA sysW (p + 1))
      (fun r ↦ CW (p + 1) (ωr.1, r)) hIndW hωr'
    have hCW_fst : (fun x : ΩCW ↦ (histLA sysW (p + 1) x.1, CW (p + 1) x)) =
        fun x : ΩCW ↦ (histLA sysW (p + 1) x.1, CW (p + 1) (ωr.1, x.2)) := by
      funext x; rcases x with ⟨ω, r⟩; rcases hp_le with rfl | rfl <;> rfl
    have hR := fiberAvgOn_snd_indep_cond ER (histLA sysW (p + 1)) (fun _ ↦ true) hIndW hωr'
    have hconst : fiberAvgOn (Prod.snd ⁻¹' ER) (fun x : ΩCW ↦ histLA sysW (p + 1) x.1)
        (fun x : ΩCW ↦ hIndW x.1) ωr =
        fiberAvgOn (Prod.snd ⁻¹' ER) (fun x : ΩCW ↦ (histLA sysW (p + 1) x.1, true))
        (fun x : ΩCW ↦ hIndW x.1) ωr := by
      classical
      rw [fiberAvgOn_eq_sum_filter, fiberAvgOn_eq_sum_filter]
      have hiff : ∀ x : ΩCW,
          (x ∈ Prod.snd ⁻¹' ER ∧ histLA sysW (p + 1) x.1 = histLA sysW (p + 1) ωr.1) ↔
          (x ∈ Prod.snd ⁻¹' ER ∧
            (histLA sysW (p + 1) x.1, true) = (histLA sysW (p + 1) ωr.1, true)) := fun x ↦
        ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, Prod.ext h2 rfl⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, (Prod.ext_iff.mp h2).1⟩⟩
      refine congrArg₂ (· / ·)
        (Finset.sum_congr rfl fun x _ ↦ by
          by_cases h1 : x ∈ Prod.snd ⁻¹' ER ∧ histLA sysW (p + 1) x.1 = histLA sysW (p + 1) ωr.1
          · rw [ite_eq_left h1, ite_eq_left ((hiff x).mp h1)]
          · rw [ite_eq_right h1, ite_eq_right (fun hc ↦ h1 ((hiff x).mpr hc))])
        (Finset.sum_congr rfl fun x _ ↦ by
          by_cases h1 : x ∈ Prod.snd ⁻¹' ER ∧ histLA sysW (p + 1) x.1 = histLA sysW (p + 1) ωr.1
          · rw [ite_eq_left h1, ite_eq_left ((hiff x).mp h1)]
          · rw [ite_eq_right h1, ite_eq_right (fun hc ↦ h1 ((hiff x).mpr hc))])
    rw [hCW_fst, hL, hconst, hR]

lemma sysCW_correctCensoringModel : IsCorrectCensoringModel sysCW CW PCW cModW := by
  classical
  intro p hp
  rcases p with _ | p
  · have h0 := (censoringMAR_zero_of_C_zero_false sysCW (C := CW) PCW fun _ ↦ rfl).2
    rw [uncensoredBefore_zero, Measure.restrict_univ]
    exact EventuallyEq.trans (Eventually.of_forall fun _ ↦ rfl) h0.symm
  · have hp_le : p = 0 ∨ p = 1 := by omega
    rw [censorSurvCondExp_def, condExpOn_def, ← comap_histLA_eq_sigmaCompletePast]
    dsimp only [PCW]
    refine EventuallyEq.trans ?_ (condExpOn_comap_eq_fiberAvgOn (uncensoredBefore CW (p + 1))
      (histLA sysCW (p + 1)) _).symm
    refine ae_restrict_of_forall_mem MeasurableSet.of_discrete fun ωr hωr ↦ ?_
    rw [fiberAvgOn_eq_sum_filter]
    symm
    rcases hp_le with rfl | rfl
    · rw [show (0 + 1 : ℕ) = 1 from rfl]
      have hunc : ∀ x : ΩCW, x ∈ uncensoredBefore CW 1 := fun x j hj ↦ by
        interval_cases j; rfl
      have hsplit : ∀ g : Fin 4 → ℝ,
          (∑ x : ΩCW, if x ∈ uncensoredBefore CW 1 ∧ histLA sysCW 1 x = histLA sysCW 1 ωr
            then g x.2 else 0) =
          (∑ ω : ΩW, if histLA sysW 1 ω = histLA sysW 1 ωr.1 then (1 : ℝ) else 0) *
            ∑ r : Fin 4, g r := fun g ↦ by
        rw [sum_omegaCW, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        by_cases hφ : histLA sysW 1 ω = histLA sysW 1 ωr.1
        · have hcond : ∀ r : Fin 4,
              ((ω, r) ∈ uncensoredBefore CW 1 ∧ histLA sysCW 1 (ω, r) = histLA sysCW 1 ωr) :=
            fun r ↦ ⟨hunc (ω, r), hφ⟩
          simp_rw [ite_eq_left (hcond _)]
          rw [ite_eq_left hφ, one_mul]
        · have hcond : ∀ r : Fin 4,
              ¬((ω, r) ∈ uncensoredBefore CW 1 ∧ histLA sysCW 1 (ω, r) = histLA sysCW 1 ωr) :=
            fun r h ↦ hφ h.2
          simp_rw [ite_eq_right (hcond _)]
          rw [ite_eq_right hφ, Finset.sum_const_zero, zero_mul]
      have hden0 : (∑ ω : ΩW, if histLA sysW 1 ω = histLA sysW 1 ωr.1 then (1 : ℝ) else 0) ≠ 0 :=
        (Finset.sum_pos' (fun _ _ ↦ by split_ifs <;> norm_num)
          ⟨ωr.1, Finset.mem_univ _, by simp⟩).ne'
      have hg : ∀ x : ΩCW, (if CW 1 x = false then (1 : ℝ) else 0) =
          if x.2.1 ≠ 0 then (1 : ℝ) else 0 := fun ⟨_, r⟩ ↦ by simp [CW]
      simp_rw [hg]
      rw [hsplit (fun r ↦ if r.1 ≠ 0 then 1 else 0), hsplit (fun _ ↦ 1),
        mul_div_mul_left _ _ hden0]
      rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp [cModW]; norm_num
    · rw [show (1 + 1 : ℕ) = 2 from rfl]
      have hunc : ∀ ω : ΩW, ∀ r : Fin 4,
          (ω, r) ∈ uncensoredBefore CW 2 ↔ r.1 ≠ 0 := fun ω r ↦ by
        simp only [mem_uncensoredBefore]
        refine ⟨fun h ↦ by simpa [CW] using h 1 (by omega), fun hr j hj ↦ ?_⟩
        interval_cases j
        · rfl
        · simpa [CW] using hr
      have hsplit : ∀ g : Fin 4 → ℝ,
          (∑ x : ΩCW, if x ∈ uncensoredBefore CW 2 ∧
              histLA sysCW 2 x = histLA sysCW 2 ωr then g x.2 else 0) =
          (∑ ω : ΩW, if histLA sysW 2 ω = histLA sysW 2 ωr.1 then (1 : ℝ) else 0) *
            ∑ r : Fin 4, if r.1 ≠ 0 then g r else 0 := fun g ↦ by
        rw [sum_omegaCW, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        by_cases hφ : histLA sysW 2 ω = histLA sysW 2 ωr.1
        · have hcond : ∀ r : Fin 4,
              ((ω, r) ∈ uncensoredBefore CW 2 ∧ histLA sysCW 2 (ω, r) = histLA sysCW 2 ωr) ↔
              r.1 ≠ 0 := fun r ↦ by
            rw [hunc]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, hφ⟩⟩
          simp_rw [hcond]
          rw [ite_eq_left hφ, one_mul]
        · have hcond : ∀ r : Fin 4,
              ¬((ω, r) ∈ uncensoredBefore CW 2 ∧ histLA sysCW 2 (ω, r) = histLA sysCW 2 ωr) :=
            fun r h ↦ hφ h.2
          simp_rw [ite_eq_right (hcond _)]
          rw [ite_eq_right hφ, Finset.sum_const_zero, zero_mul]
      have hden0 : (∑ ω : ΩW, if histLA sysW 2 ω = histLA sysW 2 ωr.1 then (1 : ℝ) else 0) ≠ 0 :=
        (Finset.sum_pos' (fun _ _ ↦ by split_ifs <;> norm_num)
          ⟨ωr.1, Finset.mem_univ _, by simp⟩).ne'
      have hg : ∀ x : ΩCW, (if CW 2 x = false then (1 : ℝ) else 0) =
          if ¬(x.2.1 ≤ 1) then (1 : ℝ) else 0 := fun ⟨_, r⟩ ↦ by simp [CW]
      simp_rw [hg]
      rw [hsplit (fun r ↦ if ¬(r.1 ≤ 1) then 1 else 0), hsplit (fun _ ↦ 1),
        mul_div_mul_left _ _ hden0]
      rw [Fin.sum_univ_four, Fin.sum_univ_four]; simp [cModW]; norm_num

lemma sysCW_ipcw_dr_witness :
    ∫ ωr, estFnGStarIPCW sysCW (linearGamma ϕW) pModW (fun _ _ _ ↦ 0) ϕW CW
      (ipcwWeight (fun j x ↦ cModW j (histLA sysCW j x))) ψWStar ωr ∂PCW = 0 := by
  have hp_meas : ∀ m ≤ 1, Measurable (pModW m) := by
    intro m hm; interval_cases m
    · exact Measurable.ite ((measurable_pi_apply 0) measurableSet_Ioi)
        measurable_const measurable_const
    · exact Measurable.ite ((measurable_pi_apply (⟨1, by omega⟩ : Fin 2)) measurableSet_Ioi)
        measurable_const measurable_const
  have hc_meas : ∀ p ≤ 2, Measurable (cModW p) := by
    intro p _; rcases p with _ | _ | p <;> exact measurable_const
  have hγ_meas : ∀ m ≤ 1, ∀ k, Measurable (linearGamma ϕW ψWStar m k) := by
    intro m _ k
    change Measurable fun hl ↦ ⟪ψWStar, ϕW m k hl⟫_ℝ
    simp only [ϕW_def]; exact measurable_const
  refine theorem_IPCW_DR_unbiased sysCW (c₀ := 2 / 3) (by norm_num) (by norm_num)
    (fun _ ↦ Measurable.of_discrete) sysCW_censoringMAR sysCW_correctCensoringModel
    hc_meas ?_ sysCW_consistent sysCW_nuc sysCW_correctSNMM
    (Or.inl sysCW_correctPropensity) hp_meas ?_
    (fun _ _ _ _ _ ↦ measurable_const) (fun _ _ _ _ _ ↦ Integrable.of_finite)
    hγ_meas (fun _ _ _ _ _ ↦ measurable_const) ?_
    (fun _ _ ↦ Integrable.of_finite) (fun _ _ _ _ ↦ Integrable.of_finite)
    (fun _ _ ↦ Integrable.of_finite)
  · intro p _
    refine Eventually.of_forall fun _ ↦ ?_
    rcases p with _ | _ | p <;> dsimp only [cModW] <;> norm_num
  · intro m hm
    refine ⟨1, fun x ↦ ?_⟩
    interval_cases m
    · rw [pModW_zero]; split_ifs <;> norm_num
    · rw [pModW_one]; split_ifs <;> norm_num
  · intro m _ k _ _
    refine ⟨‖ϕW m k (fun _ ↦ 0)‖, fun _ ↦ le_rfl⟩

end MonotoneMARIPCWWitness

end Papers.arxiv_2106_12677

end
