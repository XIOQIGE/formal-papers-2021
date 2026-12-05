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

public import Papers.arxiv_2106_12677.Defs

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Mimicking Counterfactual Outcomes and Restricted Conditioning Bridges

Formalization of §3–§5 (`Theorem \ref{mim}`, Definition `\ref{gamma}` remarks, Example
`\ref{exART2}`) of Judith J. Lok, *Optimal estimation of coarse structural nested mean models
with application to initiating ART in HIV infected patients* (`arXiv:2106.12677`):

1. Propensity score correctness (`IsCorrectPropensityModel`), `[0, 1]` bounds on
   `propensityCondExp`, event-restricted conditional expectation bridges (`condExpOn` vs `sigmaG`
   and `sigmaH`), `sigmaL`/`sigmaL0` coincidence on `{T = m}`, and propensity residual
   orthogonality (`integral_indicator_overlineAZero_mul_A_sub_propensity_eq_zero`).
2. Definition `\ref{gamma}` at `k = m` (`coarseSNMMCondExp_self_ae_zero`), additive-noise and
   rank-preservation remarks (§3), and Example `\ref{exART2}`.
3. **Theorem `\ref{mim}`** (`mimickingH_condExp_sigmaH_ae_eq`, `mimickingH_condExp_sigmaG_ae_eq`,
   `mimickingH_condExpOn_sigmaLA_ae_eq`, and restricted-window variant): under `IsConsistent` and
   correct SNMM specification, `H(k)` mimics `Y_k^{(\emptyset)}` given `\overline{L}_m,
   \overline{A}_{m-1}=0, A_m` by backwards induction from `k` to `m`, without rank preservation
   or no unmeasured confounding. Adding `IsNoUnmeasuredConfounding` drops `A_m`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Topology

namespace Papers.arxiv_2106_12677

/-! ### 1. Propensity Bounds and Restricted Conditional Expectation Bridges -/

section PropensityAndBridges

variable {K : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (sys : CoarseSNMMProcess K Ω Cov)

/-- Parametric propensity score correctness (`§3`): `pMod m (histL m ω)` agrees a.e. on
`\overline{A}_{m-1} = \overline{0}` with `propensityCondExp sys P m`. -/
def IsCorrectPropensityModel (P : Measure Ω)
    (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ) : Prop :=
  ∀ m ≤ K, (fun ω ↦ pMod m (sys.histL m ω)) =ᵐ[P.restrict (sys.overlineAZero m)]
    propensityCondExp sys P m

lemma isCorrectPropensityModel_def (P : Measure Ω)
    (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ) :
    IsCorrectPropensityModel sys P pMod =
      ∀ m ≤ K, (fun ω ↦ pMod m (sys.histL m ω)) =ᵐ[P.restrict (sys.overlineAZero m)]
        propensityCondExp sys P m := rfl

@[simp]
lemma isCorrectPropensityModel_iff {P : Measure Ω}
    {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ} :
    IsCorrectPropensityModel sys P pMod ↔
      ∀ m ≤ K, (fun ω ↦ pMod m (sys.histL m ω)) =ᵐ[P.restrict (sys.overlineAZero m)]
        propensityCondExp sys P m := Iff.rfl

lemma boolInd_nonneg (b : Bool) : 0 ≤ boolInd b := by cases b <;> norm_num
lemma boolInd_le_one (b : Bool) : boolInd b ≤ 1 := by cases b <;> norm_num

lemma integrable_boolInd_A {P : Measure Ω} [IsFiniteMeasure P] (m : ℕ) :
    Integrable (fun ω ↦ boolInd (sys.A m ω)) P :=
  Integrable.of_bound ((measurable_boolInd (sys.measurable_A m)).aestronglyMeasurable) 1
    (Eventually.of_forall fun ω ↦ by cases sys.A m ω <;> simp [boolInd_def])

lemma propensityCondExp_nonneg_ae {P : Measure Ω} (m : ℕ) :
    0 ≤ᵐ[P.restrict (sys.overlineAZero m)] propensityCondExp sys P m := by
  rw [propensityCondExp_def, condExpOn_def]
  exact condExp_nonneg (Eventually.of_forall fun ω ↦ boolInd_nonneg (sys.A m ω))

lemma propensityCondExp_le_one_ae {P : Measure Ω} [IsFiniteMeasure P] (m : ℕ) :
    propensityCondExp sys P m ≤ᵐ[P.restrict (sys.overlineAZero m)] 1 := by
  rw [propensityCondExp_def, condExpOn_def]
  have hle : (P.restrict (sys.overlineAZero m))[fun ω ↦ boolInd (sys.A m ω) | sys.sigmaL m]
      ≤ᵐ[P.restrict (sys.overlineAZero m)]
      (P.restrict (sys.overlineAZero m))[fun _ ↦ (1 : ℝ) | sys.sigmaL m] :=
    condExp_mono ((integrable_boolInd_A sys m).integrableOn) (integrable_const 1)
      (Eventually.of_forall fun ω ↦ boolInd_le_one (sys.A m ω))
  filter_upwards [hle] with ω hω
  rwa [condExp_const (sys.sigmaL_le m) (1 : ℝ)] at hω

lemma propensityCondExp_mem_Icc_ae {P : Measure Ω} [IsFiniteMeasure P] (m : ℕ) :
    ∀ᵐ ω ∂(P.restrict (sys.overlineAZero m)),
      propensityCondExp sys P m ω ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [propensityCondExp_nonneg_ae sys m, propensityCondExp_le_one_ae sys m] with ω h0 h1
  exact ⟨h0, h1⟩

lemma condExp_boolInd_A_sigmaG_mem_Icc_ae {P : Measure Ω} [IsFiniteMeasure P] (m : ℕ) :
    ∀ᵐ ω ∂P, P[fun ω' ↦ boolInd (sys.A m ω') | sys.sigmaG m] ω ∈ Set.Icc (0 : ℝ) 1 := by
  have h0 : 0 ≤ᵐ[P] P[fun ω' ↦ boolInd (sys.A m ω') | sys.sigmaG m] :=
    condExp_nonneg (Eventually.of_forall fun ω ↦ boolInd_nonneg (sys.A m ω))
  have h1 : P[fun ω' ↦ boolInd (sys.A m ω') | sys.sigmaG m] ≤ᵐ[P] 1 := by
    have hle : P[fun ω' ↦ boolInd (sys.A m ω') | sys.sigmaG m] ≤ᵐ[P]
        P[fun _ ↦ (1 : ℝ) | sys.sigmaG m] :=
      condExp_mono (integrable_boolInd_A sys m) (integrable_const (1 : ℝ))
        (Eventually.of_forall fun ω ↦ boolInd_le_one (sys.A m ω))
    filter_upwards [hle] with ω hω
    rwa [condExp_const (sys.sigmaG_le m) (1 : ℝ)] at hω
  filter_upwards [h0, h1] with ω h0ω h1ω
  exact ⟨h0ω, h1ω⟩

lemma condExpOn_overlineAZero_sigmaL_indicator_ae_eq {P : Measure Ω} [IsFiniteMeasure P]
    (m : ℕ) {f : Ω → ℝ} (hf : Integrable f P) :
    (sys.overlineAZero m).indicator (condExpOn (sys.overlineAZero m) (sys.sigmaL m) P f) =ᵐ[P]
      (sys.overlineAZero m).indicator (P[f | sys.sigmaG m]) :=
  indicator_condExpOn_ae_eq (sys.sigmaL m) (sys.sigmaABefore m) (sys.sigmaL_le m)
    (sys.sigmaABefore_le m) (sys.measurableSet_overlineAZero_sigmaABefore m)
    (sys.sigmaABefore_atom_overlineAZero m) hf

lemma condExpOn_overlineAZero_sigmaLA_indicator_ae_eq {P : Measure Ω} [IsFiniteMeasure P]
    (m : ℕ) {f : Ω → ℝ} (hf : Integrable f P) :
    (sys.overlineAZero m).indicator
        (condExpOn (sys.overlineAZero m)
          (sys.sigmaL m ⊔ MeasurableSpace.comap (sys.A m) inferInstance) P f) =ᵐ[P]
      (sys.overlineAZero m).indicator (P[f | sys.sigmaH m]) := by
  have hLA : sys.sigmaL m ⊔ MeasurableSpace.comap (sys.A m) inferInstance ≤ ‹MeasurableSpace Ω› :=
    sup_le (sys.sigmaL_le m) (sys.measurable_A m).comap_le
  have heq : (sys.sigmaL m ⊔ MeasurableSpace.comap (sys.A m) inferInstance) ⊔
      sys.sigmaABefore m = sys.sigmaH m := by
    rw [sys.sigmaH_eq_comap_A_sup_sigmaG m, sys.sigmaG_def]
    ac_rfl
  simpa only [heq] using indicator_condExpOn_ae_eq
    (sys.sigmaL m ⊔ MeasurableSpace.comap (sys.A m) inferInstance) (sys.sigmaABefore m)
    hLA (sys.sigmaABefore_le m) (sys.measurableSet_overlineAZero_sigmaABefore m)
    (sys.sigmaABefore_atom_overlineAZero m) hf

lemma propensityCondExp_indicator_ae_eq {P : Measure Ω} [IsFiniteMeasure P] (m : ℕ) :
    (sys.overlineAZero m).indicator (propensityCondExp sys P m) =ᵐ[P]
      (sys.overlineAZero m).indicator (P[fun ω ↦ boolInd (sys.A m ω) | sys.sigmaG m]) :=
  condExpOn_overlineAZero_sigmaL_indicator_ae_eq sys m (integrable_boolInd_A sys m)

lemma propensityCondExp_ae_eq_restrict_sigmaG {P : Measure Ω} [IsFiniteMeasure P] (m : ℕ) :
    propensityCondExp sys P m =ᵐ[P.restrict (sys.overlineAZero m)]
      P[fun ω ↦ boolInd (sys.A m ω) | sys.sigmaG m] := by
  have hm : MeasurableSet (sys.overlineAZero m) :=
    sys.sigmaG_le m _ (sys.measurableSet_overlineAZero_sigmaG m)
  exact (ae_eq_restrict_iff_indicator_ae_eq hm).mpr (propensityCondExp_indicator_ae_eq sys m)

/-- Under `IsConsistent`, `sigmaL m` and `sigmaL0 m` induce the same restricted conditional
expectation on `{T = m}` for `m ≤ K`. -/
lemma condExpOn_sigmaL0_ae_eq_sigmaL_on_initTimeEq {P : Measure Ω} [IsFiniteMeasure P]
    (hcons : IsConsistent sys) {m : ℕ} (hm : m ≤ K) {f : Ω → ℝ} (hf : Integrable f P) :
    condExpOn (sys.initTimeEq m) (sys.sigmaL0 m) P f =ᵐ[P.restrict (sys.initTimeEq m)]
      condExpOn (sys.initTimeEq m) (sys.sigmaL m) P f := by
  have hEm : MeasurableSet (sys.initTimeEq m) :=
    sys.sigmaH_le m _ (sys.measurableSet_initTimeEq_sigmaH hm)
  let g := condExpOn (sys.initTimeEq m) (sys.sigmaL0 m) P f
  have hgm : Measurable[sys.sigmaL0 m] g := measurable_condExpOn _ _ _ _
  obtain ⟨h, hh_meas, hcomp⟩ := Measurable.exists_eq_measurable_comp hgm
  let g' : Ω → ℝ := h ∘ sys.histL m
  have hg'_meas : StronglyMeasurable[sys.sigmaL m] g' :=
    (hh_meas.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hg_eq : g' =ᵐ[P.restrict (sys.initTimeEq m)] g := by
    refine ae_restrict_of_forall_mem hEm fun ω hω ↦ ?_
    have hTm : sys.initTime ω = m := sys.mem_initTimeEq.mp hω
    simp only [g', Function.comp_apply, hcomp]
    rw [hcons.histL_eq_histL0 (hm.trans (Nat.le_succ K)) (le_of_eq hTm.symm)]
  have hg'_cond : g' =ᵐ[P.restrict (sys.initTimeEq m)]
      (P.restrict (sys.initTimeEq m))[f | sys.sigmaL m] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (sys.sigmaL_le m) hf.integrableOn
      (fun s _ _ ↦ ?_) (fun s hs _ ↦ ?_) hg'_meas.aestronglyMeasurable
    · refine ((integrable_condExp : Integrable g (P.restrict (sys.initTimeEq m))).congr
        hg_eq.symm).integrableOn
    · rcases hs with ⟨U, hU, rfl⟩
      let s0 : Set Ω := (sys.histL0 m) ⁻¹' U
      have hs0 : MeasurableSet[sys.sigmaL0 m] s0 := ⟨U, hU, rfl⟩
      have hset_eq : (sys.histL m) ⁻¹' U ∩ sys.initTimeEq m = s0 ∩ sys.initTimeEq m := by
        ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, s0]
        constructor
        · rintro ⟨h1, h2⟩
          have hTm : sys.initTime ω = m := sys.mem_initTimeEq.mp h2
          rw [hcons.histL_eq_histL0 (hm.trans (Nat.le_succ K)) (le_of_eq hTm.symm)] at h1
          exact ⟨h1, h2⟩
        · rintro ⟨h1, h2⟩
          have hTm : sys.initTime ω = m := sys.mem_initTimeEq.mp h2
          rw [← hcons.histL_eq_histL0 (hm.trans (Nat.le_succ K)) (le_of_eq hTm.symm)] at h1
          exact ⟨h1, h2⟩
      have hL : ∫ ω in (sys.histL m) ⁻¹' U, g' ω ∂(P.restrict (sys.initTimeEq m)) =
          ∫ ω in s0, g ω ∂(P.restrict (sys.initTimeEq m)) := by
        rw [Measure.restrict_restrict ((sys.sigmaL_le m) _ ⟨U, hU, rfl⟩), hset_eq,
          ← Measure.restrict_restrict ((sys.sigmaL0_le m) _ hs0)]
        exact setIntegral_congr_ae ((sys.sigmaL0_le m) _ hs0)
          ((ae_restrict_iff' ((sys.sigmaL0_le m) _ hs0)).mp (ae_restrict_of_ae hg_eq))
      have hR : ∫ ω in (sys.histL m) ⁻¹' U, f ω ∂(P.restrict (sys.initTimeEq m)) =
          ∫ ω in s0, f ω ∂(P.restrict (sys.initTimeEq m)) := by
        rw [Measure.restrict_restrict ((sys.sigmaL_le m) _ ⟨U, hU, rfl⟩), hset_eq,
          ← Measure.restrict_restrict ((sys.sigmaL0_le m) _ hs0)]
      rw [hL, hR]
      dsimp only [g]
      rw [condExpOn_def, setIntegral_condExp (sys.sigmaL0_le m) hf.integrableOn hs0]
  exact hg_eq.symm.trans hg'_cond

/-- Under `sigmaG m`-measurability and integrability of `Z`, multiplying `Z` by
`1_{\overline{A}_{m-1}=0} (A_m - pMod m)` has integral `0` when `pMod` is correctly specified. -/
theorem integral_indicator_overlineAZero_mul_A_sub_propensity_eq_zero
    {P : Measure Ω} [IsFiniteMeasure P] {m : ℕ} {pMod : (Fin (m + 1) → Cov) → ℝ}
    (hpMod : (fun ω ↦ pMod (sys.histL m ω)) =ᵐ[P.restrict (sys.overlineAZero m)]
      propensityCondExp sys P m)
    {Z : Ω → ℝ} (hZm : AEStronglyMeasurable[sys.sigmaG m] Z P) (hZint : Integrable Z P) :
    ∫ ω in sys.overlineAZero m, Z ω * (boolInd (sys.A m ω) - pMod (sys.histL m ω)) ∂P = 0 := by
  have hmG : MeasurableSet (sys.overlineAZero m) :=
    sys.sigmaG_le m _ (sys.measurableSet_overlineAZero_sigmaG m)
  have hEq : (fun ω ↦ Z ω * (boolInd (sys.A m ω) - pMod (sys.histL m ω)))
      =ᵐ[P.restrict (sys.overlineAZero m)]
      fun ω ↦ Z ω * boolInd (sys.A m ω) -
        Z ω * P[fun ω' ↦ boolInd (sys.A m ω') | sys.sigmaG m] ω := by
    filter_upwards [hpMod, propensityCondExp_ae_eq_restrict_sigmaG sys m] with ω hp1 hp2
    rw [hp1, hp2]; ring
  rw [setIntegral_congr_ae hmG ((ae_restrict_iff' hmG).mp hEq)]
  have hg_int : Integrable (fun ω ↦ Z ω * boolInd (sys.A m ω)) P :=
    (hZint.bdd_mul ((measurable_boolInd (sys.measurable_A m)).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (boolInd_nonneg _)]
        exact boolInd_le_one (sys.A m ω) :
        ∀ᵐ ω ∂P, ‖boolInd (sys.A m ω)‖ ≤ (1 : ℝ))).congr
      (Eventually.of_forall fun ω ↦ mul_comm _ _)
  have hh_int : Integrable (fun ω ↦ Z ω * P[fun ω' ↦ boolInd (sys.A m ω') | sys.sigmaG m] ω) P :=
    (hZint.bdd_mul ((stronglyMeasurable_condExp :
        StronglyMeasurable[sys.sigmaG m] _).aestronglyMeasurable.mono (sys.sigmaG_le m))
      (by
        filter_upwards [condExp_boolInd_A_sigmaG_mem_Icc_ae sys m] with ω hω
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [hω.1], hω.2⟩ :
        ∀ᵐ ω ∂P, ‖P[fun ω' ↦ boolInd (sys.A m ω') | sys.sigmaG m] ω‖ ≤ (1 : ℝ))).congr
      (Eventually.of_forall fun ω ↦ mul_comm _ _)
  rw [integral_sub hg_int.integrableOn hh_int.integrableOn]
  have hce : P[fun ω ↦ Z ω * boolInd (sys.A m ω) | sys.sigmaG m] =ᵐ[P]
      fun ω ↦ Z ω * P[fun ω' ↦ boolInd (sys.A m ω') | sys.sigmaG m] ω :=
    condExp_mul_of_aestronglyMeasurable_left hZm hg_int (integrable_boolInd_A sys m)
  have hset : ∫ ω in sys.overlineAZero m,
      P[fun ω' ↦ Z ω' * boolInd (sys.A m ω') | sys.sigmaG m] ω ∂P =
      ∫ ω in sys.overlineAZero m, Z ω * boolInd (sys.A m ω) ∂P :=
    setIntegral_condExp (sys.sigmaG_le m) hg_int (sys.measurableSet_overlineAZero_sigmaG m)
  have hcongr : ∫ ω in sys.overlineAZero m,
      Z ω * P[fun ω' ↦ boolInd (sys.A m ω') | sys.sigmaG m] ω ∂P =
      ∫ ω in sys.overlineAZero m,
        P[fun ω' ↦ Z ω' * boolInd (sys.A m ω') | sys.sigmaG m] ω ∂P :=
    setIntegral_congr_ae hmG ((ae_restrict_iff' hmG).mp (ae_restrict_of_ae hce.symm))
  rw [hcongr, hset, sub_self]

end PropensityAndBridges

/-! ### 2. Coarse SNMM at `k = m`, Additive-Noise / Rank-Preservation Remarks, Ex. `\ref{exART2}` -/

section CoarseSNMMProperties

variable {K : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (sys : CoarseSNMMProcess K Ω Cov)

/-- Definition `\ref{gamma}` at `k = m`: under Consistency Assumption `\ref{cons}`,
`\gamma_m^m(\overline{L}_m^{(\emptyset)}) = 0` a.e. on `{T = m}`. -/
theorem coarseSNMMCondExp_self_ae_zero {P : Measure Ω}
    (hcons : IsConsistent sys) {m : ℕ} (hm : m ≤ K) :
    coarseSNMMCondExp sys P m m =ᵐ[P.restrict (sys.initTimeEq m)] 0 := by
  have hm_set : MeasurableSet (sys.initTimeEq m) :=
    sys.sigmaH_le m _ (sys.measurableSet_initTimeEq_sigmaH hm)
  have hdiff_zero : (fun ω ↦ sys.Ym m m ω - sys.Y0 m ω) =ᵐ[P.restrict (sys.initTimeEq m)] 0 := by
    refine ae_restrict_of_forall_mem hm_set fun ω hω ↦ ?_
    have hTm : sys.initTime ω = m := sys.mem_initTimeEq.mp hω
    have hm_le : m ≤ sys.initTime ω := le_of_eq hTm.symm
    simp only [Pi.zero_apply]
    rw [hcons.Ym_eq_Y hm (hm.trans (Nat.le_succ K)) hTm,
      hcons.Y_eq_Y0 (hm.trans (Nat.le_succ K)) hm_le, sub_self]
  rw [coarseSNMMCondExp_def, condExpOn_def]
  exact (condExp_congr_ae hdiff_zero).trans (by rw [condExp_zero])

/-- Section 3 additive-noise regression remark: if on `{T = m}`,
`Y_k^{(∅)} = g_k(\overline{L}_m^{(∅)}) + \epsilon_k^{(∅)}` and
`Y_k^{(m)} = g_k(\overline{L}_m^{(∅)}) + \gamma(\overline{L}_m^{(∅)}) + \epsilon_k^{(m)}` with
`E[\epsilon_k^{(m)} - \epsilon_k^{(∅)} | \overline{L}_m^{(∅)}, T = m] = 0`, then
`coarseSNMMCondExp` equals `\gamma(\overline{L}_m^{(∅)})` a.e. on `{T = m}`. -/
theorem coarseSNMMCondExp_eq_of_additive_noise {P : Measure Ω} [IsFiniteMeasure P]
    {m k : ℕ} {g γ_fn eps0 epsm : Ω → ℝ}
    (hγ : StronglyMeasurable[sys.sigmaL0 m] γ_fn)
    (hγ_int : Integrable γ_fn (P.restrict (sys.initTimeEq m)))
    (he0_int : Integrable eps0 (P.restrict (sys.initTimeEq m)))
    (hem_int : Integrable epsm (P.restrict (sys.initTimeEq m)))
    (hY0 : sys.Y0 k =ᵐ[P.restrict (sys.initTimeEq m)] g + eps0)
    (hYm : sys.Ym m k =ᵐ[P.restrict (sys.initTimeEq m)] g + γ_fn + epsm)
    (hnoise : condExpOn (sys.initTimeEq m) (sys.sigmaL0 m) P (epsm - eps0)
      =ᵐ[P.restrict (sys.initTimeEq m)] 0) :
    coarseSNMMCondExp sys P m k =ᵐ[P.restrict (sys.initTimeEq m)] γ_fn := by
  rw [coarseSNMMCondExp_def, condExpOn_def]
  have hdiff : (fun ω ↦ sys.Ym m k ω - sys.Y0 k ω) =ᵐ[P.restrict (sys.initTimeEq m)]
      γ_fn + (epsm - eps0) := by
    filter_upwards [hY0, hYm] with ω h0 hm'
    simp only [Pi.add_apply, Pi.sub_apply] at h0 hm' ⊢
    rw [hm', h0]; ring
  have hadd := condExp_add hγ_int (hem_int.sub he0_int) (sys.sigmaL0 m)
  have hγ_ce := condExp_of_stronglyMeasurable (sys.sigmaL0_le m) hγ hγ_int
  filter_upwards [condExp_congr_ae hdiff, hadd, hnoise] with ω h1 h2 h3
  rw [h1, h2]
  simp only [Pi.add_apply, Pi.zero_apply] at h3 ⊢
  change (P.restrict (sys.initTimeEq m))[γ_fn | sys.sigmaL0 m] ω +
    condExpOn (sys.initTimeEq m) (sys.sigmaL0 m) P (epsm - eps0) ω = γ_fn ω
  rw [hγ_ce, h3, add_zero]

/-- Section 3 rank-preservation remark: if `Y_k^{(m)} - Y_k^{(∅)} = \gamma(\overline{L}_m^{(∅)})`
a.e. on `{T = m}`, then `coarseSNMMCondExp` equals `\gamma(\overline{L}_m^{(∅)})`
a.e. on `{T = m}`. -/
theorem coarseSNMMCondExp_of_rankPreserving {P : Measure Ω} [IsFiniteMeasure P]
    {m k : ℕ} {γ_fn : Ω → ℝ}
    (hγ : StronglyMeasurable[sys.sigmaL0 m] γ_fn)
    (hγ_int : Integrable γ_fn (P.restrict (sys.initTimeEq m)))
    (hrp : (fun ω ↦ sys.Ym m k ω - sys.Y0 k ω) =ᵐ[P.restrict (sys.initTimeEq m)] γ_fn) :
    coarseSNMMCondExp sys P m k =ᵐ[P.restrict (sys.initTimeEq m)] γ_fn := by
  rw [coarseSNMMCondExp_def, condExpOn_def]
  refine (condExp_congr_ae hrp).trans ?_
  exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (sys.sigmaL0_le m) hγ hγ_int)

/-- Example `\ref{exART2}`: for `exART3Gamma`, on `T < k`,
`H_ψ(k) = Y_k - (ψ_0 + ψ_1 T + ψ_2 T^2) (k - T)`. -/
lemma mimickingHParam_exART3_of_initTime_lt (ψ : EuclideanSpace ℝ (Fin 3)) {k : ℕ} {ω : Ω}
    (hTk : sys.initTime ω < k) :
    mimickingHParam sys exART3Gamma ψ k ω =
      sys.Y k ω - (ψ 0 + ψ 1 * (sys.initTime ω : ℝ) + ψ 2 * (sys.initTime ω : ℝ) ^ 2) *
        ((k - sys.initTime ω : ℕ) : ℝ) := by
  rw [mimickingHParam_def, mimickingH_of_initTime_eq sys (exART3Gamma ψ) rfl hTk,
    exART3Gamma_def, exART3Features_def, ite_eq_left hTk]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

end CoarseSNMMProperties

/-! ### 3. Theorem `\ref{mim}`: Blipped-Down Outcome Mimics `Y_k^{(\emptyset)}` -/

section MimickingTheorem

variable {K p : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (sys : CoarseSNMMProcess K Ω Cov)

private lemma overlineAZero_partition_eq (j : ℕ) (hj : j ≤ K) :
    sys.overlineAZero j = sys.overlineAZero (j + 1) ∪ sys.initTimeEq j := by
  ext ω
  rw [Set.mem_union, sys.mem_initTimeEq, sys.initTime_eq_iff_overlineAZero_and_A hj,
    sys.overlineAZero_succ_eq, Set.mem_inter_iff, sys.overlineAZero_iff_A, Set.mem_ofPred_eq]
  cases hA : sys.A j ω <;> tauto

private lemma overlineAZero_succ_disjoint_initTimeEq (j : ℕ) (hj : j ≤ K) :
    Disjoint (sys.overlineAZero (j + 1)) (sys.initTimeEq j) := by
  rw [Set.disjoint_iff]
  rintro ω ⟨h0, h1⟩
  have h1' := (sys.initTime_eq_iff_overlineAZero_and_A hj).mp (sys.mem_initTimeEq.mp h1)
  have h0' := h0 j (Nat.lt_succ_self j)
  rw [h1'.2] at h0'
  contradiction

private lemma indicator_overlineAZero_split (j : ℕ) (hj : j ≤ K) (f : Ω → ℝ) :
    (sys.overlineAZero j).indicator f =
      (sys.overlineAZero (j + 1)).indicator f + (sys.initTimeEq j).indicator f := by
  rw [overlineAZero_partition_eq sys j hj,
    Set.indicator_union_of_disjoint (overlineAZero_succ_disjoint_initTimeEq sys j hj) f]
  rfl

private lemma mimickingH_condExp_step {P : Measure Ω} [IsFiniteMeasure P]
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
    {ψStar : EuclideanSpace ℝ (Fin p)}
    (hcons : IsConsistent sys) {k j : ℕ} (hjk : j < k) (hk : k ≤ K + 1)
    (hmod_jk : (fun ω ↦ γ ψStar j k (sys.histL0 j ω)) =ᵐ[P.restrict (sys.initTimeEq j)]
      coarseSNMMCondExp sys P j k)
    (hγ_meas_jk : Measurable (γ ψStar j k))
    (hY0_int : Integrable (sys.Y0 k) P) (hYm_int : Integrable (sys.Ym j k) P)
    (hH_int : Integrable (mimickingHParam sys γ ψStar k) P)
    (hIH : (sys.overlineAZero (j + 1)).indicator
        (P[mimickingHParam sys γ ψStar k | sys.sigmaG (j + 1)]) =ᵐ[P]
      (sys.overlineAZero (j + 1)).indicator (P[sys.Y0 k | sys.sigmaG (j + 1)])) :
    (sys.overlineAZero j).indicator (P[mimickingHParam sys γ ψStar k | sys.sigmaH j]) =ᵐ[P]
      (sys.overlineAZero j).indicator (P[sys.Y0 k | sys.sigmaH j]) := by
  have hjK : j ≤ K := by omega
  have hH_split := indicator_overlineAZero_split sys j hjK
    (P[mimickingHParam sys γ ψStar k | sys.sigmaH j])
  have hY0_split := indicator_overlineAZero_split sys j hjK (P[sys.Y0 k | sys.sigmaH j])
  have h_succ :
      (sys.overlineAZero (j + 1)).indicator (P[mimickingHParam sys γ ψStar k | sys.sigmaH j]) =ᵐ[P]
        (sys.overlineAZero (j + 1)).indicator (P[sys.Y0 k | sys.sigmaH j]) := by
    have hE_H : MeasurableSet[sys.sigmaH j] (sys.overlineAZero (j + 1)) :=
      sys.measurableSet_overlineAZero_succ_sigmaH j
    have htower_H : P[mimickingHParam sys γ ψStar k | sys.sigmaH j] =ᵐ[P]
        P[P[mimickingHParam sys γ ψStar k | sys.sigmaG (j + 1)] | sys.sigmaH j] :=
      (condExp_condExp_of_le (sys.sigmaH_le_sigmaG_succ j) (sys.sigmaG_le (j + 1))).symm
    have htower_Y0 : P[sys.Y0 k | sys.sigmaH j] =ᵐ[P]
        P[P[sys.Y0 k | sys.sigmaG (j + 1)] | sys.sigmaH j] :=
      (condExp_condExp_of_le (sys.sigmaH_le_sigmaG_succ j) (sys.sigmaG_le (j + 1))).symm
    have hind_H := (condExp_indicator (integrable_condExp : Integrable
      (P[mimickingHParam sys γ ψStar k | sys.sigmaG (j + 1)]) P) hE_H).symm
    have hind_Y0 := (condExp_indicator (integrable_condExp : Integrable
      (P[sys.Y0 k | sys.sigmaG (j + 1)]) P) hE_H).symm
    have hind_H' : (sys.overlineAZero (j + 1)).indicator
        (P[mimickingHParam sys γ ψStar k | sys.sigmaH j]) =ᵐ[P]
        P[(sys.overlineAZero (j + 1)).indicator
          (P[mimickingHParam sys γ ψStar k | sys.sigmaG (j + 1)]) | sys.sigmaH j] := by
      filter_upwards [htower_H, hind_H] with ω ht hi
      by_cases hmem : ω ∈ sys.overlineAZero (j + 1)
      · simp only [Set.indicator_of_mem hmem] at hi ⊢; rw [ht, hi]
      · simp only [Set.indicator_of_notMem hmem] at hi ⊢; exact hi
    have hind_Y0' : (sys.overlineAZero (j + 1)).indicator (P[sys.Y0 k | sys.sigmaH j]) =ᵐ[P]
        P[(sys.overlineAZero (j + 1)).indicator (P[sys.Y0 k | sys.sigmaG (j + 1)]) |
          sys.sigmaH j] := by
      filter_upwards [htower_Y0, hind_Y0] with ω ht hi
      by_cases hmem : ω ∈ sys.overlineAZero (j + 1)
      · simp only [Set.indicator_of_mem hmem] at hi ⊢; rw [ht, hi]
      · simp only [Set.indicator_of_notMem hmem] at hi ⊢; exact hi
    exact hind_H'.trans ((condExp_congr_ae hIH).trans hind_Y0'.symm)
  have h_eqj :
      (sys.initTimeEq j).indicator (P[mimickingHParam sys γ ψStar k | sys.sigmaH j]) =ᵐ[P]
        (sys.initTimeEq j).indicator (P[sys.Y0 k | sys.sigmaH j]) := by
    have hEj_H : MeasurableSet[sys.sigmaH j] (sys.initTimeEq j) :=
      sys.measurableSet_initTimeEq_sigmaH hjK
    have hEj_Ω : MeasurableSet (sys.initTimeEq j) := sys.sigmaH_le j _ hEj_H
    let γ_L : Ω → ℝ := fun ω ↦ γ ψStar j k (sys.histL j ω)
    let γ_L0 : Ω → ℝ := fun ω ↦ γ ψStar j k (sys.histL0 j ω)
    have hγL_m : StronglyMeasurable[sys.sigmaL j] γ_L :=
      (hγ_meas_jk.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
    have hγ_pt : (sys.initTimeEq j).indicator γ_L0 = (sys.initTimeEq j).indicator γ_L := by
      ext ω
      by_cases hω : ω ∈ sys.initTimeEq j
      · have hTm : sys.initTime ω = j := sys.mem_initTimeEq.mp hω
        simp only [Set.indicator_of_mem hω, γ_L0, γ_L]
        rw [hcons.histL_eq_histL0 (hjK.trans (Nat.le_succ K)) (le_of_eq hTm.symm)]
      · simp [Set.indicator_of_notMem hω]
    have hH_pt : (sys.initTimeEq j).indicator (mimickingHParam sys γ ψStar k) =
        (sys.initTimeEq j).indicator (sys.Ym j k) - (sys.initTimeEq j).indicator γ_L := by
      ext ω; rw [Pi.sub_apply]
      by_cases hω : ω ∈ sys.initTimeEq j
      · have hTm : sys.initTime ω = j := sys.mem_initTimeEq.mp hω
        simp only [Set.indicator_of_mem hω, mimickingHParam_def, γ_L]
        rw [mimickingH_of_initTime_eq sys (γ ψStar) hTm hjk, hcons.Ym_eq_Y hjK hk hTm]
      · simp [Set.indicator_of_notMem hω]
    have hγ_ind_int : Integrable ((sys.initTimeEq j).indicator γ_L) P := by
      have heq : (sys.initTimeEq j).indicator γ_L =
          (sys.initTimeEq j).indicator (sys.Ym j k) -
            (sys.initTimeEq j).indicator (mimickingHParam sys γ ψStar k) := by rw [hH_pt]; abel
      rw [heq]; exact (hYm_int.indicator hEj_Ω).sub (hH_int.indicator hEj_Ω)
    have hγ_ind_sm : StronglyMeasurable[sys.sigmaH j] ((sys.initTimeEq j).indicator γ_L) :=
      (hγL_m.mono le_sup_left).indicator hEj_H
    have hce_γ : P[(sys.initTimeEq j).indicator γ_L | sys.sigmaH j] =ᵐ[P]
        (sys.initTimeEq j).indicator γ_L :=
      EventuallyEq.of_eq (condExp_of_stronglyMeasurable (sys.sigmaH_le j) hγ_ind_sm hγ_ind_int)
    have h_atom : (sys.initTimeEq j).indicator γ_L =ᵐ[P]
        (sys.initTimeEq j).indicator (P[fun ω ↦ sys.Ym j k ω - sys.Y0 k ω | sys.sigmaH j]) := by
      have h2 : coarseSNMMCondExp sys P j k =ᵐ[P.restrict (sys.initTimeEq j)]
          condExpOn (sys.initTimeEq j) (sys.sigmaL j) P (fun ω ↦ sys.Ym j k ω - sys.Y0 k ω) :=
        condExpOn_sigmaL0_ae_eq_sigmaL_on_initTimeEq sys hcons hjK (hYm_int.sub hY0_int)
      have h3 : (sys.initTimeEq j).indicator γ_L =ᵐ[P]
          (sys.initTimeEq j).indicator
            (condExpOn (sys.initTimeEq j) (sys.sigmaL j) P
              (fun ω ↦ sys.Ym j k ω - sys.Y0 k ω)) := by
        rw [← hγ_pt, ← ae_eq_restrict_iff_indicator_ae_eq hEj_Ω]
        exact hmod_jk.trans h2
      have h4 : (sys.initTimeEq j).indicator
            (condExpOn (sys.initTimeEq j) (sys.sigmaL j) P
              (fun ω ↦ sys.Ym j k ω - sys.Y0 k ω)) =ᵐ[P]
          (sys.initTimeEq j).indicator
            (P[fun ω ↦ sys.Ym j k ω - sys.Y0 k ω | sys.sigmaH j]) :=
        indicator_condExpOn_ae_eq (sys.sigmaL j) (sys.sigmaABefore (j + 1)) (sys.sigmaL_le j)
          (sys.sigmaABefore_le (j + 1))
          (by rw [sys.initTimeEq_eq_overlineAZero_inter hjK]
              exact ((sys.sigmaABefore_mono (Nat.le_succ j)) _
                (sys.measurableSet_overlineAZero_sigmaABefore j)).inter
                ((sys.measurable_A_sigmaABefore (Nat.lt_succ_self j))
                  (measurableSet_singleton true)))
          (sys.sigmaABefore_succ_atom_initTimeEq hjK) (hYm_int.sub hY0_int)
      exact h3.trans h4
    have hH_ce := (condExp_indicator hH_int hEj_H).symm
    have hYm_ce := (condExp_indicator hYm_int hEj_H).symm
    have hsub_ce := condExp_sub (hYm_int.indicator hEj_Ω) hγ_ind_int (sys.sigmaH j)
    have hdiff_ce : P[fun ω ↦ sys.Ym j k ω - sys.Y0 k ω | sys.sigmaH j] =ᵐ[P]
        P[sys.Ym j k | sys.sigmaH j] - P[sys.Y0 k | sys.sigmaH j] :=
      condExp_sub hYm_int hY0_int (sys.sigmaH j)
    filter_upwards [hH_ce, hsub_ce, hYm_ce, hce_γ, h_atom, hdiff_ce] with
      ω h1 h2 h3 h4 h5 h6
    have h1' : (sys.initTimeEq j).indicator
        (P[mimickingHParam sys γ ψStar k | sys.sigmaH j]) ω =
        P[(sys.initTimeEq j).indicator (sys.Ym j k) -
          (sys.initTimeEq j).indicator γ_L | sys.sigmaH j] ω := by rw [h1, hH_pt]
    rw [h1', h2]
    simp only [Pi.sub_apply] at h4 h6 ⊢
    rw [← h3, h4, h5]
    by_cases hω : ω ∈ sys.initTimeEq j
    · simp only [Set.indicator_of_mem hω] at h6 ⊢
      rw [h6]; ring
    · simp [Set.indicator_of_notMem hω]
  rw [hH_split, hY0_split]
  exact h_succ.add h_eqj

/-- Backwards-induction mimicking equality at `sigmaG m` assuming model correctness only for
initiation times `j ∈ [m, k - 1]` and fixed outcome time `k`. -/
theorem mimickingH_condExp_sigmaG_ae_eq_of {P : Measure Ω} [IsFiniteMeasure P]
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
    {ψStar : EuclideanSpace ℝ (Fin p)}
    (hcons : IsConsistent sys) {m k : ℕ} (hmk : m ≤ k) (hk : k ≤ K + 1)
    (hmod_k : ∀ j, m ≤ j → j < k →
      (fun ω ↦ γ ψStar j k (sys.histL0 j ω)) =ᵐ[P.restrict (sys.initTimeEq j)]
        coarseSNMMCondExp sys P j k)
    (hγ_meas_k : ∀ j, m ≤ j → j < k → Measurable (γ ψStar j k))
    (hY0_int : Integrable (sys.Y0 k) P)
    (hYm_int : ∀ j, m ≤ j → j < k → Integrable (sys.Ym j k) P)
    (hH_int : Integrable (mimickingHParam sys γ ψStar k) P) :
    (sys.overlineAZero m).indicator (P[mimickingHParam sys γ ψStar k | sys.sigmaG m]) =ᵐ[P]
      (sys.overlineAZero m).indicator (P[sys.Y0 k | sys.sigmaG m]) := by
  have h_down : ∀ d : ℕ, d ≤ k - m →
      (sys.overlineAZero (k - d)).indicator
          (P[mimickingHParam sys γ ψStar k | sys.sigmaG (k - d)]) =ᵐ[P]
        (sys.overlineAZero (k - d)).indicator (P[sys.Y0 k | sys.sigmaG (k - d)]) := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [Nat.sub_zero]
      have h_pt : (sys.overlineAZero k).indicator (mimickingHParam sys γ ψStar k) =
          (sys.overlineAZero k).indicator (sys.Y0 k) := by
        ext ω
        by_cases hω : ω ∈ sys.overlineAZero k
        · simp only [Set.indicator_of_mem hω, mimickingHParam_def]
          have hkT : k ≤ sys.initTime ω := (sys.mem_overlineAZero_iff_le_initTime hk).mp hω
          rw [mimickingH_of_initTime_ge sys (γ ψStar) hkT, hcons.Y_eq_Y0 hk hkT]
        · simp [Set.indicator_of_notMem hω]
      have hEk : MeasurableSet[sys.sigmaG k] (sys.overlineAZero k) :=
        sys.measurableSet_overlineAZero_sigmaG k
      exact (condExp_indicator hH_int hEk).symm.trans
        (by rw [h_pt]; exact condExp_indicator hY0_int hEk)
    | succ d ih =>
      intro hd
      have h_prev : k - (d + 1) + 1 = k - d := by omega
      have h_lt : k - (d + 1) < k := by omega
      have h_ge_m : m ≤ k - (d + 1) := by omega
      let j := k - (d + 1)
      have h_step : (sys.overlineAZero j).indicator
          (P[mimickingHParam sys γ ψStar k | sys.sigmaH j]) =ᵐ[P]
          (sys.overlineAZero j).indicator (P[sys.Y0 k | sys.sigmaH j]) :=
        mimickingH_condExp_step sys hcons h_lt hk (hmod_k j h_ge_m h_lt)
          (hγ_meas_k j h_ge_m h_lt) hY0_int (hYm_int j h_ge_m h_lt) hH_int
          (by rw [h_prev]; exact ih (Nat.le_of_succ_le hd))
      have hEj_G : MeasurableSet[sys.sigmaG j] (sys.overlineAZero j) :=
        sys.measurableSet_overlineAZero_sigmaG j
      have htower_H : P[mimickingHParam sys γ ψStar k | sys.sigmaG j] =ᵐ[P]
          P[P[mimickingHParam sys γ ψStar k | sys.sigmaH j] | sys.sigmaG j] :=
        (condExp_condExp_of_le (sys.sigmaG_le_sigmaH j) (sys.sigmaH_le j)).symm
      have htower_Y0 : P[sys.Y0 k | sys.sigmaG j] =ᵐ[P]
          P[P[sys.Y0 k | sys.sigmaH j] | sys.sigmaG j] :=
        (condExp_condExp_of_le (sys.sigmaG_le_sigmaH j) (sys.sigmaH_le j)).symm
      have hind_H := (condExp_indicator (integrable_condExp : Integrable
        (P[mimickingHParam sys γ ψStar k | sys.sigmaH j]) P) hEj_G).symm
      have hind_Y0 := (condExp_indicator (integrable_condExp : Integrable
        (P[sys.Y0 k | sys.sigmaH j]) P) hEj_G).symm
      have hce_step : P[(sys.overlineAZero j).indicator
            (P[mimickingHParam sys γ ψStar k | sys.sigmaH j]) | sys.sigmaG j] =ᵐ[P]
          P[(sys.overlineAZero j).indicator (P[sys.Y0 k | sys.sigmaH j]) | sys.sigmaG j] :=
        condExp_congr_ae h_step
      change (sys.overlineAZero j).indicator (P[mimickingHParam sys γ ψStar k | sys.sigmaG j]) =ᵐ[P]
        (sys.overlineAZero j).indicator (P[sys.Y0 k | sys.sigmaG j])
      filter_upwards [htower_H, htower_Y0, hind_H, hind_Y0, hce_step] with
        ω htH htY hiH hiY hce
      by_cases hmem : ω ∈ sys.overlineAZero j
      · simp only [Set.indicator_of_mem hmem] at hiH hiY ⊢
        rw [htH, htY, hiH, hce, hiY]
      · simp only [Set.indicator_of_notMem hmem]
  simpa [show k - (k - m) = m by omega] using h_down (k - m) le_rfl

/-- Backwards-induction mimicking equality at `sigmaG m` under `IsCorrectSNMMModel`. -/
theorem mimickingH_condExp_sigmaG_ae_eq {P : Measure Ω} [IsFiniteMeasure P]
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
    {ψStar : EuclideanSpace ℝ (Fin p)}
    (hcons : IsConsistent sys) (hmod : IsCorrectSNMMModel sys P γ ψStar)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    {m k : ℕ} (hmk : m ≤ k) (hk : k ≤ K + 1)
    (hY0_int : Integrable (sys.Y0 k) P)
    (hYm_int : ∀ j, m ≤ j → j < k → Integrable (sys.Ym j k) P)
    (hH_int : Integrable (mimickingHParam sys γ ψStar k) P) :
    (sys.overlineAZero m).indicator (P[mimickingHParam sys γ ψStar k | sys.sigmaG m]) =ᵐ[P]
      (sys.overlineAZero m).indicator (P[sys.Y0 k | sys.sigmaG m]) :=
  mimickingH_condExp_sigmaG_ae_eq_of sys hcons hmk hk
    (fun j _ hjk ↦ hmod j (by omega) k hjk hk) (fun j _ hjk ↦ hγ_meas j (by omega) k)
    hY0_int hYm_int hH_int

/-- Window-restricted version of Theorem `\ref{mim}` (`§9`): valid whenever `γ` matches
`coarseSNMMCondExp` at `(j, k)` for `m ≤ j < k`. -/
theorem mimickingH_condExp_sigmaH_ae_eq_of {P : Measure Ω} [IsFiniteMeasure P]
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
    {ψStar : EuclideanSpace ℝ (Fin p)}
    (hcons : IsConsistent sys) {m k : ℕ} (hm : m ≤ K) (hmk : m ≤ k) (hk : k ≤ K + 1)
    (hmod_k : ∀ j, m ≤ j → j < k →
      (fun ω ↦ γ ψStar j k (sys.histL0 j ω)) =ᵐ[P.restrict (sys.initTimeEq j)]
        coarseSNMMCondExp sys P j k)
    (hγ_meas_k : ∀ j, m ≤ j → j < k → Measurable (γ ψStar j k))
    (hY0_int : Integrable (sys.Y0 k) P)
    (hYm_int : ∀ j, m ≤ j → j < k → Integrable (sys.Ym j k) P)
    (hH_int : Integrable (mimickingHParam sys γ ψStar k) P) :
    (sys.overlineAZero m).indicator (P[mimickingHParam sys γ ψStar k | sys.sigmaH m]) =ᵐ[P]
      (sys.overlineAZero m).indicator (P[sys.Y0 k | sys.sigmaH m]) := by
  rcases Nat.eq_or_lt_of_le hmk with rfl | hlt
  · have h_pt : (sys.overlineAZero m).indicator (mimickingHParam sys γ ψStar m) =
        (sys.overlineAZero m).indicator (sys.Y0 m) := by
      ext ω
      by_cases hω : ω ∈ sys.overlineAZero m
      · have hmT : m ≤ sys.initTime ω :=
          (sys.mem_overlineAZero_iff_le_initTime (hm.trans (Nat.le_succ K))).mp hω
        simp only [Set.indicator_of_mem hω, mimickingHParam_def]
        rw [mimickingH_of_initTime_ge sys (γ ψStar) hmT,
          hcons.Y_eq_Y0 (hm.trans (Nat.le_succ K)) hmT]
      · simp [Set.indicator_of_notMem hω]
    have hEm : MeasurableSet[sys.sigmaH m] (sys.overlineAZero m) :=
      sys.measurableSet_overlineAZero_sigmaH m
    exact (condExp_indicator hH_int hEm).symm.trans
      (by rw [h_pt]; exact condExp_indicator hY0_int hEm)
  · have hIH := mimickingH_condExp_sigmaG_ae_eq_of sys hcons (Nat.succ_le_of_lt hlt) hk
      (fun j hj hjk ↦ hmod_k j (Nat.le_of_succ_le hj) hjk)
      (fun j hj hjk ↦ hγ_meas_k j (Nat.le_of_succ_le hj) hjk)
      hY0_int (fun j hj hjk ↦ hYm_int j (Nat.le_of_succ_le hj) hjk) hH_int
    exact mimickingH_condExp_step sys hcons hlt hk (hmod_k m le_rfl hlt)
      (hγ_meas_k m le_rfl hlt) hY0_int (hYm_int m le_rfl hlt) hH_int hIH

/-- **Theorem `\ref{mim}` (Mimicking Counterfactual Outcomes)**: under Consistency Assumption
`\ref{cons}` and correct SNMM specification Assumption `\ref{model}`, for `m ≤ K` and
`m ≤ k ≤ K + 1`,
`1_{\overline{A}_{m-1}=0} E[H(k) \mid \overline{L}_m, \overline{A}_{m-1}=0, A_m] =
 1_{\overline{A}_{m-1}=0} E[Y_k^{(\emptyset)} \mid \overline{L}_m, \overline{A}_{m-1}=0, A_m]`
a.e. under `P`. Does not require no unmeasured confounding or rank preservation. -/
theorem mimickingH_condExp_sigmaH_ae_eq {P : Measure Ω} [IsFiniteMeasure P]
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
    {ψStar : EuclideanSpace ℝ (Fin p)}
    (hcons : IsConsistent sys) (hmod : IsCorrectSNMMModel sys P γ ψStar)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    {m k : ℕ} (hm : m ≤ K) (hmk : m ≤ k) (hk : k ≤ K + 1)
    (hY0_int : Integrable (sys.Y0 k) P)
    (hYm_int : ∀ j, m ≤ j → j < k → Integrable (sys.Ym j k) P)
    (hH_int : Integrable (mimickingHParam sys γ ψStar k) P) :
    (sys.overlineAZero m).indicator (P[mimickingHParam sys γ ψStar k | sys.sigmaH m]) =ᵐ[P]
      (sys.overlineAZero m).indicator (P[sys.Y0 k | sys.sigmaH m]) :=
  mimickingH_condExp_sigmaH_ae_eq_of sys hcons hm hmk hk
    (fun j _ hjk ↦ hmod j (by omega) k hjk hk) (fun j _ hjk ↦ hγ_meas j (by omega) k)
    hY0_int hYm_int hH_int

/-- Restricted-measure formulation of Theorem `\ref{mim}` conditioning directly on
`(\overline{L}_m, A_m)` on the event `\overline{A}_{m-1} = \overline{0}`. -/
theorem mimickingH_condExpOn_sigmaLA_ae_eq {P : Measure Ω} [IsFiniteMeasure P]
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
    {ψStar : EuclideanSpace ℝ (Fin p)}
    (hcons : IsConsistent sys) (hmod : IsCorrectSNMMModel sys P γ ψStar)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    {m k : ℕ} (hm : m ≤ K) (hmk : m ≤ k) (hk : k ≤ K + 1)
    (hY0_int : Integrable (sys.Y0 k) P)
    (hYm_int : ∀ j, m ≤ j → j < k → Integrable (sys.Ym j k) P)
    (hH_int : Integrable (mimickingHParam sys γ ψStar k) P) :
    condExpOn (sys.overlineAZero m)
        (sys.sigmaL m ⊔ MeasurableSpace.comap (sys.A m) inferInstance) P
        (mimickingHParam sys γ ψStar k) =ᵐ[P.restrict (sys.overlineAZero m)]
      condExpOn (sys.overlineAZero m)
        (sys.sigmaL m ⊔ MeasurableSpace.comap (sys.A m) inferInstance) P (sys.Y0 k) := by
  have hm_set : MeasurableSet (sys.overlineAZero m) :=
    sys.sigmaG_le m _ (sys.measurableSet_overlineAZero_sigmaG m)
  rw [ae_eq_restrict_iff_indicator_ae_eq hm_set]
  exact (condExpOn_overlineAZero_sigmaLA_indicator_ae_eq sys m hH_int).trans
    ((mimickingH_condExp_sigmaH_ae_eq sys hcons hmod hγ_meas hm hmk hk hY0_int hYm_int hH_int).trans
      (condExpOn_overlineAZero_sigmaLA_indicator_ae_eq sys m hY0_int).symm)

lemma mimickingH_condExp_sigmaH_eq_Y0_sigmaG_ae_of [StandardBorelSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P]
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
    {ψStar : EuclideanSpace ℝ (Fin p)}
    (hcons : IsConsistent sys) {m k : ℕ} (hm : m ≤ K) (hmk : m < k) (hk : k ≤ K + 1)
    (hCI : CondIndep (sys.sigmaG m) (MeasurableSpace.comap (sys.A m) inferInstance)
      (MeasurableSpace.comap (sys.Y0 k) inferInstance) (sys.sigmaG_le m) P)
    (hmod_k : ∀ j, m ≤ j → j < k →
      (fun ω ↦ γ ψStar j k (sys.histL0 j ω)) =ᵐ[P.restrict (sys.initTimeEq j)]
        coarseSNMMCondExp sys P j k)
    (hγ_meas_k : ∀ j, m ≤ j → j < k → Measurable (γ ψStar j k))
    (hY0_int : Integrable (sys.Y0 k) P)
    (hYm_int : ∀ j, m ≤ j → j < k → Integrable (sys.Ym j k) P)
    (hH_int : Integrable (mimickingHParam sys γ ψStar k) P) :
    (sys.overlineAZero m).indicator (P[mimickingHParam sys γ ψStar k | sys.sigmaH m]) =ᵐ[P]
      (sys.overlineAZero m).indicator (P[sys.Y0 k | sys.sigmaG m]) := by
  have hmim := mimickingH_condExp_sigmaH_ae_eq_of sys hcons hm hmk.le hk hmod_k hγ_meas_k
    hY0_int hYm_int hH_int
  have hci : P[sys.Y0 k | sys.sigmaH m] =ᵐ[P] P[sys.Y0 k | sys.sigmaG m] := by
    rw [sys.sigmaH_eq_comap_A_sup_sigmaG m]
    exact condExp_sup_eq_of_condIndep (sys.measurable_A m).comap_le (sys.sigmaG_le m)
      (sys.measurable_Y0 k).comap_le hCI (Measurable.of_comap_le le_rfl) hY0_int
  filter_upwards [hmim, hci] with ω h1 h2
  by_cases hmem : ω ∈ sys.overlineAZero m
  · simp only [Set.indicator_of_mem hmem] at h1 ⊢; exact h1.trans h2
  · simp only [Set.indicator_of_notMem hmem]

/-- Combining Theorem `\ref{mim}` with No Unmeasured Confounding (Assumption `\ref{intconf}`):
for `m < k ≤ K + 1`, `P[H(k) | \overline{L}_m, \overline{A}_{m-1}=0, A_m]` does not depend on `A_m`
and agrees with `P[Y_k^{(\emptyset)} | \overline{L}_m, \overline{A}_{m-1}=0]` and `outcomeCondExp`
on `\overline{A}_{m-1} = \overline{0}`. -/
theorem mimickingH_condExp_sigmaH_eq_Y0_sigmaG_ae [StandardBorelSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P]
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
    {ψStar : EuclideanSpace ℝ (Fin p)}
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P γ ψStar)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    {m k : ℕ} (hm : m ≤ K) (hmk : m < k) (hk : k ≤ K + 1)
    (hY0_int : Integrable (sys.Y0 k) P)
    (hYm_int : ∀ j, m ≤ j → j < k → Integrable (sys.Ym j k) P)
    (hH_int : Integrable (mimickingHParam sys γ ψStar k) P) :
    (sys.overlineAZero m).indicator (P[mimickingHParam sys γ ψStar k | sys.sigmaH m]) =ᵐ[P]
      (sys.overlineAZero m).indicator (P[sys.Y0 k | sys.sigmaG m]) :=
  mimickingH_condExp_sigmaH_eq_Y0_sigmaG_ae_of sys hcons hm hmk hk (hnuc m hm k hmk hk)
    (fun j _ hjk ↦ hmod j (by omega) k hjk hk) (fun j _ hjk ↦ hγ_meas j (by omega) k)
    hY0_int hYm_int hH_int

theorem outcomeCondExp_ae_eq_condExp_sigmaH [StandardBorelSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P]
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, ℕ → (Fin (m + 1) → Cov) → ℝ}
    {ψStar : EuclideanSpace ℝ (Fin p)}
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P γ ψStar)
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    {m k : ℕ} (hm : m ≤ K) (hmk : m < k) (hk : k ≤ K + 1)
    (hY0_int : Integrable (sys.Y0 k) P)
    (hYm_int : ∀ j, m ≤ j → j < k → Integrable (sys.Ym j k) P)
    (hH_int : Integrable (mimickingHParam sys γ ψStar k) P) :
    outcomeCondExp sys P γ ψStar m k =ᵐ[P.restrict (sys.overlineAZero m)]
      P[mimickingHParam sys γ ψStar k | sys.sigmaH m] := by
  have hm_set : MeasurableSet (sys.overlineAZero m) :=
    sys.sigmaG_le m _ (sys.measurableSet_overlineAZero_sigmaG m)
  rw [ae_eq_restrict_iff_indicator_ae_eq hm_set, outcomeCondExp_def]
  exact (condExpOn_overlineAZero_sigmaL_indicator_ae_eq sys m hH_int).trans <|
    (mimickingH_condExp_sigmaG_ae_eq sys hcons hmod hγ_meas hmk.le hk hY0_int hYm_int
      hH_int).trans <|
    (mimickingH_condExp_sigmaH_eq_Y0_sigmaG_ae sys hcons hnuc hmod hγ_meas hm hmk hk hY0_int
      hYm_int hH_int).symm

end MimickingTheorem

end Papers.arxiv_2106_12677

end
