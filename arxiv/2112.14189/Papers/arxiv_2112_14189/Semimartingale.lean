module

public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.StochasticCalculus.ItoProcess
public import PaperLib.Probability.StochasticCalculus.LocalIntegral.Basic
public import PaperLib.Probability.StochasticCalculus.QuadraticVariation.Uniqueness
public import PaperLib.Probability.StochasticCalculus.StochasticExponential

import PaperLib.Probability.StochasticCalculus.ItoIntegral.DoobMaximal
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Stopping
import PaperLib.Probability.StochasticIntegration.Elementary
import TauCeti.MeasureTheory.Measure.NNReal
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Martingale.CountableStopping
import TauCeti.Probability.Martingale.Local.Centering
import TauCeti.Probability.Martingale.Local.Congruence
import TauCeti.Probability.Martingale.LpLimit
import TauCeti.Probability.Martingale.NullAugmentation
import TauCeti.Probability.Process.Stopping
import TauCeti.Probability.Process.StoppingApproximation
import TauCeti.Topology.EMetricSpace.BoundedVariation

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beso Chikvinidze, Michael Mania, Revaz
   Tevzadze, "Functional Equations for the Stochastic Exponential", arXiv:2112.14189v1,
   https://arxiv.org/abs/2112.14189v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

/-!
# Continuous Semimartingales, Covariation Brackets, and Elementary Brownian Integrals

This module develops the continuous semimartingale infrastructure on raw filtrations required for
analyzing functional equations of the stochastic exponential in `arXiv:2112.14189v1`:

1. **Local predictable quadratic variation and local covariation brackets**:
   `IsLocalPredictableQuadVar` and `IsLocalCovariation`, uniqueness up to
   `P`-indistinguishability (`IsLocalCovariation.indist`, `IsLocalPredictableQuadVar.indist`),
   and the quadratic-variation polarization/sum rule (`IsLocalPredictableQuadVar.add_eq_indist`).
2. **Continuous semimartingales vanishing at `0` (class `𝒮`)**:
   `IsContinuousSemimartingaleDecomp`, canonical uniqueness of `(M, A, Q)`, closure under
   deterministic continuous BV paths, Brownian motion, Brownian Itô integrals, localized Brownian
   Itô integrals, `L²` Itô processes, and sum-plus-covariation
   (`isContinuousSemimartingaleDecomp_add_covar`).
3. **Elementary Brownian integrals `ℳ^W(I)`**:
   deterministic indicator integrands `detIccIntegrand s t` on `[s, t]`, their `BrownianIntegrable`
   membership, explicit evaluation of `itoQuadVar` and `itoCovariation`, identification
   `hW.itoIntegral (detIccIntegrand s t) t =ᵐ[P] W t - W s`, and a concrete Wiener-space
   witness on `stdWienerInfinitePi` and `gluedWienerProcess`.

## Main declarations

* `Papers.arxiv_2112_14189.IsLocalPredictableQuadVar`,
  `Papers.arxiv_2112_14189.IsLocalCovariation`,
  `Papers.arxiv_2112_14189.IsLocalCovariation.indist`,
  `Papers.arxiv_2112_14189.IsLocalPredictableQuadVar.indist`,
  `Papers.arxiv_2112_14189.IsLocalPredictableQuadVar.add_eq_indist`.
* `Papers.arxiv_2112_14189.IsContinuousSemimartingaleDecomp`,
  `Papers.arxiv_2112_14189.IsContinuousSemimartingaleDecomp.indist`,
  `Papers.arxiv_2112_14189.isContinuousSemimartingaleDecomp_det_bv`,
  `Papers.arxiv_2112_14189.isContinuousSemimartingaleDecomp_brownian`,
  `Papers.arxiv_2112_14189.isContinuousSemimartingaleDecomp_itoIntegral`,
  `Papers.arxiv_2112_14189.isContinuousSemimartingaleDecomp_localItoIntegral`,
  `Papers.arxiv_2112_14189.isContinuousSemimartingaleDecomp_itoProcess`,
  `Papers.arxiv_2112_14189.isContinuousSemimartingaleDecomp_add_covar`.
* `Papers.arxiv_2112_14189.detIccIntegrand`,
  `Papers.arxiv_2112_14189.brownianIntegrable_detIcc`,
  `Papers.arxiv_2112_14189.itoQuadVar_detIcc`,
  `Papers.arxiv_2112_14189.itoIntegral_detIcc_ae_eq`,
  `Papers.arxiv_2112_14189.exists_gluedWiener_semimartingale_witness`.

## Source correspondence

* `main.tex` (Section 2, `def`, lines 278–283): class `𝒮` of
  continuous semimartingales with `X₀ = 0`, class `ℳ^W`, and elementary integrals `ℳ^W(I)`.

## Formalization notes

None for this module.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Finance TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2112_14189

/-! ### Private local-martingale, stopping, and null-augmentation helpers -/

section Helpers

private lemma boundedVariationOn_const_mul {f : ℝ≥0 → ℝ} {s : Set ℝ≥0} (c : ℝ)
    (hf : BoundedVariationOn f s) : BoundedVariationOn (fun t ↦ c * f t) s := by
  have he (x y : ℝ≥0) : edist (c * f x) (c * f y) = ENNReal.ofReal |c| * edist (f x) (f y) := by
    rw [edist_dist, Real.dist_eq, ← mul_sub, abs_mul, ENNReal.ofReal_mul (abs_nonneg c),
      ← Real.dist_eq, ← edist_dist]
  rw [BoundedVariationOn]
  refine ne_top_of_le_ne_top (b := ENNReal.ofReal |c| * eVariationOn f s)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) ?_
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  calc ∑ i ∈ Finset.range n, edist (c * f (u (i + 1))) (c * f (u i))
      = ENNReal.ofReal |c| * ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) := by
        simp_rw [he, ← Finset.mul_sum]
    _ ≤ ENNReal.ofReal |c| * eVariationOn f s :=
        mul_le_mul_right (eVariationOn.sum_le hu hus) _

private lemma locallyBoundedVariationOn_of_monotone {f : ℝ≥0 → ℝ} (hf : Monotone f) :
    LocallyBoundedVariationOn f univ := fun a b _ _ ↦ by
  rw [Set.univ_inter]
  exact (hf.monotoneOn _).boundedVariationOn (C := max |f a| |f b|) fun _ hx ↦ abs_le.mpr
    ⟨by linarith [hf hx.1, neg_abs_le (f a), le_max_left |f a| |f b|],
     by linarith [hf hx.2, le_abs_self (f b), le_max_right |f a| |f b|]⟩

private lemma clean_nullAugment_local_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} [SigmaFiniteFiltration P ℱ] {M : ℝ≥0 → Ω → ℝ}
    (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P)
    (hM_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) :
    ∃ M₁ : ℝ≥0 → NullMeasurableSpace Ω P → ℝ,
      StronglyAdapted (ℱ.nullAugment P) M₁ ∧
      (∀ ω, Continuous (fun t ↦ M₁ t ω)) ∧
      Locally (fun Y ↦ Martingale Y (ℱ.nullAugment P) P.completion)
        (ℱ.nullAugment P) M₁ P.completion ∧
      (∀ᵐ ω ∂P, ∀ t, M₁ t ω = M t ω) := by
  have hM' := hM.martingale_nullAugment
  let τ := hM.localSeq
  let Z (n : ℕ) :=
    stoppedProcess (fun s ↦ {ω | (⊥ : WithTop ℝ≥0) < τ n ω}.indicator (M s)) (τ n)
  let G : Set Ω :=
    {ω | Continuous (fun t ↦ M t ω) ∧ Tendsto (fun n ↦ τ n ω) atTop (𝓝 ⊤)}
  let G' : Set (NullMeasurableSpace Ω P) := G
  have hGc_ae : ∀ᵐ ω ∂P, ω ∈ G :=
    hM_cont.and hM.isLocalizingSequence_localSeq.tendsto_top
  have hG_meas (t : ℝ≥0) : MeasurableSet[ℱ.nullAugment P t] G' :=
    compl_compl G' ▸ (ℱ.measurableSet_nullAugment_of_null P t (mem_ae_iff.mp hGc_ae)).compl
  have hZ_eval (n : ℕ) (t : ℝ≥0) (x : Ω) (hn : (t : WithTop ℝ≥0) < τ n x) :
      Z n t x = M t x := by
    dsimp only [Z]
    rw [stoppedProcess_eq_of_le hn.le,
      indicator_of_mem (lt_of_le_of_lt bot_le hn : x ∈ {y | (⊥ : WithTop ℝ≥0) < τ n y})]
  let M₁ : ℝ≥0 → NullMeasurableSpace Ω P → ℝ := fun t ω ↦ G'.indicator (fun ω' ↦ M t ω') ω
  have hM₁_lim (t : ℝ≥0) (ω : NullMeasurableSpace Ω P) :
      M₁ t ω = limUnder atTop (fun n ↦ G'.indicator (fun ω' ↦ Z n t ω') ω) := by
    by_cases hω : ω ∈ G'
    · dsimp only [M₁]; rw [indicator_of_mem hω]
      refine ((tendsto_const_nhds (x := M t (ω : Ω))).congr' ?_).limUnder_eq.symm
      filter_upwards [hω.2.eventually (eventually_gt_nhds (WithTop.coe_lt_top t))] with n hn
      rw [indicator_of_mem hω]; exact (hZ_eval n t (ω : Ω) hn).symm
    · dsimp only [M₁]; rw [indicator_of_notMem hω]
      simp_rw [indicator_of_notMem hω]; exact tendsto_const_nhds.limUnder_eq.symm
  have hM₁_sa : StronglyAdapted (ℱ.nullAugment P) M₁ := fun t ↦ by
    rw [funext (hM₁_lim t)]
    have hsm_lim : ∀ {m : MeasurableSpace (NullMeasurableSpace Ω P)}
        {g : ℕ → NullMeasurableSpace Ω P → ℝ},
        (∀ n, StronglyMeasurable[m] (g n)) →
          StronglyMeasurable[m] (fun a ↦ limUnder atTop (fun n ↦ g n a)) :=
      fun hg ↦ StronglyMeasurable.limUnder hg
    exact hsm_lim fun n ↦
      (((hM.stoppedProcess_localSeq n).stronglyAdapted t).mono
        (ℱ.le_nullAugment P t)).indicator (hG_meas t)
  have hM₁_cont (ω : NullMeasurableSpace Ω P) : Continuous (fun t ↦ M₁ t ω) := by
    by_cases hω : ω ∈ G'
    · exact hω.1.congr fun t ↦ (indicator_of_mem hω _).symm
    · exact continuous_const.congr fun t ↦ (indicator_of_notMem hω _).symm
  have hM₁_prog := (hM₁_sa.isStronglyPredictable_of_continuous hM₁_cont).isStronglyProgressive
  have hindist' : (fun t (ω : NullMeasurableSpace Ω P) ↦ M t ω) ≡ᵐ[P.completion] M₁ := by
    change ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion, ∀ t, M t (ω : Ω) = M₁ t ω
    exact hGc_ae.mono fun ω hω t ↦ (indicator_of_mem hω _).symm
  exact ⟨M₁, hM₁_sa, hM₁_cont, hM₁_prog.locally_martingale_of_indist hM' hindist',
    hGc_ae.mono fun ω hω t ↦ indicator_of_mem hω _⟩

private lemma martingale_stoppedProcess_of_ae_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ}
    (hM : Martingale M ℱ P) (hM_prog : IsStronglyProgressive ℱ M)
    (hM_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
    Martingale (stoppedProcess M τ) ℱ P := by
  have hY_sa : StronglyAdapted ℱ (stoppedProcess M τ) :=
    (hM_prog.stoppedProcess hτ).stronglyAdapted
  let τd (d : ℕ) (ω : Ω) : WithTop ℝ≥0 := dyadicCeilTime d (τ ω)
  have hMd (d : ℕ) : Martingale (stoppedProcess M (τd d)) ℱ P :=
    hM.stoppedProcess_of_countable_range (hτ.dyadicCeilTime d) (countable_range_dyadicCeilTime τ d)
  refine martingale_of_tendsto_eLpNorm_one hMd hY_sa fun t ↦ ?_
  let κ (d : ℕ) (ω : Ω) : WithTop ℝ≥0 := min (t : WithTop ℝ≥0) (τd d ω)
  have hκ (d : ℕ) : IsStoppingTime ℱ (κ d) := (isStoppingTime_const ℱ t).min (hτ.dyadicCeilTime d)
  have hκ_ae (d : ℕ) : P[M t | (hκ d).measurableSpace] =ᵐ[P] stoppedProcess M (τd d) t := by
    rw [stoppedProcess_eq_stoppedValue]
    exact (hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hκ d)
      (fun _ ↦ min_le_left _ _)
      (((countable_singleton (t : WithTop ℝ≥0)).mono range_const_subset).range_min
        (countable_range_dyadicCeilTime τ d))).symm
  have hUI : UniformIntegrable (fun d ↦ stoppedProcess M (τd d) t) 1 P :=
    ((hM.integrable t).uniformIntegrable_condExp (fun d ↦ (hκ d).measurableSpace_le)).ae_eq hκ_ae
  have hlim_ae : ∀ᵐ ω ∂P, Tendsto (fun d ↦ stoppedProcess M (τd d) t ω) atTop
      (𝓝 (stoppedProcess M τ t ω)) :=
    hM_cont.mono fun ω hω ↦
      tendsto_stoppedProcess_dyadicCeilTime M τ t ω hω.continuousAt.continuousWithinAt
  exact tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top
    (fun d ↦ ((hMd d).stronglyAdapted t).mono (ℱ.le t) |>.aestronglyMeasurable)
    (hUI.memLp_of_ae_tendsto hlim_ae) hUI.1 hlim_ae

private lemma isStronglyProgressive_smul_add_smul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {M N : ℝ≥0 → Ω → ℝ} (a b : ℝ)
    (hM : IsStronglyProgressive ℱ M) (hN : IsStronglyProgressive ℱ N) :
    IsStronglyProgressive ℱ (fun t ω ↦ a * M t ω + b * N t ω) :=
  ((isStronglyProgressive_const ℱ a).mul hM).add ((isStronglyProgressive_const ℱ b).mul hN)

private lemma locally_martingale_linear_of_progressive {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {M N : ℝ≥0 → Ω → ℝ}
    (a b : ℝ) (hM_prog : IsStronglyProgressive ℱ M) (hN_prog : IsStronglyProgressive ℱ N)
    (hM_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (hN_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ N t ω))
    (hM_loc : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P)
    (hN_loc : Locally (fun Y ↦ Martingale Y ℱ P) ℱ N P) :
    Locally (fun Y ↦ Martingale Y ℱ P) ℱ (fun t ω ↦ a * M t ω + b * N t ω) P := by
  let τM := hM_loc.localSeq; let τN := hN_loc.localSeq; let σ := τM ⊓ τN
  have hσ_loc : IsLocalizingSequence ℱ σ P :=
    hM_loc.isLocalizingSequence_localSeq.min hN_loc.isLocalizingSequence_localSeq
  let ind (τ : Ω → WithTop ℝ≥0) (U : ℝ≥0 → Ω → ℝ) : ℝ≥0 → Ω → ℝ :=
    fun s ↦ {ω | (⊥ : WithTop ℝ≥0) < τ ω}.indicator (U s)
  have hind_prog {U : ℝ≥0 → Ω → ℝ} (hU : IsStronglyProgressive ℱ U)
      {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) :
      IsStronglyProgressive ℱ (stoppedProcess (ind τ U) τ) := by
    rw [stoppedProcess_indicator_comm']
    have hgt : MeasurableSet[ℱ ⊥] {ω | (⊥ : WithTop ℝ≥0) < τ ω} := hτ.measurableSet_gt ⊥
    intro t
    have h1 := (hU.stoppedProcess hτ t).indicator
      (MeasurableSet.univ.prod (ℱ.mono bot_le _ hgt))
    convert h1 using 1
    ext ⟨⟨s, hs⟩, ω⟩
    change {ω' | (⊥ : WithTop ℝ≥0) < τ ω'}.indicator (stoppedProcess U τ s) ω =
      (univ ×ˢ {ω' | (⊥ : WithTop ℝ≥0) < τ ω'}).indicator
        (fun p : Set.Iic t × Ω ↦ stoppedProcess U τ p.1 p.2) (⟨s, hs⟩, ω)
    by_cases hω : (⊥ : WithTop ℝ≥0) < τ ω
    · rw [indicator_of_mem hω,
        indicator_of_mem (mem_prod.mpr ⟨mem_univ _, hω⟩)]
    · rw [indicator_of_notMem hω,
        indicator_of_notMem (fun h ↦ hω (mem_prod.mp h).2)]
  have hind_cont {U : ℝ≥0 → Ω → ℝ} (hUc : ∀ᵐ ω ∂P, Continuous (fun t ↦ U t ω))
      (τ : Ω → WithTop ℝ≥0) :
      ∀ᵐ ω ∂P, Continuous (fun t ↦ stoppedProcess (ind τ U) τ t ω) :=
    hUc.mono fun ω hω ↦ by
      have heq (t : ℝ≥0) : stoppedProcess (ind τ U) τ t ω =
          {ω' | (⊥ : WithTop ℝ≥0) < τ ω'}.indicator (stoppedProcess U τ t) ω :=
        congrFun₂ (stoppedProcess_indicator_comm'
          (s := {ω' | (⊥ : WithTop ℝ≥0) < τ ω'}) (u := U) (τ := τ)) t ω
      simp_rw [heq]
      by_cases hp : ω ∈ {ω' | (⊥ : WithTop ℝ≥0) < τ ω'}
      · exact (continuous_stoppedProcess hω _).congr fun _ ↦ (indicator_of_mem hp _).symm
      · exact continuous_const.congr fun _ ↦ (indicator_of_notMem hp _).symm
  have hstop {U : ℝ≥0 → Ω → ℝ} (hU_prog : IsStronglyProgressive ℱ U)
      (hU_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ U t ω))
      (hUl : Locally (fun Y ↦ Martingale Y ℱ P) ℱ U P)
      {η : Ω → WithTop ℝ≥0} (hη : IsStoppingTime ℱ η) (n : ℕ) :
      Martingale (stoppedProcess (stoppedProcess (ind (hUl.localSeq n) U) (hUl.localSeq n)) η)
        ℱ P :=
    martingale_stoppedProcess_of_ae_continuous (hUl.stoppedProcess_localSeq n)
      (hind_prog hU_prog (hUl.isLocalizingSequence_localSeq.isStoppingTime n))
      (hind_cont hU_cont (hUl.localSeq n)) hη
  refine (isStronglyProgressive_smul_add_smul a b hM_prog
    hN_prog).locally_martingale_of_ae_stopped_eq
    hσ_loc (Z := fun n t ω ↦ {ω' | (⊥ : WithTop ℝ≥0) < σ n ω'}.indicator (fun ω' ↦
      a * stoppedProcess (stoppedProcess (ind (τM n) M) (τM n)) (τN n) t ω' +
      b * stoppedProcess (stoppedProcess (ind (τN n) N) (τN n)) (τM n) t ω') ω)
    (fun n ↦ (((hstop hM_prog hM_cont hM_loc
        (hN_loc.isLocalizingSequence_localSeq.isStoppingTime n) n).smul a).add
      ((hstop hN_prog hN_cont hN_loc
        (hM_loc.isLocalizingSequence_localSeq.isStoppingTime n) n).smul b)).indicator
      (fun _ ↦ ℱ.mono bot_le _ ((hσ_loc.isStoppingTime n).measurableSet_gt ⊥)))
    (fun n t ↦ .of_forall fun ω ↦ ?_)
  change {ω' | (⊥ : WithTop ℝ≥0) < σ n ω'}.indicator _ ω =
    {ω' | (⊥ : WithTop ℝ≥0) < σ n ω'}.indicator
      (stoppedProcess (fun s ω' ↦ a * M s ω' + b * N s ω') (σ n) t) ω
  by_cases hp : ω ∈ {ω' | (⊥ : WithTop ℝ≥0) < σ n ω'}
  · have hp' : (⊥ : WithTop ℝ≥0) < σ n ω := hp
    rw [indicator_of_mem hp, indicator_of_mem hp, stoppedProcess_stoppedProcess,
      stoppedProcess_stoppedProcess, inf_comm (τN n)]
    have h1 := congrFun₂ (stoppedProcess_indicator_comm'
      (s := {ω' | (⊥ : WithTop ℝ≥0) < τM n ω'}) (u := M) (τ := σ n)) t ω
    have h2 := congrFun₂ (stoppedProcess_indicator_comm'
      (s := {ω' | (⊥ : WithTop ℝ≥0) < τN n ω'}) (u := N) (τ := σ n)) t ω
    change a * stoppedProcess _ (σ n) t ω + b * stoppedProcess _ (σ n) t ω = _
    rw [h1, h2, indicator_of_mem (hp'.trans_le inf_le_left),
      indicator_of_mem (hp'.trans_le inf_le_right)]
    rfl
  · rw [indicator_of_notMem hp, indicator_of_notMem hp]

/-- Scaling a native local martingale by a constant `c : ℝ` preserves native locality. -/
theorem locally_martingale_const_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → ℝ} (c : ℝ)
    (hM : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P) :
    Locally (fun Y ↦ Martingale Y ℱ P) ℱ (fun t ω ↦ c * M t ω) P := by
  refine ⟨hM.localSeq, hM.isLocalizingSequence_localSeq, fun n ↦ ?_⟩
  convert (hM.stoppedProcess_localSeq n).smul c using 1
  ext t ω; simp only [Pi.smul_apply, smul_eq_mul, stoppedProcess_indicator_comm',
    Set.indicator_apply, Set.mem_ofPred_eq, stoppedProcess]; split_ifs <;> simp

/-- Adding two strongly progressive, `P`-a.s. continuous native local martingales preserves native
locality on a raw filtration. -/
theorem locally_martingale_add_of_progressive {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {M N : ℝ≥0 → Ω → ℝ}
    (hM_prog : IsStronglyProgressive ℱ M) (hN_prog : IsStronglyProgressive ℱ N)
    (hM_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (hN_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ N t ω))
    (hM_loc : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P)
    (hN_loc : Locally (fun Y ↦ Martingale Y ℱ P) ℱ N P) :
    Locally (fun Y ↦ Martingale Y ℱ P) ℱ (M + N) P := by
  simpa only [one_mul, Pi.add_def] using
    locally_martingale_linear_of_progressive 1 1 hM_prog hN_prog hM_cont hN_cont hM_loc hN_loc

/-- Subtracting two strongly progressive, `P`-a.s. continuous native local martingales preserves
native locality on a raw filtration. -/
theorem locally_martingale_sub_of_progressive {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {M N : ℝ≥0 → Ω → ℝ}
    (hM_prog : IsStronglyProgressive ℱ M) (hN_prog : IsStronglyProgressive ℱ N)
    (hM_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (hN_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ N t ω))
    (hM_loc : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P)
    (hN_loc : Locally (fun Y ↦ Martingale Y ℱ P) ℱ N P) :
    Locally (fun Y ↦ Martingale Y ℱ P) ℱ (M - N) P := by
  simpa only [one_mul, neg_one_mul, ← sub_eq_add_neg, Pi.sub_def] using
    locally_martingale_linear_of_progressive 1 (-1) hM_prog hN_prog hM_cont hN_cont hM_loc hN_loc

/-- Adding two strongly adapted, everywhere-continuous native local martingales preserves native
locality on a raw filtration. -/
theorem locally_martingale_add_of_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {M N : ℝ≥0 → Ω → ℝ}
    (hM_sa : StronglyAdapted ℱ M) (hN_sa : StronglyAdapted ℱ N)
    (hM_cont : ∀ ω, Continuous (fun t ↦ M t ω)) (hN_cont : ∀ ω, Continuous (fun t ↦ N t ω))
    (hM_loc : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P)
    (hN_loc : Locally (fun Y ↦ Martingale Y ℱ P) ℱ N P) :
    Locally (fun Y ↦ Martingale Y ℱ P) ℱ (M + N) P :=
  locally_martingale_add_of_progressive
    (hM_sa.isStronglyPredictable_of_continuous hM_cont).isStronglyProgressive
    (hN_sa.isStronglyPredictable_of_continuous hN_cont).isStronglyProgressive
    (.of_forall hM_cont) (.of_forall hN_cont) hM_loc hN_loc

/-- Subtracting two strongly adapted, everywhere-continuous native local martingales preserves
native locality on a raw filtration. -/
theorem locally_martingale_sub_of_continuous {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {M N : ℝ≥0 → Ω → ℝ}
    (hM_sa : StronglyAdapted ℱ M) (hN_sa : StronglyAdapted ℱ N)
    (hM_cont : ∀ ω, Continuous (fun t ↦ M t ω)) (hN_cont : ∀ ω, Continuous (fun t ↦ N t ω))
    (hM_loc : Locally (fun Y ↦ Martingale Y ℱ P) ℱ M P)
    (hN_loc : Locally (fun Y ↦ Martingale Y ℱ P) ℱ N P) :
    Locally (fun Y ↦ Martingale Y ℱ P) ℱ (M - N) P :=
  locally_martingale_sub_of_progressive
    (hM_sa.isStronglyPredictable_of_continuous hM_cont).isStronglyProgressive
    (hN_sa.isStronglyPredictable_of_continuous hN_cont).isStronglyProgressive
    (.of_forall hM_cont) (.of_forall hN_cont) hM_loc hN_loc

end Helpers

/-! ### Local predictable quadratic variation and local covariation brackets -/

section LocalBrackets

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {M M₁ M₂ N₁ N₂ Q Q₁ Q₂ Q₁₂ C C₁ C₂ : ℝ≥0 → Ω → ℝ}

/-- `IsLocalPredictableQuadVar ℱ P M Q` characterizes `Q` as a local predictable quadratic
variation bracket of `M` on `(ℱ, P)`: `Q` is strongly `ℱ`-adapted, vanishes `P`-a.s. at `0`, has
`P`-a.s. continuous nondecreasing sample paths, and `M^2 - Q` is a native `(ℱ, P)`-local
martingale. -/
def IsLocalPredictableQuadVar (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (M Q : ℝ≥0 → Ω → ℝ) : Prop :=
  StronglyAdapted ℱ Q ∧ (Q 0 =ᵐ[P] 0) ∧
    (∀ᵐ ω ∂P, Continuous (fun t ↦ Q t ω) ∧ Monotone (fun t ↦ Q t ω)) ∧
    Locally (fun Z ↦ Martingale Z ℱ P) ℱ (fun t ω ↦ M t ω ^ 2 - Q t ω) P

/-- Definitional `↔` characterization of `IsLocalPredictableQuadVar`. -/
@[simp, grind =]
theorem isLocalPredictableQuadVar_iff :
    IsLocalPredictableQuadVar ℱ P M Q ↔
      StronglyAdapted ℱ Q ∧ (Q 0 =ᵐ[P] 0) ∧
        (∀ᵐ ω ∂P, Continuous (fun t ↦ Q t ω) ∧ Monotone (fun t ↦ Q t ω)) ∧
        Locally (fun Z ↦ Martingale Z ℱ P) ℱ (fun t ω ↦ M t ω ^ 2 - Q t ω) P :=
  Iff.rfl

/-- Extract strong adaptedness of `Q` from `IsLocalPredictableQuadVar`. -/
theorem IsLocalPredictableQuadVar.stronglyAdapted (h : IsLocalPredictableQuadVar ℱ P M Q) :
    StronglyAdapted ℱ Q := h.1

/-- Extract `P`-a.s. vanishing at time `0` from `IsLocalPredictableQuadVar`. -/
theorem IsLocalPredictableQuadVar.zero_ae_eq (h : IsLocalPredictableQuadVar ℱ P M Q) :
    Q 0 =ᵐ[P] 0 := h.2.1

/-- Extract `P`-a.s. continuity and monotonicity from `IsLocalPredictableQuadVar`. -/
theorem IsLocalPredictableQuadVar.ae_continuous_and_monotone
    (h : IsLocalPredictableQuadVar ℱ P M Q) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ Q t ω) ∧ Monotone (fun t ↦ Q t ω) := h.2.2.1

/-- Extract `P`-a.s. continuity from `IsLocalPredictableQuadVar`. -/
theorem IsLocalPredictableQuadVar.ae_continuous (h : IsLocalPredictableQuadVar ℱ P M Q) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ Q t ω) := h.2.2.1.mono fun _ hω ↦ hω.1

/-- Extract `P`-a.s. monotonicity from `IsLocalPredictableQuadVar`. -/
theorem IsLocalPredictableQuadVar.ae_monotone (h : IsLocalPredictableQuadVar ℱ P M Q) :
    ∀ᵐ ω ∂P, Monotone (fun t ↦ Q t ω) := h.2.2.1.mono fun _ hω ↦ hω.2

/-- Extract local martingality of `M^2 - Q` from `IsLocalPredictableQuadVar`. -/
theorem IsLocalPredictableQuadVar.locally_martingale_sq_sub
    (h : IsLocalPredictableQuadVar ℱ P M Q) :
    Locally (fun Z ↦ Martingale Z ℱ P) ℱ (fun t ω ↦ M t ω ^ 2 - Q t ω) P := h.2.2.2

/-- Any global predictable quadratic variation is a local predictable quadratic variation. -/
theorem IsLocalPredictableQuadVar.of_isPredictableQuadVar
    (h : IsPredictableQuadVar ℱ P M Q) : IsLocalPredictableQuadVar ℱ P M Q :=
  ⟨h.stronglyAdapted, h.zero_ae_eq, h.ae_continuous_and_monotone,
    Locally.of_prop h.martingale_sq_sub⟩

/-- A local predictable quadratic variation is `P`-a.s. nonnegative simultaneously for all `t`. -/
theorem IsLocalPredictableQuadVar.nonneg_ae (h : IsLocalPredictableQuadVar ℱ P M Q) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ Q t ω := by
  filter_upwards [h.zero_ae_eq, h.ae_monotone] with ω h0 hm t
  have h0' : Q 0 ω = 0 := h0
  exact h0' ▸ hm zero_le

/-- Transfer `IsLocalPredictableQuadVar` across `P`-indistinguishable processes when the target
compensated square `N^2 - Q₂` is strongly progressive. -/
theorem IsLocalPredictableQuadVar.congr_indist {N : ℝ≥0 → Ω → ℝ}
    (h : IsLocalPredictableQuadVar ℱ P M Q₁) (hQ₂_sa : StronglyAdapted ℱ Q₂)
    (hQ₂_path : ∀ᵐ ω ∂P, Continuous (fun t ↦ Q₂ t ω) ∧ Monotone (fun t ↦ Q₂ t ω))
    (hprog : IsStronglyProgressive ℱ (fun t ω ↦ N t ω ^ 2 - Q₂ t ω))
    (hM : M ≡ᵐ[P] N) (hQ : Q₁ ≡ᵐ[P] Q₂) :
    IsLocalPredictableQuadVar ℱ P N Q₂ := by
  refine ⟨hQ₂_sa, (hQ.ae_eq_eval 0).symm.trans h.zero_ae_eq, hQ₂_path,
    hprog.locally_martingale_of_indist h.locally_martingale_sq_sub ?_⟩
  filter_upwards [hM, hQ] with ω hm hq t
  rw [hm t, hq t]

/-- `IsLocalCovariation ℱ P M₁ M₂ C` characterizes `C` as a local covariation bracket of `M₁` and
`M₂` on `(ℱ, P)`: `C` is strongly `ℱ`-adapted, vanishes `P`-a.s. at `0`, has `P`-a.s. continuous
sample paths of locally bounded variation, and `M₁ * M₂ - C` is a native `(ℱ, P)`-local
martingale. -/
def IsLocalCovariation (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (M₁ M₂ C : ℝ≥0 → Ω → ℝ) : Prop :=
  StronglyAdapted ℱ C ∧ (C 0 =ᵐ[P] 0) ∧
    (∀ᵐ ω ∂P, Continuous (fun t ↦ C t ω) ∧ LocallyBoundedVariationOn (fun t ↦ C t ω) univ) ∧
    Locally (fun Z ↦ Martingale Z ℱ P) ℱ (fun t ω ↦ M₁ t ω * M₂ t ω - C t ω) P

/-- Definitional `↔` characterization of `IsLocalCovariation`. -/
@[simp, grind =]
theorem isLocalCovariation_iff :
    IsLocalCovariation ℱ P M₁ M₂ C ↔
      StronglyAdapted ℱ C ∧ (C 0 =ᵐ[P] 0) ∧
        (∀ᵐ ω ∂P, Continuous (fun t ↦ C t ω) ∧ LocallyBoundedVariationOn (fun t ↦ C t ω) univ) ∧
        Locally (fun Z ↦ Martingale Z ℱ P) ℱ (fun t ω ↦ M₁ t ω * M₂ t ω - C t ω) P :=
  Iff.rfl

/-- Extract strong adaptedness of `C` from `IsLocalCovariation`. -/
theorem IsLocalCovariation.stronglyAdapted (h : IsLocalCovariation ℱ P M₁ M₂ C) :
    StronglyAdapted ℱ C := h.1

/-- Extract `P`-a.s. vanishing at time `0` from `IsLocalCovariation`. -/
theorem IsLocalCovariation.zero_ae_eq (h : IsLocalCovariation ℱ P M₁ M₂ C) :
    C 0 =ᵐ[P] 0 := h.2.1

/-- Extract `P`-a.s. continuity and locally bounded variation from `IsLocalCovariation`. -/
theorem IsLocalCovariation.ae_continuous_and_bv (h : IsLocalCovariation ℱ P M₁ M₂ C) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ C t ω) ∧ LocallyBoundedVariationOn (fun t ↦ C t ω) univ :=
  h.2.2.1

/-- Extract `P`-a.s. continuity from `IsLocalCovariation`. -/
theorem IsLocalCovariation.ae_continuous (h : IsLocalCovariation ℱ P M₁ M₂ C) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ C t ω) := h.2.2.1.mono fun _ hω ↦ hω.1

/-- Extract `P`-a.s. locally bounded variation from `IsLocalCovariation`. -/
theorem IsLocalCovariation.ae_locallyBoundedVariationOn (h : IsLocalCovariation ℱ P M₁ M₂ C) :
    ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t ↦ C t ω) univ := h.2.2.1.mono fun _ hω ↦ hω.2

/-- Extract local martingality of `M₁ * M₂ - C` from `IsLocalCovariation`. -/
theorem IsLocalCovariation.locally_martingale_mul_sub (h : IsLocalCovariation ℱ P M₁ M₂ C) :
    Locally (fun Z ↦ Martingale Z ℱ P) ℱ (fun t ω ↦ M₁ t ω * M₂ t ω - C t ω) P := h.2.2.2

/-- A local predictable quadratic variation `Q` of `M` is a local self-covariation of `M`. -/
theorem IsLocalPredictableQuadVar.to_isLocalCovariation
    (h : IsLocalPredictableQuadVar ℱ P M Q) : IsLocalCovariation ℱ P M M Q := by
  refine ⟨h.stronglyAdapted, h.zero_ae_eq,
    h.ae_continuous_and_monotone.mono fun _ ⟨hc, hm⟩ ↦
      ⟨hc, locallyBoundedVariationOn_of_monotone hm⟩, ?_⟩
  simpa only [sq] using h.locally_martingale_sq_sub

/-- Symmetry of `IsLocalCovariation` in its two process arguments. -/
theorem IsLocalCovariation.symm (h : IsLocalCovariation ℱ P M₁ M₂ C) :
    IsLocalCovariation ℱ P M₂ M₁ C := by
  refine ⟨h.stronglyAdapted, h.zero_ae_eq, h.ae_continuous_and_bv, ?_⟩
  simpa only [mul_comm] using h.locally_martingale_mul_sub

/-- The local covariation of `0` and any process `M` is `0`. -/
theorem IsLocalCovariation.zero_left (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (M : ℝ≥0 → Ω → ℝ) : IsLocalCovariation ℱ P 0 M 0 := by
  refine ⟨fun _ ↦ stronglyMeasurable_zero, .rfl,
    .of_forall fun _ ↦ ⟨continuous_const, fun _ _ _ _ ↦ by simp [BoundedVariationOn, eVariationOn]⟩,
    ?_⟩
  simpa only [Pi.zero_apply, zero_mul, sub_zero] using Locally.of_prop (martingale_zero ℝ ℱ P)

/-- The local covariation of any process `M` and `0` is `0`. -/
theorem IsLocalCovariation.zero_right (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (M : ℝ≥0 → Ω → ℝ) : IsLocalCovariation ℱ P M 0 0 :=
  (IsLocalCovariation.zero_left ℱ P M).symm

/-- Transfer `IsLocalCovariation` across `P`-indistinguishable processes when the target
compensated product `N₁ * N₂ - C₂` is strongly progressive. -/
theorem IsLocalCovariation.congr_indist
    (h : IsLocalCovariation ℱ P M₁ M₂ C₁) (hC₂_sa : StronglyAdapted ℱ C₂)
    (hC₂_path : ∀ᵐ ω ∂P,
      Continuous (fun t ↦ C₂ t ω) ∧ LocallyBoundedVariationOn (fun t ↦ C₂ t ω) univ)
    (hprog : IsStronglyProgressive ℱ (fun t ω ↦ N₁ t ω * N₂ t ω - C₂ t ω))
    (h₁ : M₁ ≡ᵐ[P] N₁) (h₂ : M₂ ≡ᵐ[P] N₂) (hC : C₁ ≡ᵐ[P] C₂) :
    IsLocalCovariation ℱ P N₁ N₂ C₂ := by
  refine ⟨hC₂_sa, (hC.ae_eq_eval 0).symm.trans h.zero_ae_eq, hC₂_path,
    hprog.locally_martingale_of_indist h.locally_martingale_mul_sub ?_⟩
  filter_upwards [h₁, h₂, hC] with ω h1 h2 hc t
  rw [h1 t, h2 t, hc t]

/-- **Uniqueness of local covariation brackets**: any two local covariations `C₁` and `C₂` of
`P`-a.s. continuous processes `M₁` and `M₂` are `P`-indistinguishable. -/
theorem IsLocalCovariation.indist [IsFiniteMeasure P]
    (hM₁_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M₁ t ω))
    (hM₂_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M₂ t ω))
    (h₁ : IsLocalCovariation ℱ P M₁ M₂ C₁) (h₂ : IsLocalCovariation ℱ P M₁ M₂ C₂) :
    C₁ ≡ᵐ[P] C₂ := by
  have hcont₁ : ∀ᵐ ω ∂P, Continuous (fun t ↦ M₁ t ω * M₂ t ω - C₁ t ω) := by
    filter_upwards [hM₁_cont, hM₂_cont, h₁.ae_continuous] with ω h1 h2 hc
    exact (h1.mul h2).sub hc
  have hcont₂ : ∀ᵐ ω ∂P, Continuous (fun t ↦ M₁ t ω * M₂ t ω - C₂ t ω) := by
    filter_upwards [hM₁_cont, hM₂_cont, h₂.ae_continuous] with ω h1 h2 hc
    exact (h1.mul h2).sub hc
  exact (indist_of_locally_martingale_add_eq h₁.locally_martingale_mul_sub
    h₂.locally_martingale_mul_sub hcont₁ hcont₂ h₁.zero_ae_eq h₂.zero_ae_eq
    h₁.ae_continuous_and_bv h₂.ae_continuous_and_bv (.of_forall fun ω t ↦ by
      simp only [Pi.add_apply]; ring)).1

/-- **Uniqueness of local predictable quadratic variation**: any two local predictable quadratic
variations `Q₁` and `Q₂` of a `P`-a.s. continuous process `M` are `P`-indistinguishable. -/
theorem IsLocalPredictableQuadVar.indist [IsFiniteMeasure P]
    (hM_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω))
    (h₁ : IsLocalPredictableQuadVar ℱ P M Q₁) (h₂ : IsLocalPredictableQuadVar ℱ P M Q₂) :
    Q₁ ≡ᵐ[P] Q₂ :=
  h₁.to_isLocalCovariation.indist hM_cont hM_cont h₂.to_isLocalCovariation

/-- Local predictable quadratic variations of `P`-indistinguishable `P`-a.s. continuous processes
are `P`-indistinguishable. -/
theorem IsLocalPredictableQuadVar.indist_of_indist [IsFiniteMeasure P]
    (hM₁_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M₁ t ω))
    (hM₂_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M₂ t ω))
    (hM : M₁ ≡ᵐ[P] M₂)
    (h₁ : IsLocalPredictableQuadVar ℱ P M₁ Q₁) (h₂ : IsLocalPredictableQuadVar ℱ P M₂ Q₂) :
    Q₁ ≡ᵐ[P] Q₂ := by
  have hcont₁ : ∀ᵐ ω ∂P, Continuous (fun t ↦ M₁ t ω ^ 2 - Q₁ t ω) := by
    filter_upwards [hM₁_cont, h₁.ae_continuous] with ω hm hq; exact (hm.pow 2).sub hq
  have hcont₂ : ∀ᵐ ω ∂P, Continuous (fun t ↦ M₂ t ω ^ 2 - Q₂ t ω) := by
    filter_upwards [hM₂_cont, h₂.ae_continuous] with ω hm hq; exact (hm.pow 2).sub hq
  exact (indist_of_locally_martingale_add_eq h₁.locally_martingale_sq_sub
    h₂.locally_martingale_sq_sub hcont₁ hcont₂ h₁.zero_ae_eq h₂.zero_ae_eq
    (h₁.ae_continuous_and_monotone.mono fun _ ⟨hc, hm⟩ ↦
      ⟨hc, locallyBoundedVariationOn_of_monotone hm⟩)
    (h₂.ae_continuous_and_monotone.mono fun _ ⟨hc, hm⟩ ↦
      ⟨hc, locallyBoundedVariationOn_of_monotone hm⟩)
    (hM.mono fun ω hω t ↦ by simp only [Pi.add_apply]; rw [hω t]; ring)).1

/-- **Sum rule for local predictable quadratic variation**:
if `M₁, M₂` are `P`-a.s. continuous with local quadratic variations `Q₁, Q₂`, local covariation
`C`, and sum quadratic variation `Q₁₂`, then `Q₁₂ ≡ᵐ[P] Q₁ + 2 * C + Q₂`. -/
theorem IsLocalPredictableQuadVar.add_eq_indist [IsFiniteMeasure P]
    (hM₁_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M₁ t ω))
    (hM₂_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M₂ t ω))
    (hQ₁ : IsLocalPredictableQuadVar ℱ P M₁ Q₁)
    (hQ₂ : IsLocalPredictableQuadVar ℱ P M₂ Q₂)
    (hC : IsLocalCovariation ℱ P M₁ M₂ C)
    (hQ₁₂ : IsLocalPredictableQuadVar ℱ P (M₁ + M₂) Q₁₂) :
    Q₁₂ ≡ᵐ[P] fun t ω ↦ Q₁ t ω + 2 * C t ω + Q₂ t ω := by
  have hfin_comp : @IsFiniteMeasure (NullMeasurableSpace Ω P)
      (eventuallyMeasurableSpace mΩ (ae P)) P.completion :=
    ⟨(P.completion_apply (univ : Set Ω)).trans_lt (measure_lt_top P univ)⟩
  have hcont₁ : ∀ᵐ ω ∂P, Continuous (fun t ↦ M₁ t ω ^ 2 - Q₁ t ω) := by
    filter_upwards [hM₁_cont, hQ₁.ae_continuous] with ω hm hq; exact (hm.pow 2).sub hq
  have hcont₂ : ∀ᵐ ω ∂P, Continuous (fun t ↦ M₂ t ω ^ 2 - Q₂ t ω) := by
    filter_upwards [hM₂_cont, hQ₂.ae_continuous] with ω hm hq; exact (hm.pow 2).sub hq
  have hcontC : ∀ᵐ ω ∂P, Continuous (fun t ↦ M₁ t ω * M₂ t ω - C t ω) := by
    filter_upwards [hM₁_cont, hM₂_cont, hC.ae_continuous] with ω h1 h2 hc
    exact (h1.mul h2).sub hc
  have hcont₁₂ : ∀ᵐ ω ∂P, Continuous (fun t ↦ (M₁ t ω + M₂ t ω) ^ 2 - Q₁₂ t ω) := by
    filter_upwards [hM₁_cont, hM₂_cont, hQ₁₂.ae_continuous] with ω h1 h2 hq
    exact ((h1.add h2).pow 2).sub hq
  obtain ⟨U₁, hU₁_sa, hU₁_cont, hU₁_loc, hU₁_ae⟩ :=
    clean_nullAugment_local_martingale hQ₁.locally_martingale_sq_sub hcont₁
  obtain ⟨U₂, hU₂_sa, hU₂_cont, hU₂_loc, hU₂_ae⟩ :=
    clean_nullAugment_local_martingale hQ₂.locally_martingale_sq_sub hcont₂
  obtain ⟨UC, hUC_sa, hUC_cont, hUC_loc, hUC_ae⟩ :=
    clean_nullAugment_local_martingale hC.locally_martingale_mul_sub hcontC
  obtain ⟨U₁₂, hU₁₂_sa, hU₁₂_cont, hU₁₂_loc, hU₁₂_ae⟩ :=
    clean_nullAugment_local_martingale hQ₁₂.locally_martingale_sq_sub hcont₁₂
  let V : ℝ≥0 → NullMeasurableSpace Ω P → ℝ :=
    fun t ω ↦ U₁₂ t ω - (U₁ t ω + (2 * UC t ω + U₂ t ω))
  have h2UC_sa : StronglyAdapted (ℱ.nullAugment P) (fun t ω ↦ 2 * UC t ω) :=
    fun t ↦ (hUC_sa t).const_mul 2
  have h2UC_cont : ∀ ω, Continuous (fun t ↦ 2 * UC t ω) :=
    fun ω ↦ continuous_const.mul (hUC_cont ω)
  have h2UC_loc : Locally (fun Y ↦ Martingale Y (ℱ.nullAugment P) P.completion)
      (ℱ.nullAugment P) (fun t ω ↦ 2 * UC t ω) P.completion :=
    locally_martingale_const_mul 2 hUC_loc
  have hR_loc : Locally (fun Y ↦ Martingale Y (ℱ.nullAugment P) P.completion)
      (ℱ.nullAugment P) (fun t ω ↦ U₁ t ω + (2 * UC t ω + U₂ t ω)) P.completion :=
    @locally_martingale_add_of_continuous (NullMeasurableSpace Ω P)
      (eventuallyMeasurableSpace mΩ (ae P)) P.completion hfin_comp (ℱ.nullAugment P) _ _
      hU₁_sa (fun t ↦ (h2UC_sa t).add (hU₂_sa t)) hU₁_cont (fun ω ↦ (h2UC_cont ω).add (hU₂_cont ω))
      hU₁_loc (@locally_martingale_add_of_continuous (NullMeasurableSpace Ω P)
        (eventuallyMeasurableSpace mΩ (ae P)) P.completion hfin_comp (ℱ.nullAugment P) _ _
        h2UC_sa hU₂_sa h2UC_cont hU₂_cont h2UC_loc hU₂_loc)
  have hV_loc : Locally (fun Y ↦ Martingale Y (ℱ.nullAugment P) P.completion)
      (ℱ.nullAugment P) V P.completion :=
    @locally_martingale_sub_of_continuous (NullMeasurableSpace Ω P)
      (eventuallyMeasurableSpace mΩ (ae P)) P.completion hfin_comp (ℱ.nullAugment P) _ _
      hU₁₂_sa (fun t ↦ (hU₁_sa t).add ((h2UC_sa t).add (hU₂_sa t)))
      hU₁₂_cont (fun ω ↦ (hU₁_cont ω).add ((h2UC_cont ω).add (hU₂_cont ω))) hU₁₂_loc hR_loc
  have hV_eq : ∀ᵐ ω ∂P, ∀ t, V t ω = (Q₁ t ω + 2 * C t ω + Q₂ t ω) - Q₁₂ t ω := by
    filter_upwards [hU₁_ae, hU₂_ae, hUC_ae, hU₁₂_ae] with ω h1 h2 hc h12 t
    dsimp only [V]
    rw [h1 t, h2 t, hc t, h12 t]
    change (M₁ t ω + M₂ t ω) ^ 2 - Q₁₂ t ω -
        (M₁ t ω ^ 2 - Q₁ t ω + (2 * (M₁ t ω * M₂ t ω - C t ω) + (M₂ t ω ^ 2 - Q₂ t ω))) =
      Q₁ t ω + 2 * C t ω + Q₂ t ω - Q₁₂ t ω
    ring
  have hV0 : V 0 =ᵐ[P.completion] 0 := by
    change ∀ᵐ ω ∂P, V 0 ω = 0
    filter_upwards [hV_eq, hQ₁.zero_ae_eq, hQ₂.zero_ae_eq, hC.zero_ae_eq,
      hQ₁₂.zero_ae_eq] with ω hv hq1 hq2 hc0 hq12
    have hq1' : Q₁ 0 ω = 0 := hq1
    have hq2' : Q₂ 0 ω = 0 := hq2
    have hc0' : C 0 ω = 0 := hc0
    have hq12' : Q₁₂ 0 ω = 0 := hq12
    rw [hv 0, hq1', hq2', hc0', hq12']; ring
  have hV_path : ∀ᵐ ω : NullMeasurableSpace Ω P ∂P.completion,
      Continuous (fun t ↦ V t ω) ∧ LocallyBoundedVariationOn (fun t ↦ V t ω) univ := by
    change ∀ᵐ ω ∂P, Continuous (fun t ↦ V t ω) ∧ LocallyBoundedVariationOn (fun t ↦ V t ω) univ
    filter_upwards [hV_eq, hQ₁.ae_continuous_and_monotone, hQ₂.ae_continuous_and_monotone,
      hC.ae_continuous_and_bv, hQ₁₂.ae_continuous_and_monotone]
      with ω hv ⟨hc1, hm1⟩ ⟨hc2, hm2⟩ ⟨hcc, hbc⟩ ⟨hc12, hm12⟩
    refine ⟨((hU₁₂_cont ω).sub ((hU₁_cont ω).add ((h2UC_cont ω).add (hU₂_cont ω)))),
      fun a b ha hb ↦ ?_⟩
    have hb1 := locallyBoundedVariationOn_of_monotone hm1 a b ha hb
    have hb2 := locallyBoundedVariationOn_of_monotone hm2 a b ha hb
    have hb12 := locallyBoundedVariationOn_of_monotone hm12 a b ha hb
    have hbc2 := boundedVariationOn_const_mul 2 (hbc a b ha hb)
    exact ((hb1.add hbc2 |>.add hb2).sub hb12).congr fun s _ ↦ (hv s).symm
  have hV_zero := @indist_zero_of_locally_martingale_of_locallyBoundedVariationOn
    (NullMeasurableSpace Ω P) (eventuallyMeasurableSpace mΩ (ae P)) P.completion hfin_comp
    (ℱ.nullAugment P) V hV_loc hV0 hV_path
  have hV_zero_P : ∀ᵐ ω ∂P, ∀ t, V t ω = 0 := hV_zero
  filter_upwards [hV_eq, hV_zero_P] with ω hv h0 t
  linarith [hv t, h0 t]

end LocalBrackets

/-! ### Continuous semimartingale decomposition vanishing at `0` (class `𝒮`) -/

section SemimartingaleDecomp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {X X₁ X₂ Y M M₁ M₂ M_X M_Y A A₁ A₂ A_X A_Y Q Q₁ Q₂ Q_X Q_Y Q_XY C : ℝ≥0 → Ω → ℝ}

/-- `IsContinuousSemimartingaleDecomp ℱ P X M A Q` states that `X` belongs to class `𝒮` of
continuous semimartingales vanishing `P`-a.s. at `0`, with canonical decomposition `X ≡ᵐ[P] M + A`
into a continuous local martingale `M` started at `0` with local predictable quadratic variation
`Q` and a continuous locally bounded-variation process `A` started at `0`. -/
def IsContinuousSemimartingaleDecomp (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (X M A Q : ℝ≥0 → Ω → ℝ) : Prop :=
  StronglyAdapted ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
    StronglyAdapted ℱ M ∧ (M 0 =ᵐ[P] 0) ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) ∧
    Locally (fun Z ↦ Martingale Z ℱ P) ℱ M P ∧
    StronglyAdapted ℱ A ∧ (A 0 =ᵐ[P] 0) ∧
    (∀ᵐ ω ∂P, Continuous (fun t ↦ A t ω) ∧ LocallyBoundedVariationOn (fun t ↦ A t ω) univ) ∧
    (X ≡ᵐ[P] M + A) ∧ IsLocalPredictableQuadVar ℱ P M Q

/-- Definitional `↔` characterization of `IsContinuousSemimartingaleDecomp`. -/
@[simp, grind =]
theorem isContinuousSemimartingaleDecomp_iff :
    IsContinuousSemimartingaleDecomp ℱ P X M A Q ↔
      StronglyAdapted ℱ X ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) ∧
        StronglyAdapted ℱ M ∧ (M 0 =ᵐ[P] 0) ∧ (∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) ∧
        Locally (fun Z ↦ Martingale Z ℱ P) ℱ M P ∧
        StronglyAdapted ℱ A ∧ (A 0 =ᵐ[P] 0) ∧
        (∀ᵐ ω ∂P, Continuous (fun t ↦ A t ω) ∧ LocallyBoundedVariationOn (fun t ↦ A t ω) univ) ∧
        (X ≡ᵐ[P] M + A) ∧ IsLocalPredictableQuadVar ℱ P M Q :=
  Iff.rfl

/-- Extract strong adaptedness of `X`. -/
theorem IsContinuousSemimartingaleDecomp.stronglyAdapted_process
    (h : IsContinuousSemimartingaleDecomp ℱ P X M A Q) : StronglyAdapted ℱ X := h.1

/-- Extract `P`-a.s. continuity of `X`. -/
theorem IsContinuousSemimartingaleDecomp.ae_continuous_process
    (h : IsContinuousSemimartingaleDecomp ℱ P X M A Q) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω) := h.2.1

/-- Extract strong adaptedness of the local martingale part `M`. -/
theorem IsContinuousSemimartingaleDecomp.stronglyAdapted_martingale
    (h : IsContinuousSemimartingaleDecomp ℱ P X M A Q) : StronglyAdapted ℱ M := h.2.2.1

/-- Extract `P`-a.s. vanishing at `0` of `M`. -/
theorem IsContinuousSemimartingaleDecomp.martingale_zero_ae_eq
    (h : IsContinuousSemimartingaleDecomp ℱ P X M A Q) : M 0 =ᵐ[P] 0 := h.2.2.2.1

/-- Extract `P`-a.s. continuity of `M`. -/
theorem IsContinuousSemimartingaleDecomp.ae_continuous_martingale
    (h : IsContinuousSemimartingaleDecomp ℱ P X M A Q) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω) := h.2.2.2.2.1

/-- Extract native local martingality of `M`. -/
theorem IsContinuousSemimartingaleDecomp.locally_martingale
    (h : IsContinuousSemimartingaleDecomp ℱ P X M A Q) :
    Locally (fun Z ↦ Martingale Z ℱ P) ℱ M P := h.2.2.2.2.2.1

/-- Extract strong adaptedness of the bounded-variation part `A`. -/
theorem IsContinuousSemimartingaleDecomp.stronglyAdapted_bv
    (h : IsContinuousSemimartingaleDecomp ℱ P X M A Q) : StronglyAdapted ℱ A := h.2.2.2.2.2.2.1

/-- Extract `P`-a.s. vanishing at `0` of `A`. -/
theorem IsContinuousSemimartingaleDecomp.bv_zero_ae_eq
    (h : IsContinuousSemimartingaleDecomp ℱ P X M A Q) : A 0 =ᵐ[P] 0 := h.2.2.2.2.2.2.2.1

/-- Extract `P`-a.s. continuity and locally bounded variation of `A`. -/
theorem IsContinuousSemimartingaleDecomp.ae_continuous_and_bv
    (h : IsContinuousSemimartingaleDecomp ℱ P X M A Q) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ A t ω) ∧ LocallyBoundedVariationOn (fun t ↦ A t ω) univ :=
  h.2.2.2.2.2.2.2.2.1

/-- Extract `P`-a.s. continuity of `A`. -/
theorem IsContinuousSemimartingaleDecomp.ae_continuous_bv
    (h : IsContinuousSemimartingaleDecomp ℱ P X M A Q) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ A t ω) := h.ae_continuous_and_bv.mono fun _ hω ↦ hω.1

/-- Extract `P`-a.s. locally bounded variation of `A`. -/
theorem IsContinuousSemimartingaleDecomp.ae_locallyBoundedVariationOn
    (h : IsContinuousSemimartingaleDecomp ℱ P X M A Q) :
    ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t ↦ A t ω) univ :=
  h.ae_continuous_and_bv.mono fun _ hω ↦ hω.2

/-- Extract `X ≡ᵐ[P] M + A`. -/
theorem IsContinuousSemimartingaleDecomp.indist_add
    (h : IsContinuousSemimartingaleDecomp ℱ P X M A Q) : X ≡ᵐ[P] M + A :=
  h.2.2.2.2.2.2.2.2.2.1

/-- Extract `IsLocalPredictableQuadVar ℱ P M Q`. -/
theorem IsContinuousSemimartingaleDecomp.isLocalPredictableQuadVar
    (h : IsContinuousSemimartingaleDecomp ℱ P X M A Q) : IsLocalPredictableQuadVar ℱ P M Q :=
  h.2.2.2.2.2.2.2.2.2.2

/-- Any process in class `𝒮` vanishes `P`-a.s. at time `0`. -/
theorem IsContinuousSemimartingaleDecomp.zero_ae_eq
    (h : IsContinuousSemimartingaleDecomp ℱ P X M A Q) : X 0 =ᵐ[P] 0 := by
  filter_upwards [h.indist_add.ae_eq_eval 0, h.martingale_zero_ae_eq, h.bv_zero_ae_eq]
    with ω hx hm ha
  have hm' : M 0 ω = 0 := hm
  have ha' : A 0 ω = 0 := ha
  have hx' : X 0 ω = M 0 ω + A 0 ω := hx
  linarith

/-- **Canonical uniqueness of continuous semimartingale decompositions** in class `𝒮`: any two
decompositions `(M₁, A₁, Q₁)` and `(M₂, A₂, Q₂)` of `X` agree componentwise up to
`P`-indistinguishability. -/
theorem IsContinuousSemimartingaleDecomp.indist [IsFiniteMeasure P]
    (h₁ : IsContinuousSemimartingaleDecomp ℱ P X M₁ A₁ Q₁)
    (h₂ : IsContinuousSemimartingaleDecomp ℱ P X M₂ A₂ Q₂) :
    (M₁ ≡ᵐ[P] M₂) ∧ (A₁ ≡ᵐ[P] A₂) ∧ (Q₁ ≡ᵐ[P] Q₂) := by
  obtain ⟨hA, hMsub⟩ := indist_of_locally_martingale_add_eq h₁.locally_martingale
    h₂.locally_martingale h₁.ae_continuous_martingale h₂.ae_continuous_martingale
    h₁.bv_zero_ae_eq h₂.bv_zero_ae_eq h₁.ae_continuous_and_bv h₂.ae_continuous_and_bv
    (h₁.indist_add.symm.trans h₂.indist_add)
  have hM : M₁ ≡ᵐ[P] M₂ := by
    filter_upwards [hMsub, h₁.martingale_zero_ae_eq, h₂.martingale_zero_ae_eq]
      with ω hω h10 h20 t
    have h10' : M₁ 0 ω = 0 := h10
    have h20' : M₂ 0 ω = 0 := h20
    have ht : M₁ t ω - M₁ 0 ω = M₂ t ω - M₂ 0 ω := hω t
    linarith
  exact ⟨hM, hA, h₁.isLocalPredictableQuadVar.indist_of_indist
    h₁.ae_continuous_martingale h₂.ae_continuous_martingale hM h₂.isLocalPredictableQuadVar⟩

/-- Transfer `IsContinuousSemimartingaleDecomp` across `P`-indistinguishability when the target
martingale and compensated square are strongly progressive. -/
theorem IsContinuousSemimartingaleDecomp.congr_indist
    (h : IsContinuousSemimartingaleDecomp ℱ P X₁ M₁ A₁ Q₁)
    (hX₂_sa : StronglyAdapted ℱ X₂) (hX₂_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X₂ t ω))
    (hM₂_sa : StronglyAdapted ℱ M₂) (hM₂_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M₂ t ω))
    (hM₂_prog : IsStronglyProgressive ℱ M₂)
    (hA₂_sa : StronglyAdapted ℱ A₂)
    (hA₂_path : ∀ᵐ ω ∂P,
      Continuous (fun t ↦ A₂ t ω) ∧ LocallyBoundedVariationOn (fun t ↦ A₂ t ω) univ)
    (hQ₂_sa : StronglyAdapted ℱ Q₂)
    (hQ₂_path : ∀ᵐ ω ∂P, Continuous (fun t ↦ Q₂ t ω) ∧ Monotone (fun t ↦ Q₂ t ω))
    (hQ₂_prog : IsStronglyProgressive ℱ (fun t ω ↦ M₂ t ω ^ 2 - Q₂ t ω))
    (hX : X₁ ≡ᵐ[P] X₂) (hM : M₁ ≡ᵐ[P] M₂) (hA : A₁ ≡ᵐ[P] A₂) (hQ : Q₁ ≡ᵐ[P] Q₂) :
    IsContinuousSemimartingaleDecomp ℱ P X₂ M₂ A₂ Q₂ := by
  refine ⟨hX₂_sa, hX₂_cont, hM₂_sa, (hM.ae_eq_eval 0).symm.trans h.martingale_zero_ae_eq,
    hM₂_cont, hM₂_prog.locally_martingale_of_indist h.locally_martingale hM, hA₂_sa,
    (hA.ae_eq_eval 0).symm.trans h.bv_zero_ae_eq, hA₂_path, ?_,
    h.isLocalPredictableQuadVar.congr_indist hQ₂_sa hQ₂_path hQ₂_prog hM hQ⟩
  filter_upwards [hX, h.indist_add, hM, hA] with ω hx hadd hm ha t
  simp only [Pi.add_apply] at hadd ⊢
  rw [← hx t, hadd t, hm t, ha t]

/-- Any deterministic continuous locally bounded-variation function vanishing at `0` belongs to
class `𝒮` with decomposition `(0, φ, 0)`. -/
theorem isContinuousSemimartingaleDecomp_det_bv (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    {φ : ℝ≥0 → ℝ} (hφ0 : φ 0 = 0) (hφc : Continuous φ)
    (hφbv : LocallyBoundedVariationOn φ univ) :
    IsContinuousSemimartingaleDecomp ℱ P (fun t _ ↦ φ t) 0 (fun t _ ↦ φ t) 0 := by
  refine ⟨fun _ ↦ stronglyMeasurable_const, .of_forall fun _ ↦ hφc,
    fun _ ↦ stronglyMeasurable_zero, .rfl, .of_forall fun _ ↦ continuous_const,
    Locally.of_prop (martingale_zero ℝ ℱ P), fun _ ↦ stronglyMeasurable_const,
    .of_forall fun _ ↦ hφ0, .of_forall fun _ ↦ ⟨hφc, hφbv⟩,
    .of_forall fun _ _ ↦ by simp, ⟨fun _ ↦ stronglyMeasurable_zero, .rfl,
      .of_forall fun _ ↦ ⟨continuous_const, monotone_const⟩, ?_⟩⟩
  simpa only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_self] using Locally.of_prop (martingale_zero ℝ ℱ P)

/-- A pathwise-continuous filtered Brownian motion `W` belongs to class `𝒮` with decomposition
`(W, 0, t)`. -/
theorem isContinuousSemimartingaleDecomp_brownian {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) :
    IsContinuousSemimartingaleDecomp ℱ P W W 0 (fun t _ ↦ (t : ℝ)) := by
  refine ⟨hW.adapted.stronglyAdapted, hc, hW.adapted.stronglyAdapted, hW.eval_zero_ae_eq_zero,
    hc, Locally.of_prop hW.martingale, fun _ ↦ stronglyMeasurable_zero, .rfl,
    .of_forall fun _ ↦ ⟨continuous_const, fun _ _ _ _ ↦ by simp [BoundedVariationOn, eVariationOn]⟩,
    .of_forall fun _ _ ↦ by simp, ⟨fun _ ↦ stronglyMeasurable_const, .of_forall fun _ ↦ rfl,
      .of_forall fun _ ↦ ⟨NNReal.continuous_coe, fun _ _ h ↦ NNReal.coe_le_coe.mpr h⟩,
      Locally.of_prop hW.martingale_sq_sub⟩⟩

/-- Two `BrownianIntegrable` Itô integrals have `itoCovariation H K` as their local covariation. -/
theorem isLocalCovariation_itoIntegral {W H K : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) (hK : BrownianIntegrable ℱ P K) :
    IsLocalCovariation ℱ P (hW.itoIntegral H) (hW.itoIntegral K) (itoCovariation H K) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨(isStronglyPredictable_itoCovariation hH.isStronglyPredictable
      hK.isStronglyPredictable).stronglyAdapted, .of_forall (itoCovariation_zero_time H K), ?_,
    Locally.of_prop (hW.martingale_itoIntegral_mul_sub_itoCovariation hc hH hK)⟩
  filter_upwards [ae_continuous_itoCovariation hH.locallyBrownianIntegrable
      hK.locallyBrownianIntegrable,
    ae_eVariationOn_itoCovariation_eq hH.locallyBrownianIntegrable
      hK.locallyBrownianIntegrable] with ω hcont hvar
  refine ⟨hcont, fun a b _ _ ↦ ?_⟩
  rw [Set.univ_inter]
  rcases le_or_gt a b with hab | hba
  · rw [BoundedVariationOn, hvar hab]; exact ENNReal.ofReal_ne_top
  · simp [BoundedVariationOn, Icc_eq_empty_of_lt hba]

/-- Every `BrownianIntegrable` Itô integral belongs to class `𝒮` with decomposition
`(hW.itoIntegral H, 0, itoQuadVar H)`. -/
theorem isContinuousSemimartingaleDecomp_itoIntegral {W H : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : BrownianIntegrable ℱ P H) :
    IsContinuousSemimartingaleDecomp ℱ P (hW.itoIntegral H) (hW.itoIntegral H) 0
      (itoQuadVar H) :=
  ⟨(hW.isStronglyPredictable_itoIntegral hc hH).stronglyAdapted,
    hW.ae_continuous_itoIntegral hc hH,
    (hW.isStronglyPredictable_itoIntegral hc hH).stronglyAdapted,
    hW.itoIntegral_zero_ae_eq hc hH,
    hW.ae_continuous_itoIntegral hc hH,
    Locally.of_prop (hW.martingale_itoIntegral hc hH),
    fun _ ↦ stronglyMeasurable_zero, .rfl,
    .of_forall fun _ ↦ ⟨continuous_const, fun _ _ _ _ ↦ by simp [BoundedVariationOn, eVariationOn]⟩,
    .of_forall fun _ _ ↦ by simp,
    IsLocalPredictableQuadVar.of_isPredictableQuadVar (hW.isPredictableQuadVar_itoIntegral hc hH)⟩

/-- Stopping `itoCovariation H K` at any `ℱ`-stopping time `τ` is `P`-indistinguishable from
`itoCovariation (H · 1_{⟦0, τ⟧}) (K · 1_{⟦0, τ⟧})`. -/
theorem stoppedProcess_itoCovariation_indist {H K : ℝ≥0 → Ω → ℝ}
    (hH : LocallyBrownianIntegrable ℱ P H) (hK : LocallyBrownianIntegrable ℱ P K)
    {τ : Ω → WithTop ℝ≥0} :
    stoppedProcess (itoCovariation H K) τ ≡ᵐ[P]
      itoCovariation
        (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then H t ω else 0)
        (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then K t ω else 0) := by
  classical
  filter_upwards [hH.ae_integrableOn_mul hK] with ω hmul t
  by_cases hle : (t : WithTop ℝ≥0) ≤ τ ω
  · rw [stoppedProcess_eq_of_le hle, itoCovariation_apply, itoCovariation_apply]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    have hsτ : (s : WithTop ℝ≥0) ≤ τ ω := (WithTop.coe_le_coe.mpr hs.2).trans hle
    rw [ite_eq_left hsτ, ite_eq_left hsτ]
  · have hlt : τ ω < (t : WithTop ℝ≥0) := lt_of_not_ge hle
    cases hτ : τ ω with
    | top => exact absurd (hτ ▸ hlt) (not_lt_of_ge le_top)
    | coe u =>
      have hut : u < t := WithTop.coe_lt_coe.mp (hτ ▸ hlt)
      rw [stoppedProcess_eq_of_ge hlt.le, show (τ ω).untopA = u by rw [hτ]; rfl,
        itoCovariation_apply, itoCovariation_apply]
      have hdisj : Disjoint (Ioc 0 u) (Ioc u t) :=
        disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2.1
      have hunion : Ioc 0 u ∪ Ioc u t = Ioc 0 t := Ioc_union_Ioc_eq_Ioc zero_le hut.le
      rw [← hunion, setIntegral_union hdisj measurableSet_Ioc
        ((hmul t).mono_set (Ioc_subset_Ioc_right hut.le) |>.congr_fun (fun s hs ↦ by
          have hsτ : (s : WithTop ℝ≥0) ≤ τ ω := hτ ▸ WithTop.coe_le_coe.mpr hs.2
          rw [ite_eq_left hsτ, ite_eq_left hsτ]) measurableSet_Ioc)
        ((integrableOn_zero (μ := nnvolume)).congr_fun (fun s hs ↦ by
          have hsτ : ¬ (s : WithTop ℝ≥0) ≤ τ ω :=
            hτ ▸ not_le_of_gt (WithTop.coe_lt_coe.mpr hs.1)
          rw [ite_eq_right hsτ, ite_eq_right hsτ, mul_zero]) measurableSet_Ioc)]
      have h1 : ∫ s in Ioc 0 u,
          (if (s : WithTop ℝ≥0) ≤ τ ω then H s ω else 0) *
            (if (s : WithTop ℝ≥0) ≤ τ ω then K s ω else 0) ∂nnvolume =
          ∫ s in Ioc 0 u, H s ω * K s ω ∂nnvolume :=
        setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
          have hsτ : (s : WithTop ℝ≥0) ≤ τ ω := hτ ▸ WithTop.coe_le_coe.mpr hs.2
          rw [ite_eq_left hsτ, ite_eq_left hsτ]
      have h2 : ∫ s in Ioc u t,
          (if (s : WithTop ℝ≥0) ≤ τ ω then H s ω else 0) *
            (if (s : WithTop ℝ≥0) ≤ τ ω then K s ω else 0) ∂nnvolume = 0 := by
        rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ ↦ (0 : ℝ)) fun s hs ↦ by
          have hsτ : ¬ (s : WithTop ℝ≥0) ≤ τ ω :=
            hτ ▸ not_le_of_gt (WithTop.coe_lt_coe.mpr hs.1)
          rw [ite_eq_right hsτ, ite_eq_right hsτ, mul_zero], integral_zero]
      rw [h1, h2, add_zero]

/-- For `H ∈ LocallyBrownianIntegrable ℱ P`, `itoQuadVar H` is the local predictable quadratic
variation of `hW.localItoIntegral H`. -/
theorem isLocalPredictableQuadVar_localItoIntegral {W H : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : LocallyBrownianIntegrable ℱ P H) :
    IsLocalPredictableQuadVar ℱ P (hW.localItoIntegral H) (itoQuadVar H) := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨τ, hτ_loc, _, _, hτ_bi⟩ := hH.exists_isLocalizingSequence_brownianIntegrable
  let Hτ (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ := if (t : WithTop ℝ≥0) ≤ τ n ω then H t ω else 0
  have hprog : IsStronglyProgressive ℱ
      (fun t ω ↦ hW.localItoIntegral H t ω ^ 2 - itoQuadVar H t ω) :=
    IsStronglyPredictable.isStronglyProgressive
      (((hW.isStronglyPredictable_localItoIntegral H).pow 2).sub
        (isStronglyPredictable_itoQuadVar hH.isStronglyPredictable))
  refine ⟨(isStronglyPredictable_itoQuadVar hH.isStronglyPredictable).stronglyAdapted,
    .of_forall (itoQuadVar_zero_time H),
    (ae_continuous_itoQuadVar hH).and (ae_monotone_itoQuadVar hH), ?_⟩
  refine hprog.locally_martingale_of_ae_stopped_eq hτ_loc
    (Z := fun n t ω ↦ {ω' | (⊥ : WithTop ℝ≥0) < τ n ω'}.indicator
      (fun ω' ↦ hW.itoIntegral (Hτ n) t ω' ^ 2 - itoQuadVar (Hτ n) t ω') ω)
    (fun n ↦ (hW.martingale_sq_itoIntegral_sub_itoQuadVar hc (hτ_bi n)).indicator
      fun _ ↦ ℱ.mono bot_le _ ((hτ_loc.isStoppingTime n).measurableSet_gt ⊥))
    fun n t ↦ ?_
  have hstop_I :=
    hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hH (hτ_loc.isStoppingTime n)
      (hτ_bi n)
  have hstop_Q := stoppedProcess_itoCovariation_indist hH hH (τ := τ n)
  filter_upwards [hstop_I.ae_eq_eval t, hstop_Q.ae_eq_eval t] with ω hi hq
  rw [stoppedProcess_indicator_comm']
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs with hp
  · have hi' : stoppedProcess (hW.localItoIntegral H) (τ n) t ω =
        hW.itoIntegral (Hτ n) t ω := hi
    have hq' : stoppedProcess (itoQuadVar H) (τ n) t ω = itoQuadVar (Hτ n) t ω := by
      simpa only [itoCovariation_self] using hq
    change hW.itoIntegral (Hτ n) t ω ^ 2 - itoQuadVar (Hτ n) t ω =
      stoppedProcess (fun s ω' ↦ hW.localItoIntegral H s ω' ^ 2 - itoQuadVar H s ω')
        (τ n) t ω
    simp only [stoppedProcess] at hi' hq' ⊢
    rw [hi', hq']
  · rfl

private lemma ite_le_inf {Ω : Type*}
    [DecidableRel ((· ≤ ·) : WithTop ℝ≥0 → WithTop ℝ≥0 → Prop)]
    (H : ℝ≥0 → Ω → ℝ) (σ τ : Ω → WithTop ℝ≥0) :
    (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ (σ ⊓ τ) ω then H t ω else 0) =
      fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ τ ω then
        (if (t : WithTop ℝ≥0) ≤ σ ω then H t ω else 0) else 0 := by
  ext t ω; change (if (t : WithTop ℝ≥0) ≤ σ ω ⊓ τ ω then H t ω else 0) = _
  by_cases h1 : (t : WithTop ℝ≥0) ≤ σ ω <;> by_cases h2 : (t : WithTop ℝ≥0) ≤ τ ω
  · rw [ite_eq_left (le_inf h1 h2), ite_eq_left h2, ite_eq_left h1]
  · rw [ite_eq_right (fun h ↦ h2 (h.trans inf_le_right)), ite_eq_right h2]
  · rw [ite_eq_right (fun h ↦ h1 (h.trans inf_le_left)), ite_eq_left h2, ite_eq_right h1]
  · rw [ite_eq_right (fun h ↦ h2 (h.trans inf_le_right)), ite_eq_right h2]

/-- For `H, K ∈ LocallyBrownianIntegrable ℱ P`, `itoCovariation H K` is the local covariation
of `hW.localItoIntegral H` and `hW.localItoIntegral K`. -/
theorem isLocalCovariation_localItoIntegral {W H K : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : LocallyBrownianIntegrable ℱ P H) (hK : LocallyBrownianIntegrable ℱ P K) :
    IsLocalCovariation ℱ P (hW.localItoIntegral H) (hW.localItoIntegral K)
      (itoCovariation H K) := by
  classical
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨τH, hτH_loc, _, _, hτH_bi⟩ := hH.exists_isLocalizingSequence_brownianIntegrable
  obtain ⟨τK, hτK_loc, _, _, hτK_bi⟩ := hK.exists_isLocalizingSequence_brownianIntegrable
  let σ : ℕ → Ω → WithTop ℝ≥0 := fun n ↦ τH n ⊓ τK n
  have hσ_loc : IsLocalizingSequence ℱ σ P := hτH_loc.min hτK_loc
  let Hσ (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ := if (t : WithTop ℝ≥0) ≤ σ n ω then H t ω else 0
  let Kσ (n : ℕ) (t : ℝ≥0) (ω : Ω) : ℝ := if (t : WithTop ℝ≥0) ≤ σ n ω then K t ω else 0
  have hHσ_bi (n : ℕ) : BrownianIntegrable ℱ P (Hσ n) := by
    change BrownianIntegrable ℱ P
      (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ (τH n ⊓ τK n) ω then H t ω else 0)
    rw [ite_le_inf H (τH n) (τK n)]
    exact (hτH_bi n).ite_le (hτK_loc.isStoppingTime n)
  have hKσ_bi (n : ℕ) : BrownianIntegrable ℱ P (Kσ n) := by
    change BrownianIntegrable ℱ P
      (fun (t : ℝ≥0) ω ↦ if (t : WithTop ℝ≥0) ≤ (τH n ⊓ τK n) ω then K t ω else 0)
    rw [inf_comm, ite_le_inf K (τK n) (τH n)]
    exact (hτK_bi n).ite_le (hτH_loc.isStoppingTime n)
  have hprog : IsStronglyProgressive ℱ
      (fun t ω ↦ hW.localItoIntegral H t ω * hW.localItoIntegral K t ω -
        itoCovariation H K t ω) :=
    IsStronglyPredictable.isStronglyProgressive
      (((hW.isStronglyPredictable_localItoIntegral H).mul
        (hW.isStronglyPredictable_localItoIntegral K)).sub
        (isStronglyPredictable_itoCovariation hH.isStronglyPredictable
          hK.isStronglyPredictable))
  refine ⟨(isStronglyPredictable_itoCovariation hH.isStronglyPredictable
      hK.isStronglyPredictable).stronglyAdapted, .of_forall (itoCovariation_zero_time H K), ?_, ?_⟩
  · filter_upwards [ae_continuous_itoCovariation hH hK,
      ae_eVariationOn_itoCovariation_eq hH hK] with ω hcont hvar
    refine ⟨hcont, fun a b _ _ ↦ ?_⟩
    rw [Set.univ_inter]
    rcases le_or_gt a b with hab | hba
    · rw [BoundedVariationOn, hvar hab]; exact ENNReal.ofReal_ne_top
    · simp [BoundedVariationOn, Icc_eq_empty_of_lt hba]
  · refine hprog.locally_martingale_of_ae_stopped_eq hσ_loc
      (Z := fun n t ω ↦ {ω' | (⊥ : WithTop ℝ≥0) < σ n ω'}.indicator
        (fun ω' ↦ hW.itoIntegral (Hσ n) t ω' * hW.itoIntegral (Kσ n) t ω' -
          itoCovariation (Hσ n) (Kσ n) t ω') ω)
      (fun n ↦ (hW.martingale_itoIntegral_mul_sub_itoCovariation hc (hHσ_bi n)
        (hKσ_bi n)).indicator fun _ ↦
          ℱ.mono bot_le _ ((hσ_loc.isStoppingTime n).measurableSet_gt ⊥))
      fun n t ↦ ?_
    have hstop_H := hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hH
      (hσ_loc.isStoppingTime n) (hHσ_bi n)
    have hstop_K := hW.stoppedProcess_localItoIntegral_eq_itoIntegral_indist hc hK
      (hσ_loc.isStoppingTime n) (hKσ_bi n)
    have hstop_C := stoppedProcess_itoCovariation_indist hH hK (τ := σ n)
    filter_upwards [hstop_H.ae_eq_eval t, hstop_K.ae_eq_eval t, hstop_C.ae_eq_eval t]
      with ω hh hk hcov
    rw [stoppedProcess_indicator_comm']
    simp only [Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs with hp
    · have hh' : stoppedProcess (hW.localItoIntegral H) (σ n) t ω =
          hW.itoIntegral (Hσ n) t ω := hh
      have hk' : stoppedProcess (hW.localItoIntegral K) (σ n) t ω =
          hW.itoIntegral (Kσ n) t ω := hk
      have hcov' : stoppedProcess (itoCovariation H K) (σ n) t ω =
          itoCovariation (Hσ n) (Kσ n) t ω := hcov
      change hW.itoIntegral (Hσ n) t ω * hW.itoIntegral (Kσ n) t ω -
          itoCovariation (Hσ n) (Kσ n) t ω =
        stoppedProcess (fun s ω' ↦ hW.localItoIntegral H s ω' * hW.localItoIntegral K s ω' -
          itoCovariation H K s ω') (σ n) t ω
      simp only [stoppedProcess] at hh' hk' hcov' ⊢
      rw [hh', hk', hcov']
    · rfl

/-- Every localized Brownian Itô integral belongs to class `𝒮` with decomposition
`(hW.localItoIntegral H, 0, itoQuadVar H)`. -/
theorem isContinuousSemimartingaleDecomp_localItoIntegral {W H : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : LocallyBrownianIntegrable ℱ P H) :
    IsContinuousSemimartingaleDecomp ℱ P (hW.localItoIntegral H) (hW.localItoIntegral H) 0
      (itoQuadVar H) :=
  ⟨(hW.isStronglyPredictable_localItoIntegral H).stronglyAdapted,
    hW.ae_continuous_localItoIntegral hc hH,
    (hW.isStronglyPredictable_localItoIntegral H).stronglyAdapted,
    hW.localItoIntegral_zero_time_ae_eq hc hH,
    hW.ae_continuous_localItoIntegral hc hH,
    hW.locally_martingale_localItoIntegral hc hH,
    fun _ ↦ stronglyMeasurable_zero, .rfl,
    .of_forall fun _ ↦ ⟨continuous_const, fun _ _ _ _ ↦ by simp [BoundedVariationOn, eVariationOn]⟩,
    .of_forall fun _ _ ↦ by simp,
    isLocalPredictableQuadVar_localItoIntegral hW hc hH⟩

/-- Every `L²` Brownian Itô process `hW.itoProcess 0 b σ` (with `b, σ ∈ BrownianIntegrable ℱ P`)
belongs to class `𝒮` with decomposition `(hW.itoIntegral σ, ∫₀^· b_s ds, itoQuadVar σ)`. -/
theorem isContinuousSemimartingaleDecomp_itoProcess {W b σ : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hb : BrownianIntegrable ℱ P b) (hσ : BrownianIntegrable ℱ P σ) :
    IsContinuousSemimartingaleDecomp ℱ P (hW.itoProcess 0 b σ) (hW.itoIntegral σ)
      (fun t ω ↦ ∫ s, b s ω ∂(timeMeasure t)) (itoQuadVar σ) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hX := hW.isBrownianItoProcess_itoProcess hc stronglyMeasurable_zero MemLp.zero hb hσ
  have hm := isContinuousSemimartingaleDecomp_itoIntegral hW hc hσ
  have hconv (t : ℝ≥0) (ω : Ω) :
      ∫ s, b s ω ∂(timeMeasure t) = ∫ s in Ioc 0 t, b s ω ∂nnvolume :=
    congrArg (fun μ ↦ ∫ s, b s ω ∂μ) (by rw [timeMeasure_def, nnvolume_def])
  have hA_sa : StronglyAdapted ℱ (fun t ω ↦ ∫ s, b s ω ∂(timeMeasure t)) := by
    simp_rw [hconv]
    exact (isStronglyPredictable_integral_Ioc hb.isStronglyPredictable).stronglyAdapted
  have hA_path : ∀ᵐ ω ∂P, Continuous (fun t ↦ ∫ s, b s ω ∂(timeMeasure t)) ∧
      LocallyBoundedVariationOn (fun t ↦ ∫ s, b s ω ∂(timeMeasure t)) univ := by
    filter_upwards [hb.locallyBrownianIntegrable.ae_integrableOn] with ω hω
    have hω' : ∀ T : ℝ≥0, IntegrableOn (fun s ↦ b s ω) (Ioc 0 T) nnvolume := hω
    simp_rw [hconv]
    refine ⟨continuous_integral_Ioc_of_forall_integrable hω', fun a b _ _ ↦ ?_⟩
    rw [Set.univ_inter]
    rcases le_or_gt a b with hab | hba
    · rw [BoundedVariationOn, eVariationOn_integral_Ioc_nnvolume hab (hω' b)]
      exact ENNReal.ofReal_ne_top
    · simp [BoundedVariationOn, Icc_eq_empty_of_lt hba]
  refine ⟨hX.stronglyAdapted, hX.ae_continuous, hm.stronglyAdapted_martingale,
    hm.martingale_zero_ae_eq, hm.ae_continuous_martingale, hm.locally_martingale, hA_sa,
    .of_forall fun ω ↦ by simp [timeMeasure_zero], hA_path, .of_forall fun ω t ↦ ?_,
    hm.isLocalPredictableQuadVar⟩
  change hW.itoProcess 0 b σ t ω = hW.itoIntegral σ t ω + ∫ s, b s ω ∂(timeMeasure t)
  rw [hW.itoProcess_apply]
  simp only [Pi.zero_apply, zero_add]
  ring

/-- **Sum-plus-covariation closure of class `𝒮`**: if `X` and `Y` have decompositions
`(M_X, A_X, Q_X)` and `(M_Y, A_Y, Q_Y)` with strongly progressive local martingale parts,
`IsLocalCovariation ℱ P M_X M_Y C`, and `IsLocalPredictableQuadVar ℱ P (M_X + M_Y) Q_XY`, then
`X + Y + C` has decomposition `(M_X + M_Y, A_X + A_Y + C, Q_XY)`. -/
theorem isContinuousSemimartingaleDecomp_add_covar [IsFiniteMeasure P]
    (hX : IsContinuousSemimartingaleDecomp ℱ P X M_X A_X Q_X)
    (hY : IsContinuousSemimartingaleDecomp ℱ P Y M_Y A_Y Q_Y)
    (hMX_prog : IsStronglyProgressive ℱ M_X) (hMY_prog : IsStronglyProgressive ℱ M_Y)
    (hC : IsLocalCovariation ℱ P M_X M_Y C)
    (hQ : IsLocalPredictableQuadVar ℱ P (M_X + M_Y) Q_XY) :
    IsContinuousSemimartingaleDecomp ℱ P (fun t ω ↦ X t ω + Y t ω + C t ω)
      (M_X + M_Y) (fun t ω ↦ A_X t ω + A_Y t ω + C t ω) Q_XY := by
  refine ⟨fun t ↦ ((hX.stronglyAdapted_process t).add (hY.stronglyAdapted_process t)).add
      (hC.stronglyAdapted t), ?_,
    fun t ↦ (hX.stronglyAdapted_martingale t).add (hY.stronglyAdapted_martingale t), ?_, ?_,
    locally_martingale_add_of_progressive hMX_prog hMY_prog hX.ae_continuous_martingale
      hY.ae_continuous_martingale hX.locally_martingale hY.locally_martingale,
    fun t ↦ ((hX.stronglyAdapted_bv t).add (hY.stronglyAdapted_bv t)).add (hC.stronglyAdapted t),
    ?_, ?_, ?_, hQ⟩
  · filter_upwards [hX.ae_continuous_process, hY.ae_continuous_process, hC.ae_continuous]
      with ω hx hy hc
    exact (hx.add hy).add hc
  · filter_upwards [hX.martingale_zero_ae_eq, hY.martingale_zero_ae_eq] with ω hx hy
    have hx' : M_X 0 ω = 0 := hx
    have hy' : M_Y 0 ω = 0 := hy
    simp [hx', hy']
  · filter_upwards [hX.ae_continuous_martingale, hY.ae_continuous_martingale] with ω hx hy
    exact hx.add hy
  · filter_upwards [hX.bv_zero_ae_eq, hY.bv_zero_ae_eq, hC.zero_ae_eq] with ω hx hy hc
    have hx' : A_X 0 ω = 0 := hx
    have hy' : A_Y 0 ω = 0 := hy
    have hc' : C 0 ω = 0 := hc
    simp [hx', hy', hc']
  · filter_upwards [hX.ae_continuous_and_bv, hY.ae_continuous_and_bv, hC.ae_continuous_and_bv]
      with ω ⟨hcx, hbx⟩ ⟨hcy, hby⟩ ⟨hcc, hbc⟩
    refine ⟨(hcx.add hcy).add hcc, fun a b ha hb ↦ ?_⟩
    exact ((hbx a b ha hb).add (hby a b ha hb)).add (hbc a b ha hb)
  · filter_upwards [hX.indist_add, hY.indist_add] with ω hx hy t
    have hx' : X t ω = M_X t ω + A_X t ω := hx t
    have hy' : Y t ω = M_Y t ω + A_Y t ω := hy t
    dsimp only [Pi.add_apply]; linarith

end SemimartingaleDecomp

/-! ### Elementary Brownian integrals `ℳ^W(I)` and Wiener-space witness -/

section ElementaryBrownianIntegrals

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W : ℝ≥0 → Ω → ℝ}

/-- Deterministic indicator integrand `I_{[s, t]}` on `ℝ≥0 × Ω`. -/
def detIccIntegrand (s t : ℝ≥0) : ℝ≥0 → Ω → ℝ := fun u _ ↦ Set.indicator (Set.Icc s t) 1 u

/-- Definitional unfolding lemma for `detIccIntegrand`. -/
theorem detIccIntegrand_def (s t : ℝ≥0) :
    detIccIntegrand (Ω := Ω) s t = fun u _ ↦ Set.indicator (Set.Icc s t) 1 u := by rfl

/-- Pointwise evaluation formula for `detIccIntegrand`. -/
@[simp, grind =]
theorem detIccIntegrand_apply (s t u : ℝ≥0) (ω : Ω) :
    detIccIntegrand s t u ω = Set.indicator (Set.Icc s t) 1 u := by rfl

/-- `detIccIntegrand s t` is strongly predictable on any filtration `ℱ`. -/
theorem isStronglyPredictable_detIccIntegrand (s t : ℝ≥0) :
    IsStronglyPredictable ℱ (detIccIntegrand (Ω := Ω) s t) :=
  ((measurable_const.indicator measurableSet_Icc).comp
    ℱ.measurable_fst_predictable).stronglyMeasurable

/-- `detIccIntegrand s t` belongs to `BrownianIntegrable ℱ P` for every filtered pre-Brownian
motion `W`. -/
theorem brownianIntegrable_detIcc (hW : IsFilteredPreBrownianReal ℱ W P) (s t : ℝ≥0) :
    BrownianIntegrable ℱ P (detIccIntegrand s t) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  refine ⟨isStronglyPredictable_detIccIntegrand s t, fun T ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← nnvolume_def]
  have hpred := isStronglyPredictable_detIccIntegrand (ℱ := ℱ) (Ω := Ω) s t
  have : IsFiniteMeasure (nnvolume.restrict (Ioc 0 T)) :=
    ⟨by rw [Measure.restrict_apply_univ, nnvolume_Ioc]; exact ENNReal.coe_lt_top⟩
  refine MemLp.of_bound (hpred.mono ℱ.predictable_le_prod).aestronglyMeasurable 1
    (.of_forall fun ⟨u, ω⟩ ↦ ?_)
  change ‖Set.indicator (Set.Icc s t) (1 : ℝ≥0 → ℝ) u‖ ≤ 1
  by_cases hu : u ∈ Set.Icc s t <;> simp [hu]

private lemma nnvolume_Ioc_inter_Icc (s t u : ℝ≥0) :
    nnvolume (Ioc 0 u ∩ Icc s t) = nnvolume (Ioc (min s u) (min t u)) := by
  have hsub : Ioc (min s u) (min t u) ⊆ Ioc 0 u ∩ Icc s t := by
    rintro r ⟨hr1, hr2⟩
    have hrs : s ≤ r := by
      rcases le_total s u with hsu | hus
      · rw [min_eq_left hsu] at hr1; exact hr1.le
      · rw [min_eq_right hus] at hr1
        exact absurd (hr1.trans_le (hr2.trans (min_le_right _ _))) (lt_irrefl u)
    exact ⟨⟨zero_le.trans_lt hr1, hr2.trans (min_le_right _ _)⟩, ⟨hrs, hr2.trans (min_le_left _ _)⟩⟩
  have hdiff : (Ioc 0 u ∩ Icc s t) \ Ioc (min s u) (min t u) ⊆ {s} := by
    intro r ⟨⟨⟨_, hru⟩, ⟨hrs, hrt⟩⟩, hnot⟩
    rw [mem_singleton_iff]; by_contra hne
    exact hnot ⟨lt_of_le_of_lt (min_le_left _ _) (lt_of_le_of_ne hrs (Ne.symm hne)),
      le_min hrt hru⟩
  have hn : nnvolume ((Ioc 0 u ∩ Icc s t) \ Ioc (min s u) (min t u)) = 0 :=
    measure_mono_null hdiff (measure_singleton s)
  have hunion : Ioc (min s u) (min t u) ∪ ((Ioc 0 u ∩ Icc s t) \ Ioc (min s u) (min t u)) =
      Ioc 0 u ∩ Icc s t := union_sdiff_cancel hsub
  rw [← hunion, measure_union disjoint_sdiff_self_right
    ((measurableSet_Ioc.inter measurableSet_Icc).diff measurableSet_Ioc), hn, add_zero]

/-- Explicit evaluation of `itoQuadVar (detIccIntegrand s t) u ω` for `s ≤ t`. -/
theorem itoQuadVar_detIcc_of_le {s t : ℝ≥0} (hst : s ≤ t) (u : ℝ≥0) (ω : Ω) :
    itoQuadVar (detIccIntegrand s t) u ω = (min t u : ℝ) - min s u := by
  rw [itoQuadVar_apply]
  have heq : (fun r ↦ (detIccIntegrand s t r ω) ^ 2) =
      (Icc s t).indicator (fun _ ↦ (1 : ℝ)) := by
    ext r; change (Set.indicator (Set.Icc s t) (1 : ℝ≥0 → ℝ) r) ^ 2 = _
    by_cases hr : r ∈ Set.Icc s t <;> simp [hr]
  rw [heq, setIntegral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real_def]
  change (nnvolume (Ioc 0 u ∩ Icc s t)).toReal = (min t u : ℝ) - min s u
  rw [nnvolume_Ioc_inter_Icc s t u, nnvolume_Ioc, ENNReal.coe_toReal,
    NNReal.coe_sub (min_le_min_right u hst), NNReal.coe_min, NNReal.coe_min]

/-- For `s ≤ t`, `itoQuadVar (detIccIntegrand s t) t ω = (t : ℝ) - s`. -/
theorem itoQuadVar_detIcc {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    itoQuadVar (detIccIntegrand s t) t ω = (t : ℝ) - s := by
  rw [itoQuadVar_detIcc_of_le hst, min_self, min_eq_left hst]

/-- For `s ≤ t`, `itoQuadVar (detIccIntegrand 0 s) t ω = (s : ℝ)`. -/
theorem itoQuadVar_detIcc_zero_left {s t : ℝ≥0} (hst : s ≤ t) (ω : Ω) :
    itoQuadVar (detIccIntegrand 0 s) t ω = (s : ℝ) := by
  rw [itoQuadVar_detIcc_of_le (zero_le : (0 : ℝ≥0) ≤ s),
    min_eq_left (NNReal.coe_le_coe.mpr hst), min_eq_left zero_le,
    NNReal.coe_zero, sub_zero]

/-- The covariation of `detIccIntegrand 0 s` and `detIccIntegrand s t` vanishes identically. -/
theorem itoCovariation_detIcc_zero (s t u : ℝ≥0) (ω : Ω) :
    itoCovariation (detIccIntegrand 0 s) (detIccIntegrand s t) u ω = 0 := by
  rw [itoCovariation_apply]
  refine integral_eq_zero_of_ae ?_
  have hnull : (nnvolume.restrict (Ioc 0 u)) {s} = 0 :=
    le_antisymm ((Measure.restrict_apply_le (Ioc 0 u) {s}).trans_eq (measure_singleton s)) bot_le
  filter_upwards [compl_mem_ae_iff.mpr hnull] with r hr
  have hne : r ≠ s := by simpa using hr
  change Set.indicator (Set.Icc 0 s) 1 r * Set.indicator (Set.Icc s t) 1 r = 0
  by_cases h1 : r ∈ Set.Icc 0 s
  · by_cases h2 : r ∈ Set.Icc s t
    · exact False.elim (hne (le_antisymm h1.2 h2.1))
    · rw [indicator_of_notMem h2, mul_zero]
  · rw [indicator_of_notMem h1, zero_mul]

/-- Full process identification of `hW.itoIntegral (detIccIntegrand s t)` as
`W (min · t) - W (min · s)` up to `P`-indistinguishability. -/
theorem itoIntegral_detIcc_indist (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {s t : ℝ≥0} (hst : s ≤ t) :
    hW.itoIntegral (detIccIntegrand s t) ≡ᵐ[P] fun u ω ↦ W (min u t) ω - W (min u s) ω := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let τ : ℕ → ℝ≥0 := fun j ↦ if j = 0 then s else t
  have hτ : MonotoneOn τ (Set.Iic 1) := fun i _ j _ hij ↦ by
    dsimp [τ]; split_ifs with h1 h2 h2 <;> [exact le_rfl; exact hst; omega; exact le_rfl]
  have ha : ∀ j < 1, StronglyMeasurable[ℱ (τ j)] (fun _ : Ω ↦ (1 : ℝ)) :=
    fun _ _ ↦ stronglyMeasurable_const
  have ha₂ : ∀ j < 1, MemLp (fun _ : Ω ↦ (1 : ℝ)) 2 P := fun _ _ ↦ memLp_const 1
  have hhold_bi := brownianIntegrable_simpleHolding (P := P) ha ha₂
  have hcongr : hW.itoIntegral (detIccIntegrand s t) ≡ᵐ[P]
      hW.itoIntegral (simpleHolding τ 1 (fun _ _ ↦ 1)) := by
    refine hW.itoIntegral_congr_indist hc (brownianIntegrable_detIcc hW s t)
      hhold_bi.isStronglyPredictable fun T ↦ ?_
    have hnull : ((timeMeasure T).prod P) ({s} ×ˢ (univ : Set Ω)) = 0 := by
      rw [Measure.prod_prod, timeMeasure_def, ← nnvolume_def,
        le_antisymm ((Measure.restrict_apply_le (Ioc 0 T) {s}).trans_eq (measure_singleton s))
          bot_le,
        zero_mul]
    filter_upwards [compl_mem_ae_iff.mpr hnull] with ⟨r, ω⟩ hr
    have hne : r ≠ s := fun h0 ↦ hr ⟨h0, trivial⟩
    change Set.indicator (Set.Icc s t) 1 r = simpleHolding τ 1 (fun _ _ ↦ 1) r ω
    rw [simpleHolding_def, Finset.sum_range_one]
    change Set.indicator (Set.Icc s t) 1 r = Set.indicator (Set.Ioc s t) (fun _ ↦ (1 : ℝ)) r
    by_cases hrt : r ≤ t <;> by_cases hrs : s < r
    · simp [Set.mem_Icc, Set.mem_Ioc, hrs.le, hrs, hrt]
    · have hrs' : ¬ s ≤ r := fun h ↦ hrs (lt_of_le_of_ne h (Ne.symm hne))
      simp [Set.mem_Icc, Set.mem_Ioc, hrs, hrs']
    · simp [Set.mem_Icc, Set.mem_Ioc, hrt]
    · simp [Set.mem_Icc, Set.mem_Ioc, hrt]
  refine hcongr.trans ((hW.itoIntegral_simpleHolding_indist hc hτ ha ha₂).trans ?_)
  refine .of_forall fun ω u ↦ ?_
  simp [simpleGains_def, τ, min_comm]

/-- For `s ≤ t`, `hW.itoIntegral (detIccIntegrand s t) t =ᵐ[P] fun ω ↦ W t ω - W s ω`. -/
theorem itoIntegral_detIcc_ae_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω)) {s t : ℝ≥0} (hst : s ≤ t) :
    hW.itoIntegral (detIccIntegrand s t) t =ᵐ[P] fun ω ↦ W t ω - W s ω := by
  filter_upwards [(itoIntegral_detIcc_indist hW hc hst).ae_eq_eval t] with ω hω
  simpa [min_self, min_eq_right hst] using hω

/-- **Concrete Wiener-space witness for class `𝒮` and `ℳ^W(I)`**: on
`(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` with the natural filtration of
`gluedWienerProcess`, both `gluedWienerProcess` and the elementary Brownian integrals
`hW.itoIntegral (detIccIntegrand s t)` satisfy `IsContinuousSemimartingaleDecomp`, with
`hW.itoIntegral (detIccIntegrand s t) t =ᵐ[stdWienerInfinitePi] W t - W s` and bracket
`(t : ℝ) - s`. -/
theorem exists_gluedWiener_semimartingale_witness :
    let hm : ∀ t, StronglyMeasurable (gluedWienerProcess t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ := Filtration.natural gluedWienerProcess hm
    ∃ hW : IsFilteredPreBrownianReal ℱ gluedWienerProcess stdWienerInfinitePi,
      Nontrivial (ℕ → C(unitInterval, ℝ)) ∧
      IsContinuousSemimartingaleDecomp ℱ stdWienerInfinitePi
        gluedWienerProcess gluedWienerProcess 0 (fun t _ ↦ (t : ℝ)) ∧
      ∀ {s t : ℝ≥0}, s ≤ t →
        IsContinuousSemimartingaleDecomp ℱ stdWienerInfinitePi
          (hW.itoIntegral (detIccIntegrand s t))
          (hW.itoIntegral (detIccIntegrand s t)) 0
          (itoQuadVar (Ω := ℕ → C(unitInterval, ℝ)) (detIccIntegrand s t)) ∧
        (hW.itoIntegral (detIccIntegrand s t) t =ᵐ[stdWienerInfinitePi]
          fun ω ↦ gluedWienerProcess t ω - gluedWienerProcess s ω) ∧
        (∀ ω : ℕ → C(unitInterval, ℝ),
          itoQuadVar (detIccIntegrand s t) t ω = (t : ℝ) - s) := by
  intro hm ℱ
  have hW := isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hc : ∀ᵐ ω ∂stdWienerInfinitePi, Continuous (fun t ↦ gluedWienerProcess t ω) :=
    .of_forall continuous_gluedWienerProcess
  refine ⟨hW, ⟨0, fun _ ↦ ContinuousMap.const unitInterval 1,
      fun h ↦ zero_ne_one (congrArg (fun f : ℕ → C(unitInterval, ℝ) ↦ f 0 0) h)⟩,
    isContinuousSemimartingaleDecomp_brownian hW hc, fun hst ↦
      ⟨isContinuousSemimartingaleDecomp_itoIntegral hW hc (brownianIntegrable_detIcc hW _ _),
       itoIntegral_detIcc_ae_eq hW hc hst, fun ω ↦ itoQuadVar_detIcc hst ω⟩⟩

end ElementaryBrownianIntegrals

end Papers.arxiv_2112_14189

end
