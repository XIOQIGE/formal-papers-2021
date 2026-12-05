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

public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import PaperLib.Probability.Moments.ConditionalCovariance
public import Papers.arxiv_2106_12677.EndOfStudyModel
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real

/-!
# Optimal Estimating Equations for End-of-Study Coarse SNMMs

Formalization under standard Lean axioms of the homoscedasticity equivalence, binary conditioning
identity, optimal score contrast, expected Fréchet derivative, and cross second-moment matrix of
Web-Appendix B (``) of Judith J. Lok, *Optimal estimation of coarse structural
nested mean models with application to initiating ART in HIV infected patients*
(`arXiv:2106.12677`).

## Main declarations

- `IsHomoscedasticYend`, `varCondExpYend`, `varCondExpYendFn`,
  `isHomoscedasticYend_iff_condVar_eq_of`, `isHomoscedasticYend_iff_condVar_eq`,
  `isHomoscedasticYend_iff_condExp_sq_eq`, `condExp_sq_sigmaH_ae_eq_sigmaG`.
- `condExpOn_overlineAZero_one_events`, `condExp_sigmaH_sub_sigmaG_ae_eq_on_overlineAZero`,
  `integral_overlineAZero_mul_A_sub_prop_mul_sub_condExp_eq`.
- `linearGammaYend`, `sandwichVariance`, `realizedLinearFeatureYend`,
  `bdd_realizedLinearFeatureYend_of_bdd`, `deltaVecLinearYendFn`, `qOptLinearYend`,
  `deltaVecYend5Fn`, `qOptYend5`.
- `estGStarYendDerivMatrix`, `estGStarYendCrossMatrix`, `estGStarYendVarMatrix`,
  `prop_condExpOn_initTimeEq_eq_phi`, `hasFDerivAt_integral_estFnGStarYend`,
  `memLp_estFnGStarYend`, `estGStarYendCrossMatrix_eq`.

## Source correspondence

- Web-Appendix B (``): Assumption `\ref{HHYend}`, Eq. `(\ref{HHeq})`,
  Eq. `(\ref{qoptYend})`, Eq. `(\ref{derivativeYend})`, and Eq. `(\ref{mixYend})`.

## Formalization Notes

See `Webapp_opt_arxiv.tex` L611–619 (spurious leading minus sign in cross-moment derivation
following Eq. `(\ref{mixYend})`) recorded in `README.md#formalization-notes` and demonstrated
on `sysW.toEndOfStudy` in `WitnessErrata.lean` (`erratum_webapp_mix_sign_endOfStudy`).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Topology Matrix

namespace Papers.arxiv_2106_12677

/-! ### 5. Homoscedasticity, Second-Moment Equivalence, and Binary Conditioning Identity -/
section HomoscedasticityAndBinaryYend
variable {K p : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (esys : EndOfStudySNMMProcess K Ω Cov)

/-- Homoscedasticity: `Var[H | \overline{L}_m, \overline{A}_{m-1}=0, A_m]` does not depend on
`A_m` (`m ≤ K`). -/
def IsHomoscedasticYend (P : Measure Ω) (H : Ω → ℝ) : Prop :=
  ∀ m ≤ K, ∃ V : Ω → ℝ, StronglyMeasurable[esys.sigmaL m] V ∧
    Var[H; P.restrict (esys.overlineAZero m) | esys.sigmaL m ⊔
      MeasurableSpace.comap (esys.A m) inferInstance] =ᵐ[P.restrict (esys.overlineAZero m)] V
@[simp] lemma isHomoscedasticYend_iff {P : Measure Ω} {H : Ω → ℝ} :
    IsHomoscedasticYend esys P H ↔ ∀ m ≤ K, ∃ V : Ω → ℝ, StronglyMeasurable[esys.sigmaL m] V ∧
      Var[H; P.restrict (esys.overlineAZero m) | esys.sigmaL m ⊔
        MeasurableSpace.comap (esys.A m) inferInstance] =ᵐ[P.restrict (esys.overlineAZero m)] V :=
  Iff.rfl
/-- Conditional variance `Var[H | \overline{L}_m, \overline{A}_{m-1} = \overline{0}]`. -/
def varCondExpYend (P : Measure Ω) (H : Ω → ℝ) (m : ℕ) : Ω → ℝ :=
  Var[H; P.restrict (esys.overlineAZero m) | esys.sigmaL m]
lemma varCondExpYend_def (P : Measure Ω) (H : Ω → ℝ) (m : ℕ) :
    varCondExpYend esys P H m = Var[H; P.restrict (esys.overlineAZero m) | esys.sigmaL m] := rfl
lemma measurable_varCondExpYend (P : Measure Ω) (H : Ω → ℝ) (m : ℕ) :
    Measurable[MeasurableSpace.comap (esys.histL m) inferInstance] (varCondExpYend esys P H m) :=
  stronglyMeasurable_condVar.measurable
/-- Doob–Dynkin measurable factor of `varCondExpYend` on covariate histories `\overline{l}_m`. -/
def varCondExpYendFn (P : Measure Ω) (H : Ω → ℝ) (m : ℕ) : (Fin (m + 1) → Cov) → ℝ :=
  ddOfComap (measurable_varCondExpYend esys P H m)
lemma measurable_varCondExpYendFn (P : Measure Ω) (H : Ω → ℝ) (m : ℕ) :
    Measurable (varCondExpYendFn esys P H m) := measurable_ddOfComap _
lemma varCondExpYend_eq_comp (P : Measure Ω) (H : Ω → ℝ) (m : ℕ) :
    varCondExpYend esys P H m = varCondExpYendFn esys P H m ∘ esys.histL m := ddOfComap_comp _

/-- Equivalence between `IsHomoscedasticYend` and conditional variance equality whenever `A_m`
drops from the conditional mean. -/
theorem isHomoscedasticYend_iff_condVar_eq_of {P : Measure Ω} [IsFiniteMeasure P] {H : Ω → ℝ}
    (hH_lp : MemLp H 2 P) (hCE_eq : ∀ m ≤ K, (P.restrict (esys.overlineAZero m))[H | esys.sigmaL m
        ⊔ MeasurableSpace.comap (esys.A m) inferInstance] =ᵐ[P.restrict (esys.overlineAZero m)]
      (P.restrict (esys.overlineAZero m))[H | esys.sigmaL m]) :
    IsHomoscedasticYend esys P H ↔ ∀ m ≤ K, Var[H; P.restrict (esys.overlineAZero m) |
        esys.sigmaL m ⊔ MeasurableSpace.comap (esys.A m) inferInstance]
      =ᵐ[P.restrict (esys.overlineAZero m)] varCondExpYend esys P H m := by
  refine ⟨fun hHH m hm ↦ ?_, fun hEq m hm ↦ ⟨_, stronglyMeasurable_condVar, hEq m hm⟩⟩
  let μ := P.restrict (esys.overlineAZero m); obtain ⟨V, hVm, hVeq⟩ := hHH m hm
  have hVs := condExp_of_stronglyMeasurable (esys.sigmaL_le m) hVm
    ((integrable_condVar : Integrable _ μ).congr hVeq)
  have hv0 : Var[μ[H | esys.sigmaL m ⊔ MeasurableSpace.comap (esys.A m) inferInstance];
      μ | esys.sigmaL m] =ᵐ[μ] 0 := (condVar_congr_ae (m := esys.sigmaL m) (hCE_eq m hm)).trans <|
    EventuallyEq.of_eq (condVar_of_stronglyMeasurable_eq_zero (hm := esys.sigmaL_le m)
      stronglyMeasurable_condExp integrable_condExp)
  filter_upwards [hVeq, condExp_congr_ae (m := esys.sigmaL m) hVeq,
    condExp_condVar_add_condVar_condExp (le_sup_left : esys.sigmaL m ≤ esys.sigmaL m ⊔
      MeasurableSpace.comap (esys.A m) inferInstance) (sup_le (esys.sigmaL_le m)
      (esys.measurable_A m).comap_le) (hH_lp.restrict _), hv0] with ω h1 h2 ht h0
  simp only [Pi.add_apply, Pi.zero_apply] at ht h0
  change _ = Var[H; μ | esys.sigmaL m] ω; rw [h1, ← hVs, ← h2]; linarith

/-- Specialization of `isHomoscedasticYend_iff_condVar_eq_of` to `mimickingHYendParam`. -/
theorem isHomoscedasticYend_iff_condVar_eq [StandardBorelSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
    {ψStar : EuclideanSpace ℝ (Fin p)} (hcons : IsConsistentYend esys)
    (hnuc : IsNoUnmeasuredConfoundingYend esys P) (hmod : IsCorrectSNMMModelYend esys P γ ψStar)
    (hγ_meas : ∀ m ≤ K, Measurable (γ ψStar m)) (hY0_int : Integrable esys.Y0 P)
    (hYm_int : ∀ m ≤ K, Integrable (esys.Ym m) P)
    (hH_lp : MemLp (mimickingHYendParam esys γ ψStar) 2 P) :
    IsHomoscedasticYend esys P (mimickingHYendParam esys γ ψStar) ↔ ∀ m ≤ K,
      Var[mimickingHYendParam esys γ ψStar; P.restrict (esys.overlineAZero m) |
        esys.sigmaL m ⊔ MeasurableSpace.comap (esys.A m) inferInstance]
        =ᵐ[P.restrict (esys.overlineAZero m)]
        varCondExpYend esys P (mimickingHYendParam esys γ ψStar) m :=
  isHomoscedasticYend_iff_condVar_eq_of esys hH_lp fun _ hm ↦
    condExpOn_sigmaLA_mimickingHYend_ae_eq_outcomeCondExpYend esys hcons hnuc hmod hγ_meas hm
      hY0_int (fun j _ hjK ↦ hYm_int j hjK) (hH_lp.integrable one_le_two)

/-- Equivalence between homoscedasticity and conditional second-moment independence from `A_m`. -/
theorem isHomoscedasticYend_iff_condExp_sq_eq [StandardBorelSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
    {ψStar : EuclideanSpace ℝ (Fin p)} (hcons : IsConsistentYend esys)
    (hnuc : IsNoUnmeasuredConfoundingYend esys P) (hmod : IsCorrectSNMMModelYend esys P γ ψStar)
    (hγ_meas : ∀ m ≤ K, Measurable (γ ψStar m)) (hY0_int : Integrable esys.Y0 P)
    (hYm_int : ∀ m ≤ K, Integrable (esys.Ym m) P)
    (hH_lp : MemLp (mimickingHYendParam esys γ ψStar) 2 P) :
    IsHomoscedasticYend esys P (mimickingHYendParam esys γ ψStar) ↔ ∀ m ≤ K,
      (P.restrict (esys.overlineAZero m))[fun ω ↦ mimickingHYendParam esys γ ψStar ω ^ 2 |
          esys.sigmaL m ⊔ MeasurableSpace.comap (esys.A m) inferInstance]
        =ᵐ[P.restrict (esys.overlineAZero m)] (P.restrict (esys.overlineAZero m))[
          fun ω ↦ mimickingHYendParam esys γ ψStar ω ^ 2 | esys.sigmaL m] := by
  let H := mimickingHYendParam esys γ ψStar
  rw [isHomoscedasticYend_iff_condVar_eq esys hcons hnuc hmod hγ_meas hY0_int hYm_int hH_lp]
  refine forall₂_congr fun m hm ↦ ?_; let μ := P.restrict (esys.overlineAZero m)
  have hH_μ : MemLp H 2 μ := hH_lp.restrict _
  have hCE : μ[H | esys.sigmaL m ⊔ MeasurableSpace.comap (esys.A m) inferInstance] =ᵐ[μ]
      μ[H | esys.sigmaL m] :=
    condExpOn_sigmaLA_mimickingHYend_ae_eq_outcomeCondExpYend esys hcons hnuc hmod hγ_meas hm
      hY0_int (fun j _ hjK ↦ hYm_int j hjK) (hH_lp.integrable one_le_two)
  have hV₂ := (EventuallyEq.of_eq (condCov_self (esys.sigmaL m ⊔
      MeasurableSpace.comap (esys.A m) inferInstance) H μ).symm).trans
    (condCov_ae_eq_condExp_mul_sub_mul_condExp
      (sup_le (esys.sigmaL_le m) (esys.measurable_A m).comap_le) hH_μ hH_μ)
  have hV₁ := (EventuallyEq.of_eq (condCov_self (esys.sigmaL m) H μ).symm).trans
    (condCov_ae_eq_condExp_mul_sub_mul_condExp (esys.sigmaL_le m) hH_μ hH_μ)
  rw [show (fun ω ↦ H ω ^ 2) = H * H from funext fun _ ↦ sq _]
  refine ⟨fun hV ↦ ?_, fun hsq ↦ ?_⟩
  · filter_upwards [hV, hV₂, hV₁, hCE] with ω hVω h2 h1 hce
    simp only [varCondExpYend, Pi.sub_apply, Pi.mul_apply] at hVω h2 h1
    change _ = Var[H; μ | esys.sigmaL m] ω at hVω; rw [hVω, h1, hce] at h2; linarith
  · filter_upwards [hV₂, hV₁, hsq, hCE] with ω h2 h1 hs hce
    simp only [varCondExpYend, Pi.sub_apply, Pi.mul_apply] at h2 h1 ⊢
    change _ = Var[H; μ | esys.sigmaL m] ω; rw [h2, h1, hs, hce]

/-- Under homoscedasticity, the conditional second moment of `mimickingHYendParam` given
`sigmaH m` agrees almost everywhere on `overlineAZero m` with that given `sigmaG m`. -/
lemma condExp_sq_sigmaH_ae_eq_sigmaG [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
    {ψStar : EuclideanSpace ℝ (Fin p)} (hcons : IsConsistentYend esys)
    (hnuc : IsNoUnmeasuredConfoundingYend esys P) (hmod : IsCorrectSNMMModelYend esys P γ ψStar)
    (hHH : IsHomoscedasticYend esys P (mimickingHYendParam esys γ ψStar))
    (hγ_meas : ∀ m ≤ K, Measurable (γ ψStar m)) (hY0_int : Integrable esys.Y0 P)
    (hYm_int : ∀ m ≤ K, Integrable (esys.Ym m) P)
    (hH_lp : MemLp (mimickingHYendParam esys γ ψStar) 2 P) {m : ℕ} (hm : m ≤ K) :
    (esys.overlineAZero m).indicator
        (P[fun ω ↦ mimickingHYendParam esys γ ψStar ω ^ 2 | esys.sigmaH m]) =ᵐ[P]
      (esys.overlineAZero m).indicator
        (P[fun ω ↦ mimickingHYendParam esys γ ψStar ω ^ 2 | esys.sigmaG m]) := by
  have hsq := (isHomoscedasticYend_iff_condExp_sq_eq esys hcons hnuc hmod hγ_meas hY0_int
    hYm_int hH_lp).mp hHH m hm
  rw [ae_eq_restrict_iff_indicator_ae_eq (esys.mAZ m)] at hsq
  exact (condExpOn_overlineAZero_sigmaLA_indicator_ae_eq_Yend esys m
    hH_lp.integrable_sq).symm.trans (hsq.trans
      (condExpOn_overlineAZero_sigmaL_indicator_ae_eq_Yend esys m hH_lp.integrable_sq))

/-! #### Binary Conditioning Identity -/
private lemma overlineAZero_split_A {m : ℕ} (hm : m ≤ K) {ω : Ω} (hω : ω ∈ esys.overlineAZero m) :
    (esys.A m ω = false ∧ ω ∈ esys.overlineAZero (m + 1) ∧ ω ∉ esys.initTimeEq m) ∨
      (esys.A m ω = true ∧ ω ∈ esys.initTimeEq m ∧ ω ∉ esys.overlineAZero (m + 1)) := by
  cases hA : esys.A m ω
  · refine Or.inl ⟨rfl, esys.overlineAZero_succ_eq m ▸ ⟨hω, hA⟩, fun h ↦ absurd hA ?_⟩
    rw [((esys.initTime_eq_iff_overlineAZero_and_A hm).mp (esys.mem_initTimeEq.mp h)).2]; decide
  · refine Or.inr ⟨rfl, (esys.initTime_eq_iff_overlineAZero_and_A hm).mpr ⟨hω, hA⟩, fun h ↦ ?_⟩
    rw [esys.overlineAZero_succ_eq] at h; exact absurd (h.2 ▸ hA) (by decide)

private lemma condExpOn_sub_event_mul {P : Measure Ω} [IsFiniteMeasure P] {m : ℕ} {E B : Set Ω}
    (hB_sub : B ⊆ E) (hmB : MeasurableSet B) {Z : Ω → ℝ} (hZ_int : Integrable Z P) :
    (P.restrict E)[B.indicator Z | esys.sigmaL m] =ᵐ[P.restrict E] fun ω ↦
      condExpOn E (esys.sigmaL m) P (B.indicator fun _ ↦ (1 : ℝ)) ω *
        condExpOn B (esys.sigmaL m) P Z ω := by
  let μ := P.restrict E; let EB := condExpOn B (esys.sigmaL m) P Z
  have hEB_m := stronglyMeasurable_condExpOn B (esys.sigmaL m) P Z
  have hBE : Integrable (fun ω ↦ EB ω * B.indicator (fun _ ↦ (1 : ℝ)) ω) μ := by
    rw [show (fun ω ↦ EB ω * B.indicator (fun _ ↦ (1 : ℝ)) ω) = B.indicator EB from funext fun ω ↦
        by by_cases hω : ω ∈ B <;> simp [hω], integrable_indicator_iff hmB, IntegrableOn,
      Measure.restrict_restrict hmB, Set.inter_eq_self_of_subset_left hB_sub]
    exact integrable_condExp
  have hce : μ[fun ω ↦ EB ω * B.indicator (fun _ ↦ (1 : ℝ)) ω | esys.sigmaL m] =ᵐ[μ]
      fun ω ↦ condExpOn E (esys.sigmaL m) P (B.indicator fun _ ↦ (1 : ℝ)) ω * EB ω :=
    (condExp_mul_of_stronglyMeasurable_left hEB_m hBE ((integrable_const 1).indicator hmB)).trans
      (Eventually.of_forall fun ω ↦ by
        simp only [Pi.mul_apply]; rw [← condExpOn_def (E := E), mul_comm])
  refine (ae_eq_condExp_of_forall_setIntegral_eq (esys.sigmaL_le m)
    (hZ_int.integrableOn.indicator hmB) (fun _ _ _ ↦
      ((integrable_condExp : Integrable _ μ).congr hce).integrableOn) (fun s hs _ ↦ ?_)
    ((stronglyMeasurable_condExpOn E (esys.sigmaL m) P _).mul hEB_m).aestronglyMeasurable).symm
  have hsΩ := esys.sigmaL_le m _ hs
  have hsBE : (s ∩ B) ∩ E = s ∩ B := Set.inter_eq_left.mpr (Set.inter_subset_right.trans hB_sub)
  rw [setIntegral_congr_ae hsΩ ((ae_restrict_iff' hsΩ).mp (ae_restrict_of_ae hce.symm)),
    setIntegral_condExp (esys.sigmaL_le m) hBE hs, ← integral_indicator hsΩ,
    show s.indicator (fun ω ↦ EB ω * B.indicator (fun _ ↦ (1 : ℝ)) ω) = (s ∩ B).indicator EB from
      by ext ω; by_cases h1 : ω ∈ s <;> by_cases h2 : ω ∈ B <;> simp [h1, h2],
    integral_indicator (hsΩ.inter hmB), Measure.restrict_restrict (hsΩ.inter hmB), hsBE,
    ← Measure.restrict_restrict hsΩ]
  dsimp only [EB]
  rw [condExpOn_def, setIntegral_condExp (esys.sigmaL_le m) hZ_int.integrableOn hs,
    Measure.restrict_restrict hsΩ, hsBE.symm, ← Measure.restrict_restrict (hsΩ.inter hmB),
    ← integral_indicator (hsΩ.inter hmB),
    show (s ∩ B).indicator Z = s.indicator (B.indicator Z) by
      ext ω; by_cases h1 : ω ∈ s <;> by_cases h2 : ω ∈ B <;> simp [h1, h2],
    integral_indicator hsΩ]

/-- Event-restricted conditional probabilities of initiating treatment at `m` and remaining
untreated through `m` given `\overline{L}_m` on `\overline{A}_{m-1} = \overline{0}`. -/
lemma condExpOn_overlineAZero_one_events {P : Measure Ω} [IsFiniteMeasure P] {m : ℕ}
    (hm : m ≤ K) :
    let μ := P.restrict (esys.overlineAZero m); let p_m := endPropensityCondExp esys P m
    condExpOn (esys.overlineAZero m) (esys.sigmaL m) P
        ((esys.initTimeEq m).indicator fun _ ↦ (1 : ℝ)) =ᵐ[μ] p_m ∧
      condExpOn (esys.overlineAZero m) (esys.sigmaL m) P
        ((esys.overlineAZero (m + 1)).indicator fun _ ↦ (1 : ℝ)) =ᵐ[μ] fun ω ↦ 1 - p_m ω := by
  intro μ p_m
  refine ⟨?_, ?_⟩
  · dsimp only [p_m]; rw [condExpOn_def, endPropensityCondExp_def, condExpOn_def]
    exact condExp_congr_ae (ae_restrict_of_forall_mem (esys.mAZ m) fun ω hω ↦ by
      rcases overlineAZero_split_A esys hm hω with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> simp [*])
  · have hA_int : Integrable (fun ω ↦ boolInd (esys.A m ω)) μ :=
      (Integrable.of_bound (measurable_boolInd (esys.measurable_A m)).aestronglyMeasurable 1
        (Eventually.of_forall fun ω ↦ by cases esys.A m ω <;> simp [boolInd_def])).integrableOn
    rw [condExpOn_def]
    filter_upwards [condExp_congr_ae (m := esys.sigmaL m)
        (ae_restrict_of_forall_mem (esys.mAZ m) fun ω hω ↦
          show (esys.overlineAZero (m + 1)).indicator (fun _ ↦ (1 : ℝ)) ω =
            ((fun _ : Ω ↦ (1 : ℝ)) - fun ω ↦ boolInd (esys.A m ω)) ω by
              rcases overlineAZero_split_A esys hm hω with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> simp [*]),
      condExp_sub (integrable_const (1 : ℝ)) hA_int (esys.sigmaL m)] with ω h1 h2
    simp only [Pi.sub_apply] at h2; rw [h1, h2, condExp_const (esys.sigmaL_le m)]; rfl

private lemma condExpOn_overlineAZero_A_sub_events {P : Measure Ω} [IsFiniteMeasure P] {m : ℕ}
    (hm : m ≤ K) {Z : Ω → ℝ} (hZ_int : Integrable Z P) :
    let μ := P.restrict (esys.overlineAZero m); let p_m := endPropensityCondExp esys P m
    μ[(esys.initTimeEq m).indicator Z | esys.sigmaL m] =ᵐ[μ]
        (fun ω ↦ p_m ω * condExpOn (esys.initTimeEq m) (esys.sigmaL m) P Z ω) ∧
      μ[(esys.overlineAZero (m + 1)).indicator Z | esys.sigmaL m] =ᵐ[μ]
        (fun ω ↦ (1 - p_m ω) * condExpOn (esys.overlineAZero (m + 1)) (esys.sigmaL m) P Z ω) := by
  intro μ p_m; obtain ⟨hp1, hp0⟩ := condExpOn_overlineAZero_one_events esys (P := P) hm
  refine ⟨(condExpOn_sub_event_mul esys
      (fun _ hω ↦ ((esys.initTime_eq_iff_overlineAZero_and_A hm).mp
        (esys.mem_initTimeEq.mp hω)).1)
      (esys.sigmaABefore_le (m + 1) _ (esys.measurableSet_initTimeEq_sigmaABefore_succ hm))
      hZ_int).trans (hp1.mono fun ω h ↦ by dsimp only; rw [h]),
    (condExpOn_sub_event_mul esys (B := esys.overlineAZero (m + 1))
      (esys.overlineAZero_antitone (Nat.le_succ m)) (esys.mAZ (m + 1)) hZ_int).trans
      (hp0.mono fun ω h ↦ by dsimp only; rw [h])⟩

/-- Binary conditioning identity on `\overline{A}_{m-1} = \overline{0}`. -/
theorem condExp_sigmaH_sub_sigmaG_ae_eq_on_overlineAZero {P : Measure Ω} [IsFiniteMeasure P]
    {m : ℕ} (hm : m ≤ K) {Z : Ω → ℝ} (hZ_int : Integrable Z P) :
    (fun ω ↦ P[Z | esys.sigmaH m] ω - condExpOn (esys.overlineAZero m) (esys.sigmaL m) P Z ω)
      =ᵐ[P.restrict (esys.overlineAZero m)]
      fun ω ↦ (boolInd (esys.A m ω) - endPropensityCondExp esys P m ω) *
        (condExpOn (esys.initTimeEq m) (esys.sigmaL m) P Z ω -
          condExpOn (esys.overlineAZero (m + 1)) (esys.sigmaL m) P Z ω) := by
  have hTm_s :=
    esys.sigmaABefore_le (m + 1) _ (esys.measurableSet_initTimeEq_sigmaABefore_succ hm)
  obtain ⟨h1_ce, h0_ce⟩ := condExpOn_overlineAZero_A_sub_events esys hm hZ_int
  have hbin : condExpOn (esys.overlineAZero m) (esys.sigmaL m) P Z =ᵐ[P.restrict
      (esys.overlineAZero m)] fun ω ↦ endPropensityCondExp esys P m ω * condExpOn
        (esys.initTimeEq m) (esys.sigmaL m) P Z ω + (1 - endPropensityCondExp esys P m ω) *
        condExpOn (esys.overlineAZero (m + 1)) (esys.sigmaL m) P Z ω := by
    rw [condExpOn_def]; filter_upwards [condExp_congr_ae (m := esys.sigmaL m)
        (ae_restrict_of_forall_mem (esys.mAZ m) fun ω hω ↦ show Z ω =
          ((esys.initTimeEq m).indicator Z + (esys.overlineAZero (m + 1)).indicator Z) ω by
            rcases overlineAZero_split_A esys hm hω with ⟨_, _, _⟩ | ⟨_, _, _⟩ <;> simp [*]),
      condExp_add (hZ_int.integrableOn.indicator hTm_s)
        (hZ_int.integrableOn.indicator (esys.mAZ (m + 1))) (esys.sigmaL m), h1_ce, h0_ce]
      with ω ha hb h1 h0; simp only [Pi.add_apply] at hb; rw [ha, hb, h1, h0]
  have hA1 := indicator_condExpOn_ae_eq (esys.sigmaL m) (esys.sigmaABefore (m + 1))
    (esys.sigmaL_le m) (esys.sigmaABefore_le (m + 1))
    (esys.measurableSet_initTimeEq_sigmaABefore_succ hm)
    (esys.sigmaABefore_succ_atom_initTimeEq hm) hZ_int
  have hA0 := indicator_condExpOn_ae_eq (esys.sigmaL m) (esys.sigmaABefore (m + 1))
    (esys.sigmaL_le m) (esys.sigmaABefore_le (m + 1))
    (esys.measurableSet_overlineAZero_sigmaABefore (m + 1))
    (esys.sigmaABefore_atom_overlineAZero (m + 1)) hZ_int
  have hH_eq : esys.sigmaH m = esys.sigmaL m ⊔ esys.sigmaABefore (m + 1) := rfl
  filter_upwards [ae_restrict_of_ae hA1, ae_restrict_of_ae hA0, hbin,
    ae_restrict_mem (esys.mAZ m)] with ω h1 h0 hb hmem
  rw [hb, hH_eq]; rcases overlineAZero_split_A esys hm hmem with ⟨hA, hm1, _⟩ | ⟨hA, hTm, _⟩
  · simp only [Set.indicator_of_mem hm1] at h0; rw [hA, boolInd_false, ← h0]; ring
  · simp only [Set.indicator_of_mem hTm] at h1; rw [hA, boolInd_true, ← h1]; ring

/-- Combining binary conditioning with propensity orthogonality on `\overline{A}_{m-1}=0`. -/
theorem integral_overlineAZero_mul_A_sub_prop_mul_sub_condExp_eq {P : Measure Ω}
    [IsFiniteMeasure P] {m : ℕ} (hm : m ≤ K) {pMod_m : (Fin (m + 1) → Cov) → ℝ}
    (hpMod_m : (fun ω ↦ pMod_m (esys.histL m ω)) =ᵐ[P.restrict (esys.overlineAZero m)]
      endPropensityCondExp esys P m) {c Z : Ω → ℝ} (hcm : StronglyMeasurable[esys.sigmaL m] c)
    (hc_bdd : ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)), |c ω| ≤ C)
    (hZ_int : Integrable Z P) :
    ∫ ω in esys.overlineAZero m, c ω * (boolInd (esys.A m ω) - pMod_m (esys.histL m ω)) *
        (Z ω - condExpOn (esys.overlineAZero m) (esys.sigmaL m) P Z ω) ∂P =
      ∫ ω in esys.overlineAZero m, c ω * endPropensityCondExp esys P m ω *
        (1 - endPropensityCondExp esys P m ω) *
        (condExpOn (esys.initTimeEq m) (esys.sigmaL m) P Z ω -
          condExpOn (esys.overlineAZero (m + 1)) (esys.sigmaL m) P Z ω) ∂P := by
  obtain ⟨Cc, hCc⟩ := hc_bdd; let μ := P.restrict (esys.overlineAZero m)
  let p_m := endPropensityCondExp esys P m; let p_c : Ω → ℝ := fun ω ↦ clampUnitYend (p_m ω)
  let E_all := μ[Z | esys.sigmaL m]
  have hTm_s :=
    esys.sigmaABefore_le (m + 1) _ (esys.measurableSet_initTimeEq_sigmaABefore_succ hm)
  have hp_c_m : StronglyMeasurable[esys.sigmaL m] p_c :=
    (measurable_clampUnit_endPropensity esys P m).stronglyMeasurable
  have hc_mΩ : AEStronglyMeasurable c μ := (hcm.mono (esys.sigmaL_le m)).aestronglyMeasurable
  have hE0 : ∫ ω, c ω * (boolInd (esys.A m ω) - pMod_m (esys.histL m ω)) * E_all ω ∂μ = 0 := by
    let W_E := (esys.overlineAZero m).indicator (fun ω ↦ c ω * E_all ω)
    rw [integral_congr_ae (ae_restrict_of_forall_mem (esys.mAZ m) fun ω hω ↦
      show c ω * (boolInd (esys.A m ω) - pMod_m (esys.histL m ω)) * E_all ω =
        W_E ω * (boolInd (esys.A m ω) - pMod_m (esys.histL m ω)) by
          simp only [W_E, Set.indicator_of_mem hω]; ring)]
    exact integral_overlineAZero_mul_A_sub_prop_eq_zero_Yend esys hm hpMod_m
      ((((hcm.mul stronglyMeasurable_condExp).mono le_sup_left).indicator
        (esys.measurableSet_overlineAZero_sigmaG m)).aestronglyMeasurable)
      ((integrable_indicator_iff (esys.mAZ m)).mpr
        ((integrable_condExp : Integrable E_all μ).bdd_mul hc_mΩ hCc))
  have h_mul_int : ∀ {F : Ω → ℝ}, Integrable F μ →
      Integrable (fun ω ↦ c ω * (boolInd (esys.A m ω) - pMod_m (esys.histL m ω)) * F ω) μ :=
    fun {F} hF ↦ (hF.bdd_mul (hc_mΩ.mul ((measurable_boolInd (esys.measurable_A m)).sub
        (hp_c_m.mono (esys.sigmaL_le m)).measurable).aestronglyMeasurable)
      (hCc.mono fun ω hcω ↦ by
        rw [Real.norm_eq_abs, Pi.mul_apply, Pi.sub_apply, abs_mul]
        exact (mul_le_mul hcω (abs_boolInd_sub_clampUnitYend_le_one (esys.A m ω) _) (abs_nonneg _)
          ((abs_nonneg _).trans hcω)).trans_eq (mul_one Cc))).congr
      ((clampUnit_endPropensity_ae_eq esys hm hpMod_m).mono fun ω hω ↦ by
        simp only [Pi.mul_apply, Pi.sub_apply, p_c] at hω ⊢; rw [hω])
  change ∫ ω, c ω * (boolInd (esys.A m ω) - pMod_m (esys.histL m ω)) * (Z ω - E_all ω) ∂μ = _
  rw [show (fun ω ↦ c ω * (boolInd (esys.A m ω) - pMod_m (esys.histL m ω)) * (Z ω - E_all ω)) =
      fun ω ↦ c ω * (boolInd (esys.A m ω) - pMod_m (esys.histL m ω)) * Z ω -
        c ω * (boolInd (esys.A m ω) - pMod_m (esys.histL m ω)) * E_all ω from funext fun _ ↦
      by ring, integral_sub (h_mul_int hZ_int.integrableOn) (h_mul_int integrable_condExp),
    hE0, sub_zero]
  have h_pull : ∀ {S : Set Ω} {g : Ω → ℝ}, MeasurableSet S → StronglyMeasurable[esys.sigmaL m] g →
      (∀ ω, |g ω| ≤ 1) → Integrable (fun ω ↦ c ω * g ω * S.indicator Z ω) μ ∧
        μ[fun ω ↦ c ω * g ω * S.indicator Z ω | esys.sigmaL m] =ᵐ[μ]
          fun ω ↦ c ω * g ω * μ[S.indicator Z | esys.sigmaL m] ω :=
    fun {S g} hS hgm hg1 ↦ by
      have hint := (hZ_int.integrableOn.indicator hS).bdd_mul
        (((hcm.mul hgm).mono (esys.sigmaL_le m)).aestronglyMeasurable)
        (hCc.mono fun ω hcω ↦ by
          rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
          exact (mul_le_mul hcω (hg1 ω) (abs_nonneg _) ((abs_nonneg _).trans hcω)).trans_eq
            (mul_one Cc))
      exact ⟨hint, (condExp_mul_of_stronglyMeasurable_left (hcm.mul hgm) hint
        (hZ_int.integrableOn.indicator hS)).trans (Eventually.of_forall fun _ ↦ rfl)⟩
  obtain ⟨hF1, hP1⟩ := h_pull hTm_s (g := fun ω ↦ 1 - p_c ω) (stronglyMeasurable_const.sub hp_c_m)
    fun ω ↦ abs_le.mpr ⟨by linarith [(clampUnitYend_mem_Icc (p_m ω)).2],
      by linarith [(clampUnitYend_mem_Icc (p_m ω)).1]⟩
  obtain ⟨hF0, hP0⟩ := h_pull (esys.mAZ (m + 1)) hp_c_m fun ω ↦ abs_le.mpr
    ⟨by linarith [(clampUnitYend_mem_Icc (p_m ω)).1], (clampUnitYend_mem_Icc (p_m ω)).2⟩
  have hsplit : (fun ω ↦ c ω * (boolInd (esys.A m ω) - pMod_m (esys.histL m ω)) * Z ω) =ᵐ[μ]
      fun ω ↦ c ω * (1 - p_c ω) * (esys.initTimeEq m).indicator Z ω -
        c ω * p_c ω * (esys.overlineAZero (m + 1)).indicator Z ω := by
    filter_upwards [clampUnit_endPropensity_ae_eq esys hm hpMod_m,
      ae_restrict_mem (esys.mAZ m)] with ω hω hm'
    rcases overlineAZero_split_A esys hm hm' with ⟨hA, hm1, hnot⟩ | ⟨hA, hTm, hnot⟩
    · simp only [hω, hA, boolInd_false, Set.indicator_of_notMem hnot, Set.indicator_of_mem hm1]
      ring
    · simp only [hω, hA, boolInd_true, Set.indicator_of_notMem hnot, Set.indicator_of_mem hTm]
      ring
  obtain ⟨hce1, hce0⟩ := condExpOn_overlineAZero_A_sub_events esys hm hZ_int
  rw [integral_congr_ae hsplit, integral_sub hF1 hF0,
    ← integral_condExp (μ := μ) (esys.sigmaL_le m)
      (f := fun ω ↦ c ω * (1 - p_c ω) * (esys.initTimeEq m).indicator Z ω),
    ← integral_condExp (μ := μ) (esys.sigmaL_le m)
      (f := fun ω ↦ c ω * p_c ω * (esys.overlineAZero (m + 1)).indicator Z ω),
    ← integral_sub integrable_condExp integrable_condExp]
  refine integral_congr_ae ?_
  filter_upwards [hP1, hP0, hce1, hce0, endPropensityCondExp_mem_Icc_ae esys hm] with
    ω hp1 hp0 h1 h0 hp
  have hpω : p_c ω = p_m ω := by
    change clampUnitYend (p_m ω) = p_m ω
    rw [clampUnitYend_def, min_eq_right hp.2, max_eq_right hp.1]
  rw [hp1, hp0, h1, h0, hpω]; ring
end HomoscedasticityAndBinaryYend

/-! ### 6. Optimal Estimating Equations, Derivative, Cross-Covariance, and Sandwich Efficiency -/
section OptimalEstimatingEquationsYend

/-- General linear end-of-study SNMM
`\gamma^m_\psi(\overline{l}_m) = \langle \psi, \phi(m, \overline{l}_m) \rangle`. -/
def linearGammaYend {p : ℕ} {Cov : Type*}
    (ϕ : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p)) (m : ℕ) (hl : Fin (m + 1) → Cov) : ℝ := ⟪ψ, ϕ m hl⟫_ℝ
@[simp] lemma linearGammaYend_apply {p : ℕ} {Cov : Type*}
    (ϕ : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p)) (m : ℕ) (hl : Fin (m + 1) → Cov) :
    linearGammaYend ϕ ψ m hl = ⟪ψ, ϕ m hl⟫_ℝ := rfl
lemma measurable_linearGammaYend {K p : ℕ} {Cov : Type*} [MeasurableSpace Cov]
    {ϕ : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    (hϕ : ∀ m ≤ K, Measurable (ϕ m)) (ψ : EuclideanSpace ℝ (Fin p)) :
    ∀ m ≤ K, Measurable (linearGammaYend ϕ ψ m) :=
  fun m hm ↦ (innerSL ℝ ψ).continuous.measurable.comp (hϕ m hm)

/-- Asymptotic sandwich variance matrix `D⁻¹ S (D⁻¹)ᵀ`. -/
def sandwichVariance {ι : Type*} [Fintype ι] [DecidableEq ι] (D S : Matrix ι ι ℝ) :
    Matrix ι ι ℝ := D⁻¹ * S * D⁻¹.transpose
lemma sandwichVariance_def {ι : Type*} [Fintype ι] [DecidableEq ι] (D S : Matrix ι ι ℝ) :
    sandwichVariance D S = D⁻¹ * S * D⁻¹.transpose := rfl

variable {K p : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (esys : EndOfStudySNMMProcess K Ω Cov)

/-- Realized treatment-effect feature vector `\phi(T, \overline{L}_T) 1_{T < K + 1}`. -/
def realizedLinearFeatureYend
    (ϕ : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    EuclideanSpace ℝ (Fin p) :=
  if esys.initTime ω < K + 1 then ϕ (esys.initTime ω) (esys.histL (esys.initTime ω) ω) else 0
lemma realizedLinearFeatureYend_def
    (ϕ : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    realizedLinearFeatureYend esys ϕ ω = if esys.initTime ω < K + 1 then
      ϕ (esys.initTime ω) (esys.histL (esys.initTime ω) ω) else 0 := rfl
lemma realizedLinearFeatureYend_eq_sum
    (ϕ : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    realizedLinearFeatureYend esys ϕ ω = ∑ m ∈ Finset.range (K + 1),
      if esys.initTime ω = m then ϕ m (esys.histL m ω) else 0 := by
  rw [realizedLinearFeatureYend]; split_ifs with hT
  · rw [Finset.sum_eq_single (esys.initTime ω) (fun _ _ hne ↦ by simp [Ne.symm hne])
      (fun hnot ↦ absurd (Finset.mem_range.mpr hT) hnot),
      ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc]
  · refine (Finset.sum_eq_zero fun m hm ↦ ?_).symm
    by_cases h : esys.initTime ω = m
    · exact absurd (h ▸ Finset.mem_range.mp hm) hT
    · simp [h]
lemma measurable_realizedLinearFeatureYend
    {ϕ : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    (hϕ : ∀ m ≤ K, Measurable (ϕ m)) : Measurable (realizedLinearFeatureYend esys ϕ) := by
  rw [show realizedLinearFeatureYend esys ϕ = _ from
    funext (realizedLinearFeatureYend_eq_sum esys ϕ)]
  exact Finset.measurable_sum _ fun m hm ↦ Measurable.ite
    (esys.measurable_initTime (measurableSet_singleton m))
    ((hϕ m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).comp (esys.measurable_histL m))
    measurable_const
lemma mimickingHYendParam_linear_eq
    (ϕ : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p)) (ω : Ω) :
    mimickingHYendParam esys (linearGammaYend ϕ) ψ ω =
      esys.Y ω - ⟪ψ, realizedLinearFeatureYend esys ϕ ω⟫_ℝ := by
  rw [mimickingHYendParam_def, mimickingHYend_def, realizedLinearFeatureYend_def]
  split_ifs <;> simp [linearGammaYend]

/-- Almost-everywhere norm bound on `realizedLinearFeatureYend` from visit-wise bounds on
`\overline{A}_{m-1} = \overline{0}`. -/
lemma bdd_realizedLinearFeatureYend_of_bdd {P : Measure Ω}
    {ϕ : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    (hϕ_bdd : ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      ‖ϕ m (esys.histL m ω)‖ ≤ C) :
    ∃ C : ℝ, ∀ᵐ ω ∂P, ‖realizedLinearFeatureYend esys ϕ ω‖ ≤ C := by
  classical
  let C : ℕ → ℝ := fun m ↦ if hm : m ≤ K then max (hϕ_bdd m hm).choose 0 else 0
  have h_ae : ∀ m ∈ Finset.range (K + 1), ∀ᵐ ω ∂P,
      ω ∈ esys.overlineAZero m → ‖ϕ m (esys.histL m ω)‖ ≤ C m := fun m hm ↦ by
    have hmK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hm_s := esys.sigmaG_le m _ (esys.measurableSet_overlineAZero_sigmaG m)
    exact ((ae_restrict_iff' hm_s).mp (hϕ_bdd m hmK).choose_spec).mono fun ω hω hmem ↦
      (hω hmem).trans (by simp only [C, hmK, ↓reduceDIte]; exact le_max_left _ _)
  refine ⟨∑ m ∈ Finset.range (K + 1), C m,
    ((Filter.eventually_all_finset (Finset.range (K + 1))).mpr h_ae).mono fun ω hω ↦ ?_⟩
  rw [realizedLinearFeatureYend_def]; split_ifs with hT
  · have hmem : esys.initTime ω ∈ Finset.range (K + 1) := Finset.mem_range.mpr hT
    have hAZ := ((esys.initTime_eq_iff_overlineAZero_and_A (Nat.lt_succ_iff.mp hT)).mp rfl).1
    refine (hω _ hmem hAZ).trans (Finset.single_le_sum (fun m hm ↦ ?_) hmem)
    simp only [C, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm), ↓reduceDIte]
    exact le_max_right _ _
  · rw [norm_zero]; refine Finset.sum_nonneg fun m hm ↦ ?_
    simp only [C, Nat.lt_succ_iff.mp (Finset.mem_range.mp hm), ↓reduceDIte]
    exact le_max_right _ _

/-- Integrability of `realizedLinearFeatureYend` under visit-wise measurability and bounds on
`\overline{A}_{m-1} = \overline{0}`. -/
lemma integrable_realizedLinearFeatureYend_of_bdd {P : Measure Ω} [IsFiniteMeasure P]
    {ϕ : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    (hϕ_meas : ∀ m ≤ K, Measurable (ϕ m)) (hϕ_bdd : ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict
      (esys.overlineAZero m)), ‖ϕ m (esys.histL m ω)‖ ≤ C) :
    Integrable (realizedLinearFeatureYend esys ϕ) P := by
  obtain ⟨C, hC⟩ := bdd_realizedLinearFeatureYend_of_bdd esys hϕ_bdd
  exact (integrable_const C).mono'
    (measurable_realizedLinearFeatureYend esys hϕ_meas).aestronglyMeasurable
    (hC.mono fun ω hω ↦ by simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hω)

/-- Optimal score contrast `\vec{\Delta}_m(\overline{l}_m)` for a general linear model `\phi`. -/
def deltaVecLinearYendFn (P : Measure Ω)
    (ϕ : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (m : ℕ) (hl : Fin (m + 1) → Cov) : EuclideanSpace ℝ (Fin p) :=
  toLp 2 fun i ↦ ϕ m hl i - (Measurable.exists_eq_measurable_comp
    (measurable_condExpOn (esys.overlineAZero (m + 1)) (esys.sigmaL m) P
        (fun ω ↦ realizedLinearFeatureYend esys ϕ ω i) :
      Measurable[MeasurableSpace.comap (esys.histL m) inferInstance]
        (condExpOn (esys.overlineAZero (m + 1)) (esys.sigmaL m) P
          (fun ω ↦ realizedLinearFeatureYend esys ϕ ω i)))).choose hl
lemma measurable_deltaVecLinearYendFn (P : Measure Ω)
    {ϕ : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    (hϕ : ∀ m ≤ K, Measurable (ϕ m)) {m : ℕ} (hm : m ≤ K) :
    Measurable (deltaVecLinearYendFn esys P ϕ m) :=
  (WithLp.measurable_toLp 2 (Fin p → ℝ)).comp (measurable_pi_iff.mpr fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp (hϕ m hm)).sub
      (Measurable.exists_eq_measurable_comp
        (measurable_condExpOn (esys.overlineAZero (m + 1)) (esys.sigmaL m) P
            (fun ω ↦ realizedLinearFeatureYend esys ϕ ω i) :
          Measurable[MeasurableSpace.comap (esys.histL m) inferInstance]
            (condExpOn (esys.overlineAZero (m + 1)) (esys.sigmaL m) P
              (fun ω ↦ realizedLinearFeatureYend esys ϕ ω i)))).choose_spec.1)
lemma deltaVecLinearYendFn_apply (P : Measure Ω)
    (ϕ : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (m : ℕ) (ω : Ω) (i : Fin p) : deltaVecLinearYendFn esys P ϕ m (esys.histL m ω) i =
    ϕ m (esys.histL m ω) i - condExpOn (esys.overlineAZero (m + 1)) (esys.sigmaL m) P
      (fun ω' ↦ realizedLinearFeatureYend esys ϕ ω' i) ω := by
  simp only [deltaVecLinearYendFn, WithLp.ofLp_toLp]
  have hcomp := (Measurable.exists_eq_measurable_comp
    (measurable_condExpOn (esys.overlineAZero (m + 1)) (esys.sigmaL m) P
        (fun ω' ↦ realizedLinearFeatureYend esys ϕ ω' i) :
      Measurable[MeasurableSpace.comap (esys.histL m) inferInstance]
        (condExpOn (esys.overlineAZero (m + 1)) (esys.sigmaL m) P
          (fun ω' ↦ realizedLinearFeatureYend esys ϕ ω' i)))).choose_spec.2
  have hcomp_pt := congrFun hcomp ω
  dsimp only [Function.comp_apply] at hcomp_pt
  rw [← hcomp_pt]

/-- Optimal weight
`\vec{q}_m^{\,\mathrm{opt}}(\overline{l}_m) = \mathrm{Var}[H|\cdot]^{-1} \vec{\Delta}_m`. -/
def qOptLinearYend (P : Measure Ω) (H : Ω → ℝ)
    (ϕ : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (m : ℕ) (hl : Fin (m + 1) → Cov) : EuclideanSpace ℝ (Fin p) :=
  (varCondExpYendFn esys P H m hl)⁻¹ • deltaVecLinearYendFn esys P ϕ m hl
@[simp] lemma qOptLinearYend_apply (P : Measure Ω) (H : Ω → ℝ)
    (ϕ : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (m : ℕ) (hl : Fin (m + 1) → Cov) : qOptLinearYend esys P H ϕ m hl =
    (varCondExpYendFn esys P H m hl)⁻¹ • deltaVecLinearYendFn esys P ϕ m hl := rfl
lemma measurable_qOptLinearYend (P : Measure Ω) (H : Ω → ℝ)
    {ϕ : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    (hϕ : ∀ m ≤ K, Measurable (ϕ m)) {m : ℕ} (hm : m ≤ K) :
    Measurable (qOptLinearYend esys P H ϕ m) :=
  (measurable_varCondExpYendFn esys P H m).inv.smul
    (measurable_deltaVecLinearYendFn esys P hϕ hm)

/-- Explicit 5-parameter contrast `\vec{\Delta}_m` using `Tr`, `T`, `lvl_T`, and `A_K`. -/
def deltaVecYend5Fn (P : Measure Ω) (lvl : Cov → ℝ) (m : ℕ) (hl : Fin (m + 1) → Cov) :
    EuclideanSpace ℝ (Fin 5) :=
  toLp 2 fun i ↦ exARTYend5Features K lvl m hl i -
    (Measurable.exists_eq_measurable_comp
      (measurable_condExpOn (esys.overlineAZero (m + 1)) (esys.sigmaL m) P
          (fun ω ↦ ![(esys.totalTreated ω : ℝ), (esys.initTime ω : ℝ) * esys.totalTreated ω,
            (esys.initTime ω : ℝ) ^ 2 * esys.totalTreated ω,
            lvl (esys.L (esys.initTime ω) ω) * esys.totalTreated ω,
            lvl (esys.L (esys.initTime ω) ω) * boolInd (esys.A K ω)] i) :
        Measurable[MeasurableSpace.comap (esys.histL m) inferInstance]
          (condExpOn (esys.overlineAZero (m + 1)) (esys.sigmaL m) P
            (fun ω ↦ ![(esys.totalTreated ω : ℝ), (esys.initTime ω : ℝ) * esys.totalTreated ω,
              (esys.initTime ω : ℝ) ^ 2 * esys.totalTreated ω,
              lvl (esys.L (esys.initTime ω) ω) * esys.totalTreated ω,
              lvl (esys.L (esys.initTime ω) ω) * boolInd (esys.A K ω)] i)))).choose hl

lemma measurable_deltaVecYend5Fn (P : Measure Ω) {lvl : Cov → ℝ} (hlvl : Measurable lvl)
    (m : ℕ) : Measurable (deltaVecYend5Fn esys P lvl m) :=
  (WithLp.measurable_toLp 2 (Fin 5 → ℝ)).comp (measurable_pi_iff.mpr fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
      (measurable_exARTYend5Features K hlvl m)).sub
      (Measurable.exists_eq_measurable_comp
        (measurable_condExpOn (esys.overlineAZero (m + 1)) (esys.sigmaL m) P
            (fun ω ↦ ![(esys.totalTreated ω : ℝ), (esys.initTime ω : ℝ) * esys.totalTreated ω,
              (esys.initTime ω : ℝ) ^ 2 * esys.totalTreated ω,
              lvl (esys.L (esys.initTime ω) ω) * esys.totalTreated ω,
              lvl (esys.L (esys.initTime ω) ω) * boolInd (esys.A K ω)] i) :
          Measurable[MeasurableSpace.comap (esys.histL m) inferInstance] _)).choose_spec.1)

lemma deltaVecYend5Fn_eq_linear (P : Measure Ω) (lvl : Cov → ℝ) (m : ℕ) (ω : Ω) :
    deltaVecYend5Fn esys P lvl m (esys.histL m ω) =
      deltaVecLinearYendFn esys P (exARTYend5Features K lvl) m (esys.histL m ω) := by
  apply PiLp.ext fun i ↦ ?_
  have h_pt : (fun ω' ↦ realizedLinearFeatureYend esys (exARTYend5Features K lvl) ω' i) =
      fun ω' ↦ ![(esys.totalTreated ω' : ℝ), (esys.initTime ω' : ℝ) * esys.totalTreated ω',
        (esys.initTime ω' : ℝ) ^ 2 * esys.totalTreated ω',
        lvl (esys.L (esys.initTime ω') ω') * esys.totalTreated ω',
        lvl (esys.L (esys.initTime ω') ω') * boolInd (esys.A K ω')] i := by
    ext ω'; rw [realizedLinearFeatureYend_def, esys.totalTreated_eq_sub,
      esys.boolInd_A_K_eq_indicator]; split_ifs with hT
    · have hL : esys.histL (esys.initTime ω') ω' ⟨esys.initTime ω', Nat.lt_succ_self _⟩ =
          esys.L (esys.initTime ω') ω' := rfl
      fin_cases i <;> simp [exARTYend5Features_def, hT, hL]
    · fin_cases i <;> simp
  have h5 := (Measurable.exists_eq_measurable_comp
    (measurable_condExpOn (esys.overlineAZero (m + 1)) (esys.sigmaL m) P
        (fun ω' ↦ ![(esys.totalTreated ω' : ℝ), (esys.initTime ω' : ℝ) * esys.totalTreated ω',
          (esys.initTime ω' : ℝ) ^ 2 * esys.totalTreated ω',
          lvl (esys.L (esys.initTime ω') ω') * esys.totalTreated ω',
          lvl (esys.L (esys.initTime ω') ω') * boolInd (esys.A K ω')] i) :
      Measurable[MeasurableSpace.comap (esys.histL m) inferInstance] _)).choose_spec.2
  have h5_pt := congrFun h5 ω
  dsimp only [Function.comp_apply] at h5_pt
  rw [deltaVecLinearYendFn_apply, deltaVecYend5Fn, WithLp.ofLp_toLp, ← h5_pt]
  simp only [h_pt]

/-- Optimal weight `\vec{q}_m^{\,\mathrm{opt}}` for the 5-parameter end-of-study ART model. -/
def qOptYend5 (P : Measure Ω) (H : Ω → ℝ) (lvl : Cov → ℝ) (m : ℕ) (hl : Fin (m + 1) → Cov) :
    EuclideanSpace ℝ (Fin 5) :=
  (varCondExpYendFn esys P H m hl)⁻¹ • deltaVecYend5Fn esys P lvl m hl
lemma qOptYend5_apply (P : Measure Ω) (H : Ω → ℝ) (lvl : Cov → ℝ) (m : ℕ)
    (hl : Fin (m + 1) → Cov) : qOptYend5 esys P H lvl m hl =
    (varCondExpYendFn esys P H m hl)⁻¹ • deltaVecYend5Fn esys P lvl m hl := rfl
lemma measurable_qOptYend5 (P : Measure Ω) (H : Ω → ℝ) {lvl : Cov → ℝ} (hlvl : Measurable lvl)
    (m : ℕ) : Measurable (qOptYend5 esys P H lvl m) :=
  (measurable_varCondExpYendFn esys P H m).inv.smul (measurable_deltaVecYend5Fn esys P hlvl m)
lemma qOptYend5_eq_linear (P : Measure Ω) (H : Ω → ℝ) (lvl : Cov → ℝ) (m : ℕ) (ω : Ω) :
    qOptYend5 esys P H lvl m (esys.histL m ω) =
      qOptLinearYend esys P H (exARTYend5Features K lvl) m (esys.histL m ω) := by
  rw [qOptYend5_apply, qOptLinearYend_apply, deltaVecYend5Fn_eq_linear]

/-- Expected derivative matrix
`-E[\sum_m 1_{\overline{A}_{m-1}=0} p(m)(1-p(m)) q_m \vec{\Delta}_m^\top]`. -/
def estGStarYendDerivMatrix (P : Measure Ω)
    (ϕ q : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin p) ℝ :=
  fun i j ↦ -∑ m ∈ Finset.range (K + 1), ∫ ω in esys.overlineAZero m,
    q m (esys.histL m ω) i * endPropensityCondExp esys P m ω *
      (1 - endPropensityCondExp esys P m ω) *
      deltaVecLinearYendFn esys P ϕ m (esys.histL m ω) j ∂P
lemma estGStarYendDerivMatrix_apply (P : Measure Ω)
    (ϕ q : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)) (i j : Fin p) :
    estGStarYendDerivMatrix esys P ϕ q i j = -∑ m ∈ Finset.range (K + 1),
      ∫ ω in esys.overlineAZero m, q m (esys.histL m ω) i * endPropensityCondExp esys P m ω *
        (1 - endPropensityCondExp esys P m ω) *
        deltaVecLinearYendFn esys P ϕ m (esys.histL m ω) j ∂P := rfl

/-- Cross second-moment matrix `E[G^*(\psi, q_1) G^*(\psi, q_2)^\top]`. -/
def estGStarYendCrossMatrix (P : Measure Ω)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (q₁ q₂ : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  fun i j ↦ ∫ ω, estFnGStarYend esys P γ pMod q₁ ψ ω i *
    estFnGStarYend esys P γ pMod q₂ ψ ω j ∂P
lemma estGStarYendCrossMatrix_apply (P : Measure Ω)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (q₁ q₂ : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p)) (i j : Fin p) :
    estGStarYendCrossMatrix esys P γ pMod q₁ q₂ ψ i j =
      ∫ ω, estFnGStarYend esys P γ pMod q₁ ψ ω i *
        estFnGStarYend esys P γ pMod q₂ ψ ω j ∂P := rfl

/-- Second-moment / covariance matrix `E[G^*(\psi, q) G^*(\psi, q)^\top]`. -/
def estGStarYendVarMatrix (P : Measure Ω)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (q : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  estGStarYendCrossMatrix esys P γ pMod q q ψ
lemma estGStarYendVarMatrix_apply (P : Measure Ω)
    (γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ)
    (q : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p))
    (ψ : EuclideanSpace ℝ (Fin p)) (i j : Fin p) :
    estGStarYendVarMatrix esys P γ pMod q ψ i j =
      ∫ ω, estFnGStarYend esys P γ pMod q ψ ω i *
        estFnGStarYend esys P γ pMod q ψ ω j ∂P := rfl

/-- Propensity-weighted conditional equality replacing `E[Z | T=m, \overline{L}_m]` by
`\phi_m(\overline{L}_m)` without requiring `p(m) > 0`. -/
theorem prop_condExpOn_initTimeEq_eq_phi {P : Measure Ω} [IsFiniteMeasure P]
    {ϕ : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    (hϕ_meas : ∀ m ≤ K, Measurable (ϕ m))
    (hΦ_int : Integrable (realizedLinearFeatureYend esys ϕ) P) {m : ℕ} (hm : m ≤ K) (j : Fin p) :
    (fun ω ↦ endPropensityCondExp esys P m ω * condExpOn (esys.initTimeEq m) (esys.sigmaL m) P
        (fun ω' ↦ realizedLinearFeatureYend esys ϕ ω' j) ω)
      =ᵐ[P.restrict (esys.overlineAZero m)]
      fun ω ↦ endPropensityCondExp esys P m ω * ϕ m (esys.histL m ω) j := by
  let μ := P.restrict (esys.overlineAZero m)
  let Z : Ω → ℝ := fun ω ↦ realizedLinearFeatureYend esys ϕ ω j
  have hZ_int : Integrable Z P := (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hΦ_int
  have hϕ_mL : StronglyMeasurable[esys.sigmaL m] (fun ω ↦ ϕ m (esys.histL m ω) j) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
      ((hϕ_meas m hm).comp (Measurable.of_comap_le le_rfl))).stronglyMeasurable
  have h_ind : (esys.initTimeEq m).indicator Z =
      (esys.initTimeEq m).indicator (fun ω ↦ ϕ m (esys.histL m ω) j) := by
    have hϕ_eq : ∀ (ω : Ω) (n : ℕ), n = m →
        (if n < K + 1 then ϕ n (esys.histL n ω) else 0) = ϕ m (esys.histL m ω) := by
      rintro ω n rfl
      exact ite_eq_left_iff.mpr fun hc ↦ absurd (Nat.lt_succ_of_le hm) hc
    ext ω; by_cases hmem : ω ∈ esys.initTimeEq m
    · simp only [Set.indicator_of_mem hmem, Z, realizedLinearFeatureYend_def,
        hϕ_eq ω _ (esys.mem_initTimeEq.mp hmem)]
    · simp [hmem]
  have h_mul : (esys.initTimeEq m).indicator (fun ω ↦ ϕ m (esys.histL m ω) j) =
      fun ω ↦ ϕ m (esys.histL m ω) j * (esys.initTimeEq m).indicator (fun _ ↦ (1 : ℝ)) ω := by
    ext ω; by_cases hmem : ω ∈ esys.initTimeEq m <;> simp [hmem]
  have hTm_s :=
    esys.sigmaABefore_le (m + 1) _ (esys.measurableSet_initTimeEq_sigmaABefore_succ hm)
  have h_prod_int : Integrable (fun ω ↦ ϕ m (esys.histL m ω) j *
      (esys.initTimeEq m).indicator (fun _ ↦ (1 : ℝ)) ω) μ := by
    rw [← h_mul, ← h_ind]; exact hZ_int.integrableOn.indicator hTm_s
  filter_upwards [(condExpOn_overlineAZero_A_sub_events esys hm hZ_int).1,
    condExp_mul_of_stronglyMeasurable_left hϕ_mL h_prod_int ((integrable_const (1 : ℝ)).indicator
      hTm_s), (condExpOn_overlineAZero_one_events esys (P := P) hm).1] with ω h1 h2 hp1
  rw [← h1, h_ind, h_mul]
  change μ[(fun ω' ↦ ϕ m (esys.histL m ω') j) *
      (esys.initTimeEq m).indicator (fun _ ↦ (1 : ℝ)) | esys.sigmaL m] ω = _
  rw [h2]; simp only [Pi.mul_apply] at hp1 ⊢
  rw [show μ[(esys.initTimeEq m).indicator (fun _ ↦ (1 : ℝ)) | esys.sigmaL m] ω =
    condExpOn (esys.overlineAZero m) (esys.sigmaL m) P
      ((esys.initTimeEq m).indicator fun _ ↦ (1 : ℝ)) ω from rfl, hp1, mul_comm]

/-- Global Fréchet derivative of `ψ ↦ E[G^*(ψ, pMod, q)]` for a linear model
`\gamma_\psi = \langle \psi, \phi \rangle`. -/
theorem hasFDerivAt_integral_estFnGStarYend {P : Measure Ω} [IsFiniteMeasure P]
    {ϕ q : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
    (hpMod : IsCorrectPropensityModelYend esys P pMod) (hϕ_meas : ∀ m ≤ K, Measurable (ϕ m))
    (hΦ_int : Integrable (realizedLinearFeatureYend esys ϕ) P)
    (hq_meas : ∀ m ≤ K, Measurable (q m)) (hq_bdd : ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict
      (esys.overlineAZero m)), ‖q m (esys.histL m ω)‖ ≤ C)
    (hY_int : Integrable esys.Y P) (ψ₀ : EuclideanSpace ℝ (Fin p)) :
    HasFDerivAt (fun ψ ↦ ∫ ω, estFnGStarYend esys P (linearGammaYend ϕ) pMod q ψ ω ∂P)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (estGStarYendDerivMatrix esys P ϕ q)) ψ₀ := by
  let Φ := realizedLinearFeatureYend esys ϕ
  let Φc : Fin p → Ω → ℝ := fun j ω ↦ Φ ω j
  have hΦc_m : ∀ j, Measurable (Φc j) := fun j ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
      (measurable_realizedLinearFeatureYend esys hϕ_meas)
  have hΦc_int : ∀ j, Integrable (Φc j) P :=
    fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hΦ_int
  let term : (Ω → ℝ) → ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun B m ω ↦
    ((esys.overlineAZero m).indicator fun ω' ↦ ((B ω' - condExpOn (esys.overlineAZero m)
      (esys.sigmaL m) P B ω') * (boolInd (esys.A m ω') - pMod m (esys.histL m ω'))) •
      q m (esys.histL m ω')) ω
  have hterm_int : ∀ {B : Ω → ℝ}, Measurable B → Integrable B P → ∀ m ∈ Finset.range (K + 1),
      Integrable (term B m) P := fun {B} hBm hBint m hm ↦ by
    have hmK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    exact integrable_overlineAZero_prop_smul_Yend esys hmK (hpMod m hmK)
      (hBm.aestronglyMeasurable.restrict.sub
        ((stronglyMeasurable_condExpOn (esys.overlineAZero m) (esys.sigmaL m) P B).mono
          (esys.sigmaL_le m)).aestronglyMeasurable)
      (hBint.integrableOn.sub (by rw [condExpOn_def]; exact integrable_condExp))
      (hq_meas m hmK) (hq_bdd m hmK)
  let c₀ : EuclideanSpace ℝ (Fin p) := ∑ m ∈ Finset.range (K + 1), ∫ ω, term esys.Y m ω ∂P
  let D := Matrix.toEuclideanCLM (𝕜 := ℝ) (estGStarYendDerivMatrix esys P ϕ q)
  have heval : (fun ψ ↦ ∫ ω, estFnGStarYend esys P (linearGammaYend ϕ) pMod q ψ ω ∂P) =
      fun ψ ↦ c₀ + D ψ := by
    refine funext fun ψ ↦ ?_
    have hH_split : mimickingHYendParam esys (linearGammaYend ϕ) ψ =
        esys.Y - ∑ j : Fin p, ψ j • Φc j := funext fun ω ↦ by
      simp only [mimickingHYendParam_linear_eq, Φ, Φc, Pi.sub_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hpt_m : ∀ m ∈ Finset.range (K + 1), ((esys.overlineAZero m).indicator fun ω' ↦
        ((mimickingHYendParam esys (linearGammaYend ϕ) ψ ω' - outcomeCondExpYendFn esys P
          (linearGammaYend ϕ) ψ m (esys.histL m ω')) * (boolInd (esys.A m ω') -
          pMod m (esys.histL m ω'))) • q m (esys.histL m ω')) =ᵐ[P]
        fun ω ↦ term esys.Y m ω - ∑ j : Fin p, ψ j • term (Φc j) m ω := fun m hm ↦ by
      have hm_s := esys.sigmaG_le m _ (esys.measurableSet_overlineAZero_sigmaG m)
      let μ := P.restrict (esys.overlineAZero m)
      have hce_lin : outcomeCondExpYend esys P (linearGammaYend ϕ) ψ m =ᵐ[μ] fun ω ↦
          condExpOn (esys.overlineAZero m) (esys.sigmaL m) P esys.Y ω - ∑ j : Fin p,
            ψ j * condExpOn (esys.overlineAZero m) (esys.sigmaL m) P (Φc j) ω := by
        rw [outcomeCondExpYend_def, condExpOn_def, hH_split]
        change μ[esys.Y - ∑ j : Fin p, ψ j • Φc j | esys.sigmaL m] =ᵐ[μ] _
        have hsum_int : Integrable (∑ j : Fin p, ψ j • Φc j) μ :=
          integrable_finsetSum' _ fun j _ ↦ (hΦc_int j).integrableOn.smul (ψ j)
        filter_upwards [condExp_sub (μ := μ) hY_int.integrableOn hsum_int (esys.sigmaL m),
          condExp_finsetSum (μ := μ) (s := Finset.univ) (f := fun j ↦ ψ j • Φc j)
            (fun j _ ↦ (hΦc_int j).integrableOn.smul (ψ j)) (esys.sigmaL m),
          (Filter.eventually_all_finset (Finset.univ : Finset (Fin p))).mpr fun j _ ↦
            condExp_smul (μ := μ) (ψ j) (Φc j) (esys.sigmaL m)] with ω hs hsum hsm
        rw [condExpOn_def]; dsimp only [μ] at hs hsum hsm ⊢
        rw [Pi.sub_apply] at hs; rw [hs, hsum, Finset.sum_apply]
        exact congrArg (_ - ·) (Finset.sum_congr rfl fun j hj ↦ by
          rw [hsm j hj, Pi.smul_apply, smul_eq_mul, condExpOn_def])
      filter_upwards [(ae_restrict_iff' hm_s).mp hce_lin] with ω hω
      by_cases hmem : ω ∈ esys.overlineAZero m
      · have he_pt : outcomeCondExpYendFn esys P (linearGammaYend ϕ) ψ m (esys.histL m ω) =
            outcomeCondExpYend esys P (linearGammaYend ϕ) ψ m ω :=
          congrFun (outcomeCondExpYend_eq_comp esys P (linearGammaYend ϕ) ψ m).symm ω
        have hH_pt := congrFun hH_split ω
        simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hH_pt
        apply PiLp.ext fun i ↦ ?_
        simp only [term, Set.indicator_of_mem hmem, PiLp.sub_apply, PiLp.smul_apply,
          WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, he_pt, hω hmem, hH_pt]
        rw [sub_sub_sub_comm, ← Finset.sum_sub_distrib]
        simp_rw [← mul_sub, sub_mul, Finset.sum_mul]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
      · simp [term, hmem]
    have h_lhs_int : ∀ m ∈ Finset.range (K + 1), Integrable ((esys.overlineAZero m).indicator
        fun ω' ↦ ((mimickingHYendParam esys (linearGammaYend ϕ) ψ ω' - outcomeCondExpYendFn esys P
          (linearGammaYend ϕ) ψ m (esys.histL m ω')) * (boolInd (esys.A m ω') -
          pMod m (esys.histL m ω'))) • q m (esys.histL m ω')) P := fun m hm ↦
      ((hterm_int esys.measurable_Y hY_int m hm).sub (integrable_finsetSum _ fun j _ ↦
        (hterm_int (hΦc_m j) (hΦc_int j) m hm).smul (ψ j))).congr (hpt_m m hm).symm
    have h_sum_eq : ∫ ω, estFnGStarYend esys P (linearGammaYend ϕ) pMod q ψ ω ∂P =
        c₀ - ∑ j : Fin p, ψ j • ∑ m ∈ Finset.range (K + 1), ∫ ω, term (Φc j) m ω ∂P := by
      rw [show estFnGStarYend esys P (linearGammaYend ϕ) pMod q ψ = fun ω ↦
          ∑ m ∈ Finset.range (K + 1), ((esys.overlineAZero m).indicator fun ω' ↦
            ((mimickingHYendParam esys (linearGammaYend ϕ) ψ ω' - outcomeCondExpYendFn esys P
              (linearGammaYend ϕ) ψ m (esys.histL m ω')) * (boolInd (esys.A m ω') -
              pMod m (esys.histL m ω'))) • q m (esys.histL m ω')) ω from
        funext fun ω ↦ by rw [estFnGStarYend_def, estFnGStarModelYend_def],
        integral_finsetSum _ h_lhs_int]
      have hterm_eq : ∀ m ∈ Finset.range (K + 1), ∫ ω, ((esys.overlineAZero m).indicator fun ω' ↦
            ((mimickingHYendParam esys (linearGammaYend ϕ) ψ ω' - outcomeCondExpYendFn esys P
              (linearGammaYend ϕ) ψ m (esys.histL m ω')) * (boolInd (esys.A m ω') -
              pMod m (esys.histL m ω'))) • q m (esys.histL m ω')) ω ∂P =
          ∫ ω, term esys.Y m ω ∂P - ∑ j : Fin p, ψ j • ∫ ω, term (Φc j) m ω ∂P :=
        fun m hm ↦ by
          rw [integral_congr_ae (hpt_m m hm)]
          have hsub_i := integral_sub (hterm_int esys.measurable_Y hY_int m hm)
            (integrable_finsetSum (Finset.univ : Finset (Fin p))
              fun j _ ↦ (hterm_int (hΦc_m j) (hΦc_int j) m hm).smul (ψ j))
          have hsum_i := integral_finsetSum (Finset.univ : Finset (Fin p))
            (f := fun j ω ↦ ψ j • term (Φc j) m ω)
            fun j _ ↦ (hterm_int (hΦc_m j) (hΦc_int j) m hm).smul (ψ j)
          simp only [Pi.smul_apply] at hsub_i hsum_i ⊢
          rw [hsub_i, hsum_i]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ integral_smul (ψ j) (term (Φc j) m)
      rw [Finset.sum_congr rfl hterm_eq, Finset.sum_sub_distrib, Finset.sum_comm]
      congr 1; exact Finset.sum_congr rfl fun j _ ↦ (Finset.smul_sum).symm
    have hD_coord : ∀ i j : Fin p,
        -(∑ m ∈ Finset.range (K + 1), ∫ ω, term (Φc j) m ω ∂P) i =
          estGStarYendDerivMatrix esys P ϕ q i j := fun i j ↦ by
      rw [estGStarYendDerivMatrix_apply, WithLp.ofLp_sum, Finset.sum_apply]
      congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hm_s := esys.sigmaG_le m _ (esys.measurableSet_overlineAZero_sigmaG m)
      have hproj := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm
        (hterm_int (hΦc_m j) (hΦc_int j) m hm)
      simp only [EuclideanSpace.coe_proj] at hproj; rw [← hproj]
      have hqm : StronglyMeasurable[esys.sigmaL m] (fun ω ↦ q m (esys.histL m ω) i) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
          ((hq_meas m hmK).comp (Measurable.of_comap_le le_rfl))).stronglyMeasurable
      obtain ⟨Cq, hCq⟩ := hq_bdd m hmK
      have hq_bdd_i : ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
          |q m (esys.histL m ω) i| ≤ C :=
        ⟨Cq, hCq.mono fun ω hω ↦ (PiLp.norm_apply_le _ i).trans hω⟩
      have hind_eq : (fun ω ↦ term (Φc j) m ω i) = (esys.overlineAZero m).indicator fun ω' ↦
          q m (esys.histL m ω') i * (boolInd (esys.A m ω') - pMod m (esys.histL m ω')) *
            (Φc j ω' - condExpOn (esys.overlineAZero m) (esys.sigmaL m) P (Φc j) ω') := by
        ext ω; by_cases hmem : ω ∈ esys.overlineAZero m
        · simp only [term, Set.indicator_of_mem hmem, PiLp.smul_apply, smul_eq_mul]; ring
        · simp [term, hmem]
      rw [hind_eq, integral_indicator hm_s,
        integral_overlineAZero_mul_A_sub_prop_mul_sub_condExp_eq esys hmK (hpMod m hmK) hqm
          hq_bdd_i (hΦc_int j)]
      refine setIntegral_congr_ae hm_s (((ae_restrict_iff' hm_s).mp
        (prop_condExpOn_initTimeEq_eq_phi esys hϕ_meas hΦ_int hmK j)).mono fun ω hω_imp hmem ↦ ?_)
      have hω : endPropensityCondExp esys P m ω * condExpOn (esys.initTimeEq m) (esys.sigmaL m) P
          (fun ω' ↦ realizedLinearFeatureYend esys ϕ ω' j) ω =
          endPropensityCondExp esys P m ω * ϕ m (esys.histL m ω) j := hω_imp hmem
      simp only [deltaVecLinearYendFn_apply, Φ, Φc]
      calc q m (esys.histL m ω) i * endPropensityCondExp esys P m ω *
            (1 - endPropensityCondExp esys P m ω) * (condExpOn (esys.initTimeEq m) (esys.sigmaL m)
              P (fun ω' ↦ realizedLinearFeatureYend esys ϕ ω' j) ω - condExpOn
              (esys.overlineAZero (m + 1)) (esys.sigmaL m) P
              (fun ω' ↦ realizedLinearFeatureYend esys ϕ ω' j) ω)
          = q m (esys.histL m ω) i * (1 - endPropensityCondExp esys P m ω) *
              (endPropensityCondExp esys P m ω * condExpOn (esys.initTimeEq m) (esys.sigmaL m) P
                (fun ω' ↦ realizedLinearFeatureYend esys ϕ ω' j) ω) -
              q m (esys.histL m ω) i * endPropensityCondExp esys P m ω *
                (1 - endPropensityCondExp esys P m ω) * condExpOn (esys.overlineAZero (m + 1))
                (esys.sigmaL m) P (fun ω' ↦ realizedLinearFeatureYend esys ϕ ω' j) ω := by ring
        _ = q m (esys.histL m ω) i * (1 - endPropensityCondExp esys P m ω) *
              (endPropensityCondExp esys P m ω * ϕ m (esys.histL m ω) j) -
              q m (esys.histL m ω) i * endPropensityCondExp esys P m ω *
                (1 - endPropensityCondExp esys P m ω) * condExpOn (esys.overlineAZero (m + 1))
                (esys.sigmaL m) P (fun ω' ↦ realizedLinearFeatureYend esys ϕ ω' j) ω := by rw [hω]
        _ = q m (esys.histL m ω) i * endPropensityCondExp esys P m ω *
              (1 - endPropensityCondExp esys P m ω) * (ϕ m (esys.histL m ω) j - condExpOn
                (esys.overlineAZero (m + 1)) (esys.sigmaL m) P
                (fun ω' ↦ realizedLinearFeatureYend esys ϕ ω' j) ω) := by ring
    rw [h_sum_eq]; apply PiLp.ext fun i ↦ ?_
    have hD_app : (D ψ) i = ∑ j : Fin p, estGStarYendDerivMatrix esys P ϕ q i j * ψ j :=
      Matrix.toEuclideanCLM_apply_apply (estGStarYendDerivMatrix esys P ϕ q) ψ i
    have hsum_app : (∑ j : Fin p, ψ j • ∑ m ∈ Finset.range (K + 1), ∫ ω, term (Φc j) m ω ∂P) i =
        ∑ j : Fin p, ψ j * (∑ m ∈ Finset.range (K + 1), ∫ ω, term (Φc j) m ω ∂P) i := by
      rw [WithLp.ofLp_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [PiLp.smul_apply, smul_eq_mul]
    change c₀ i - (∑ j : Fin p, ψ j • ∑ m ∈ Finset.range (K + 1), ∫ ω, term (Φc j) m ω ∂P) i =
      c₀ i + (D ψ) i
    rw [hsum_app, hD_app, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← hD_coord i j]; ring
  rw [heval]; exact (D.hasFDerivAt (x := ψ₀)).const_add c₀

private lemma memLp_estFnGStarYend_term {P : Measure Ω} [IsFiniteMeasure P]
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
    {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
    {q : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    {ψ : EuclideanSpace ℝ (Fin p)} {m : ℕ} (hm : m ≤ K)
    (hp_m : (fun ω ↦ pMod m (esys.histL m ω)) =ᵐ[P.restrict (esys.overlineAZero m)]
      endPropensityCondExp esys P m) (hγ_m : ∀ j ≤ K, Measurable (γ ψ j))
    (hq_m : Measurable (q m))
    (hq_bdd : ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)), ‖q m (esys.histL m ω)‖ ≤ C)
    (hH_lp : MemLp (mimickingHYendParam esys γ ψ) 2 P) :
    MemLp ((esys.overlineAZero m).indicator fun ω' ↦
      ((mimickingHYendParam esys γ ψ ω' - outcomeCondExpYendFn esys P γ ψ m
          (esys.histL m ω')) *
        (boolInd (esys.A m ω') - pMod m (esys.histL m ω'))) • q m (esys.histL m ω')) 2 P := by
  obtain ⟨Cq, hCq⟩ := hq_bdd
  let μ := P.restrict (esys.overlineAZero m)
  have hm_s := esys.sigmaG_le m _ (esys.measurableSet_overlineAZero_sigmaG m)
  have hB_lp : MemLp (fun ω ↦ mimickingHYendParam esys γ ψ ω -
      outcomeCondExpYendFn esys P γ ψ m (esys.histL m ω)) 2 μ := by
    rw [show (fun ω ↦ mimickingHYendParam esys γ ψ ω -
          outcomeCondExpYendFn esys P γ ψ m (esys.histL m ω)) =
        mimickingHYendParam esys γ ψ - outcomeCondExpYend esys P γ ψ m from
      funext fun ω ↦ by simp [outcomeCondExpYend_eq_comp]]
    exact (hH_lp.restrict _).sub (MemLp.condExp one_le_two (hH_lp.restrict _))
  let M : Ω → EuclideanSpace ℝ (Fin p) := fun ω ↦
    (boolInd (esys.A m ω) - clampUnitYend (endPropensityCondExp esys P m ω)) •
      q m (esys.histL m ω)
  have hM_m : AEStronglyMeasurable M μ :=
    (((measurable_boolInd (esys.measurable_A m)).sub
      ((measurable_clampUnit_endPropensity esys P m).mono (esys.sigmaL_le m) le_rfl)).smul
      (hq_m.comp (esys.measurable_histL m))).aestronglyMeasurable
  have hB_m : AEStronglyMeasurable (fun ω ↦ mimickingHYendParam esys γ ψ ω -
      outcomeCondExpYendFn esys P γ ψ m (esys.histL m ω)) μ :=
    ((measurable_mimickingHYend esys hγ_m).sub
      ((measurable_outcomeCondExpYendFn esys P γ ψ m).comp
        (esys.measurable_histL m))).aestronglyMeasurable
  have hprod_lp : MemLp (fun ω ↦ (mimickingHYendParam esys γ ψ ω -
      outcomeCondExpYendFn esys P γ ψ m (esys.histL m ω)) • M ω) 2 μ := by
    refine (hB_lp.norm.const_mul (max Cq 0)).mono' (hB_m.smul hM_m) ?_
    filter_upwards [hCq] with ω hω
    simp only [M, norm_smul, Real.norm_eq_abs]
    rw [mul_comm (max Cq 0)]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul (abs_boolInd_sub_clampUnitYend_le_one _ _)
      (hω.trans (le_max_left Cq 0)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      (abs_nonneg _)
  refine (memLp_indicator_iff_restrict hm_s.nullMeasurableSet).mpr (hprod_lp.ae_eq ?_)
  filter_upwards [clampUnit_endPropensity_ae_eq esys hm hp_m] with ω hω
  simp only [M, hω, smul_smul]

/-- `L^2` integrability of `estFnGStarYend` when `H_ψ ∈ L^2(P)` and `q` is bounded. -/
theorem memLp_estFnGStarYend {P : Measure Ω} [IsFiniteMeasure P]
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
    {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
    {q : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    {ψ : EuclideanSpace ℝ (Fin p)} (hpMod : IsCorrectPropensityModelYend esys P pMod)
    (hγ_meas : ∀ m ≤ K, Measurable (γ ψ m)) (hq_meas : ∀ m ≤ K, Measurable (q m))
    (hq_bdd : ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      ‖q m (esys.histL m ω)‖ ≤ C)
    (hH_lp : MemLp (mimickingHYendParam esys γ ψ) 2 P) :
    MemLp (estFnGStarYend esys P γ pMod q ψ) 2 P := by
  rw [show estFnGStarYend esys P γ pMod q ψ = fun ω ↦ ∑ m ∈ Finset.range (K + 1),
      ((esys.overlineAZero m).indicator fun ω' ↦ ((mimickingHYendParam esys γ ψ ω' -
        outcomeCondExpYendFn esys P γ ψ m (esys.histL m ω')) * (boolInd (esys.A m ω') -
        pMod m (esys.histL m ω'))) • q m (esys.histL m ω')) ω from
    funext fun ω ↦ by rw [estFnGStarYend_def, estFnGStarModelYend_def]]
  have hsum : ∀ s : Finset ℕ, (∀ m ∈ s, m ≤ K) → MemLp (fun ω ↦ ∑ m ∈ s,
      ((esys.overlineAZero m).indicator fun ω' ↦ ((mimickingHYendParam esys γ ψ ω' -
        outcomeCondExpYendFn esys P γ ψ m (esys.histL m ω')) * (boolInd (esys.A m ω') -
        pMod m (esys.histL m ω'))) • q m (esys.histL m ω')) ω) 2 P := fun s hs ↦ by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have haK := hs a (Finset.mem_insert_self a s)
      exact (memLp_estFnGStarYend_term esys haK (hpMod a haK) hγ_meas (hq_meas a haK)
        (hq_bdd a haK) hH_lp).add (ih fun m hm ↦ hs m (Finset.mem_insert_of_mem hm))
  exact hsum (Finset.range (K + 1)) fun m hm ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)

private lemma cross_term_eq_zero_of_lt [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
    {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
    {q₁ q₂ : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    {ψStar : EuclideanSpace ℝ (Fin p)} {m t : ℕ} (ht : t < m) (hm : m ≤ K)
    (hcons : IsConsistentYend esys) (hnuc : IsNoUnmeasuredConfoundingYend esys P)
    (hmod : IsCorrectSNMMModelYend esys P γ ψStar)
    (hpMod_m : (fun ω ↦ pMod m (esys.histL m ω)) =ᵐ[P.restrict (esys.overlineAZero m)]
      endPropensityCondExp esys P m)
    (hpMod_t : (fun ω ↦ pMod t (esys.histL t ω)) =ᵐ[P.restrict (esys.overlineAZero t)]
      endPropensityCondExp esys P t)
    (hHH : IsHomoscedasticYend esys P (mimickingHYendParam esys γ ψStar))
    (hγ_meas : ∀ j ≤ K, Measurable (γ ψStar j))
    (hq₁_m : Measurable (q₁ m))
    (hq₁_b : ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)), ‖q₁ m (esys.histL m ω)‖ ≤ C)
    (hq₂_m : Measurable (q₂ t))
    (hq₂_b : ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero t)), ‖q₂ t (esys.histL t ω)‖ ≤ C)
    (hY0_int : Integrable esys.Y0 P) (hYm_int : ∀ j ≤ K, Integrable (esys.Ym j) P)
    (hH_lp : MemLp (mimickingHYendParam esys γ ψStar) 2 P) (i j : Fin p) :
    ∫ ω, ((esys.overlineAZero m).indicator fun ω' ↦
          ((mimickingHYendParam esys γ ψStar ω' - outcomeCondExpYendFn esys P γ ψStar m
              (esys.histL m ω')) *
            (boolInd (esys.A m ω') - pMod m (esys.histL m ω'))) • q₁ m (esys.histL m ω')) ω i *
        ((esys.overlineAZero t).indicator fun ω' ↦
          ((mimickingHYendParam esys γ ψStar ω' - outcomeCondExpYendFn esys P γ ψStar t
              (esys.histL t ω')) *
            (boolInd (esys.A t ω') - pMod t (esys.histL t ω'))) • q₂ t (esys.histL t ω')) ω j ∂P =
      0 := by
  let H := mimickingHYendParam esys γ ψStar
  let e_m := outcomeCondExpYend esys P γ ψStar m
  let e_t := outcomeCondExpYend esys P γ ψStar t
  let p_c_m : Ω → ℝ := fun ω ↦ clampUnitYend (endPropensityCondExp esys P m ω)
  let p_c_t : Ω → ℝ := fun ω ↦ clampUnitYend (endPropensityCondExp esys P t ω)
  have htK : t ≤ K := ht.le.trans hm
  have hm_s := esys.sigmaG_le m _ (esys.measurableSet_overlineAZero_sigmaG m)
  have ht_s := esys.sigmaG_le t _ (esys.measurableSet_overlineAZero_sigmaG t)
  have hsub := esys.overlineAZero_antitone ht.le
  obtain ⟨C1, hC1⟩ := hq₁_b; obtain ⟨C2, hC2⟩ := hq₂_b
  have hC2_m : ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)), ‖q₂ t (esys.histL t ω)‖ ≤ C2 :=
    (ae_restrict_iff' hm_s).mpr
      (((ae_restrict_iff' ht_s).mp hC2).mono fun ω hω hm' ↦ hω (hsub hm'))
  have hpt_t : (fun ω ↦ pMod t (esys.histL t ω)) =ᵐ[P.restrict (esys.overlineAZero m)] p_c_t :=
    (ae_restrict_iff' hm_s).mpr (((ae_restrict_iff' ht_s).mp
      (clampUnit_endPropensity_ae_eq esys htK hpMod_t)).mono fun ω hω hm' ↦ hω (hsub hm'))
  let W₁ : Ω → ℝ := fun ω ↦ q₁ m (esys.histL m ω) i * q₂ t (esys.histL t ω) j *
    (boolInd (esys.A t ω) - p_c_t ω)
  have hq₁_mL : Measurable[esys.sigmaL m] (fun ω ↦ q₁ m (esys.histL m ω) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
      (hq₁_m.comp (Measurable.of_comap_le le_rfl))
  have hq₂_mL : Measurable[esys.sigmaL m] (fun ω ↦ q₂ t (esys.histL t ω) j) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
      (hq₂_m.comp (Measurable.of_comap_le le_rfl))).mono (esys.sigmaL_mono ht.le) le_rfl
  have hpc_t_mL : Measurable[esys.sigmaL m] p_c_t :=
    (measurable_clampUnit_endPropensity esys P t).mono (esys.sigmaL_mono ht.le) le_rfl
  have h1 : Measurable[esys.sigmaG m] (fun ω ↦ q₁ m (esys.histL m ω) i) :=
    hq₁_mL.mono le_sup_left le_rfl
  have h2 : Measurable[esys.sigmaG m] (fun ω ↦ q₂ t (esys.histL t ω) j) :=
    hq₂_mL.mono le_sup_left le_rfl
  have h3 : Measurable[esys.sigmaG m] (fun ω ↦ boolInd (esys.A t ω)) :=
    @measurable_boolInd Ω (esys.sigmaG m) (esys.A t)
      ((esys.measurable_A_sigmaABefore ht).mono le_sup_right le_rfl)
  have h4 : Measurable[esys.sigmaG m] p_c_t := hpc_t_mL.mono le_sup_left le_rfl
  have hW₁_mG : StronglyMeasurable[esys.sigmaG m] W₁ :=
    ((h1.mul h2).mul (h3.sub h4)).stronglyMeasurable
  have hW₁_bdd : ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)), ‖W₁ ω‖ ≤ max C1 0 * max C2 0 := by
    filter_upwards [hC1, hC2_m] with ω h1 h2
    simp only [W₁, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul (mul_le_mul ((PiLp.norm_apply_le _ i).trans (h1.trans (le_max_left _ _)))
      ((PiLp.norm_apply_le _ j).trans (h2.trans (le_max_left _ _))) (abs_nonneg _)
      (by positivity)) (abs_boolInd_sub_clampUnitYend_le_one _ _) (abs_nonneg _)
      (by positivity)).trans_eq (mul_one _)
  let W_H := (esys.overlineAZero m).indicator fun ω ↦ W₁ ω * (boolInd (esys.A m ω) - p_c_m ω)
  have hW_H_mH : StronglyMeasurable[esys.sigmaH m] W_H :=
    ((hW₁_mG.mono (esys.sigmaG_le_sigmaH m)).mul
      ((esys.measurable_boolInd_A_sigmaH m).sub
        ((measurable_clampUnit_endPropensity esys P m).mono
          (le_sup_left.trans (esys.sigmaG_le_sigmaH m)) le_rfl)).stronglyMeasurable).indicator
      (esys.measurableSet_overlineAZero_sigmaH m)
  have hW_H_bdd : ∀ᵐ ω ∂P, ‖W_H ω‖ ≤ max C1 0 * max C2 0 := by
    filter_upwards [(ae_restrict_iff' hm_s).mp hW₁_bdd] with ω hω
    by_cases hmem : ω ∈ esys.overlineAZero m
    · simp only [W_H, Set.indicator_of_mem hmem, Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (by simpa [Real.norm_eq_abs] using hω hmem)
        (abs_boolInd_sub_clampUnitYend_le_one _ _) (abs_nonneg _) (by positivity)).trans_eq
        (mul_one _)
    · simp only [W_H, Set.indicator_of_notMem hmem, norm_zero]; positivity
  let D := (esys.overlineAZero m).indicator fun ω ↦ (H ω - e_m ω) * (H ω - e_t ω)
  have he_m_lp : MemLp e_m 2 (P.restrict (esys.overlineAZero m)) :=
    MemLp.condExp one_le_two (hH_lp.restrict _)
  have he_t_lp : MemLp e_t 2 (P.restrict (esys.overlineAZero m)) :=
    (MemLp.condExp one_le_two (hH_lp.restrict (esys.overlineAZero t))).mono_measure
      (Measure.restrict_mono hsub le_rfl)
  have hD_int : Integrable D P := (integrable_indicator_iff hm_s).mpr
    (((hH_lp.restrict _).sub he_m_lp).integrable_mul ((hH_lp.restrict _).sub he_t_lp))
  have hLHS : (fun ω ↦ ((esys.overlineAZero m).indicator fun ω' ↦ ((H ω' - outcomeCondExpYendFn
      esys P γ ψStar m (esys.histL m ω')) * (boolInd (esys.A m ω') -
      pMod m (esys.histL m ω'))) • q₁ m (esys.histL m ω')) ω i *
      ((esys.overlineAZero t).indicator fun ω' ↦ ((H ω' - outcomeCondExpYendFn esys P γ ψStar t
        (esys.histL t ω')) * (boolInd (esys.A t ω') - pMod t (esys.histL t ω'))) •
        q₂ t (esys.histL t ω')) ω j) =ᵐ[P] fun ω ↦ W_H ω * D ω := by
    filter_upwards [(ae_restrict_iff' hm_s).mp (clampUnit_endPropensity_ae_eq esys hm hpMod_m),
      (ae_restrict_iff' hm_s).mp hpt_t] with ω hm' ht'
    by_cases hmem : ω ∈ esys.overlineAZero m
    · have hem : outcomeCondExpYendFn esys P γ ψStar m (esys.histL m ω) = e_m ω :=
        congrFun (outcomeCondExpYend_eq_comp esys P γ ψStar m).symm ω
      have het : outcomeCondExpYendFn esys P γ ψStar t (esys.histL t ω) = e_t ω :=
        congrFun (outcomeCondExpYend_eq_comp esys P γ ψStar t).symm ω
      simp only [Set.indicator_of_mem hmem, Set.indicator_of_mem (hsub hmem), W_H, W₁, D,
        PiLp.smul_apply, smul_eq_mul, hem, het, hm' hmem, ht' hmem]; ring
    · simp [Set.indicator_of_notMem hmem, W_H, D]
  have he_m_mG : StronglyMeasurable[esys.sigmaG m] e_m :=
    stronglyMeasurable_condExp.mono le_sup_left
  have he_t_mG : StronglyMeasurable[esys.sigmaG m] e_t :=
    stronglyMeasurable_condExp.mono ((esys.sigmaL_mono ht.le).trans le_sup_left)
  let D₁ := (esys.overlineAZero m).indicator fun ω ↦ H ω ^ 2
  let F_G := (esys.overlineAZero m).indicator fun ω ↦ e_m ω + e_t ω
  let D₃ := (esys.overlineAZero m).indicator fun ω ↦ e_m ω * e_t ω
  have hD₁_int : Integrable D₁ P :=
    (hH_lp.integrable_sq).indicator hm_s
  have hF_int : Integrable (F_G * H) P := by
    rw [show F_G * H = (esys.overlineAZero m).indicator fun ω ↦ (e_m ω + e_t ω) * H ω from
      by ext ω; by_cases hmem : ω ∈ esys.overlineAZero m <;> simp [F_G, hmem]]
    exact (integrable_indicator_iff hm_s).mpr
      ((he_m_lp.add he_t_lp).integrable_mul (hH_lp.restrict _))
  have hD₃_int : Integrable D₃ P :=
    (integrable_indicator_iff hm_s).mpr (he_m_lp.integrable_mul he_t_lp)
  have hD_split : D = D₁ - F_G * H + D₃ := funext fun ω ↦ by
    by_cases hmem : ω ∈ esys.overlineAZero m <;> simp [D, D₁, F_G, D₃, hmem]; ring
  have hF_mG : StronglyMeasurable[esys.sigmaG m] F_G :=
    (he_m_mG.add he_t_mG).indicator (esys.measurableSet_overlineAZero_sigmaG m)
  have hD₃_mG : StronglyMeasurable[esys.sigmaG m] D₃ :=
    (he_m_mG.mul he_t_mG).indicator (esys.measurableSet_overlineAZero_sigmaG m)
  let S₁ := (esys.overlineAZero m).indicator (P[fun ω ↦ H ω ^ 2 | esys.sigmaG m])
  let S₂ := F_G * P[esys.Y0 | esys.sigmaG m]
  have hS₁_ae : P[D₁ | esys.sigmaH m] =ᵐ[P] S₁ :=
    (condExp_indicator (hH_lp.integrable_sq) (esys.measurableSet_overlineAZero_sigmaH m)).trans
      (condExp_sq_sigmaH_ae_eq_sigmaG esys hcons hnuc hmod hHH hγ_meas hY0_int hYm_int hH_lp hm)
  have hS₂_ae : P[F_G * H | esys.sigmaH m] =ᵐ[P] S₂ := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (hF_mG.mono (esys.sigmaG_le_sigmaH m))
        hF_int (hH_lp.integrable one_le_two),
      mimickingHYend_condExp_sigmaH_eq_Y0_sigmaG_ae esys hcons hnuc hmod hγ_meas hm hY0_int
        (fun j _ hjK ↦ hYm_int j hjK) (hH_lp.integrable one_le_two)] with ω h1 h2
    simp only [Pi.mul_apply, S₂, F_G] at h1 ⊢
    rw [h1]
    by_cases hmem : ω ∈ esys.overlineAZero m
    · simp only [Set.indicator_of_mem hmem] at h2 ⊢; rw [h2]
    · simp only [Set.indicator_of_notMem hmem, zero_mul]
  have hS₃_ae : P[D₃ | esys.sigmaH m] =ᵐ[P] D₃ :=
    EventuallyEq.of_eq (condExp_of_stronglyMeasurable (esys.sigmaH_le m)
      (hD₃_mG.mono (esys.sigmaG_le_sigmaH m)) hD₃_int)
  have hCD : P[D | esys.sigmaH m] =ᵐ[P] S₁ - S₂ + D₃ := by
    rw [hD_split]
    filter_upwards [condExp_add (hD₁_int.sub hF_int) hD₃_int (esys.sigmaH m),
      condExp_sub hD₁_int hF_int (esys.sigmaH m), hS₁_ae, hS₂_ae, hS₃_ae] with ω ha hs h1 h2 h3
    simp only [Pi.add_apply, Pi.sub_apply] at ha hs ⊢; rw [ha, hs, h1, h2, h3]
  let Z := (esys.overlineAZero m).indicator fun ω ↦ W₁ ω * (S₁ ω - S₂ ω + D₃ ω)
  have hS_int : Integrable (S₁ - S₂ + D₃) P :=
    ((integrable_condExp.congr hS₁_ae).sub (integrable_condExp.congr hS₂_ae)).add hD₃_int
  have hZ_mG : AEStronglyMeasurable[esys.sigmaG m] Z P :=
    ((hW₁_mG.mul (((stronglyMeasurable_condExp.indicator
        (esys.measurableSet_overlineAZero_sigmaG m)).sub
      (hF_mG.mul stronglyMeasurable_condExp)).add hD₃_mG)).indicator
      (esys.measurableSet_overlineAZero_sigmaG m)).aestronglyMeasurable
  have hZ_int : Integrable Z P := (integrable_indicator_iff hm_s).mpr
    (hS_int.integrableOn.bdd_mul (hW₁_mG.mono (esys.sigmaG_le m)).aestronglyMeasurable.restrict
      hW₁_bdd)
  have hrew : (fun ω ↦ W_H ω * P[D | esys.sigmaH m] ω) =ᵐ[P] (esys.overlineAZero m).indicator
      fun ω ↦ Z ω * (boolInd (esys.A m ω) - pMod m (esys.histL m ω)) := by
    filter_upwards [hCD, (ae_restrict_iff' hm_s).mp
      (clampUnit_endPropensity_ae_eq esys hm hpMod_m)] with ω h1 h2
    by_cases hmem : ω ∈ esys.overlineAZero m
    · simp only [Set.indicator_of_mem hmem, W_H, p_c_m, Z] at h1 ⊢
      rw [h1, h2 hmem]; simp only [Pi.add_apply, Pi.sub_apply]; ring
    · simp [W_H, Set.indicator_of_notMem hmem]
  rw [integral_congr_ae hLHS, integral_mul_eq_condExp_sigmaH esys hW_H_mH hW_H_bdd hD_int,
    integral_congr_ae hrew, integral_indicator hm_s]
  exact integral_overlineAZero_mul_A_sub_prop_eq_zero_Yend esys hm hpMod_m hZ_mG hZ_int

private lemma diag_term_eq [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
    {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
    {q₁ q₂ : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    {ψStar : EuclideanSpace ℝ (Fin p)} {m : ℕ} (hm : m ≤ K) (hcons : IsConsistentYend esys)
    (hnuc : IsNoUnmeasuredConfoundingYend esys P) (hmod : IsCorrectSNMMModelYend esys P γ ψStar)
    (hpMod_m : (fun ω ↦ pMod m (esys.histL m ω)) =ᵐ[P.restrict (esys.overlineAZero m)]
      endPropensityCondExp esys P m)
    (hHH : IsHomoscedasticYend esys P (mimickingHYendParam esys γ ψStar))
    (hγ_meas : ∀ j ≤ K, Measurable (γ ψStar j))
    (hq₁_m : Measurable (q₁ m))
    (hq₁_b : ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)), ‖q₁ m (esys.histL m ω)‖ ≤ C)
    (hq₂_m : Measurable (q₂ m))
    (hq₂_b : ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)), ‖q₂ m (esys.histL m ω)‖ ≤ C)
    (hY0_int : Integrable esys.Y0 P) (hYm_int : ∀ j ≤ K, Integrable (esys.Ym j) P)
    (hH_lp : MemLp (mimickingHYendParam esys γ ψStar) 2 P) (i j : Fin p) :
    ∫ ω, ((esys.overlineAZero m).indicator fun ω' ↦
          ((mimickingHYendParam esys γ ψStar ω' - outcomeCondExpYendFn esys P γ ψStar m
              (esys.histL m ω')) *
            (boolInd (esys.A m ω') - pMod m (esys.histL m ω'))) • q₁ m (esys.histL m ω')) ω i *
        ((esys.overlineAZero m).indicator fun ω' ↦
          ((mimickingHYendParam esys γ ψStar ω' - outcomeCondExpYendFn esys P γ ψStar m
              (esys.histL m ω')) *
            (boolInd (esys.A m ω') - pMod m (esys.histL m ω'))) • q₂ m (esys.histL m ω')) ω j ∂P =
      ∫ ω in esys.overlineAZero m, q₁ m (esys.histL m ω) i * q₂ m (esys.histL m ω) j *
        endPropensityCondExp esys P m ω * (1 - endPropensityCondExp esys P m ω) *
        varCondExpYend esys P (mimickingHYendParam esys γ ψStar) m ω ∂P := by
  let H := mimickingHYendParam esys γ ψStar
  let e_m := outcomeCondExpYend esys P γ ψStar m
  let p_m := endPropensityCondExp esys P m
  let p_c : Ω → ℝ := fun ω ↦ clampUnitYend (p_m ω)
  let μ := P.restrict (esys.overlineAZero m)
  have hm_s := esys.sigmaG_le m _ (esys.measurableSet_overlineAZero_sigmaG m)
  have hmLA_le : esys.sigmaL m ⊔ MeasurableSpace.comap (esys.A m) inferInstance ≤
      ‹MeasurableSpace Ω› :=
    sup_le (esys.sigmaL_le m) (esys.measurable_A m).comap_le
  obtain ⟨C1, hC1⟩ := hq₁_b; obtain ⟨C2, hC2⟩ := hq₂_b
  let c : Ω → ℝ := fun ω ↦ q₁ m (esys.histL m ω) i * q₂ m (esys.histL m ω) j
  have hc_mL : StronglyMeasurable[esys.sigmaL m] c :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.measurable.comp
        (hq₁_m.comp (Measurable.of_comap_le le_rfl))).mul
      ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp
        (hq₂_m.comp (Measurable.of_comap_le le_rfl)))).stronglyMeasurable
  have hc_bdd : ∀ᵐ ω ∂μ, |c ω| ≤ max C1 0 * max C2 0 := by
    filter_upwards [hC1, hC2] with ω h1 h2
    rw [abs_mul]
    exact mul_le_mul ((PiLp.norm_apply_le _ i).trans (h1.trans (le_max_left _ _)))
      ((PiLp.norm_apply_le _ j).trans (h2.trans (le_max_left _ _))) (abs_nonneg _)
      (by positivity)
  let W : Ω → ℝ := fun ω ↦ c ω * (boolInd (esys.A m ω) - p_c ω) ^ 2
  have hpc_mL : StronglyMeasurable[esys.sigmaL m] p_c :=
    (measurable_clampUnit_endPropensity esys P m).stronglyMeasurable
  have hW_mLA :
      StronglyMeasurable[esys.sigmaL m ⊔ MeasurableSpace.comap (esys.A m) inferInstance] W := by
    have hc_mLA :
        StronglyMeasurable[esys.sigmaL m ⊔ MeasurableSpace.comap (esys.A m) inferInstance] c :=
      hc_mL.mono le_sup_left
    have hpc_mLA :
        Measurable[esys.sigmaL m ⊔ MeasurableSpace.comap (esys.A m) inferInstance] p_c :=
      hpc_mL.measurable.mono le_sup_left le_rfl
    have hA_mLA :
        Measurable[esys.sigmaL m ⊔ MeasurableSpace.comap (esys.A m) inferInstance]
          (fun ω ↦ boolInd (esys.A m ω)) :=
      @measurable_boolInd Ω (esys.sigmaL m ⊔ MeasurableSpace.comap (esys.A m) inferInstance)
        (esys.A m) (Measurable.of_comap_le le_sup_right)
    exact hc_mLA.mul ((hA_mLA.sub hpc_mLA).pow_const 2).stronglyMeasurable
  have hW_bdd : ∀ᵐ ω ∂μ, ‖W ω‖ ≤ max C1 0 * max C2 0 := hc_bdd.mono fun ω hω ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_sq]
    have hsq1 : (boolInd (esys.A m ω) - p_c ω) ^ 2 ≤ 1 := by
      have hab := abs_le.mp (abs_boolInd_sub_clampUnitYend_le_one (esys.A m ω) (p_m ω))
      nlinarith
    exact (mul_le_mul hω hsq1 (sq_nonneg _) (by positivity)).trans_eq (mul_one _)
  have hLHS : (fun ω ↦ ((esys.overlineAZero m).indicator fun ω' ↦ ((H ω' - outcomeCondExpYendFn
      esys P γ ψStar m (esys.histL m ω')) * (boolInd (esys.A m ω') -
      pMod m (esys.histL m ω'))) • q₁ m (esys.histL m ω')) ω i *
      ((esys.overlineAZero m).indicator fun ω' ↦ ((H ω' - outcomeCondExpYendFn esys P γ ψStar m
        (esys.histL m ω')) * (boolInd (esys.A m ω') - pMod m (esys.histL m ω'))) •
        q₂ m (esys.histL m ω')) ω j) =ᵐ[P] (esys.overlineAZero m).indicator fun ω ↦
      W ω * (H ω - e_m ω) ^ 2 := by
    filter_upwards [(ae_restrict_iff' hm_s).mp
      (clampUnit_endPropensity_ae_eq esys hm hpMod_m)] with ω hω
    by_cases hmem : ω ∈ esys.overlineAZero m
    · have hem : outcomeCondExpYendFn esys P γ ψStar m (esys.histL m ω) = e_m ω :=
        congrFun (outcomeCondExpYend_eq_comp esys P γ ψStar m).symm ω
      simp only [Set.indicator_of_mem hmem, W, c, PiLp.smul_apply, smul_eq_mul, hem, hω hmem]
      ring
    · simp [Set.indicator_of_notMem hmem]
  have he_m_lp : MemLp e_m 2 μ := MemLp.condExp one_le_two (hH_lp.restrict _)
  have hsq_int : Integrable (fun ω ↦ (H ω - e_m ω) ^ 2) μ :=
    ((hH_lp.restrict _).sub he_m_lp).integrable_sq
  have hW_sq_int : Integrable (fun ω ↦ W ω * (H ω - e_m ω) ^ 2) μ :=
    hsq_int.bdd_mul (hW_mLA.mono hmLA_le).aestronglyMeasurable hW_bdd
  have hce_sq : μ[fun ω ↦ (H ω - e_m ω) ^ 2 |
      esys.sigmaL m ⊔ MeasurableSpace.comap (esys.A m) inferInstance] =ᵐ[μ]
      varCondExpYend esys P H m := by
    have he_m_mLA : AEStronglyMeasurable[esys.sigmaL m ⊔ MeasurableSpace.comap (esys.A m)
        inferInstance] e_m μ :=
      ((stronglyMeasurable_condExp (m := esys.sigmaL m) (μ := μ)
        (f := H)).mono (le_sup_left : esys.sigmaL m ≤ esys.sigmaL m ⊔
          MeasurableSpace.comap (esys.A m) inferInstance)).aestronglyMeasurable
    have hpy := condExp_sub_sq_ae_eq hmLA_le (hH_lp.restrict _) he_m_lp he_m_mLA
    have hce_la := condExpOn_sigmaLA_mimickingHYend_ae_eq_outcomeCondExpYend esys hcons hnuc hmod
      hγ_meas hm hY0_int (fun j _ hjK ↦ hYm_int j hjK) (hH_lp.integrable one_le_two)
    have hv_eq := (isHomoscedasticYend_iff_condVar_eq esys hcons hnuc hmod hγ_meas hY0_int
      (fun j hjK ↦ hYm_int j hjK) hH_lp).mp hHH m hm
    filter_upwards [hpy, hce_la, hv_eq] with ω hp hla hv
    change μ[(H - e_m) ^ 2 | esys.sigmaL m ⊔ MeasurableSpace.comap (esys.A m) inferInstance] ω =
      Var[H; μ | esys.sigmaL m ⊔ MeasurableSpace.comap (esys.A m) inferInstance] ω +
      (μ[H | esys.sigmaL m ⊔ MeasurableSpace.comap (esys.A m) inferInstance] ω - e_m ω) ^ 2 at hp
    change μ[H | esys.sigmaL m ⊔ MeasurableSpace.comap (esys.A m) inferInstance] ω = e_m ω at hla
    change _ = varCondExpYend esys P H m ω at hv
    change μ[(H - e_m) ^ 2 | esys.sigmaL m ⊔ MeasurableSpace.comap (esys.A m) inferInstance] ω = _
    rw [hp, hla, sub_self, zero_pow two_ne_zero, add_zero, hv]
  have hstep1 : ∫ ω, W ω * (H ω - e_m ω) ^ 2 ∂μ =
      ∫ ω, (c ω * varCondExpYend esys P H m ω) * (boolInd (esys.A m ω) - p_c ω) ^ 2 ∂μ := by
    rw [show (fun ω ↦ W ω * (H ω - e_m ω) ^ 2) = W * fun ω ↦ (H ω - e_m ω) ^ 2 from rfl,
      ← integral_condExp hmLA_le,
      integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hW_mLA hW_sq_int hsq_int)]
    refine integral_congr_ae (hce_sq.mono fun ω hω ↦ ?_)
    simp only [Pi.mul_apply, W, hω]; ring
  let g : Ω → ℝ := fun ω ↦ c ω * varCondExpYend esys P H m ω
  have hg_mL : StronglyMeasurable[esys.sigmaL m] g := hc_mL.mul stronglyMeasurable_condVar
  have hg_int : Integrable g μ := integrable_condVar.bdd_mul
    (hc_mL.mono (esys.sigmaL_le m)).aestronglyMeasurable (hc_bdd.mono fun ω hω ↦ by
      simpa [Real.norm_eq_abs] using hω)
  have hg1_mL : StronglyMeasurable[esys.sigmaL m] (fun ω ↦ g ω * (1 - 2 * p_c ω)) :=
    hg_mL.mul (stronglyMeasurable_const.sub (stronglyMeasurable_const.mul hpc_mL))
  have h12_bdd : ∀ ω, |1 - 2 * p_c ω| ≤ 1 := fun ω ↦ by
    have hp := clampUnitYend_mem_Icc (p_m ω)
    dsimp only [p_c]; rw [abs_le]; constructor <;> linarith [hp.1, hp.2]
  have hA_int : Integrable (fun ω ↦ boolInd (esys.A m ω)) μ :=
    Integrable.of_bound (measurable_boolInd (esys.measurable_A m)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by cases esys.A m ω <;> simp [boolInd_def])
  have hg1_int : Integrable (fun ω ↦ g ω * (1 - 2 * p_c ω)) μ :=
    (hg_int.bdd_mul ((stronglyMeasurable_const.sub (stronglyMeasurable_const.mul hpc_mL)).mono
        (esys.sigmaL_le m)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using h12_bdd ω)).congr
      (Eventually.of_forall fun ω ↦ by simp only [Pi.sub_apply, Pi.mul_apply]; ring)
  have hg1A_int : Integrable (fun ω ↦ (g ω * (1 - 2 * p_c ω)) * boolInd (esys.A m ω)) μ :=
    (hg1_int.bdd_mul (measurable_boolInd (esys.measurable_A m)).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (boolInd_nonneg _)]; exact boolInd_le_one _)).congr
      (Eventually.of_forall fun ω ↦ by dsimp only; ring)
  have hgp_int : Integrable (fun ω ↦ g ω * p_c ω ^ 2) μ := by
    have hp2_m : AEStronglyMeasurable (fun ω ↦ p_c ω ^ 2) μ :=
      ((hpc_mL.mono (esys.sigmaL_le m)).measurable.pow_const 2).aestronglyMeasurable
    refine (hg_int.bdd_mul (c := 1) hp2_m (Eventually.of_forall fun ω ↦ ?_)).congr
      (Eventually.of_forall fun ω ↦ by dsimp only; ring)
    have hp := clampUnitYend_mem_Icc (p_m ω)
    dsimp only [p_c]; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith [hp.1, hp.2]
  have hsplit : (fun ω ↦ g ω * (boolInd (esys.A m ω) - p_c ω) ^ 2) = fun ω ↦
      (g ω * (1 - 2 * p_c ω)) * boolInd (esys.A m ω) + g ω * p_c ω ^ 2 := funext fun ω ↦ by
    have hsq := boolInd_sq (esys.A m ω)
    calc g ω * (boolInd (esys.A m ω) - p_c ω) ^ 2
        = g ω * ((boolInd (esys.A m ω)) ^ 2 - 2 * p_c ω * boolInd (esys.A m ω) + p_c ω ^ 2) :=
          by ring
      _ = g ω * (boolInd (esys.A m ω) - 2 * p_c ω * boolInd (esys.A m ω) + p_c ω ^ 2) :=
          by rw [hsq]
      _ = (g ω * (1 - 2 * p_c ω)) * boolInd (esys.A m ω) + g ω * p_c ω ^ 2 := by ring
  rw [integral_congr_ae hLHS, integral_indicator hm_s]
  change ∫ ω, W ω * (H ω - e_m ω) ^ 2 ∂μ = _
  rw [hstep1, hsplit, integral_add hg1A_int hgp_int,
    show (fun ω ↦ (g ω * (1 - 2 * p_c ω)) * boolInd (esys.A m ω)) =
      (fun ω ↦ g ω * (1 - 2 * p_c ω)) * (fun ω ↦ boolInd (esys.A m ω)) from rfl,
    ← integral_condExp (esys.sigmaL_le m),
    integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hg1_mL hg1A_int hA_int)]
  rw [← integral_add (integrable_condExp.congr (condExp_mul_of_stronglyMeasurable_left hg1_mL
      hg1A_int hA_int)) hgp_int]
  refine integral_congr_ae ((endPropensityCondExp_mem_Icc_ae esys hm).mono fun ω hp ↦ ?_)
  have hpc_ω : p_c ω = p_m ω := by
    change clampUnitYend (p_m ω) = p_m ω
    rw [clampUnitYend_def, min_eq_right hp.2, max_eq_right hp.1]
  simp only [Pi.mul_apply]; change (g ω * (1 - 2 * p_c ω)) * p_m ω + g ω * p_c ω ^ 2 = _
  rw [hpc_ω]; simp only [g, c, p_m]; ring

/-- Cross second-moment identity for `estGStarYendCrossMatrix` under homoscedasticity,
consistency, no unmeasured confounding, and correct model specification. -/
theorem estGStarYendCrossMatrix_eq [StandardBorelSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {γ : EuclideanSpace ℝ (Fin p) → ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
    {pMod : ∀ m : ℕ, (Fin (m + 1) → Cov) → ℝ}
    {q₁ q₂ : ∀ m : ℕ, (Fin (m + 1) → Cov) → EuclideanSpace ℝ (Fin p)}
    {ψStar : EuclideanSpace ℝ (Fin p)} (hcons : IsConsistentYend esys)
    (hnuc : IsNoUnmeasuredConfoundingYend esys P) (hmod : IsCorrectSNMMModelYend esys P γ ψStar)
    (hpMod : IsCorrectPropensityModelYend esys P pMod)
    (hHH : IsHomoscedasticYend esys P (mimickingHYendParam esys γ ψStar))
    (hγ_meas : ∀ m ≤ K, Measurable (γ ψStar m))
    (hq₁_meas : ∀ m ≤ K, Measurable (q₁ m))
    (hq₁_bdd : ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      ‖q₁ m (esys.histL m ω)‖ ≤ C)
    (hq₂_meas : ∀ m ≤ K, Measurable (q₂ m))
    (hq₂_bdd : ∀ m ≤ K, ∃ C : ℝ, ∀ᵐ ω ∂(P.restrict (esys.overlineAZero m)),
      ‖q₂ m (esys.histL m ω)‖ ≤ C)
    (hY0_int : Integrable esys.Y0 P) (hYm_int : ∀ m ≤ K, Integrable (esys.Ym m) P)
    (hH_lp : MemLp (mimickingHYendParam esys γ ψStar) 2 P) (i j : Fin p) :
    estGStarYendCrossMatrix esys P γ pMod q₁ q₂ ψStar i j =
      ∑ m ∈ Finset.range (K + 1), ∫ ω in esys.overlineAZero m,
        q₁ m (esys.histL m ω) i * q₂ m (esys.histL m ω) j * endPropensityCondExp esys P m ω *
          (1 - endPropensityCondExp esys P m ω) *
          varCondExpYend esys P (mimickingHYendParam esys γ ψStar) m ω ∂P := by
  let f₁ : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun m ω ↦ ((esys.overlineAZero m).indicator
    fun ω' ↦ ((mimickingHYendParam esys γ ψStar ω' - outcomeCondExpYendFn esys P γ ψStar m
      (esys.histL m ω')) * (boolInd (esys.A m ω') - pMod m (esys.histL m ω'))) •
      q₁ m (esys.histL m ω')) ω
  let f₂ : ℕ → Ω → EuclideanSpace ℝ (Fin p) := fun m ω ↦ ((esys.overlineAZero m).indicator
    fun ω' ↦ ((mimickingHYendParam esys γ ψStar ω' - outcomeCondExpYendFn esys P γ ψStar m
      (esys.histL m ω')) * (boolInd (esys.A m ω') - pMod m (esys.histL m ω'))) •
      q₂ m (esys.histL m ω')) ω
  have hf₁_lp : ∀ m ≤ K, MemLp (fun ω ↦ f₁ m ω i) 2 P := fun m hm ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).comp_memLp' (memLp_estFnGStarYend_term esys hm (hpMod m hm)
      hγ_meas (hq₁_meas m hm) (hq₁_bdd m hm) hH_lp)
  have hf₂_lp : ∀ t ≤ K, MemLp (fun ω ↦ f₂ t ω j) 2 P := fun t ht ↦
    (EuclideanSpace.proj (𝕜 := ℝ) j).comp_memLp' (memLp_estFnGStarYend_term esys ht (hpMod t ht)
      hγ_meas (hq₂_meas t ht) (hq₂_bdd t ht) hH_lp)
  have hprod_int : ∀ m ∈ Finset.range (K + 1), ∀ t ∈ Finset.range (K + 1),
      Integrable (fun ω ↦ f₁ m ω i * f₂ t ω j) P := fun m hm t ht ↦
    (hf₁_lp m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))).integrable_mul
      (hf₂_lp t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)))
  rw [estGStarYendCrossMatrix_apply, show (fun ω ↦ estFnGStarYend esys P γ pMod q₁ ψStar ω i *
      estFnGStarYend esys P γ pMod q₂ ψStar ω j) = fun ω ↦ ∑ m ∈ Finset.range (K + 1),
      ∑ t ∈ Finset.range (K + 1), f₁ m ω i * f₂ t ω j from funext fun ω ↦ by
    simp only [estFnGStarYend_def, estFnGStarModelYend_def, WithLp.ofLp_sum, Finset.sum_apply, f₁,
      f₂, Finset.sum_mul_sum]]
  rw [integral_finsetSum _ fun m hm ↦ integrable_finsetSum _ (hprod_int m hm)]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  rw [integral_finsetSum _ (hprod_int m hm), Finset.sum_eq_single m (fun t ht hne ↦ ?_)
    (fun hnot ↦ absurd hm hnot)]
  · exact diag_term_eq esys hmK hcons hnuc hmod (hpMod m hmK) hHH hγ_meas (hq₁_meas m hmK)
      (hq₁_bdd m hmK) (hq₂_meas m hmK) (hq₂_bdd m hmK) hY0_int hYm_int hH_lp i j
  · have htK := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rcases lt_or_gt_of_ne hne with htm | hmt
    · exact cross_term_eq_zero_of_lt esys htm hmK hcons hnuc hmod (hpMod m hmK) (hpMod t htK) hHH
        hγ_meas (hq₁_meas m hmK) (hq₁_bdd m hmK) (hq₂_meas t htK) (hq₂_bdd t htK) hY0_int
        hYm_int hH_lp i j
    · simp_rw [mul_comm (f₁ m _ i) (f₂ t _ j)]
      exact cross_term_eq_zero_of_lt esys hmt htK hcons hnuc hmod (hpMod t htK) (hpMod m hmK) hHH
        hγ_meas (hq₂_meas t htK) (hq₂_bdd t htK) (hq₁_meas m hmK) (hq₁_bdd m hmK) hY0_int
        hYm_int hH_lp j i

end OptimalEstimatingEquationsYend

end Papers.arxiv_2106_12677
end
