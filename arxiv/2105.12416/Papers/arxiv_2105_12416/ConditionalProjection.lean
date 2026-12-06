module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Lanconelli, Ramiro Scorolli, "A
   small time approximation for the solution to the Zakai Equation", arXiv:2105.12416,
   https://arxiv.org/abs/2105.12416, DOI: https://doi.org/10.1007/s11118-021-09950-z. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_12416.FilteringSetup
public import Papers.arxiv_2105_12416.WienerExponentialEstimate
public import PaperLib.Probability.StochasticCalculus.Filtering.ZakaiFeynmanKac
public import PaperLib.Probability.StochasticDifferentialEquation.FeynmanKacCauchy

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import PaperLib.Probability.StochasticIntegration.WienerIntegral.IntegrationByParts

/-!
# Zakai SPDE Existence, Rescaled Kolmogorov Feynman–Kac Formula, and Conditional Projection

Formalizes the observation filtration and Zakai SPDE existence (Eq. (1.1)), the
auxiliary adjoint Itô diffusion (Eq. (2.2)) and rescaled degenerate Kolmogorov Feynman–Kac
representation (Eq. (2.3)), and the conditional expectation projection identity of
Remark 1.4 (`main.tex:223`) from Lanconelli and Scorolli (`arXiv:2105.12416v1`).

## Main declarations

* `Papers.arxiv_2105_12416.Assumption1.isRegularZakaiData`,
  `FilteringSystem.obsCentered`, `FilteringSystem.obsFiltration`,
  `FilteringSystem.obsFiltration_eq_iSup_observationProcess`,
  `FilteringSystem.indepFun_obsCentered_signalBrownian`,
  `FilteringSystem.exists_zakai_solution`, `FilteringSystem.exists_obsFiltration_zakai_solution`.
* `Papers.arxiv_2105_12416.exists_adjoint_sde_family`,
  `Papers.arxiv_2105_12416.kolmogorov_rescaled_feynmanKac_eq`.
* `Papers.arxiv_2105_12416.zakai_condExp_given_obsIncrement`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2105.12416v1`):
* Section 1 (`main.tex:108-110`, `124`, `159-165`): Eq. (1.1), `\mathcal{F}^Y_t`, and
  Girsanov decoupling of `Y_t - y₀` and `B`.
* Remark 1.4 (`main.tex:221-225`): `zakai_condExp_given_obsIncrement`.
* Section 2 (`main.tex:267-278`, Eq. (2.2), Eq. (2.3)): `exists_adjoint_sde_family`,
  `kolmogorov_rescaled_feynmanKac_eq`.
-/

public section

namespace Papers.arxiv_2105_12416

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Set Real Filter Finset TauCeti
  TauCeti.Probability
open scoped Matrix ENNReal NNReal Topology InnerProductSpace

/-! ### 1. Regularity Bridges, Observation Filtration, and Zakai Solution Existence -/

section RegularityAndObservationFiltration

variable {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
  {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {u₀ h : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : ℝ}

/-- Agreement between `coordPartial` and `eucCoordPartial`. -/
theorem coordPartial_eq_eucCoordPartial (i : Fin d) (φ : EuclideanSpace ℝ (Fin d) → ℝ) :
    coordPartial i φ = eucCoordPartial i φ := by
  ext x; rw [coordPartial_apply, eucCoordPartial_apply]

/-- `Assumption1` implies `PaperLib.ProbabilityTheory.IsRegularZakaiData`. -/
theorem Assumption1.isRegularZakaiData (hA : Assumption1 d b σ u₀ h) :
    IsRegularZakaiData b σ u₀ h := by
  obtain ⟨μ₁, μ₂, hell0⟩ := hA.elliptic
  rw [isUniformlyElliptic_iff] at hell0
  rcases hell0 with ⟨hμ₁, hμ₁₂, hell⟩
  obtain ⟨B, hB_nn, hB⟩ := hA.coeff_bdd
  have ha_eq : ∀ (y : EuclideanSpace ℝ (Fin d)) (i j : Fin d),
      (σ y * (σ y)ᵀ) i j = diffusionMatrix σ y i j := fun y i j ↦ by rw [diffusionMatrix_def]
  rw [isRegularZakaiData_def]
  simp_rw [← coordPartial_eq_eucCoordPartial, ha_eq]
  refine ⟨⟨μ₁, μ₂, hμ₁, hμ₁₂.le, fun x z ↦ ?_⟩, hA.b_contDiff, hA.a_contDiff,
    ⟨B, hB_nn, fun x i ↦ ((hB x).1 i).1, fun x i k ↦ ((hB x).1 i).2.1 k,
      fun x i k l ↦ ((hB x).1 i).2.2.1 l k, fun x i k l m ↦ ((hB x).1 i).2.2.2 m l k,
      fun x i j ↦ ((hB x).2 i j).1, fun x i j k ↦ ((hB x).2 i j).2.1 k,
      fun x i j k l ↦ ((hB x).2 i j).2.2.1 l k,
      fun x i j k l m ↦ ((hB x).2 i j).2.2.2 m l k⟩,
    hA.σ_lipschitz, hA.u₀_meas, hA.u₀_bdd, hA.h_bdd, hA.h_lipschitz⟩
  have hnorm : ‖z‖ ^ 2 = ∑ i : Fin d, z.ofLp i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp_rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm]; exact hell x z

/-- Agreement between `signalGenerator` and `zakaiSignalGenerator`. -/
@[simp] theorem signalGenerator_eq_zakaiSignalGenerator :
    signalGenerator b σ = zakaiSignalGenerator b σ := by
  ext φ x
  simp [signalGenerator_apply, zakaiSignalGenerator_apply, diffusionMatrix_apply,
    Matrix.mul_apply, Matrix.transpose_apply, coordPartial_eq_eucCoordPartial,
    eucCoordPartial_def]

/-- Agreement between `adjointDrift` and `zakaiAdjointDrift`. -/
theorem adjointDrift_eq_zakaiAdjointDrift :
    adjointDrift b σ = zakaiAdjointDrift b σ := by
  ext x i
  simp [adjointDrift_apply, zakaiAdjointDrift_apply, diffusionMatrix_apply,
    Matrix.mul_apply, Matrix.transpose_apply, coordPartial_apply]

/-- Agreement between `adjointPotential` and `zakaiAdjointPotential`. -/
@[simp] theorem adjointPotential_eq_zakaiAdjointPotential :
    adjointPotential b σ = zakaiAdjointPotential b σ := by
  ext x
  simp [adjointPotential_apply, zakaiAdjointPotential_apply, diffusionMatrix_apply,
    Matrix.mul_apply, Matrix.transpose_apply, coordPartial_eq_eucCoordPartial,
    eucCoordPartial_def]

/-- Agreement between `formalAdjoint` and `zakaiFormalAdjoint`. -/
@[simp] theorem formalAdjoint_eq_zakaiFormalAdjoint :
    formalAdjoint b σ = zakaiFormalAdjoint b σ := by
  ext φ x
  rw [formalAdjoint_eq_principalAdjoint_add, principalAdjoint_apply, zakaiFormalAdjoint_apply,
    ← adjointDrift_eq_zakaiAdjointDrift, ← adjointPotential_eq_zakaiAdjointPotential]
  simp only [diffusionMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
    coordPartial_eq_eucCoordPartial, eucCoordPartial_def]

/-- Agreement between `formalAdjoint b σ` and `parabolicGenerator` with `(b⋆, σ, c)`. -/
theorem formalAdjoint_eq_parabolicGenerator (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    formalAdjoint b σ φ x =
      parabolicGenerator (adjointDrift b σ) σ (adjointPotential b σ) φ x := by
  rw [formalAdjoint_eq_principalAdjoint_add, principalAdjoint_apply, parabolicGenerator_apply]
  simp only [diffusionMatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
    coordPartial_eq_eucCoordPartial]

/-- Centered observation process `Y_t(ω) - y₀`. -/
noncomputable def FilteringSystem.obsCentered
    (sys : FilteringSystem d Ω P b σ u₀ h y₀) (t : ℝ≥0) (ω : Ω) : ℝ :=
  sys.observationProcess t ω - y₀

lemma FilteringSystem.obsCentered_def (sys : FilteringSystem d Ω P b σ u₀ h y₀) :
    sys.obsCentered = fun t ω ↦ sys.observationProcess t ω - y₀ := by rfl

@[simp, grind =] lemma FilteringSystem.obsCentered_apply
    (sys : FilteringSystem d Ω P b σ u₀ h y₀) (t : ℝ≥0) (ω : Ω) :
    sys.obsCentered t ω = sys.observationProcess t ω - y₀ := by rfl

/-- Strong measurability of each time marginal `sys.obsCentered t`. -/
theorem FilteringSystem.stronglyMeasurable_obsCentered
    (sys : FilteringSystem d Ω P b σ u₀ h y₀) (t : ℝ≥0) :
    StronglyMeasurable (sys.obsCentered t) :=
  let _ : MeasurableSpace Ω := mΩ
  ((sys.girsanov_decoupling.{_, 0}.2.2.1.adapted t).mono
    (sys.enlargedFiltration.le t) le_rfl).stronglyMeasurable

/-- Natural observation filtration `ℱ^Y_t = σ(Y_s : 0 ≤ s ≤ t)` generated by the observation
process (`main.tex:124`). -/
noncomputable def FilteringSystem.obsFiltration
    (sys : FilteringSystem d Ω P b σ u₀ h y₀) : Filtration ℝ≥0 mΩ :=
  let _ : MeasurableSpace Ω := mΩ
  Filtration.natural sys.obsCentered sys.stronglyMeasurable_obsCentered

lemma FilteringSystem.obsFiltration_def (sys : FilteringSystem d Ω P b σ u₀ h y₀) :
    sys.obsFiltration =
      let _ : MeasurableSpace Ω := mΩ
      Filtration.natural sys.obsCentered sys.stronglyMeasurable_obsCentered := by rfl

/-- The natural filtration of `Y_t - y₀` coincides identically with `σ(Y_s : 0 ≤ s ≤ t)`. -/
theorem FilteringSystem.obsFiltration_eq_iSup_observationProcess
    (sys : FilteringSystem d Ω P b σ u₀ h y₀) (t : ℝ≥0) :
    sys.obsFiltration t =
      ⨆ s ≤ t, MeasurableSpace.comap (sys.observationProcess s) inferInstance := by
  change (⨆ s ≤ t, MeasurableSpace.comap (sys.obsCentered s) inferInstance) = _
  refine iSup_congr fun s ↦ iSup_congr fun _ ↦ le_antisymm ?_ ?_
  · rw [show sys.obsCentered s = (fun r : ℝ ↦ r - y₀) ∘ sys.observationProcess s from rfl,
      ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_id.sub_const y₀).comap_le
  · have heq : sys.observationProcess s = (fun r : ℝ ↦ r + y₀) ∘ sys.obsCentered s := by
      ext ω; dsimp only [Function.comp_apply]; rw [FilteringSystem.obsCentered_apply]; ring
    rw [heq, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_id.add_const y₀).comap_le

/-- Under `sys.girsanovProb`, `Y_t - y₀` is a filtered pre-Brownian motion with respect to
`sys.obsFiltration`. -/
theorem FilteringSystem.hY_obsFiltration (sys : FilteringSystem d Ω P b σ u₀ h y₀) :
    TauCeti.Probability.IsFilteredPreBrownianReal sys.obsFiltration
      sys.obsCentered sys.girsanovProb :=
  let _ : MeasurableSpace Ω := mΩ
  (sys.girsanov_decoupling.{_, 0}).2.2.1.toIsPreBrownianReal.isFilteredPreBrownianReal_natural
    sys.stronglyMeasurable_obsCentered

/-- Under `sys.girsanovProb`, `Y_t - y₀` is a filtered pre-Brownian motion with respect to
`sys.enlargedFiltration`. -/
theorem FilteringSystem.hY_enlargedFiltration (sys : FilteringSystem d Ω P b σ u₀ h y₀) :
    TauCeti.Probability.IsFilteredPreBrownianReal sys.enlargedFiltration
      sys.obsCentered sys.girsanovProb :=
  (sys.girsanov_decoupling.{_, 0}).2.2.1

/-- Almost-sure path continuity of `Y_t - y₀` under `sys.girsanovProb`. -/
theorem FilteringSystem.ae_continuous_obsCentered (sys : FilteringSystem d Ω P b σ u₀ h y₀) :
    ∀ᵐ ω ∂sys.girsanovProb, Continuous (fun t ↦ sys.obsCentered t ω) :=
  (sys.girsanov_decoupling.{_, 0}).2.2.2.1.2

/-- Under `sys.girsanovProb`, `Y_t - y₀` is a 1D Brownian motion independent of the `d`-dimensional
signal Brownian motion `B`, which preserves its `P`-law (`main.tex:163`). -/
theorem FilteringSystem.indepFun_obsCentered_signalBrownian
    (sys : FilteringSystem d Ω P b σ u₀ h y₀) :
    IsBrownianReal sys.obsCentered sys.girsanovProb ∧
      sys.girsanovProb.map (fun ω (k : Fin d) (t : ℝ≥0) ↦ sys.B k t ω) =
        P.map (fun ω (k : Fin d) (t : ℝ≥0) ↦ sys.B k t ω) ∧
      IndepFun (fun ω (t : ℝ≥0) ↦ sys.obsCentered t ω)
        (fun ω (k : Fin d) (t : ℝ≥0) ↦ sys.B k t ω) sys.girsanovProb := by
  have hcoord : ∀ (k : Fin d) (t : ℝ≥0), Measurable[sys.sigSigmaAlg] (sys.B k t) := fun k t ↦
    ((sys.hB.coord_isFilteredPreBrownianReal k).adapted t).mono (sys.le_sigSigmaAlg t) le_rfl
  have hmB : Measurable[sys.sigSigmaAlg] (fun ω (k : Fin d) (t : ℝ≥0) ↦ sys.B k t ω) := by
    let _ : MeasurableSpace Ω := sys.sigSigmaAlg
    exact measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun t ↦ hcoord k t
  exact ⟨(sys.girsanov_decoupling.{_, 0}).2.2.2.1,
    sys.girsanov_decoupling.2.2.2.2.1 _ hmB⟩

/-- Existence of a jointly measurable weak solution of the Zakai SPDE (Eq. (1.1)) on any
filtration `ℱY` under which `Y_t - y₀` is a filtered pre-Brownian motion under `ℙ₁`. -/
theorem FilteringSystem.exists_zakai_solution (sys : FilteringSystem d Ω P b σ u₀ h y₀)
    {ℱY : Filtration ℝ≥0 mΩ}
    (hY₁ : TauCeti.Probability.IsFilteredPreBrownianReal ℱY sys.obsCentered sys.girsanovProb) :
    ∃ u : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Ω → ℝ,
      IsMeasurableZakaiSPDESolution ℱY sys.obsCentered sys.girsanovProb hY₁ b σ u₀ h u :=
  kunita_pardoux_zakai_exists ℱY sys.obsCentered sys.girsanovProb hY₁
    sys.ae_continuous_obsCentered sys.assumption.isRegularZakaiData

/-- Existence of an `ℱ^Y_t`-adapted jointly measurable weak solution of the Zakai SPDE
(Eq. (1.1)). -/
theorem FilteringSystem.exists_obsFiltration_zakai_solution
    (sys : FilteringSystem d Ω P b σ u₀ h y₀) :
    ∃ u : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Ω → ℝ,
      IsMeasurableZakaiSPDESolution sys.obsFiltration sys.obsCentered sys.girsanovProb
        sys.hY_obsFiltration b σ u₀ h u :=
  sys.exists_zakai_solution sys.hY_obsFiltration

end RegularityAndObservationFiltration

/-! ### 2. Auxiliary Adjoint Diffusion and Rescaled Kolmogorov Feynman–Kac Formula -/

section FeynmanKacRepresentations

private lemma isFilteredIndepPreBrownian_aux (d : ℕ) :
    IsFilteredIndepPreBrownian (multiWienerFiltration (Fin d))
      (multiWienerCoord (κ := Fin d)) (multiWienerMeasure (Fin d)) := by
  refine isFilteredIndepPreBrownian_iff.mpr
    ⟨inferInstance, fun k ↦ (isFilteredPreBrownianReal_multiWienerCoord k).toIsPreBrownianReal,
      adapted_multiWienerCoord, fun s t hst ↦ ⟨iIndepFun_sub_multiWienerCoord, ?_⟩⟩
  have hcomap : MeasurableSpace.comap
      (fun (ω : MultiWienerSpace (Fin d)) (k : Fin d) ↦
        multiWienerCoord k t ω - multiWienerCoord k s ω) inferInstance =
      ⨆ k : Fin d, MeasurableSpace.comap
        (multiWienerCoord (κ := Fin d) k t - multiWienerCoord k s) inferInstance := by
    change MeasurableSpace.comap _ MeasurableSpace.pi = _
    rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    exact iSup_congr fun k ↦ by rw [MeasurableSpace.comap_comp]; rfl
  rw [hcomap]; exact indep_iSup_comap_sub_multiWienerFiltration hst

/-- Existence of the auxiliary `d`-dimensional Itô diffusion family `ξ^x` solving
`dξ^x_s = b⋆(ξ^x_s) ds + σ(ξ^x_s) dB̂_s`, `ξ^x_0 = x` (Eq. (2.2), `main.tex:273`) on canonical
Wiener space `MultiWienerSpace (Fin d)`. -/
theorem exists_adjoint_sde_family {d : ℕ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u₀ h : EuclideanSpace ℝ (Fin d) → ℝ} (hA : Assumption1 d b σ u₀ h) :
    ∃ (hB₀ : IsFilteredIndepPreBrownian (multiWienerFiltration (Fin d))
        (multiWienerCoord (κ := Fin d)) (multiWienerMeasure (Fin d)))
      (ξ : EuclideanSpace ℝ (Fin d) → ℝ≥0 → MultiWienerSpace (Fin d) →
        EuclideanSpace ℝ (Fin d)),
      (∀ k : Fin d, ∀ᵐ ω₀ ∂(multiWienerMeasure (Fin d)),
        Continuous (fun t ↦ multiWienerCoord k t ω₀)) ∧
      ∀ x : EuclideanSpace ℝ (Fin d),
        IsMultiItoSDESolution (multiWienerFiltration (Fin d))
          (multiWienerCoord (κ := Fin d)) (multiWienerMeasure (Fin d))
          (fun k ↦ hB₀.coord_isFilteredPreBrownianReal k) (adjointDrift b σ) σ (fun _ ↦ x)
          (ξ x) := by
  let hB₀ := isFilteredIndepPreBrownian_aux d
  have hB₀_cont : ∀ k : Fin d, ∀ᵐ ω₀ ∂(multiWienerMeasure (Fin d)),
      Continuous (fun t ↦ multiWienerCoord k t ω₀) :=
    fun k ↦ .of_forall (continuous_multiWienerCoord k)
  have hlip : ∃ L : ℝ, 0 ≤ L ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
      ‖adjointDrift b σ x - adjointDrift b σ y‖ ≤ L * ‖x - y‖ ∧
        ∀ i k : Fin d, |σ x i k - σ y i k| ≤ L * ‖x - y‖ := by
    simpa only [← adjointDrift_eq_zakaiAdjointDrift] using
      hA.isRegularZakaiData.adjoint_sde_lipschitz
  obtain ⟨ξ, hξ⟩ := exists_family_isMultiItoSDESolution_of_lipschitz
    (multiWienerFiltration (Fin d)) (multiWienerCoord (κ := Fin d)) (multiWienerMeasure (Fin d))
    (fun k ↦ hB₀.coord_isFilteredPreBrownianReal k) hB₀_cont (adjointDrift b σ) σ hlip
  exact ⟨hB₀, ξ, hB₀_cont, hξ⟩

/-- Rescaled degenerate Kolmogorov Feynman–Kac formula (Eq. (2.3), `main.tex:268-278`):
for any classical solution `v` of Eq. (1.7) on `[0, T]` (`0 < T`),
`exp(y² / (2T)) * v(T, x, y)` equals the auxiliary expectation of
`u₀(ξ^x_T) exp(∫₀ᵀ c(ξ^x_s) ds) exp(y (∫₀ᵀ h(ξ^x_s) ds) / T - (∫₀ᵀ h(ξ^x_s) ds)² / (2T))`. -/
theorem kolmogorov_rescaled_feynmanKac_eq {d : ℕ} {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {ℱ₀ : Filtration ℝ≥0 mΩ₀} {B₀ : Fin d → ℝ≥0 → Ω₀ → ℝ} {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] (hB₀ : IsFilteredIndepPreBrownian ℱ₀ B₀ P₀)
    (hB₀_cont : ∀ k : Fin d, ∀ᵐ ω₀ ∂P₀, Continuous (fun t ↦ B₀ k t ω₀))
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u₀ h : EuclideanSpace ℝ (Fin d) → ℝ} (hA : Assumption1 d b σ u₀ h)
    {T : ℝ≥0} (hT : 0 < (T : ℝ)) {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hv : IsKolmogorovCauchySolution b σ u₀ h (T : ℝ) v)
    {x : EuclideanSpace ℝ (Fin d)} {ξ : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hξ : IsMultiItoSDESolution ℱ₀ B₀ P₀
      (fun k ↦ hB₀.coord_isFilteredPreBrownianReal k) (adjointDrift b σ) σ (fun _ ↦ x) ξ)
    (y : ℝ) :
    Integrable (fun ω₀ ↦ u₀ (ξ T ω₀) *
        Real.exp (∫ s in (0 : ℝ)..(T : ℝ), adjointPotential b σ (ξ s.toNNReal ω₀)) *
        Real.exp (y * (∫ s in (0 : ℝ)..(T : ℝ), h (ξ s.toNNReal ω₀)) / (T : ℝ) -
          (∫ s in (0 : ℝ)..(T : ℝ), h (ξ s.toNNReal ω₀)) ^ 2 / (2 * (T : ℝ)))) P₀ ∧
      Real.exp (y ^ 2 / (2 * (T : ℝ))) * v (T : ℝ) x y =
        ∫ ω₀, u₀ (ξ T ω₀) *
          Real.exp (∫ s in (0 : ℝ)..(T : ℝ), adjointPotential b σ (ξ s.toNNReal ω₀)) *
          Real.exp (y * (∫ s in (0 : ℝ)..(T : ℝ), h (ξ s.toNNReal ω₀)) / (T : ℝ) -
            (∫ s in (0 : ℝ)..(T : ℝ), h (ξ s.toNNReal ω₀)) ^ 2 / (2 * (T : ℝ))) ∂P₀ := by
  obtain ⟨L_sde, hLsde_nn, hLsde⟩ := hA.isRegularZakaiData.adjoint_sde_lipschitz
  obtain ⟨L_h, _, hLh⟩ := hA.h_lipschitz
  have hlip_all : ∃ L : ℝ, 0 ≤ L ∧ ∀ x₁ x₂ : EuclideanSpace ℝ (Fin d),
      ‖adjointDrift b σ x₁ - adjointDrift b σ x₂‖ ≤ L * ‖x₁ - x₂‖ ∧
        (∀ i k : Fin d, |σ x₁ i k - σ x₂ i k| ≤ L * ‖x₁ - x₂‖) ∧
        |h x₁ - h x₂| ≤ L * ‖x₁ - x₂‖ :=
    ⟨max L_sde L_h, le_max_of_le_left hLsde_nn, fun x₁ x₂ ↦
      ⟨by rw [adjointDrift_eq_zakaiAdjointDrift]
          exact ((hLsde x₁ x₂).1).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
        fun i k ↦ ((hLsde x₁ x₂).2 i k).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
        (hLh x₁ x₂).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩⟩
  have hpde' : ∀ t ∈ Ioc 0 (T : ℝ), ∀ z w, deriv (fun s ↦ v s z w) t =
      parabolicGenerator (adjointDrift b σ) σ (adjointPotential b σ) (fun q ↦ v t q w) z -
        h z * deriv (fun r ↦ v t z r) w := fun t ht z w ↦ by
    rw [← formalAdjoint_eq_parabolicGenerator]; exact hv.pde t ht z w
  have hv_dx : ∀ i : Fin d, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
      eucCoordPartial i (fun z ↦ v p.1 z p.2.2) p.2.1) (Ioc 0 (T : ℝ) ×ˢ univ ×ˢ univ) :=
    fun i ↦ by simpa only [← coordPartial_eq_eucCoordPartial] using hv.continuousOn_coordPartial i
  have hv_dx2 : ∀ i j : Fin d, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
      eucCoordPartial i (eucCoordPartial j (fun z ↦ v p.1 z p.2.2)) p.2.1)
      (Ioc 0 (T : ℝ) ×ˢ univ ×ˢ univ) := fun i j ↦ by
    simpa only [← coordPartial_eq_eucCoordPartial] using hv.continuousOn_coordPartial2 i j
  have hv_dxdy : ∀ i : Fin d, ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) × ℝ ↦
      eucCoordPartial i (fun z ↦ deriv (fun r ↦ v p.1 z r) p.2.2) p.2.1)
      (Ioc 0 (T : ℝ) ×ˢ univ ×ˢ univ) := fun i ↦ by
    simpa only [← coordPartial_eq_eucCoordPartial] using hv.continuousOn_mixed_partial i
  obtain ⟨hint_raw, hv_eq⟩ := feynman_kac_degenerate_kolmogorov hB₀ hB₀_cont hT
    hv.continuousOn_v hv.contDiff_space hv.differentiableAt_time hv.continuousOn_deriv_time
    hv.continuousOn_deriv_obs hv.continuousOn_deriv2_obs hv_dx hv_dx2 hv_dxdy
    hv.quad_growth hpde' hv.init hlip_all hA.continuous_adjointPotential
    hA.adjointPotential_bdd y hξ le_rfl
  have hpt : ∀ ω₀ : Ω₀,
      Real.exp (y ^ 2 / (2 * (T : ℝ))) *
        (u₀ (ξ T ω₀) *
          Real.exp (-(y - ∫ s in (0 : ℝ)..(T : ℝ), h (ξ s.toNNReal ω₀)) ^ 2 / (2 * (T : ℝ))) *
          Real.exp (∫ s in (0 : ℝ)..(T : ℝ), adjointPotential b σ (ξ s.toNNReal ω₀))) =
      u₀ (ξ T ω₀) *
        Real.exp (∫ s in (0 : ℝ)..(T : ℝ), adjointPotential b σ (ξ s.toNNReal ω₀)) *
        Real.exp (y * (∫ s in (0 : ℝ)..(T : ℝ), h (ξ s.toNNReal ω₀)) / (T : ℝ) -
          (∫ s in (0 : ℝ)..(T : ℝ), h (ξ s.toNNReal ω₀)) ^ 2 / (2 * (T : ℝ))) := fun ω₀ ↦ by
    set I : ℝ := ∫ s in (0 : ℝ)..(T : ℝ), h (ξ s.toNNReal ω₀)
    have hexp : Real.exp (y ^ 2 / (2 * (T : ℝ))) * Real.exp (-(y - I) ^ 2 / (2 * (T : ℝ))) =
        Real.exp (y * I / (T : ℝ) - I ^ 2 / (2 * (T : ℝ))) := by
      rw [← Real.exp_add]; congr 1; field_simp [hT.ne']; ring
    calc Real.exp (y ^ 2 / (2 * (T : ℝ))) *
          (u₀ (ξ T ω₀) * Real.exp (-(y - I) ^ 2 / (2 * (T : ℝ))) *
            Real.exp (∫ s in (0 : ℝ)..(T : ℝ), adjointPotential b σ (ξ s.toNNReal ω₀)))
      _ = u₀ (ξ T ω₀) *
            Real.exp (∫ s in (0 : ℝ)..(T : ℝ), adjointPotential b σ (ξ s.toNNReal ω₀)) *
            (Real.exp (y ^ 2 / (2 * (T : ℝ))) * Real.exp (-(y - I) ^ 2 / (2 * (T : ℝ)))) := by
              ring
      _ = u₀ (ξ T ω₀) *
            Real.exp (∫ s in (0 : ℝ)..(T : ℝ), adjointPotential b σ (ξ s.toNNReal ω₀)) *
            Real.exp (y * I / (T : ℝ) - I ^ 2 / (2 * (T : ℝ))) := by rw [hexp]
  refine ⟨(hint_raw.const_mul (Real.exp (y ^ 2 / (2 * (T : ℝ))))).congr (.of_forall hpt), ?_⟩
  rw [hv_eq, ← integral_const_mul]
  exact integral_congr_ae (.of_forall hpt)

end FeynmanKacRepresentations

/-! ### 3. Remark 1.4: Conditional Expectation Projection Identity -/

section ConditionalExpectationProjection

private lemma condExp_comap_ae_eq_of_ae_eq {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X₁ X₂ f : Ω → ℝ} {φ : ℝ → ℝ} (hX₁ : Measurable X₁) (hX₂ : Measurable X₂)
    (hX_eq : X₁ =ᵐ[μ] X₂) (hf : Integrable f μ) (hφ : Measurable φ)
    (hφX₂ : Integrable (fun ω ↦ φ (X₂ ω)) μ)
    (hce : μ[f | MeasurableSpace.comap X₁ inferInstance] =ᵐ[μ] fun ω ↦ φ (X₁ ω)) :
    μ[f | MeasurableSpace.comap X₂ inferInstance] =ᵐ[μ] fun ω ↦ φ (X₂ ω) := by
  have hm₁ : MeasurableSpace.comap X₁ inferInstance ≤ mΩ := hX₁.comap_le
  have hm₂ : MeasurableSpace.comap X₂ inferInstance ≤ mΩ := hX₂.comap_le
  have hsm₂ : StronglyMeasurable[MeasurableSpace.comap X₂ inferInstance] (fun ω ↦ φ (X₂ ω)) :=
    hφ.stronglyMeasurable.comp_measurable (Measurable.of_comap_le le_rfl)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm₂ hf (fun _ _ _ ↦ hφX₂.integrableOn)
    (fun s hs _ ↦ ?_) hsm₂.aestronglyMeasurable
  rcases hs with ⟨B, hB, rfl⟩
  have hind_eq : (X₂ ⁻¹' B).indicator (fun ω ↦ φ (X₂ ω)) =ᵐ[μ]
      (X₁ ⁻¹' B).indicator (fun ω ↦ φ (X₁ ω)) :=
    hX_eq.mono fun ω hω ↦ by
      by_cases hm : X₁ ω ∈ B <;> simp [Set.mem_preimage, ← hω, hm]
  have hf_ind_eq : (X₂ ⁻¹' B).indicator f =ᵐ[μ] (X₁ ⁻¹' B).indicator f :=
    hX_eq.mono fun ω hω ↦ by
      by_cases hm : X₁ ω ∈ B <;> simp [Set.mem_preimage, ← hω, hm]
  have hs₁ : MeasurableSet[MeasurableSpace.comap X₁ inferInstance] (X₁ ⁻¹' B) := ⟨B, hB, rfl⟩
  rw [← integral_indicator (hm₂ _ ⟨B, hB, rfl⟩), integral_congr_ae hind_eq,
    integral_indicator (hm₁ _ hs₁),
    setIntegral_congr_ae (hm₁ _ hs₁) (hce.symm.mono fun _ hω _ ↦ hω),
    setIntegral_condExp hm₁ hf hs₁, ← integral_indicator (hm₁ _ hs₁),
    ← integral_congr_ae hf_ind_eq, integral_indicator (hm₂ _ ⟨B, hB, rfl⟩)]

private lemma integral_timeMeasure_eq_interval (T : ℝ≥0) (g : ℝ → ℝ) :
    ∫ s, g (s : ℝ) ∂timeMeasure T = ∫ u in (0 : ℝ)..(T : ℝ), g u := by
  have hsub : Ioc (0 : ℝ) T ⊆ Ici (0 : ℝ) := fun _ hu ↦ mem_Ici.mpr hu.1.le
  have hmap : (timeMeasure T).map ((↑) : ℝ≥0 → ℝ) = volume.restrict (Ioc (0 : ℝ) T) := by
    rw [timeMeasure_def, ← NNReal.comap_volume_restrict_Ioc,
      NNReal.isClosedEmbedding_coe.measurableEmbedding.map_comap, NNReal.range_coe,
      Measure.restrict_restrict measurableSet_Ici, inter_eq_right.mpr hsub]
  by_cases hint : IntegrableOn g (Ioc (0 : ℝ) T) volume
  · rw [intervalIntegral.integral_of_le T.coe_nonneg, ← hmap,
      integral_map NNReal.continuous_coe.measurable.aemeasurable
        (by rw [hmap]; exact hint.aestronglyMeasurable)]
  · have hnot_dom : ¬ Integrable (fun s : ℝ≥0 ↦ g (s : ℝ)) (timeMeasure T) := fun h ↦ hint
      (by rw [IntegrableOn, ← hmap]
          exact NNReal.isClosedEmbedding_coe.measurableEmbedding.integrable_map_iff.mpr h)
    rw [intervalIntegral.integral_of_le T.coe_nonneg, integral_undef hnot_dom,
      integral_undef hint]

private lemma stronglyMeasurable_interval_sde {κ : Type*} [Fintype κ] {d : ℕ} {Ω₀ : Type*}
    {mΩ₀ : MeasurableSpace Ω₀} {ℱ₀ : Filtration ℝ≥0 mΩ₀} {B₀ : κ → ℝ≥0 → Ω₀ → ℝ}
    {P₀ : Measure Ω₀} {hB₀ : ∀ k : κ, IsFilteredPreBrownianReal ℱ₀ (B₀ k) P₀}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) κ ℝ}
    {ξ₀ : Ω₀ → EuclideanSpace ℝ (Fin d)} {ξ : ℝ≥0 → Ω₀ → EuclideanSpace ℝ (Fin d)}
    (hξ : IsMultiItoSDESolution ℱ₀ B₀ P₀ hB₀ b σ ξ₀ ξ) (T : ℝ≥0)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : Continuous φ) :
    StronglyMeasurable (fun ω₀ ↦ ∫ s in (0 : ℝ)..(T : ℝ), φ (ξ s.toNNReal ω₀)) := by
  simp_rw [intervalIntegral.integral_of_le T.coe_nonneg]
  exact (hφ.comp_stronglyMeasurable
    ((hξ.isStronglyPredictable.mono ℱ₀.predictable_le_prod).comp_measurable
      ((continuous_real_toNNReal.measurable.comp measurable_snd).prodMk measurable_fst))
    ).integral_prod_right

/-- **Conditional expectation identity (Remark 1.4, `main.tex:223`)**: under `ℙ₁`,
conditioning any jointly measurable weak Zakai SPDE solution `u(T, x)` on `σ(Y_T - y₀)` yields
the pathwise rescaled Kolmogorov Cauchy solution `exp((Y_T - y₀)² / (2T)) * v(T, x, Y_T - y₀)`
almost surely. -/
theorem zakai_condExp_given_obsIncrement {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {u₀ h : EuclideanSpace ℝ (Fin d) → ℝ} {y₀ : ℝ}
    (sys : FilteringSystem d Ω P b σ u₀ h y₀) {ℱY : Filtration ℝ≥0 mΩ}
    (hY₁ : TauCeti.Probability.IsFilteredPreBrownianReal ℱY sys.obsCentered sys.girsanovProb)
    {u : ℝ≥0 → EuclideanSpace ℝ (Fin d) → Ω → ℝ}
    (hu : IsMeasurableZakaiSPDESolution ℱY sys.obsCentered sys.girsanovProb hY₁ b σ u₀ h u)
    {T : ℝ≥0} (hT0 : 0 < T) (hT1 : T ≤ 1)
    {v : ℝ → EuclideanSpace ℝ (Fin d) → ℝ → ℝ}
    (hv : IsKolmogorovCauchySolution b σ u₀ h (T : ℝ) v) (x : EuclideanSpace ℝ (Fin d)) :
    sys.girsanovProb[u T x |
        MeasurableSpace.comap (fun ω ↦ sys.observationProcess T ω - y₀) inferInstance]
      =ᵐ[sys.girsanovProb]
      fun ω ↦ Real.exp ((sys.observationProcess T ω - y₀) ^ 2 / (2 * (T : ℝ))) *
        v (T : ℝ) x (sys.observationProcess T ω - y₀) := by
  let _ : MeasurableSpace Ω := mΩ
  let P₁ := sys.girsanovProb
  have : IsProbabilityMeasure P₁ := (sys.girsanov_decoupling.{_, 0}).1
  let hY := hY₁.toIsPreBrownianReal
  have hT_real : 0 < (T : ℝ) := NNReal.coe_pos.mpr hT0
  obtain ⟨hB₀, ξ, hB₀_cont, hξ⟩ := exists_adjoint_sde_family sys.assumption
  let P₀ := multiWienerMeasure (Fin d)
  have hξ_zakai : ∀ z : EuclideanSpace ℝ (Fin d),
      IsMultiItoSDESolution (multiWienerFiltration (Fin d)) (multiWienerCoord (κ := Fin d)) P₀
        (fun k ↦ hB₀.coord_isFilteredPreBrownianReal k) (zakaiAdjointDrift b σ) σ
        (fun _ ↦ z) (ξ z) := by
    simpa only [← adjointDrift_eq_zakaiAdjointDrift] using hξ
  have hu_fk : u T x =ᵐ[P₁]
      zakaiFeynmanKac P₀ hY (adjointPotential b σ) u₀ h ξ T x := by
    rw [adjointPotential_eq_zakaiAdjointPotential]
    exact benth_kunita_zakai_feynman_kac hB₀ hB₀_cont hY₁ sys.ae_continuous_obsCentered
      sys.assumption.isRegularZakaiData hu hξ_zakai ⟨hT0, hT1⟩ x
  let A := fun ω₀ : MultiWienerSpace (Fin d) ↦ u₀ (ξ x T ω₀) *
    Real.exp (∫ s in (0 : ℝ)..(T : ℝ), adjointPotential b σ (ξ x s.toNNReal ω₀))
  let I := fun ω₀ : MultiWienerSpace (Fin d) ↦
    ∫ s in (0 : ℝ)..(T : ℝ), h (ξ x s.toNNReal ω₀)
  let f_lp := zakaiTimeRevIntegrand h ξ T x
  let F := fun (ω₀ : MultiWienerSpace (Fin d)) (ω : Ω) ↦
    A ω₀ * Real.exp (hY.parametricWienerIntegral P₀ T f_lp ω₀ ω - ‖f_lp ω₀‖ ^ 2 / 2)
  let G := fun (ω₀ : MultiWienerSpace (Fin d)) (ω : Ω) ↦
    A ω₀ * Real.exp ((I ω₀ / (T : ℝ)) * sys.obsCentered T ω - (I ω₀) ^ 2 / (2 * (T : ℝ)))
  have hξ_meas : ∀ t : ℝ≥0, AEStronglyMeasurable (ξ x t) P₀ :=
    fun t ↦ ((hξ x).memLp t).aestronglyMeasurable
  have hf_memLp : MemLp f_lp 2 P₀ := memLp_zakaiTimeRevIntegrand T x sys.assumption.continuous_h
    ⟨linfNorm h, sys.assumption.abs_h_le_linfNorm⟩ hξ_meas (hξ x).ae_continuous
  have hI_sm : StronglyMeasurable I :=
    stronglyMeasurable_interval_sde (hξ x) T sys.assumption.continuous_h
  have hA_meas : AEStronglyMeasurable A P₀ :=
    (sys.assumption.u₀_meas.comp_aemeasurable (hξ_meas T).aemeasurable).aestronglyMeasurable.mul
      (Real.continuous_exp.comp_stronglyMeasurable
        (stronglyMeasurable_interval_sde (hξ x) T sys.assumption.continuous_adjointPotential)
        ).aestronglyMeasurable
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (P₀.prod P₁) :=
    hA_meas.comp_fst.mul (Real.continuous_exp.comp_aestronglyMeasurable
      ((aestronglyMeasurable_parametricWienerIntegral hY hf_memLp).sub
        ((((continuous_norm.pow 2).div_const 2).comp_aestronglyMeasurable
          hf_memLp.aestronglyMeasurable).comp_fst)))
  let B_bound : ℝ := linfNorm u₀ * Real.exp ((T : ℝ) * linfNorm (adjointPotential b σ))
  have hF_int : Integrable (Function.uncurry F) (P₀.prod P₁) := by
    refine ⟨hF_meas, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hF_meas.eNorm]
    have hslice : ∀ᵐ ω₀ ∂P₀, ∫⁻ ω, ‖F ω₀ ω‖ₑ ∂P₁ ≤ ENNReal.ofReal B_bound := by
      filter_upwards [parametricWienerIntegral_ae_eq hY hf_memLp] with ω₀ hW_eq
      have h1 : (fun ω ↦ F ω₀ ω) =ᵐ[P₁] fun ω ↦ A ω₀ *
          Real.exp (1 * hY.wienerIntegralL2 T (f_lp ω₀) ω - 1 ^ 2 * ‖f_lp ω₀‖ ^ 2 / 2) :=
        hW_eq.mono fun ω hω ↦ by dsimp only [F]; congr 1; congr 1; rw [hω]; ring
      have hexp_int := (hY.memLp_exp_wienerIntegralL2_sub_half_norm_sq T 1 (f_lp ω₀)
        ENNReal.one_ne_top).integrable le_rfl
      have hnonneg : 0 ≤ᵐ[P₁] fun ω ↦
          Real.exp (1 * hY.wienerIntegralL2 T (f_lp ω₀) ω - 1 ^ 2 * ‖f_lp ω₀‖ ^ 2 / 2) :=
        .of_forall fun _ ↦ (Real.exp_pos _).le
      rw [lintegral_congr_ae (h1.mono fun _ hω ↦ congrArg (‖·‖ₑ) hω)]
      simp_rw [eNorm_mul]
      rw [lintegral_const_mul'' _ hexp_int.aemeasurable.eNorm]
      have hl1 : ∫⁻ ω, ‖Real.exp (1 * hY.wienerIntegralL2 T (f_lp ω₀) ω -
          1 ^ 2 * ‖f_lp ω₀‖ ^ 2 / 2)‖ₑ ∂P₁ = 1 := by
        simp_rw [Real.eNorm_eq_ofReal (Real.exp_pos _).le]
        rw [← ofReal_integral_eq_lintegral_ofReal hexp_int hnonneg,
          hY.integral_exp_wienerIntegralL2_sub_half_norm_sq T 1 (f_lp ω₀), ENNReal.ofReal_one]
      rw [hl1, mul_one, Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_mul, Real.abs_exp]
      refine mul_le_mul (hv.abs_u₀_le_linfNorm sys.assumption hT_real _) (Real.exp_le_exp.mpr ?_)
        (Real.exp_nonneg _) (linfNorm_nonneg _)
      by_cases hint_c : IntervalIntegrable
          (fun s ↦ adjointPotential b σ (ξ x s.toNNReal ω₀)) volume 0 (T : ℝ)
      · exact (intervalIntegral.integral_mono_on T.coe_nonneg hint_c intervalIntegrable_const
          fun _ _ ↦ (le_abs_self _).trans (sys.assumption.abs_adjointPotential_le_linfNorm _)
          ).trans_eq (by simp)
      · rw [intervalIntegral.integral_of_le T.coe_nonneg,
          integral_undef (by rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le T.coe_nonneg]
            at hint_c)]
        exact mul_nonneg T.coe_nonneg (linfNorm_nonneg _)
    exact (lintegral_mono_ae hslice).trans_lt
      (by simp [lintegral_const, ENNReal.ofReal_lt_top])
  have hmY : MeasurableSpace.comap (sys.obsCentered T) inferInstance ≤ mΩ :=
    (sys.stronglyMeasurable_obsCentered T).measurable.comap_le
  have hG_meas : AEStronglyMeasurable[MeasurableSpace.prod inferInstance
      (MeasurableSpace.comap (sys.obsCentered T) inferInstance)]
      (Function.uncurry G) (P₀.prod P₁) := by
    let A₀ := hA_meas.mk A
    let φ₂ : (ℝ × ℝ) × ℝ → ℝ := fun q ↦
      q.1.1 * Real.exp ((q.1.2 / (T : ℝ)) * q.2 - q.1.2 ^ 2 / (2 * (T : ℝ)))
    have hφ₂ : Continuous φ₂ := by fun_prop
    have hm1 : Measurable (fun ω₀ : MultiWienerSpace (Fin d) ↦ (A₀ ω₀, I ω₀)) :=
      hA_meas.stronglyMeasurable_mk.measurable.prodMk hI_sm.measurable
    have hm2 : @Measurable Ω ℝ (MeasurableSpace.comap (sys.obsCentered T) inferInstance)
        inferInstance (sys.obsCentered T) := Measurable.of_comap_le le_rfl
    have hG₀_sm : StronglyMeasurable[MeasurableSpace.prod inferInstance
        (MeasurableSpace.comap (sys.obsCentered T) inferInstance)]
        (φ₂ ∘ Prod.map (fun ω₀ ↦ (A₀ ω₀, I ω₀)) (sys.obsCentered T)) :=
      hφ₂.stronglyMeasurable.comp_measurable (hm1.prodMap hm2)
    refine ⟨φ₂ ∘ Prod.map (fun ω₀ ↦ (A₀ ω₀, I ω₀)) (sys.obsCentered T), hG₀_sm, ?_⟩
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := P₀) (ν := P₁)).ae
        hA_meas.ae_eq_mk] with p hpA
    simp only [Function.uncurry, Function.comp_apply, Prod.map_fst, Prod.map_snd, G, φ₂, A₀]
    rw [hpA]
  have hI1_ae : ⇑(hY.wienerIntegralL2 T (Lp.const 2 (timeMeasure T) 1)) =ᵐ[P₁]
      sys.obsCentered T := by
    have h1 := wienerIntegral_const_avg_eq hY T (T : ℝ)
    rw [div_self hT_real.ne', one_smul] at h1
    rw [h1]; exact hY.coeFn_toL2 T
  have hFG : ∀ᵐ ω₀ ∂P₀, P₁[F ω₀ |
      MeasurableSpace.comap (sys.obsCentered T) inferInstance] =ᵐ[P₁] G ω₀ := by
    filter_upwards [(hξ x).ae_continuous, parametricWienerIntegral_ae_eq hY hf_memLp,
      hF_int.prod_right_ae] with ω₀ hω₀_cont hW_eq hFω₀_int
    let a₀ : ℝ := I ω₀ / (T : ℝ)
    let ua : Lp ℝ 2 (timeMeasure T) := Lp.const 2 (timeMeasure T) a₀
    let g₀ : Lp ℝ 2 (timeMeasure T) := f_lp ω₀ - ua
    have hh_cont : Continuous h := sys.assumption.continuous_h
    have hlp_f : MemLp (fun s : ℝ≥0 ↦ h (ξ x (T - s) ω₀)) 2 (timeMeasure T) :=
      IsPreBrownianReal.memLp_continuous_timeMeasure T (by fun_prop)
    have horth : inner ℝ (Lp.const 2 (timeMeasure T) 1) g₀ = 0 := by
      rw [inner_sub_right, L2.inner_def, L2.inner_def]
      have hf_int : ∫ s, ⟪(Lp.const 2 (timeMeasure T) (1 : ℝ)) s, (f_lp ω₀) s⟫_ℝ ∂timeMeasure T =
          I ω₀ := by
        have hae_mem : ∀ᵐ s ∂timeMeasure T, s ∈ Ioc 0 T := by
          rw [timeMeasure_def]; exact ae_restrict_mem measurableSet_Ioc
        have hcongr : ∫ s, ⟪(Lp.const 2 (timeMeasure T) (1 : ℝ)) s, (f_lp ω₀) s⟫_ℝ ∂timeMeasure T =
            ∫ s, h (ξ x ((T : ℝ) - (s : ℝ)).toNNReal ω₀) ∂timeMeasure T := by
          rw [show f_lp ω₀ = hlp_f.toLp (fun s ↦ h (ξ x (T - s) ω₀)) from
            (zakaiTimeRevIntegrand_apply h ξ T x ω₀).trans (toLpTimeMeasure_of_memLp hlp_f)]
          refine integral_congr_ae ((Lp.coeFn_const 2 (timeMeasure T) (1 : ℝ)).and
            (hlp_f.coeFn_toLp.and hae_mem) |>.mono fun s ⟨h1, hs, hs_mem⟩ ↦ ?_)
          have hts : T - s = ((T : ℝ) - (s : ℝ)).toNNReal := by
            ext; rw [NNReal.coe_sub hs_mem.2,
              Real.coe_toNNReal _ (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs_mem.2))]
          simp only [RCLike.inner_apply, conj_trivial]
          rw [h1, hs]; simp only [Function.const_apply, hts]; ring
        rw [hcongr,
          integral_timeMeasure_eq_interval T (fun u ↦ h (ξ x ((T : ℝ) - u).toNNReal ω₀)),
          intervalIntegral.integral_comp_sub_left (fun u ↦ h (ξ x u.toNNReal ω₀)) (T : ℝ),
          sub_self, sub_zero]
      have hua_int : ∫ s, ⟪(Lp.const 2 (timeMeasure T) (1 : ℝ)) s, ua s⟫_ℝ ∂timeMeasure T =
          I ω₀ := by
        have hcongr : ∫ s, ⟪(Lp.const 2 (timeMeasure T) (1 : ℝ)) s, ua s⟫_ℝ ∂timeMeasure T =
            ∫ _s, a₀ ∂timeMeasure T := by
          refine integral_congr_ae ((Lp.coeFn_const 2 (timeMeasure T) (1 : ℝ)).and
            (Lp.coeFn_const 2 (timeMeasure T) a₀) |>.mono fun s ⟨h1, ha⟩ ↦ ?_)
          simp only [RCLike.inner_apply, conj_trivial]
          rw [h1, ha]; simp only [Function.const_apply]; ring
        rw [hcongr, integral_const, Measure.real, timeMeasure_univ T, ENNReal.coe_toReal,
          smul_eq_mul]
        dsimp only [a₀]; field_simp [hT_real.ne']
      rw [hf_int, hua_int, sub_self]
    have hadd_ug : ua + g₀ = f_lp ω₀ := add_sub_cancel _ _
    have hce_unit := condExp_exp_wienerIntegral_given_unit hY T a₀ g₀ horth
    rw [hadd_ug] at hce_unit
    have hua_norm : ‖ua‖ ^ 2 = (I ω₀) ^ 2 / (T : ℝ) := norm_sq_const_avg_eq hT_real (I ω₀)
    have hua_wiener : ⇑(hY.wienerIntegralL2 T ua) =ᵐ[P₁]
        fun ω ↦ a₀ * hY.wienerIntegralL2 T (Lp.const 2 (timeMeasure T) 1) ω := by
      have h1 := wienerIntegral_const_avg_eq hY T (I ω₀)
      have h2 := wienerIntegral_const_avg_eq hY T (T : ℝ)
      rw [div_self hT_real.ne', one_smul] at h2
      change ⇑(hY.wienerIntegralL2 T (Lp.const 2 (timeMeasure T) (I ω₀ / (T : ℝ)))) =ᵐ[P₁] _
      rw [h1, ← h2]
      exact Lp.coeFn_smul a₀ (hY.wienerIntegralL2 T (Lp.const 2 (timeMeasure T) 1))
    let φ : ℝ → ℝ := fun r ↦ A ω₀ * Real.exp (a₀ * r - (I ω₀) ^ 2 / (2 * (T : ℝ)))
    have hF_ae_exp : F ω₀ =ᵐ[P₁] A ω₀ •
        fun ω ↦ Real.exp (hY.wienerIntegralL2 T (f_lp ω₀) ω - ‖f_lp ω₀‖ ^ 2 / 2) :=
      hW_eq.mono fun ω hω ↦ by dsimp only [F, Pi.smul_apply, smul_eq_mul]; rw [hω]
    have hce_I1 : P₁[F ω₀ |
        MeasurableSpace.comap (hY.wienerIntegralL2 T (Lp.const 2 (timeMeasure T) 1))
          inferInstance] =ᵐ[P₁]
        fun ω ↦ φ (hY.wienerIntegralL2 T (Lp.const 2 (timeMeasure T) 1) ω) := by
      refine (condExp_congr_ae hF_ae_exp).trans ((condExp_smul (A ω₀) _ _).trans ?_)
      filter_upwards [hce_unit, hua_wiener] with ω hce_ω hua_ω
      dsimp only [φ, Pi.smul_apply, smul_eq_mul]
      rw [hce_ω, hua_ω, hua_norm]
      congr 2; ring
    have hG_int : Integrable (fun ω ↦ φ (sys.obsCentered T ω)) P₁ := by
      have hua_Y : ⇑(hY.wienerIntegralL2 T ua) =ᵐ[P₁] fun ω ↦ a₀ * sys.obsCentered T ω :=
        hua_wiener.trans (hI1_ae.mono fun ω hω ↦ by dsimp only; rw [hω])
      have hexp_ua := ((hY.memLp_exp_wienerIntegralL2_sub_half_norm_sq T 1 ua
        ENNReal.one_ne_top).integrable le_rfl).const_mul (A ω₀)
      refine hexp_ua.congr ?_
      filter_upwards [hua_Y] with ω hω
      dsimp only [φ]
      rw [one_mul, one_pow, hω, hua_norm]
      congr 2; ring
    exact condExp_comap_ae_eq_of_ae_eq
      (Lp.stronglyMeasurable _).measurable (sys.stronglyMeasurable_obsCentered T).measurable
      hI1_ae hFω₀_int (by fun_prop) hG_int hce_I1
  have hcomm := MeasureTheory.condExp_integral_comm_of_ae_eq hmY hF_int hG_meas hFG
  have hkv : ∀ ω : Ω, ∫ ω₀, G ω₀ ω ∂P₀ =
      Real.exp ((sys.obsCentered T ω) ^ 2 / (2 * (T : ℝ))) *
        v (T : ℝ) x (sys.obsCentered T ω) := fun ω ↦ by
    have hfk := (kolmogorov_rescaled_feynmanKac_eq hB₀ hB₀_cont sys.assumption hT_real hv
      (hξ x) (sys.obsCentered T ω)).2
    rw [hfk]
    refine integral_congr_ae (.of_forall fun ω₀ ↦ ?_)
    dsimp only [G, A, I]
    congr 2; ring
  have hu_fk_int : u T x =ᵐ[P₁] fun ω ↦ ∫ ω₀, F ω₀ ω ∂P₀ :=
    hu_fk.mono fun ω hω ↦ by
      rw [hω, zakaiFeynmanKac_apply]
      dsimp only [F, A, f_lp]
      simp_rw [zakaiTimeRevIntegrand_def]
  simp_rw [← FilteringSystem.obsCentered_apply]
  exact (condExp_congr_ae hu_fk_int).trans (hcomm.trans (.of_forall hkv))

/-- Under `Assumption1` in dimension `d = 2`, in Lean's 0-indexed `Fin 2` coordinates
`x = (x₀, x₁)` (corresponding to `b(x₁, x₂) = (sin x₂, 0)` in 1-indexed notation), the
divergence-free shear drift `b(x₀, x₁) = (sin x₁, 0)` with `σ(x) = I₂` has
`adjointPotential b σ 0 = 0` and `formalAdjoint b σ (fun _ ↦ 1) 0 = 0`, whereas the unbound
0-indexed `k = 1` (1-indexed `k = 2`) and summed-`k` readings of the zeroth-order formula in
`main.tex:244` evaluate at `x = 0` to `-1 ≠ 0`. -/
theorem exists_assumption1_adjointPotential_index_mismatch :
    ∃ (b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
      (u₀ h : EuclideanSpace ℝ (Fin 2) → ℝ),
      Assumption1 2 b σ u₀ h ∧
      adjointPotential b σ 0 = 0 ∧
      formalAdjoint b σ (fun _ ↦ 1) 0 = 0 ∧
      (∑ i : Fin 2, ((1 / 2 : ℝ) * ∑ j : Fin 2, ∑ m : Fin 2,
          coordPartial j (coordPartial m (fun y ↦ diffusionMatrix σ y i j)) 0 -
        coordPartial 1 (fun y ↦ (b y).ofLp i) 0)) = -1 ∧
      (∑ i : Fin 2, ((1 / 2 : ℝ) * ∑ j : Fin 2, ∑ m : Fin 2,
          coordPartial j (coordPartial m (fun y ↦ diffusionMatrix σ y i j)) 0 -
        ∑ m : Fin 2, coordPartial m (fun y ↦ (b y).ofLp i) 0)) = -1 := by
  obtain ⟨_, _, u₀, h, hA₀, _, _, _⟩ := exists_assumption1_witness (d := 2) (by norm_num)
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ WithLp.toLp 2 ![Real.sin (p₁ x), 0]
  let σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
  have ha_pt : ∀ x, diffusionMatrix σ x = 1 := fun _ ↦ by rw [diffusionMatrix_def]; simp [σ]
  have ha_const : ∀ i j : Fin 2, (fun y ↦ diffusionMatrix σ y i j) =
      fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := fun _ _ ↦ funext fun x ↦ by rw [ha_pt x]
  have hb0 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (b y).ofLp 0) = fun y ↦ Real.sin (p₁ y) := by
    ext y; simp [b]
  have hb1 : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (b y).ofLp 1) = fun _ ↦ 0 := by
    ext y; simp [b]
  have hcp_sin : ∀ k : Fin 2, coordPartial k (fun y ↦ Real.sin (p₁ y)) =
      fun x ↦ p₁ (EuclideanSpace.single k 1) * Real.cos (p₁ x) := fun k ↦ funext fun x ↦ by
    rw [coordPartial_apply]
    change (fderiv ℝ (Real.sin ∘ p₁) x) (EuclideanSpace.single k 1) = _
    rw [((Real.hasDerivAt_sin (p₁ x)).comp_hasFDerivAt x p₁.hasFDerivAt).fderiv]
    simp [mul_comm]
  have hcp_cos : ∀ k : Fin 2, coordPartial k (fun y ↦ Real.cos (p₁ y)) =
      fun x ↦ -p₁ (EuclideanSpace.single k 1) * Real.sin (p₁ x) := fun k ↦ funext fun x ↦ by
    rw [coordPartial_apply]
    change (fderiv ℝ (Real.cos ∘ p₁) x) (EuclideanSpace.single k 1) = _
    rw [((Real.hasDerivAt_cos (p₁ x)).comp_hasFDerivAt x p₁.hasFDerivAt).fderiv]
    simp [mul_comm]
  have hcp_cmul : ∀ (c : ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (hφ : Differentiable ℝ φ)
      (k : Fin 2), coordPartial k (fun y ↦ c * φ y) = fun x ↦ c * coordPartial k φ x :=
    fun c φ hφ k ↦ funext fun x ↦ by
      rw [coordPartial_apply, coordPartial_apply, fderiv_const_mul (hφ x)]; simp
  have hp₁_le : ∀ k : Fin 2, |p₁ (EuclideanSpace.single k 1)| ≤ 1 := fun k ↦ by
    fin_cases k <;> simp [p₁, EuclideanSpace.single]
  have hA : Assumption1 2 b σ u₀ h :=
    { elliptic := ⟨1 / 2, 2, (isUniformlyElliptic_iff _ _ _).mpr ⟨by norm_num, by norm_num,
        fun x z ↦ by
          have hsum : (∑ i : Fin 2, ∑ j : Fin 2, diffusionMatrix σ x i j * z.ofLp i * z.ofLp j) =
              ∑ i : Fin 2, z.ofLp i ^ 2 := by
            rw [ha_pt x]
            exact Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.one_apply, sq]
          rw [hsum]
          have hnn : 0 ≤ ∑ i : Fin 2, z.ofLp i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          exact ⟨by linarith, by linarith⟩⟩⟩
      b_contDiff := fun i ↦ by
        fin_cases i
        · change ContDiff ℝ 3 (fun y ↦ (b y).ofLp 0)
          rw [hb0]; exact Real.contDiff_sin.comp p₁.contDiff
        · change ContDiff ℝ 3 (fun y ↦ (b y).ofLp 1)
          rw [hb1]; exact contDiff_const
      a_contDiff := fun i j ↦ by rw [ha_const i j]; exact contDiff_const
      coeff_bdd := ⟨1, zero_le_one, fun x ↦ ⟨fun i ↦ by
        have hmul1 {u v : ℝ} (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) (hu : u ≤ 1) (hv : v ≤ 1) :
            u * v ≤ 1 := by nlinarith
        fin_cases i
        · change |(b x).ofLp 0| ≤ 1 ∧
            (∀ k : Fin 2, |coordPartial k (fun y ↦ (b y).ofLp 0) x| ≤ 1) ∧
            (∀ k l : Fin 2, |coordPartial k (coordPartial l (fun y ↦ (b y).ofLp 0)) x| ≤ 1) ∧
            ∀ k l m : Fin 2,
              |coordPartial k (coordPartial l (coordPartial m (fun y ↦ (b y).ofLp 0))) x| ≤ 1
          rw [congrFun hb0 x, hb0]
          refine ⟨Real.abs_sin_le_one _, fun k ↦ ?_, fun k l ↦ ?_, fun k l m ↦ ?_⟩
          · rw [hcp_sin k, abs_mul]
            exact hmul1 (abs_nonneg _) (abs_nonneg _) (hp₁_le k) (Real.abs_cos_le_one _)
          · rw [hcp_sin l, hcp_cmul _ _ (by fun_prop : Differentiable ℝ fun y ↦ Real.cos (p₁ y)) k,
              hcp_cos k, abs_mul, abs_mul, abs_neg]
            exact hmul1 (abs_nonneg _) (by positivity) (hp₁_le l)
              (hmul1 (abs_nonneg _) (abs_nonneg _) (hp₁_le k) (Real.abs_sin_le_one _))
          · rw [hcp_sin m, hcp_cmul _ _ (by fun_prop : Differentiable ℝ fun y ↦ Real.cos (p₁ y)) l,
              hcp_cos l,
              hcp_cmul _ _ (by fun_prop : Differentiable ℝ fun y ↦
                -p₁ (EuclideanSpace.single l 1) * Real.sin (p₁ y)) k,
              hcp_cmul _ _ (by fun_prop : Differentiable ℝ fun y ↦ Real.sin (p₁ y)) k, hcp_sin k]
            simp only [abs_mul, abs_neg]
            exact hmul1 (abs_nonneg _) (by positivity) (hp₁_le m)
              (hmul1 (abs_nonneg _) (by positivity) (hp₁_le l)
                (hmul1 (abs_nonneg _) (abs_nonneg _) (hp₁_le k) (Real.abs_cos_le_one _)))
        · change |(b x).ofLp 1| ≤ 1 ∧
            (∀ k : Fin 2, |coordPartial k (fun y ↦ (b y).ofLp 1) x| ≤ 1) ∧
            (∀ k l : Fin 2, |coordPartial k (coordPartial l (fun y ↦ (b y).ofLp 1)) x| ≤ 1) ∧
            ∀ k l m : Fin 2,
              |coordPartial k (coordPartial l (coordPartial m (fun y ↦ (b y).ofLp 1))) x| ≤ 1
          rw [congrFun hb1 x, hb1]; simp,
        fun i j ↦ ⟨by rw [ha_pt x]; by_cases hij : i = j <;> simp [Matrix.one_apply, hij],
          by rw [ha_const i j]; simp⟩⟩⟩
      σ_lipschitz := ⟨0, le_rfl, fun _ _ _ _ ↦ by simp [σ]⟩
      u₀_meas := hA₀.u₀_meas
      u₀_nonneg := hA₀.u₀_nonneg
      u₀_bdd := hA₀.u₀_bdd
      u₀_integral_one := hA₀.u₀_integral_one
      h_bdd := hA₀.h_bdd
      h_lipschitz := hA₀.h_lipschitz }
  have hc0 : adjointPotential b σ 0 = 0 := by
    rw [adjointPotential_apply, Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [ha_const i j]; simp, Fin.sum_univ_two, hb0, hb1, hcp_sin 0]
    simp [p₁, EuclideanSpace.single]
  have hpart_a : ∀ (i j m : Fin 2),
      coordPartial j (coordPartial m (fun y ↦ diffusionMatrix σ y i j)) 0 = 0 := fun i j m ↦ by
    rw [ha_const i j]; simp
  refine ⟨b, σ, u₀, h, hA, hc0, ?_, ?_, ?_⟩
  · rw [formalAdjoint_eq_principalAdjoint_add, hc0]; simp [principalAdjoint_apply]
  · simp only [hpart_a, Finset.sum_const_zero, mul_zero, zero_sub]
    rw [Fin.sum_univ_two, hb0, hb1, hcp_sin 1]
    simp [p₁, EuclideanSpace.single]
  · simp only [hpart_a, Finset.sum_const_zero, mul_zero, zero_sub]
    rw [Fin.sum_univ_two, hb0, hb1]
    simp only [coordPartial_const, Finset.sum_const_zero]
    rw [Fin.sum_univ_two, hcp_sin 0, hcp_sin 1]
    simp [p₁, EuclideanSpace.single]

end ConditionalExpectationProjection

end Papers.arxiv_2105_12416
