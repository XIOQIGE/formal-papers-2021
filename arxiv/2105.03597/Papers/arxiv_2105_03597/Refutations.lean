/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peibiao Zhao, Uday Chand De, Bülent Ünal,
   Krishnendu De, "Sufficient conditions for a pseudosymmetric spacetime to be a perfect fluid
   spacetime", arXiv:2105.03597 (v1), https://arxiv.org/abs/2105.03597, DOI:
   https://doi.org/10.1142/S0219887821502170. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_03597.ConformalWave
public import Papers.arxiv_2105_03597.Defs
public import Papers.arxiv_2105_03597.WarpedProductCounterexample

import PaperLib.Geometry.RobertsonWalker.Ricci
import PaperLib.Geometry.RobertsonWalker.Spacetime

/-!
# Case-2 Refutations of Theorems 1 and 2 (`arXiv:2105.03597v1`)

Formalizes standard-Lean-axioms disproofs of Theorem 1 (`\label{thm1}`, `manuscript.tex:175-178`)
and Theorem 2 (`\label{thm2}`, `manuscript.tex:183-186`) of Peibiao Zhao, Uday Chand De,
Bülent Ünal, and Krishnendu De, *Sufficient conditions for a pseudosymmetric spacetime to be a
perfect fluid spacetime* (`arXiv:2105.03597v1`), together with standing-hypothesis non-vacuity
witnesses.

## Main declarations

* `Papers.arxiv_2105_03597.theorem1_counterexample_warped`: complete verified properties of
  `warpedCounterMetric` on `EuclideanSpace ℝ (Fin 4)`.
* `Papers.arxiv_2105_03597.theorem1_counterexample_grwWarpedMetric`,
  `Papers.arxiv_2105_03597.admitsTorseFormingRicciEigenvector_warpedCounterGRWMetric`:
  complete verified properties of the literal warped-product metric `warpedCounterGRWMetric`.
* `Papers.arxiv_2105_03597.not_every_pseudosymmetric_grw_is_perfect_fluid`: universal disproof
  of Theorem 1 under all standing spacetime hypotheses.
* `Papers.arxiv_2105_03597.not_every_pseudosymmetric_concircular_is_perfect_fluid`,
  `Papers.arxiv_2105_03597.not_every_pseudosymmetric_torseForming_is_perfect_fluid`: universal
  disproofs of the stronger concircular and torse-forming Ricci-eigenvector variants.
* `Papers.arxiv_2105_03597.theorem2_counterexample_conformal_ppWave`: complete global and
  open-subset verified properties of `conformalWaveMetric` on `EuclideanSpace ℝ (Fin 4)`.
* `Papers.arxiv_2105_03597.not_every_conformally_flat_ps_is_grw`,
  `Papers.arxiv_2105_03597.not_every_conformally_flat_ps_is_locally_grw`,
  `Papers.arxiv_2105_03597.not_every_conformally_flat_ps_is_perfect_fluid`: universal disproofs
  of Theorem 2 (both globally and locally on nonempty open subsets) and of the intermediate
  perfect-fluid claim (`manuscript.tex:342`).
* `Papers.arxiv_2105_03597.standing_hypotheses_nonvacuous_witnesses`: joint non-vacuity
  witnesses for all standing and local hypotheses of Theorems 1 and 2 on `warpedCounterMetric`
  and `conformalWaveMetric`.
-/

public section

noncomputable section

open Bundle CovariantDerivative FiberBundle Function LinearMap Lorentzian Manifold Module Set
  TauCeti.Manifold TopologicalSpace
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2105_03597

section Theorem1Refutations

/-- Summary of all verified properties of the Theorem 1 counterexample metric `warpedCounterMetric`
on `EuclideanSpace ℝ (Fin 4)`. -/
theorem theorem1_counterexample_warped :
    IsLorentzianMetric 3 warpedCounterMetric ∧
      Nonempty (TimeOrientation warpedCounterMetric) ∧
      IsChakiPseudosymmetric warpedCounterMetric ∧
      IsGRWSpacetime warpedCounterMetric ∧
      AdmitsTimelikeConcircularVectorField warpedCounterMetric ∧
      AdmitsTorseFormingRicciEigenvector warpedCounterMetric ∧
      ¬ IsPerfectFluidSpacetime warpedCounterMetric :=
  ⟨isLorentzianMetric_warpedCounterMetric,
    ⟨warpedCounterTimeOrientation⟩,
    isChakiPseudosymmetric_warpedCounterMetric,
    isGRWSpacetime_warpedCounterMetric,
    admitsTimelikeConcircularVectorField_warpedCounterMetric,
    admitsTorseFormingRicciEigenvector_warpedCounterMetric,
    not_isPerfectFluidSpacetime_warpedCounterMetric⟩

private lemma isLocalIsometry_warpedCounterDiffeomorph_symm :
    warpedCounterGRWMetric.IsLocalIsometry warpedCounterMetric warpedCounterDiffeomorph.symm where
  contMDiff := warpedCounterDiffeomorph.symm.contMDiff
  isInvertible_mfderiv _ := warpedCounterDiffeomorph.symm.isInvertible_mfderiv (by simp)
  apply_mfderiv y u v := by
    let I4 := 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
    let Igrw := 𝓘(ℝ, ℝ).prod ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ))
    let x := warpedCounterDiffeomorph.symm y
    have hcomp :
        mfderiv Igrw Igrw
            ((warpedCounterDiffeomorph : EuclideanSpace ℝ (Fin 4) → _) ∘
              (warpedCounterDiffeomorph.symm :
                ↥(⊤ : Opens ℝ) × ((ℝ × ℝ) × ℝ) → EuclideanSpace ℝ (Fin 4))) y =
          (mfderiv I4 Igrw warpedCounterDiffeomorph x).comp
            (mfderiv Igrw I4 warpedCounterDiffeomorph.symm y) :=
      mfderiv_comp y ((warpedCounterDiffeomorph.contMDiff).mdifferentiableAt (by simp))
        ((warpedCounterDiffeomorph.symm.contMDiff).mdifferentiableAt (by simp))
    have hid : ((warpedCounterDiffeomorph : EuclideanSpace ℝ (Fin 4) → _) ∘
        (warpedCounterDiffeomorph.symm :
          ↥(⊤ : Opens ℝ) × ((ℝ × ℝ) × ℝ) → EuclideanSpace ℝ (Fin 4))) = id :=
      funext warpedCounterDiffeomorph.apply_symm_apply
    have hinv (w : TangentSpace Igrw y) :
        mfderiv I4 Igrw warpedCounterDiffeomorph x
          (mfderiv Igrw I4 warpedCounterDiffeomorph.symm y w) = w := by
      have happ := congrArg (fun L ↦ L w) hcomp
      rw [hid, mfderiv_id] at happ
      exact happ.symm
    have hiso := (isLocalIsometry_warpedCounterMetric_grw.apply_mfderiv x
      (mfderiv Igrw I4 warpedCounterDiffeomorph.symm y u)
      (mfderiv Igrw I4 warpedCounterDiffeomorph.symm y v)).symm
    rw [hinv u, hinv v, warpedCounterDiffeomorph.apply_symm_apply y] at hiso
    exact hiso

/-- The literal warped-product metric `warpedCounterGRWMetric` admits a unit timelike
torse-forming Ricci eigenvector (`∂_t` with `φ = 0`, `μ = 0`). -/
theorem admitsTorseFormingRicciEigenvector_warpedCounterGRWMetric :
    AdmitsTorseFormingRicciEigenvector warpedCounterGRWMetric := by
  let JF := (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)
  let u := grwUnitTimeField (JF := JF) (⊤ : Opens ℝ) ((ℝ × ℝ) × ℝ)
  rw [admitsTorseFormingRicciEigenvector_iff]
  refine ⟨u, fun _ ↦ 0, fun _ ↦ 0, contMDiff_grwUnitTimeField (⊤ : Opens ℝ), contMDiff_const,
    fun p ↦ ?_, fun p w ↦ ?_, fun p w ↦ ?_⟩
  · rw [warpedCounterGRWMetric_def]
    exact grwWarpedMetric_grwUnitTimeField_self (⊤ : Opens ℝ) (fun _ ↦ (1 : ℝ))
      contMDiff_const (fun _ ↦ one_pos) warpedCounterFiberMetric p
  · rw [zero_smul]
    apply (TauCeti.Manifold.tangentSpaceProdEquiv p).injective
    rw [warpedCounterGRWMetric_def, leviCivitaConnection_grwUnitTimeField]
    have htd : timeDeriv (⊤ : Opens ℝ) (fun _ : (⊤ : Opens ℝ) ↦ (1 : ℝ)) p.1 = 0 := by
      rw [timeDeriv_def, mvfderiv_const]; rfl
    rw [htd, zero_div, zero_smul, map_zero]
    rfl
  · rw [zero_mul, warpedCounterGRWMetric_def, ricciTensor_grwWarpedMetric_const_one]
    change warpedCounterFiberMetric.toNondegenerateMetric.leviCivitaConnection.ricciTensor p.2
      (tangentSpaceProdEquiv p w).2
      (tangentSpaceProdEquiv p (grwUnitTimeField (JF := JF) (⊤ : Opens ℝ) ((ℝ × ℝ) × ℝ) p)).2 = 0
    rw [tangentSpaceProdEquiv_grwUnitTimeField, map_zero]

/-- Summary of all verified properties of the literal GRW warped-product metric
`warpedCounterGRWMetric` on `↥(⊤ : Opens ℝ) × ((ℝ × ℝ) × ℝ)`. -/
theorem theorem1_counterexample_grwWarpedMetric :
    IsLorentzianMetric 3 warpedCounterGRWMetric ∧
      Nonempty (TimeOrientation warpedCounterGRWMetric) ∧
      IsChakiPseudosymmetric warpedCounterGRWMetric ∧
      IsGRWSpacetime warpedCounterGRWMetric ∧
      AdmitsTimelikeConcircularVectorField warpedCounterGRWMetric ∧
      ¬ IsPerfectFluidSpacetime warpedCounterGRWMetric := by
  let JF := (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)
  let Igrw := 𝓘(ℝ, ℝ).prod JF
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [warpedCounterGRWMetric_def]
    have hlor := isLorentzianMetric_grwWarpedMetric (⊤ : Opens ℝ) (fun _ ↦ (1 : ℝ))
      contMDiff_const (fun _ ↦ one_pos) warpedCounterFiberMetric
    have hdim : Module.finrank ℝ ((ℝ × ℝ) × ℝ) = 3 := by simp [Module.finrank_prod]
    rwa [hdim] at hlor
  · refine ⟨⟨⟨grwUnitTimeField (JF := JF) (⊤ : Opens ℝ) ((ℝ × ℝ) × ℝ),
        contMDiff_grwUnitTimeField (⊤ : Opens ℝ)⟩, fun p ↦ ?_⟩⟩
    change warpedCounterGRWMetric p
      (grwUnitTimeField (JF := JF) (⊤ : Opens ℝ) ((ℝ × ℝ) × ℝ) p)
      (grwUnitTimeField (JF := JF) (⊤ : Opens ℝ) ((ℝ × ℝ) × ℝ) p) < 0
    rw [warpedCounterGRWMetric_def, grwWarpedMetric_grwUnitTimeField_self]
    norm_num
  · exact isChakiPseudosymmetric_of_isLocalIsometry_diffeomorph
      warpedCounterDiffeomorph.symm isLocalIsometry_warpedCounterDiffeomorph_symm
      isChakiPseudosymmetric_warpedCounterMetric
  · rw [isGRWSpacetime_def]
    refine ⟨(⊤ : Opens ℝ), ⟨0, trivial⟩, isPreconnected_univ,
      fun _ ↦ 1, contMDiff_const, fun _ ↦ one_pos,
      (ℝ × ℝ) × ℝ, inferInstance, inferInstance, inferInstance,
      ModelProd (ModelProd ℝ ℝ) ℝ, inferInstance, JF,
      (ℝ × ℝ) × ℝ, inferInstance, inferInstance, inferInstance, inferInstance,
      warpedCounterFiberMetric,
      Diffeomorph.refl Igrw (↥(⊤ : Opens ℝ) × ((ℝ × ℝ) × ℝ)) ∞, ?_⟩
    rw [← warpedCounterGRWMetric_def]
    exact ContMDiffNondegenerateMetric.IsLocalIsometry.id (g := warpedCounterGRWMetric)
  · rw [warpedCounterGRWMetric_def, admitsTimelikeConcircularVectorField_iff]
    exact ⟨grwCanonicalField (JF := JF) (⊤ : Opens ℝ) ((ℝ × ℝ) × ℝ) (fun _ ↦ 1), _,
      isTimelikeConcircularVectorField_grwCanonicalField (JF := JF) (F := (ℝ × ℝ) × ℝ)
        (⊤ : Opens ℝ) (fun _ ↦ 1) contMDiff_const (fun _ ↦ one_pos) warpedCounterFiberMetric⟩
  · exact not_isPerfectFluidSpacetime_of_isLocalIsometry_diffeomorph
      warpedCounterDiffeomorph isLocalIsometry_warpedCounterMetric_grw
      not_isPerfectFluidSpacetime_warpedCounterMetric

/-- **Formal refutation of Theorem 1** (`\label{thm1}`, `manuscript.tex:175-178`): not every
connected Hausdorff four-dimensional time-oriented Lorentzian Chaki pseudosymmetric `(PS)_4` GRW
spacetime is a perfect fluid spacetime. -/
theorem not_every_pseudosymmetric_grw_is_perfect_fluid :
    ¬ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
        {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [PreconnectedSpace M]
        (g : ContMDiffNondegenerateMetric (I := I) (M := M)),
        Module.finrank ℝ E = 4 → IsLorentzianMetric 3 g → Nonempty (TimeOrientation g) →
          IsChakiPseudosymmetric g → IsGRWSpacetime g → IsPerfectFluidSpacetime g) := by
  intro h
  exact not_isPerfectFluidSpacetime_warpedCounterMetric
    (h warpedCounterMetric (by simp)
      isLorentzianMetric_warpedCounterMetric ⟨warpedCounterTimeOrientation⟩
      isChakiPseudosymmetric_warpedCounterMetric isGRWSpacetime_warpedCounterMetric)

/-- Stronger refutation of Theorem 1 via Theorem A: not every connected Hausdorff
four-dimensional time-oriented Lorentzian `(PS)_4` spacetime admitting a timelike concircular
vector field is a perfect fluid spacetime. -/
theorem not_every_pseudosymmetric_concircular_is_perfect_fluid :
    ¬ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
        {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [PreconnectedSpace M]
        (g : ContMDiffNondegenerateMetric (I := I) (M := M)),
        Module.finrank ℝ E = 4 → IsLorentzianMetric 3 g → Nonempty (TimeOrientation g) →
          IsChakiPseudosymmetric g → AdmitsTimelikeConcircularVectorField g →
          IsPerfectFluidSpacetime g) := by
  intro h
  exact not_isPerfectFluidSpacetime_warpedCounterMetric
    (h warpedCounterMetric (by simp)
      isLorentzianMetric_warpedCounterMetric ⟨warpedCounterTimeOrientation⟩
      isChakiPseudosymmetric_warpedCounterMetric
      admitsTimelikeConcircularVectorField_warpedCounterMetric)

/-- Direct refutation of the proof step used for Theorem 1 (`manuscript.tex:193-200`, via
Theorem B): not every connected Hausdorff four-dimensional time-oriented Lorentzian `(PS)_4`
spacetime admitting a unit timelike torse-forming Ricci eigenvector is a perfect fluid spacetime. -/
theorem not_every_pseudosymmetric_torseForming_is_perfect_fluid :
    ¬ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
        {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [PreconnectedSpace M]
        (g : ContMDiffNondegenerateMetric (I := I) (M := M)),
        Module.finrank ℝ E = 4 → IsLorentzianMetric 3 g → Nonempty (TimeOrientation g) →
          IsChakiPseudosymmetric g → AdmitsTorseFormingRicciEigenvector g →
          IsPerfectFluidSpacetime g) := by
  intro h
  exact not_isPerfectFluidSpacetime_warpedCounterMetric
    (h warpedCounterMetric (by simp)
      isLorentzianMetric_warpedCounterMetric ⟨warpedCounterTimeOrientation⟩
      isChakiPseudosymmetric_warpedCounterMetric
      admitsTorseFormingRicciEigenvector_warpedCounterMetric)

end Theorem1Refutations

section Theorem2Refutations

/-- Summary of all verified global and local properties of the Theorem 2 counterexample
`conformalWaveMetric` on `EuclideanSpace ℝ (Fin 4)`. -/
theorem theorem2_counterexample_conformal_ppWave :
    IsLorentzianMetric 3 conformalWaveMetric ∧
      Nonempty (TimeOrientation conformalWaveMetric) ∧
      IsConformallyFlat conformalWaveMetric ∧
      IsChakiPseudosymmetric conformalWaveMetric ∧
      (∀ x, conformalWaveMetric.leviCivitaConnection.derivCurvatureTensor
        conformalWaveMetric.leviCivitaConnection x ≠ 0) ∧
      ¬ IsGRWSpacetime conformalWaveMetric ∧
      ∀ (V : Opens (EuclideanSpace ℝ (Fin 4))),
        (V : Set (EuclideanSpace ℝ (Fin 4))).Nonempty →
        ¬ IsGRWSpacetime (conformalWaveMetric.restrictOpenTangentSpace V) ∧
          ¬ AdmitsTimelikeConcircularVectorField
            (conformalWaveMetric.restrictOpenTangentSpace V) ∧
          ¬ AdmitsTorseFormingRicciEigenvector
            (conformalWaveMetric.restrictOpenTangentSpace V) ∧
          ¬ IsPerfectFluidSpacetime (conformalWaveMetric.restrictOpenTangentSpace V) :=
  ⟨isLorentzianMetric_conformalWaveMetric,
    ⟨conformalWaveTimeOrientation⟩,
    isConformallyFlat_conformalWaveMetric,
    isChakiPseudosymmetric_conformalWaveMetric,
    derivCurvatureTensor_conformalWaveMetric_ne_zero,
    not_isGRWSpacetime_conformalWaveMetric,
    fun V hV ↦
      ⟨not_isGRWSpacetime_conformalWaveMetric_open V hV,
        not_admitsTimelikeConcircularVectorField_conformalWaveMetric_open V hV,
        not_admitsTorseFormingRicciEigenvector_conformalWaveMetric_open V hV,
        not_isPerfectFluidSpacetime_conformalWaveMetric_open V hV⟩⟩

/-- **Formal refutation of Theorem 2** (`\label{thm2}`, `manuscript.tex:183-186`): not every
connected Hausdorff four-dimensional time-oriented Lorentzian conformally flat Chaki
pseudosymmetric `(PS)_4` spacetime is a GRW spacetime. -/
theorem not_every_conformally_flat_ps_is_grw :
    ¬ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
        {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [PreconnectedSpace M]
        (g : ContMDiffNondegenerateMetric (I := I) (M := M)),
        Module.finrank ℝ E = 4 → IsLorentzianMetric 3 g → Nonempty (TimeOrientation g) →
          IsConformallyFlat g → IsChakiPseudosymmetric g → IsGRWSpacetime g) := by
  intro h
  exact not_isGRWSpacetime_conformalWaveMetric
    (h conformalWaveMetric (by simp)
      isLorentzianMetric_conformalWaveMetric ⟨conformalWaveTimeOrientation⟩
      isConformallyFlat_conformalWaveMetric isChakiPseudosymmetric_conformalWaveMetric)

/-- **Local refutation of Theorem 2**: not every connected Hausdorff four-dimensional
time-oriented Lorentzian conformally flat Chaki pseudosymmetric `(PS)_4` spacetime is even
locally a GRW spacetime on some nonempty open subset. -/
theorem not_every_conformally_flat_ps_is_locally_grw :
    ¬ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
        {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [PreconnectedSpace M]
        (g : ContMDiffNondegenerateMetric (I := I) (M := M)),
        Module.finrank ℝ E = 4 → IsLorentzianMetric 3 g → Nonempty (TimeOrientation g) →
          IsConformallyFlat g → IsChakiPseudosymmetric g →
          ∃ V : Opens M, (V : Set M).Nonempty ∧ IsGRWSpacetime (g.restrictOpenTangentSpace V)) := by
  intro h
  obtain ⟨V, hV, hgrw⟩ :=
    h conformalWaveMetric (by simp)
      isLorentzianMetric_conformalWaveMetric ⟨conformalWaveTimeOrientation⟩
      isConformallyFlat_conformalWaveMetric isChakiPseudosymmetric_conformalWaveMetric
  exact not_isGRWSpacetime_conformalWaveMetric_open V hV hgrw

/-- Refutation of the intermediate perfect-fluid claim used in the proof of Theorem 2
(`manuscript.tex:342`): not every connected Hausdorff four-dimensional time-oriented Lorentzian
conformally flat `(PS)_4` spacetime is a perfect fluid spacetime. -/
theorem not_every_conformally_flat_ps_is_perfect_fluid :
    ¬ (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
        {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
        {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
        [T2Space M] [PreconnectedSpace M]
        (g : ContMDiffNondegenerateMetric (I := I) (M := M)),
        Module.finrank ℝ E = 4 → IsLorentzianMetric 3 g → Nonempty (TimeOrientation g) →
          IsConformallyFlat g → IsChakiPseudosymmetric g → IsPerfectFluidSpacetime g) := by
  intro h
  exact not_isPerfectFluidSpacetime_conformalWaveMetric
    (h conformalWaveMetric (by simp)
      isLorentzianMetric_conformalWaveMetric ⟨conformalWaveTimeOrientation⟩
      isConformallyFlat_conformalWaveMetric isChakiPseudosymmetric_conformalWaveMetric)

end Theorem2Refutations

section NonVacuity

private lemma derivCurvatureTensor_warpedCounterMetric_ne_zero_at_one :
    warpedCounterMetric.leviCivitaConnection.derivCurvatureTensor
      warpedCounterMetric.leviCivitaConnection (EuclideanSpace.single 1 (1 : ℝ)) ≠ 0 := by
  let x₀ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 1 (1 : ℝ)
  intro hzero
  have hRic0 : warpedCounterMetric.leviCivitaConnection.derivRicciTensor x₀ = 0 := by
    have hflip : ∀ a b c,
        ((warpedCounterMetric.leviCivitaConnection.derivCurvatureTensor
          warpedCounterMetric.leviCivitaConnection x₀ a).flip b).flip c = 0 := by
      intro a b c
      rw [hzero]
      ext z
      simp
    ext u w l
    rw [warpedCounterMetric.leviCivitaConnection.derivRicciTensor_eq_trace x₀ u w l,
      hflip l u w, map_zero]
    rfl
  have hdR0 : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (warpedCounterMetric.scalarCurvature warpedCounterMetric.leviCivitaConnection) x₀
      (warpedCounterFrame 1 x₀) = 0 := by
    let b := Module.finBasis ℝ (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) x₀)
    have hLC := warpedCounterMetric.isLeviCivitaConnection_leviCivitaConnection
    rw [← hLC.isMetricCompatible.sum_derivRicciTensor_dualBasis_eq_mvfderiv_scalarCurvature x₀ b]
    simp [hRic0]
  have hdiff : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (warpedCounterMetric.scalarCurvature warpedCounterMetric.leviCivitaConnection) x₀
      (warpedCounterFrame 1 x₀) = 2 := by
    have hfun : warpedCounterMetric.scalarCurvature warpedCounterMetric.leviCivitaConnection =
        fun y ↦ (-4 : ℝ) * (y 1 ^ 2 + 1)⁻¹ := by
      funext y
      rw [scalarCurvature_warpedCounterMetric, div_eq_mul_inv]
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y 1 ^ 2 + 1)
        ((2 * x₀ 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) x₀ :=
      ((((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt (x := x₀)).pow 2).add_const
        1).congr_fderiv <| by ext u; simp
    have hx₀_ne : x₀ 1 ^ 2 + 1 ≠ 0 := by positivity
    have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ (-4 : ℝ) * (y 1 ^ 2 + 1)⁻¹)
        ((-4 : ℝ) • ((ContinuousLinearMap.toSpanSingleton ℝ (-((x₀ 1 ^ 2 + 1) ^ 2)⁻¹)).comp
          ((2 * x₀ 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)))) x₀ :=
      ((hasFDerivAt_inv hx₀_ne).comp x₀ h1).const_mul (-4 : ℝ)
    have hmv : mvfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (warpedCounterMetric.scalarCurvature warpedCounterMetric.leviCivitaConnection) x₀
        (warpedCounterFrame 1 x₀) =
        fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 4) ↦ (-4 : ℝ) * (y 1 ^ 2 + 1)⁻¹) x₀
          (NormedSpace.fromTangentSpace x₀ (warpedCounterFrame 1 x₀)) := by
      rw [hfun, mvfderiv_eq_fderiv]; rfl
    rw [hmv, hd.fderiv, warpedCounterFrame_apply]
    simp [x₀]
    norm_num
  linarith

/-- Joint non-vacuity witnesses showing that all standing and local hypotheses of Theorem 1
(connected Hausdorff 4D time-oriented Lorentzian `(PS)_4` GRW spacetime) and Theorem 2
(connected Hausdorff 4D time-oriented Lorentzian conformally flat non-locally-symmetric `(PS)_4`
spacetime) are simultaneously inhabited on genuine manifolds (`warpedCounterMetric` and
`conformalWaveMetric`). -/
theorem standing_hypotheses_nonvacuous_witnesses :
    (T2Space (EuclideanSpace ℝ (Fin 4)) ∧
      ConnectedSpace (EuclideanSpace ℝ (Fin 4)) ∧
      PreconnectedSpace (EuclideanSpace ℝ (Fin 4)) ∧
      IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (EuclideanSpace ℝ (Fin 4)) ∧
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 ∧
      IsLorentzianMetric 3 warpedCounterMetric ∧
      Nonempty (TimeOrientation warpedCounterMetric) ∧
      IsChakiPseudosymmetric warpedCounterMetric ∧
      IsGRWSpacetime warpedCounterMetric ∧
      AdmitsTimelikeConcircularVectorField warpedCounterMetric ∧
      AdmitsTorseFormingRicciEigenvector warpedCounterMetric ∧
      ∃ x, warpedCounterMetric.leviCivitaConnection.derivCurvatureTensor
        warpedCounterMetric.leviCivitaConnection x ≠ 0) ∧
    (T2Space (EuclideanSpace ℝ (Fin 4)) ∧
      ConnectedSpace (EuclideanSpace ℝ (Fin 4)) ∧
      PreconnectedSpace (EuclideanSpace ℝ (Fin 4)) ∧
      IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ (EuclideanSpace ℝ (Fin 4)) ∧
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 ∧
      IsLorentzianMetric 3 conformalWaveMetric ∧
      Nonempty (TimeOrientation conformalWaveMetric) ∧
      IsConformallyFlat conformalWaveMetric ∧
      IsChakiPseudosymmetric conformalWaveMetric ∧
      (∀ x, conformalWaveMetric.leviCivitaConnection.derivCurvatureTensor
        conformalWaveMetric.leviCivitaConnection x ≠ 0) ∧
      ∀ x, conformalWaveMetric.leviCivitaConnection.ricciTensor x ≠ 0) :=
  ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance,
      by simp,
      isLorentzianMetric_warpedCounterMetric,
      ⟨warpedCounterTimeOrientation⟩,
      isChakiPseudosymmetric_warpedCounterMetric,
      isGRWSpacetime_warpedCounterMetric,
      admitsTimelikeConcircularVectorField_warpedCounterMetric,
      admitsTorseFormingRicciEigenvector_warpedCounterMetric,
      ⟨EuclideanSpace.single 1 1, derivCurvatureTensor_warpedCounterMetric_ne_zero_at_one⟩⟩,
    ⟨inferInstance, inferInstance, inferInstance, inferInstance,
      by simp,
      isLorentzianMetric_conformalWaveMetric,
      ⟨conformalWaveTimeOrientation⟩,
      isConformallyFlat_conformalWaveMetric,
      isChakiPseudosymmetric_conformalWaveMetric,
      derivCurvatureTensor_conformalWaveMetric_ne_zero,
      ricciTensor_conformalWaveMetric_ne_zero⟩⟩

end NonVacuity

end Papers.arxiv_2105_03597

end
