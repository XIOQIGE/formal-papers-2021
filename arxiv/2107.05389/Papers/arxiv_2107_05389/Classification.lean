module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tee-How Loo, Avik De, "A classification of
   conformally flat generalized Ricci recurrent pseudo-Riemannian manifolds", arXiv:2107.05389
   (v1), https://arxiv.org/abs/2107.05389, DOI: https://doi.org/10.1142/S0219887822500232.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2107_05389.LightlikeCase
public import Papers.arxiv_2107_05389.NonLightlikeCase

import Mathlib.Analysis.Convex.PathConnected
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Chart
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Metric
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Smoothness
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Hom
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.Regularity
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# Classification of Conformally Flat Generalized Ricci Recurrent Manifolds and Spacetimes

Global gluing across causal transitions and zeros of the recurrence 1-forms, establishing the
complete classification of preconnected locally conformally flat generalized Ricci recurrent
`(GR)_n` pseudo-Riemannian manifolds (`n ≥ 3`) and Lorentzian spacetimes under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2107_05389.exists_isEinsteinWith_ne_zero_of_conformallyFlat_ricciRecurrent`:
  every preconnected locally conformally flat `(GR)_n` pseudo-Riemannian manifold of dimension
  `n ≥ 3` is Einstein with a non-zero global proportionality constant `c ≠ 0`.
- `Papers.arxiv_2107_05389.isEinstein_of_isLocallyConformallyFlat_isGeneralizedRicciRecurrent`:
  every preconnected locally conformally flat `(GR)_n` pseudo-Riemannian manifold of dimension
  `n ≥ 3` is an Einstein manifold.
- `Papers.arxiv_2107_05389.exists_constantSectionalCurvature_of_conformallyFlat_ricciRecurrent`:
  every preconnected locally conformally flat `(GR)_n` pseudo-Riemannian manifold of dimension
  `n ≥ 3` has non-zero constant sectional curvature `κ ≠ 0` on all non-degenerate tangent 2-planes.
- `Papers.arxiv_2107_05389.conformally_flat_generalizedRicciRecurrent_classification`:
  signature-general classification proving that every preconnected locally conformally flat `(GR)_n`
  pseudo-Riemannian manifold of dimension `n ≥ 3` is Einstein and has either strictly positive
  (`κ > 0`) or strictly negative (`κ < 0`) constant sectional curvature.
- `Papers.arxiv_2107_05389.conformally_flat_generalizedRicciRecurrent_spacetime_classification`:
  every preconnected locally conformally flat `(GR)_{m+1}` Lorentzian spacetime of spatial dimension
  `m ≥ 2` is either a locally de Sitter spacetime or a locally anti-de Sitter spacetime.
- `Papers.arxiv_2107_05389.conformally_flat_generalizedRicciRecurrent_spacetime4_classification`:
  specialization of the spacetime classification to 4-dimensional Lorentzian spacetimes (`m = 3`).

## Source correspondence

- `main.tex` (`arXiv:2107.05389v1`):
  - Introduction, Theorem 1.1 (lines 80--86), and Section 2 (lines 303--305):
    `exists_isEinsteinWith_ne_zero_of_conformallyFlat_ricciRecurrent`,
    `isEinstein_of_isLocallyConformallyFlat_isGeneralizedRicciRecurrent`,
    `exists_constantSectionalCurvature_of_conformallyFlat_ricciRecurrent`, and
    `conformally_flat_generalizedRicciRecurrent_classification`.
  - Introduction, Corollary 1.1 (lines 88--90), and Section 2 (line 305):
    `conformally_flat_generalizedRicciRecurrent_spacetime_classification` and
    `conformally_flat_generalizedRicciRecurrent_spacetime4_classification`.

## Formalization notes

- `main.tex` (`arXiv:2107.05389v1`), Theorem 1.1 (lines 80--86)
  and Section 2, line 97: Theorem 1.1 phrases non-zero constant sectional curvature as "either a
  de Sitter space or an anti-de Sitter space", whereas Section 2 allows arbitrary
  pseudo-Riemannian index `0 ≤ q ≤ n` (for instance, the Riemannian round 3-sphere `S³` has `q = 0`
  and signature `(3, 0)` rather than Lorentzian signature). For general index `0 ≤ q ≤ n`, the
  invariant conclusion proved by the tensor-calculus argument is that `(M, g)` is Einstein of
  constant sectional curvature `κ > 0` or `κ < 0`
  (`conformally_flat_generalizedRicciRecurrent_classification`), which specializes in Lorentzian
  signature to locally de Sitter or locally anti-de Sitter spacetimes as stated in Corollary 1.1
  (`conformally_flat_generalizedRicciRecurrent_spacetime_classification`); see
  `Papers/arxiv_2107_05389/README.md` (`## Formalization Notes`).
-/

public section

open Bundle CovariantDerivative FiberBundle Filter Manifold Set TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology Papers.arxiv_2107_05389

noncomputable section

namespace Papers.arxiv_2107_05389

/-! ### 1. Trace-Free Ricci Tensor Regularity, Topology, and Parallelism at Zero Locus -/

section GlobalGluingHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- The bundled smooth `(0, 2)` trace-free Ricci tensor field `Ric - (R / n) g`. -/
private def traceFreeRicci (g : ContMDiffNondegenerateMetric (I := I) (M := M))
    (y : M) : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
  (g.leviCivitaConnection.ricciTensor y).toContinuousBilinearMap -
    (g.scalarCurvature g.leviCivitaConnection y / (Module.finrank ℝ E : ℝ)) • g y

private theorem traceFreeRicci_eq_zero_iff
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (y : M) :
    traceFreeRicci g y = 0 ↔
      ∀ u v : TangentSpace I y,
        g.leviCivitaConnection.ricciTensor y u v =
          (g.scalarCurvature g.leviCivitaConnection y / (Module.finrank ℝ E : ℝ)) * g y u v := by
  constructor
  · intro h u v
    have h0 := congr($h u v)
    simpa only [traceFreeRicci, sub_apply, smul_apply, LinearMap.toContinuousBilinearMap_apply,
      zero_apply, smul_eq_mul, sub_eq_zero] using h0
  · intro h
    ext u v
    simpa only [traceFreeRicci, sub_apply, smul_apply, LinearMap.toContinuousBilinearMap_apply,
      zero_apply, smul_eq_mul, sub_eq_zero] using h u v

private theorem contMDiff_traceFreeRicci
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ)
        x (traceFreeRicci g x)) := by
  let _ : ∀ x : M, NormedAddCommGroup (TangentSpace I x) :=
    fun _ ↦ inferInstanceAs (NormedAddCommGroup E)
  let _ : ∀ x : M, NormedSpace ℝ (TangentSpace I x) :=
    fun _ ↦ inferInstanceAs (NormedSpace ℝ E)
  apply (TauCeti.Manifold.contMDiff_hom_iff _).2
  intro X hX
  apply (TauCeti.Manifold.contMDiff_hom_iff _).2
  intro Y hY x
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_id, ?_⟩
  have hRic : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ g.leviCivitaConnection.ricciTensor y (X y) (Y y)) x :=
    g.leviCivitaConnection.contMDiffAt_ricciTensor_apply (hX x) (hY x)
  have hScal : ContMDiffAt I 𝓘(ℝ) ∞
      (fun y ↦ g.scalarCurvature g.leviCivitaConnection y / (Module.finrank ℝ E : ℝ)) x :=
    ((contMDiff_scalarCurvature g).div_const (Module.finrank ℝ E : ℝ)) x
  have hgXY : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ g y (X y) (Y y)) x := by
    simpa using (contMDiffAt_totalSpace_iff.mp ((g.contMDiff x).clm_bundle_apply₂ (hX x) (hY x))).2
  simpa [Trivial.eq_trivialization, traceFreeRicci, LinearMap.toContinuousBilinearMap_apply,
    smul_eq_mul] using hRic.sub (hScal.mul hgXY)

private theorem isClosed_setOf_bilinear_eq_zero
    {F : (y : M) → TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ}
    (hF : ∀ ⦃X Y : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) →
      Continuous (fun y ↦ F y (X y) (Y y))) :
    IsClosed {y : M | F y = 0} := by
  rw [← isOpen_compl_iff, isOpen_iff_eventually]
  intro x hx
  change F x ≠ 0 at hx
  have hex : ∃ u v : TangentSpace I x, F x u v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (by ext u v; exact hall u v)
  obtain ⟨u, v, huv⟩ := hex
  obtain ⟨U, hU, rfl⟩ := exists_contMDiff_section_eq I E ∞ u
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  filter_upwards [(hF hU hV).continuousAt.eventually_ne huv] with y hy
  intro hFy
  rw [hFy] at hy
  exact hy rfl

private theorem isClosed_setOf_traceFreeRicci_eq_zero
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) :
    IsClosed {y : M | traceFreeRicci g y = 0} := by
  refine isClosed_setOf_bilinear_eq_zero fun X Y hX hY ↦ ?_
  have hRic : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ g.leviCivitaConnection.ricciTensor y (X y) (Y y)) :=
    fun y ↦ g.leviCivitaConnection.contMDiffAt_ricciTensor_apply (hX y) (hY y)
  have hScal : ContMDiff I 𝓘(ℝ) ∞
      (fun y ↦ g.scalarCurvature g.leviCivitaConnection y / (Module.finrank ℝ E : ℝ)) :=
    (contMDiff_scalarCurvature g).div_const (Module.finrank ℝ E : ℝ)
  have hgXY : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ g y (X y) (Y y)) := fun y ↦ by
    simpa using (contMDiffAt_totalSpace_iff.mp ((g.contMDiff y).clm_bundle_apply₂ (hX y) (hY y))).2
  exact (hRic.sub (hScal.mul hgXY)).continuous

private theorem isClosed_setOf_ricciTensor_eq_smul
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (c : ℝ) :
    IsClosed {x : M | ∀ u v : TangentSpace I x,
      g.leviCivitaConnection.ricciTensor x u v = c * g x u v} := by
  let F (y : M) : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    (g.leviCivitaConnection.ricciTensor y).toContinuousBilinearMap - c • g y
  have hset : {x : M | ∀ u v : TangentSpace I x,
      g.leviCivitaConnection.ricciTensor x u v = c * g x u v} = {y : M | F y = 0} := by
    ext x
    constructor
    · intro h
      ext u v
      simpa only [F, sub_apply, smul_apply, LinearMap.toContinuousBilinearMap_apply,
        zero_apply, smul_eq_mul, sub_eq_zero] using h u v
    · intro h u v
      have h0 := congr($h u v)
      simpa only [F, sub_apply, smul_apply, LinearMap.toContinuousBilinearMap_apply,
        zero_apply, smul_eq_mul, sub_eq_zero] using h0
  rw [hset]
  refine isClosed_setOf_bilinear_eq_zero fun X Y hX hY ↦ ?_
  have hRic : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ g.leviCivitaConnection.ricciTensor y (X y) (Y y)) :=
    fun y ↦ g.leviCivitaConnection.contMDiffAt_ricciTensor_apply (hX y) (hY y)
  have hgXY : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ g y (X y) (Y y)) := fun y ↦ by
    simpa using (contMDiffAt_totalSpace_iff.mp ((g.contMDiff y).clm_bundle_apply₂ (hX y) (hY y))).2
  exact (hRic.sub (contMDiff_const.mul hgXY)).continuous

private theorem isOpen_setOf_oneForm_ne_zero
    (η : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯) :
    IsOpen {y : M | η y ≠ 0} := by
  rw [isOpen_iff_eventually]
  intro x hx
  change η x ≠ 0 at hx
  have hex : ∃ v : TangentSpace I x, η x v ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hx (ContinuousLinearMap.ext hall)
  obtain ⟨v, hv⟩ := hex
  obtain ⟨V, hV, rfl⟩ := exists_contMDiff_section_eq I E ∞ v
  filter_upwards [(contMDiff_oneForm_apply η hV).continuous.continuousAt.eventually_ne hv]
    with y hy
  intro hηy
  rw [hηy] at hy
  exact hy rfl

/-- On any open set `Ω` where `A` is non-zero and at least one of `B` or `R` is non-zero, the
trace-free Ricci tensor vanishes everywhere on `Ω`, gluing the non-lightlike and locally lightlike
regimes across causal-character transitions. -/
private theorem traceFreeRicci_eq_zero_of_isOpen
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {A B : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯}
    (hn : 3 ≤ Module.finrank ℝ E)
    (hcf : IsLocallyConformallyFlat g)
    (hgr_eq : IsGeneralizedRicciRecurrentEq g A B)
    {Ω : Set M} (hA_ne : ∀ y ∈ Ω, A y ≠ 0)
    (hBR : ∀ y ∈ Ω, B y ≠ 0 ∨ g.scalarCurvature g.leviCivitaConnection y ≠ 0) :
    ∀ y ∈ Ω, traceFreeRicci g y = 0 := by
  let s : M → ℝ := fun z ↦ g z (g.sharp z (A z)) (g.sharp z (A z))
  have hs_ne : ∀ z : M, s z ≠ 0 → traceFreeRicci g z = 0 := fun z hz ↦
    (traceFreeRicci_eq_zero_iff g z).mpr
      (ricciTensor_eq_scalarCurvature_div_of_normSq_ne_zero hcf hn hgr_eq hz)
  intro y hy
  by_cases hnull : ∀ᶠ z in 𝓝 y, s z = 0
  · exact (traceFreeRicci_eq_zero_iff g y).mpr
      (ricciTensor_eq_scalarCurvature_div_of_eventually_lightlike hcf hn hgr_eq
        (hA_ne y hy) hnull (hBR y hy))
  · have hfreq : ∃ᶠ z in 𝓝 y, z ∈ {w : M | traceFreeRicci g w = 0} := by
      rw [Filter.not_eventually] at hnull
      exact hnull.mono fun z hz ↦ hs_ne z hz
    exact (isClosed_iff_frequently.mp (isClosed_setOf_traceFreeRicci_eq_zero g)) y hfreq

/-- At any point `z` where `A z = 0`, the Levi-Civita covariant derivative of `traceFreeRicci g`
vanishes. -/
private theorem derivBilinearTensor_traceFreeRicci_eq_zero_of_apply_eq_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {A B : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯}
    (hn : 3 ≤ Module.finrank ℝ E)
    (hgr_eq : IsGeneralizedRicciRecurrentEq g A B)
    {z : M} (hAz : A z = 0) :
    g.leviCivitaConnection.derivBilinearTensor (traceFreeRicci g) z = 0 := by
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := inferInstanceAs (IsManifold I 2 M)
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let _ : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let cov := g.leviCivitaConnection
  have hBz : B z = 0 := eq_zero_of_apply_eq_zero_of_isGeneralizedRicciRecurrentEq hn hgr_eq hAz
  have hS_smooth := contMDiff_traceFreeRicci g
  have hSdiff : ∀ ⦃Y Z : Π q : M, TangentSpace I q⦄, MDiffAt (T% Y) z →
      MDiffAt (T% Z) z → MDiffAt (fun q ↦ traceFreeRicci g q (Y q) (Z q)) z :=
    fun _ _ hY hZ ↦ by
      have h := ((hS_smooth z).mdifferentiableAt (by simp)).clm_bundle_apply₂ hY hZ
      simpa [mdifferentiableAt_section] using h
  ext u v ξ
  rw [zero_apply, zero_apply, zero_apply,
    cov.derivBilinearTensor_apply_eq_extend hSdiff u v ξ]
  let U := extend E u
  let V := extend E v
  have hUd : MDiffAt (T% U) z := mdifferentiableAt_extend I E u
  have hVd : MDiffAt (T% V) z := mdifferentiableAt_extend I E v
  have hRic_d : MDiffAt (fun y ↦ cov.ricciTensor y (U y) (V y)) z :=
    cov.mdifferentiableAt_ricciTensor_apply hUd hVd
  let fR : M → ℝ := fun y ↦ g.scalarCurvature cov y / (Module.finrank ℝ E : ℝ)
  have hfR_d : MDiffAt fR z :=
    (((contMDiff_scalarCurvature g).div_const (Module.finrank ℝ E : ℝ)) z).mdifferentiableAt
      (by simp)
  have hgUV_d : MDiffAt (fun y ↦ g y (U y) (V y)) z := g.mdifferentiableAt_apply hUd hVd
  have hfun : (fun y ↦ traceFreeRicci g y (U y) (V y)) =
      (fun y ↦ cov.ricciTensor y (U y) (V y)) - fR * fun y ↦ g y (U y) (V y) := by
    funext y
    simp [traceFreeRicci, cov, fR, smul_eq_mul]
  have hdfR : mvfderiv I fR z ξ = 0 := by
    have hsmul : fR = (Module.finrank ℝ E : ℝ)⁻¹ • g.scalarCurvature cov := by
      funext y
      simp [fR, div_eq_inv_mul]
    have hdR := mvfderiv_scalarCurvature_eq_of_isGeneralizedRicciRecurrentEq hgr_eq z ξ
    rw [hAz, hBz] at hdR
    simp only [zero_apply, mul_zero, add_zero] at hdR
    rw [hsmul, TauCeti.mvfderiv_const_smul_field, smul_apply, hdR, smul_zero]
  have hdRic_z : cov.derivRicciTensor z u v ξ = 0 := by
    have h := (isGeneralizedRicciRecurrentEq_iff g A B).mp hgr_eq z ξ u v
    rw [hAz, hBz] at h
    simpa using h
  have hdRic_apply := cov.derivRicciTensor_apply hUd hVd ξ
  simp only [U, V, extend_apply_self] at hdRic_apply
  have hmc := g.isLeviCivitaConnection_leviCivitaConnection.isMetricCompatible.mvfderiv_eq hUd hVd ξ
  simp only [U, V, extend_apply_self] at hmc
  change mvfderiv I (fun y ↦ traceFreeRicci g y (U y) (V y)) z ξ -
      traceFreeRicci g z (cov U z ξ) v - traceFreeRicci g z u (cov V z ξ) = 0
  rw [hfun, mvfderiv_sub hRic_d (hfR_d.mul hgUV_d), mvfderiv_mul hfR_d hgUV_d]
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, hdfR, mul_zero, hmc,
    U, V, extend_apply_self]
  simp only [traceFreeRicci, cov, fR, sub_apply, smul_apply,
    LinearMap.toContinuousBilinearMap_apply, smul_eq_mul]
  linarith

/-- Existence of a point `x₀ : M` and a non-zero constant `c ≠ 0` such that `Ric_{x₀} = c g_{x₀}`,
extracted from any point where `B x₀ ≠ 0`. -/
private theorem exists_einstein_point_ne_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {A B : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯}
    (hn : 3 ≤ Module.finrank ℝ E)
    (hcf : IsLocallyConformallyFlat g)
    (hB_ne : B ≠ 0)
    (hgr_eq : IsGeneralizedRicciRecurrentEq g A B) :
    ∃ (x₀ : M) (c : ℝ), c ≠ 0 ∧
      ∀ u v : TangentSpace I x₀, g.leviCivitaConnection.ricciTensor x₀ u v = c * g x₀ u v := by
  have hexB : ∃ x₀ : M, B x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hB_ne (ContMDiffSection.ext fun x ↦ hall x)
  obtain ⟨x₀, hx₀⟩ := hexB
  let Ω_B : Set M := {y : M | B y ≠ 0}
  have hΩ_open : IsOpen Ω_B := isOpen_setOf_oneForm_ne_zero B
  have hA_on : ∀ y ∈ Ω_B, A y ≠ 0 := fun y hy hAy ↦
    hy (eq_zero_of_apply_eq_zero_of_isGeneralizedRicciRecurrentEq hn hgr_eq hAy)
  have hS_on : ∀ y ∈ Ω_B, traceFreeRicci g y = 0 :=
    traceFreeRicci_eq_zero_of_isOpen hn hcf hgr_eq hA_on fun y hy ↦ Or.inl hy
  let a : M → ℝ := fun y ↦
    g.scalarCurvature g.leviCivitaConnection y / (Module.finrank ℝ E : ℝ)
  have ha_on : ∀ y ∈ Ω_B, ∀ u v : TangentSpace I y,
      g.leviCivitaConnection.ricciTensor y u v = a y * g y u v :=
    fun y hy ↦ (traceFreeRicci_eq_zero_iff g y).mp (hS_on y hy)
  have had : MDifferentiableOn I 𝓘(ℝ) a Ω_B :=
    (((contMDiff_scalarCurvature g).div_const (Module.finrank ℝ E : ℝ)).mdifferentiable
      (by simp)).mdifferentiableOn
  have hzero : ∀ z ∈ Ω_B, mfderiv I 𝓘(ℝ) a z = 0 := fun z hz ↦ by
    refine mfderiv_eq_zero_of_eventually_ricciTensor_eq_smul g (by omega) ?_
    filter_upwards [hΩ_open.mem_nhds hz] with w hw using ha_on w hw
  have ha_const : a =ᶠ[𝓝 x₀] fun _ ↦ a x₀ :=
    had.eventuallyEq_const_of_mfderiv_eq_zero hΩ_open hzero hx₀
  let c : ℝ := a x₀
  refine ⟨x₀, c, ?_, ha_on x₀ hx₀⟩
  intro hc0
  have hRic_ev : ∀ᶠ y in 𝓝 x₀, ∀ u v : TangentSpace I y,
      g.leviCivitaConnection.ricciTensor y u v = 0 := by
    filter_upwards [hΩ_open.mem_nhds hx₀, ha_const] with y hy hay u v
    rw [ha_on y hy u v, hay, show a x₀ = c from rfl, hc0, zero_mul]
  have hdRic0 : ∀ u v w : TangentSpace I x₀,
      g.leviCivitaConnection.derivRicciTensor x₀ v w u = 0 := by
    intro u v w
    let V := extend E v
    let W := extend E w
    have hVd : MDiffAt (T% V) x₀ := mdifferentiableAt_extend I E v
    have hWd : MDiffAt (T% W) x₀ := mdifferentiableAt_extend I E w
    have hfun0 : (fun y ↦ g.leviCivitaConnection.ricciTensor y (V y) (W y)) =ᶠ[𝓝 x₀]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hRic_ev] with y hy using hy (V y) (W y)
    have hval := g.leviCivitaConnection.derivRicciTensor_apply hVd hWd u
    simp only [V, W, extend_apply_self] at hval
    rw [hval, hfun0.mvfderiv_eq, mvfderiv_const, zero_apply,
      hRic_ev.self_of_nhds, hRic_ev.self_of_nhds]
    ring
  have hpos : 0 < Module.finrank ℝ (TangentSpace I x₀) := by
    rw [TauCeti.finrank_tangentSpace]; omega
  have hnt : Nontrivial (TangentSpace I x₀) := Module.nontrivial_of_finrank_pos (R := ℝ) hpos
  obtain ⟨v, hv⟩ := exists_ne (0 : TangentSpace I x₀)
  have hexw : ∃ w : TangentSpace I x₀, g x₀ v w ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hv ((g.nondegenerate x₀).1 v hall)
  obtain ⟨w, hvw⟩ := hexw
  refine hx₀ (ContinuousLinearMap.ext fun u ↦ ?_)
  have heq := (isGeneralizedRicciRecurrentEq_iff g A B).mp hgr_eq x₀ u v w
  rw [hdRic0 u v w, hRic_ev.self_of_nhds v w, mul_zero, zero_add] at heq
  exact (mul_eq_zero.mp heq.symm).resolve_right hvw

/-- Openness of the non-zero Einstein locus `E_c = {x : M | Ric_x = c g_x}` (`c ≠ 0`): around any
`p ∈ E_c`, the scalar curvature `R` is non-zero on a preconnected convex chart ball `V` around `p`,
and the trace-free Ricci tensor `S = Ric - (R / n) g` vanishes at `p`, vanishes wherever `A ≠ 0` in
`V`, and is parallel wherever `S ≠ 0` in `V`, forcing `S = 0` throughout `V` by a Grönwall estimate
from the last zero along chart segments; Schur constancy on `V` then yields `V ⊆ E_c`. -/
private theorem isOpen_setOf_ricciTensor_eq_smul_of_ne_zero
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    {A B : Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯}
    (hn : 3 ≤ Module.finrank ℝ E)
    (hcf : IsLocallyConformallyFlat g)
    (hgr_eq : IsGeneralizedRicciRecurrentEq g A B)
    {c : ℝ} (hc : c ≠ 0) :
    IsOpen {x : M | ∀ u v : TangentSpace I x,
      g.leviCivitaConnection.ricciTensor x u v = c * g x u v} := by
  let _ : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _ : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) := inferInstance
  let _ : IsManifold I 2 M := IsManifold.of_le (m := 2) (n := ∞) (by simp)
  let _ : IsManifold I (1 + 1) M := inferInstanceAs (IsManifold I 2 M)
  let _ : IsManifold I 1 M := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1 + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  let _ : ContMDiffVectorBundle 1 E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let _ : ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let _ : ContMDiffVectorBundle ((∞ : ℕ∞ω) + 1) E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  let cov := g.leviCivitaConnection
  have hn0 : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let U_R : Set M := {y : M | g.scalarCurvature cov y ≠ 0}
  have hUR_open : IsOpen U_R :=
    isOpen_compl_singleton.preimage (contMDiff_scalarCurvature g).continuous
  have hS_smooth := contMDiff_traceFreeRicci g
  rw [isOpen_iff_eventually]
  intro p hp
  have hRp_eq : g.scalarCurvature cov p = (Module.finrank ℝ E : ℝ) * c :=
    scalarCurvature_eq_of_ricciTensor_eq_smul g hp
  have hpUR : p ∈ U_R := by
    change g.scalarCurvature cov p ≠ 0
    rw [hRp_eq]
    exact mul_ne_zero hn0 hc
  have hSp : traceFreeRicci g p = 0 := by
    rw [traceFreeRicci_eq_zero_iff]
    intro u v
    rw [hp u v, hRp_eq, mul_div_cancel_left₀ _ hn0]
  let ch := extChartAt I p
  let e := trivializationAt E (TangentSpace I : M → Type _) p
  have hpe : p ∈ e.baseSet := mem_baseSet_trivializationAt E _ p
  have hcp : ch p ∈ ch.target ∩ ch.symm ⁻¹' (U_R ∩ e.baseSet) := by
    refine ⟨mem_extChartAt_target p, ?_⟩
    simp only [mem_preimage, ch, extChartAt_to_inv]
    exact ⟨hpUR, hpe⟩
  have hnhdsW : ch.target ∩ ch.symm ⁻¹' (U_R ∩ e.baseSet) ∈ 𝓝[range I] ch p :=
    inter_mem (extChartAt_target_mem_nhdsWithin p)
      ((continuousAt_extChartAt_symm p).continuousWithinAt.preimage_mem_nhdsWithin
        ((hUR_open.inter e.open_baseSet).mem_nhds hcp.2))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp hnhdsW
  let W : Set E := range I ∩ Metric.ball (ch p) r
  have hsub : W ⊆ ch.target ∩ ch.symm ⁻¹' (U_R ∩ e.baseSet) :=
    fun u hu ↦ hball ⟨hu.2, hu.1⟩
  have hconv : Convex ℝ W := I.convex_range.inter (convex_ball _ _)
  have hcp_mem : ch p ∈ W :=
    ⟨extChartAt_target_subset_range p (mem_extChartAt_target p), Metric.mem_ball_self hr⟩
  let V : Set M := ch.source ∩ ch ⁻¹' Metric.ball (ch p) r
  have hV_open : IsOpen V :=
    (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p)
      Metric.isOpen_ball
  have hpV : p ∈ V := ⟨mem_extChartAt_source p, Metric.mem_ball_self hr⟩
  have hV_sub : V ⊆ U_R ∩ e.baseSet := fun y hy ↦ by
    have hyW : ch y ∈ W := ⟨extChartAt_target_subset_range p (ch.map_source hy.1), hy.2⟩
    simpa only [mem_preimage, ch.left_inv hy.1] using (hsub hyW).2
  have hV_eq : V = ch.symm '' W := by
    ext y
    constructor
    · intro hy
      exact ⟨ch y, ⟨extChartAt_target_subset_range p (ch.map_source hy.1), hy.2⟩,
        ch.left_inv hy.1⟩
    · rintro ⟨w, hw, rfl⟩
      have hw_tgt : w ∈ ch.target := (hsub hw).1
      exact ⟨ch.map_target hw_tgt, by simpa only [mem_preimage, ch.right_inv hw_tgt] using hw.2⟩
  have hV_preconn : IsPreconnected V := by
    rw [hV_eq]
    exact hconv.isPreconnected.image ch.symm
      ((continuousOn_extChartAt_symm p).mono fun w hw ↦ (hsub hw).1)
  -- At any `z ∈ V` where `traceFreeRicci g z ≠ 0`, `A z = 0`, so `∇(traceFreeRicci g)_z = 0`.
  have hpar_of_ne : ∀ z ∈ V, traceFreeRicci g z ≠ 0 →
      cov.derivBilinearTensor (traceFreeRicci g) z = 0 := by
    intro z hzV hSz
    have hAz : A z = 0 := by
      by_contra hAz_ne
      let Ω_A : Set M := V ∩ {q : M | A q ≠ 0}
      have hSz0 : traceFreeRicci g z = 0 :=
        traceFreeRicci_eq_zero_of_isOpen hn hcf hgr_eq
          (Ω := Ω_A) (fun q hq ↦ hq.2) (fun q hq ↦ Or.inr (hV_sub hq.1).1)
          z ⟨hzV, hAz_ne⟩
      exact hSz hSz0
    exact derivBilinearTensor_traceFreeRicci_eq_zero_of_apply_eq_zero hn hgr_eq hAz
  -- Show `traceFreeRicci g y = 0` for every `y ∈ V` via Grönwall from the last zero on `[0, 1]`.
  let _ : ContMDiffCovariantDerivativeOn E ∞ cov.toFun e.baseSet :=
    cov.contMDiffCovariantDerivativeOn_of_isOpen e.open_baseSet
  let Γ := christoffelMap (Module.finBasis ℝ E) (cov.isCovariantDerivativeOn (s := e.baseSet))
  have hΓ_smooth : CMDiff[e.baseSet] ∞ Γ :=
    contMDiffOn_christoffelMap (Module.finBasis ℝ E)
      (cov.isCovariantDerivativeOn (s := e.baseSet))
  let Φ : M → E →L[ℝ] E →L[ℝ] ℝ := fun y ↦
    ((traceFreeRicci g y).toLinearMap₁₂.compl₁₂
      (e.symmₗ ℝ y) (e.symmₗ ℝ y)).toContinuousBilinearMap
  have hΦ_smooth : ContMDiffOn I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ Φ e.baseSet :=
    e.contMDiffOn_compl₁₂_symmₗ hS_smooth.contMDiffOn
  have hS_zero_on_V : ∀ y ∈ V, traceFreeRicci g y = 0 := by
    intro y hyV
    by_contra hSy_ne
    have hy_mem : ch y ∈ W :=
      ⟨extChartAt_target_subset_range p (ch.map_source hyV.1), hyV.2⟩
    have hy_in : y ∈ U_R ∩ e.baseSet := hV_sub hyV
    let u : ℝ → E := fun t ↦ (1 - t) • ch p + t • ch y
    have hu_mem : ∀ t ∈ Icc (0 : ℝ) 1, u t ∈ W := fun t ht ↦
      hconv hcp_mem hy_mem (sub_nonneg.2 ht.2) ht.1 (by ring)
    let γ : ℝ → M := fun t ↦ ch.symm (u t)
    have hγ0 : γ 0 = p := by simp [γ, u, ch]
    have hγ1 : γ 1 = y := by simpa [γ, u] using ch.left_inv hyV.1
    have hγ_V : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ V := fun t ht ↦ by
      rw [hV_eq]
      exact ⟨u t, hu_mem t ht, rfl⟩
    have hγ_in : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U_R ∩ e.baseSet :=
      fun t ht ↦ hV_sub (hγ_V t ht)
    have hu_smooth : ContDiff ℝ ∞ u := by fun_prop
    have hγ_smooth : ContMDiffOn 𝓘(ℝ, ℝ) I 2 γ (Icc 0 1) := by
      have hsymm : ContMDiffOn 𝓘(ℝ, E) I 2 ch.symm ch.target :=
        contMDiffOn_extChartAt_symm (I := I) (n := 2) p
      exact hsymm.comp (hu_smooth.of_le (by simp)).contMDiff.contMDiffOn
        fun t ht ↦ (hsub (hu_mem t ht)).1
    have hγ_mdiff : MDifferentiableOn 𝓘(ℝ, ℝ) I γ (Icc 0 1) :=
      hγ_smooth.mdifferentiableOn (by norm_num)
    have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
    let ψ : ℝ → E →L[ℝ] E →L[ℝ] ℝ := fun t ↦ Φ (γ t)
    have hψ0 : ψ 0 = 0 := by
      rw [show ψ 0 = Φ (γ 0) from rfl, hγ0]
      ext v w
      simp [Φ, hSp]
    have hψ1_ne : ψ 1 ≠ 0 := by
      intro hψ1
      rw [show ψ 1 = Φ y from by simp [ψ, hγ1]] at hψ1
      apply hSy_ne
      ext u_vec w_vec
      rw [← e.symmL_continuousLinearMapAt (R := ℝ) hy_in.2 u_vec,
        ← e.symmL_continuousLinearMapAt (R := ℝ) hy_in.2 w_vec]
      have hval := congr($hψ1 (e.continuousLinearMapAt ℝ y u_vec)
        (e.continuousLinearMapAt ℝ y w_vec))
      simpa [Φ, e.symmL_apply hy_in.2, e.symmₗ_apply hy_in.2] using hval
    let Mv (t : ℝ) : E →L[ℝ] E := (Γ (γ t)).flip (ch y - ch p)
    let ψ' (t : ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
      (ψ t).comp (Mv t) + ((ψ t).flip.comp (Mv t)).flip
    have hψ'_apply (t : ℝ) (v w : E) :
        ψ' t v w = ψ t (Γ (γ t) v (ch y - ch p)) w + ψ t v (Γ (γ t) w (ch y - ch p)) := by
      simp only [ψ', Mv, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.flip_apply]
    have hψ_smooth : ContDiffOn ℝ 1 ψ (Icc 0 1) := by
      have hcomp : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) 1 ψ (Icc 0 1) :=
        (hΦ_smooth.of_le (by simp)).comp (hγ_smooth.of_le one_le_two)
          (fun t ht ↦ (hγ_in t ht).2)
      exact contMDiffOn_iff_contDiffOn.mp hcomp
    have hψ_diff (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        DifferentiableWithinAt ℝ ψ (Icc 0 1) t :=
      (hψ_smooth t ht).differentiableWithinAt one_ne_zero
    have hderiv_of_par (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
        (hpar_t : cov.derivBilinearTensor (traceFreeRicci g) (γ t) = 0) :
        derivWithin ψ (Icc 0 1) t = ψ' t := by
      ext v w
      let ev : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
        (ContinuousLinearMap.apply ℝ ℝ w).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) v)
      have hev : HasDerivWithinAt (fun r ↦ ψ r v w)
          (derivWithin ψ (Icc 0 1) t v w) (Icc 0 1) t :=
        ev.hasFDerivAt.comp_hasDerivWithinAt t (hψ_diff t ht).hasDerivWithinAt
      let Vf (a : E) (r : ℝ) : TangentSpace I (γ r) := e.symm (γ r) a
      have hcoord_const (a : E) :
          EqOn (sectionCoord ℝ (F := E) γ (Vf a) p) (fun _ ↦ a) (Icc 0 1) := fun r hr ↦ by
        rw [sectionCoord_apply,
          Bundle.Trivialization.continuousLinearMapAt_apply_of_mem ℝ e (hγ_in r hr).2]
        exact congrArg Prod.snd (e.apply_mk_symm (hγ_in r hr).2 a)
      have hV_coord (a : E) :
          DifferentiableWithinAt ℝ (sectionCoord ℝ (F := E) γ (Vf a) (γ t)) (Icc 0 1) t := by
        have hsec : CMDiff[e.baseSet] ∞ (T% (fun q ↦ e.symm q a)) := contMDiffOn_symm_baseSet a
        have hlift : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I.tangent
            (fun r ↦ TotalSpace.mk' E (γ r) (Vf a r)) (Icc 0 1) t :=
          ((hsec.mdifferentiableOn (by simp)) (γ t) (hγ_in t ht).2).comp t (hγ_mdiff t ht)
            (fun r hr ↦ (hγ_in r hr).2)
        exact differentiableWithinAt_sectionCoord γ (Vf a) hlift
          (mem_baseSet_trivializationAt E (TangentSpace I) (γ t))
      have hBdiff : ∀ ⦃Y Z : Π q : M, TangentSpace I q⦄, MDiffAt (T% Y) (γ t) →
          MDiffAt (T% Z) (γ t) → MDiffAt (fun q ↦ traceFreeRicci g q (Y q) (Z q)) (γ t) :=
        fun _ _ hY hZ ↦ by
          have h := ((hS_smooth (γ t)).mdifferentiableAt (by simp)).clm_bundle_apply₂ hY hZ
          simpa [mdifferentiableAt_section] using h
      have hBcompat : ∀ ⦃Y Z : Π q : M, TangentSpace I q⦄, MDiffAt (T% Y) (γ t) →
          MDiffAt (T% Z) (γ t) → ∀ ξ : TangentSpace I (γ t),
            mvfderiv I (fun q ↦ traceFreeRicci g q (Y q) (Z q)) (γ t) ξ =
              traceFreeRicci g (γ t) (cov Y (γ t) ξ) (Z (γ t)) +
                traceFreeRicci g (γ t) (Y (γ t)) (cov Z (γ t) ξ) :=
        fun Y Z hY hZ ξ ↦ by
          have hp0 := congr($hpar_t (Y (γ t)) (Z (γ t)) ξ)
          rw [cov.derivBilinearTensor_apply hBdiff hY hZ ξ] at hp0
          simp only [zero_apply] at hp0
          linarith
      have hprod := CovariantDerivative.hasDerivWithinAt_apply_alongCurveWithin
        (cov := cov) (b := traceFreeRicci g) hBdiff hBcompat (hγ_mdiff t ht)
        (hV_coord v) (hV_coord w)
      have hψ_eq : EqOn (fun r ↦ ψ r v w)
          (fun r ↦ traceFreeRicci g (γ r) (Vf v r) (Vf w r)) (Icc 0 1) :=
        fun r hr ↦ by simp [ψ, Φ, Vf, e.symmₗ_apply (hγ_in r hr).2]
      have hprod' := hprod.congr hψ_eq (hψ_eq ht)
      have halong (a : E) :
          alongCurveWithin cov γ (Vf a) (Icc 0 1) t =
            e.symmL ℝ (γ t) (Γ (γ t) a (ch y - ch p)) := by
        rw [← symmL_alongCurveInChartWithin cov γ (Vf a) (hγ_in t ht).2
          (hγ_mdiff t ht) (hV_coord a), alongCurveInChartWithin_apply]
        have hd_sec : derivWithin (sectionCoord ℝ (F := E) γ (Vf a) p) (Icc 0 1) t = 0 :=
          ((hasDerivWithinAt_const t (Icc 0 1) a).congr (hcoord_const a)
            (hcoord_const a ht)).derivWithin (huniq t ht)
        have hc_eq : EqOn (ch ∘ γ) u (Icc 0 1) :=
          fun r hr ↦ ch.right_inv (hsub (hu_mem r hr)).1
        have hu_deriv : HasDerivWithinAt u (ch y - ch p) (Icc 0 1) t := by
          have h1 : HasDerivAt (fun r : ℝ ↦ (1 - r) • ch p + r • ch y)
              (((0 : ℝ) - 1) • ch p + (1 : ℝ) • ch y) t :=
            HasDerivAt.add
              (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const (ch p))
              ((hasDerivAt_id t).smul_const (ch y))
          convert h1.hasDerivWithinAt using 1
          simp [sub_eq_add_neg, add_comm]
        have hd_u : derivWithin (ch ∘ γ) (Icc 0 1) t = ch y - ch p :=
          (hu_deriv.congr hc_eq (hc_eq ht)).derivWithin (huniq t ht)
        have hv_at : sectionCoord ℝ (F := E) γ (Vf a) p t = a := hcoord_const a ht
        change e.symmL ℝ (γ t)
            (derivWithin (sectionCoord ℝ (F := E) γ (Vf a) p) (Icc 0 1) t +
              Γ (γ t) (sectionCoord ℝ (F := E) γ (Vf a) p t)
                (derivWithin (ch ∘ γ) (Icc 0 1) t)) = _
        rw [hd_sec, zero_add, hv_at, hd_u]
      have hderiv_val : derivWithin ψ (Icc 0 1) t v w =
          traceFreeRicci g (γ t) (alongCurveWithin cov γ (Vf v) (Icc 0 1) t) (Vf w t) +
            traceFreeRicci g (γ t) (Vf v t) (alongCurveWithin cov γ (Vf w) (Icc 0 1) t) :=
        (hev.derivWithin (huniq t ht)).symm.trans (hprod'.derivWithin (huniq t ht))
      rw [hderiv_val, halong v, halong w, hψ'_apply]
      have hsymm_eq (q₁ q₂ : E) :
          traceFreeRicci g (γ t) (e.symmL ℝ (γ t) q₁) (e.symmL ℝ (γ t) q₂) = ψ t q₁ q₂ := by
        simp [ψ, Φ, e.symmL_apply (hγ_in t ht).2, e.symmₗ_apply (hγ_in t ht).2]
      have hV_eq' (a : E) : Vf a t = e.symmL ℝ (γ t) a :=
        (e.symmL_apply (hγ_in t ht).2 a).symm
      rw [hV_eq' v, hV_eq' w, hsymm_eq, hsymm_eq]
    have hMv_cont : ContinuousOn Mv (Icc 0 1) := by
      have hΓ_cont : ContinuousOn (fun t ↦ Γ (γ t)) (Icc 0 1) :=
        hΓ_smooth.continuousOn.comp hγ_smooth.continuousOn (fun t ht ↦ (hγ_in t ht).2)
      have hflip : ContinuousOn (fun t ↦ (Γ (γ t)).flip) (Icc 0 1) :=
        (ContinuousLinearMap.flipₗᵢ ℝ E E E).continuous.comp_continuousOn hΓ_cont
      exact hflip.clm_apply continuousOn_const
    have hψ_cont : ContinuousOn ψ (Icc 0 1) := hψ_smooth.continuousOn
    have hψ'_cont : ContinuousOn ψ' (Icc 0 1) := by
      have h1 : ContinuousOn (fun t ↦ (ψ t).comp (Mv t)) (Icc 0 1) :=
        hψ_cont.clm_comp hMv_cont
      have hflip_ψ : ContinuousOn (fun t ↦ (ψ t).flip) (Icc 0 1) :=
        (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).continuous.comp_continuousOn hψ_cont
      have h2 : ContinuousOn (fun t ↦ ((ψ t).flip.comp (Mv t)).flip) (Icc 0 1) :=
        (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).continuous.comp_continuousOn
          (hflip_ψ.clm_comp hMv_cont)
      exact h1.add h2
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hMv_cont
    let K : ℝ := 2 * max C 0
    have hbound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖ψ' t‖ ≤ K * ‖ψ t‖ := by
      have hMt : ‖Mv t‖ ≤ max C 0 := (hC t ht).trans (le_max_left C 0)
      have h1 : ‖(ψ t).comp (Mv t)‖ ≤ ‖ψ t‖ * max C 0 :=
        (ContinuousLinearMap.opNorm_comp_le (ψ t) (Mv t)).trans
          (mul_le_mul_of_nonneg_left hMt (norm_nonneg _))
      have hflip_norm : ‖(ψ t).flip‖ = ‖ψ t‖ :=
        (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).norm_map (ψ t)
      have h2 : ‖((ψ t).flip.comp (Mv t)).flip‖ ≤ ‖ψ t‖ * max C 0 := by
        have hiso : ‖((ψ t).flip.comp (Mv t)).flip‖ = ‖(ψ t).flip.comp (Mv t)‖ :=
          (ContinuousLinearMap.flipₗᵢ ℝ E E ℝ).norm_map ((ψ t).flip.comp (Mv t))
        rw [hiso]
        exact (ContinuousLinearMap.opNorm_comp_le (ψ t).flip (Mv t)).trans
          (by rw [hflip_norm]; exact mul_le_mul_of_nonneg_left hMt (norm_nonneg _))
      calc ‖ψ' t‖
          ≤ ‖(ψ t).comp (Mv t)‖ + ‖((ψ t).flip.comp (Mv t)).flip‖ := norm_add_le _ _
        _ ≤ ‖ψ t‖ * max C 0 + ‖ψ t‖ * max C 0 := add_le_add h1 h2
        _ = K * ‖ψ t‖ := by simp only [K]; ring
    -- Let `t₀ = sSup K₀` be the last zero of `ψ` on `[0, 1]`.
    let K₀ : Set ℝ := Icc (0 : ℝ) 1 ∩ ψ ⁻¹' {0}
    have hK₀_closed : IsClosed K₀ :=
      hψ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hK₀_compact : IsCompact K₀ :=
      isCompact_Icc.of_isClosed_subset hK₀_closed inter_subset_left
    have h0_mem : (0 : ℝ) ∈ K₀ := ⟨⟨le_rfl, zero_le_one⟩, hψ0⟩
    let t₀ : ℝ := sSup K₀
    have ht₀_mem : t₀ ∈ K₀ := hK₀_compact.sSup_mem ⟨0, h0_mem⟩
    have ht₀_Icc : t₀ ∈ Icc (0 : ℝ) 1 := ht₀_mem.1
    have hψt₀ : ψ t₀ = 0 := ht₀_mem.2
    have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀_Icc.2 fun h1 ↦ hψ1_ne (h1 ▸ hψt₀)
    have hderiv_Ioc : ∀ t ∈ Ioc t₀ 1, derivWithin ψ (Icc 0 1) t = ψ' t := by
      intro t ht
      have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht₀_Icc.1.trans ht.1.le, ht.2⟩
      have ht_not : t ∉ K₀ := notMem_of_csSup_lt ht.1 hK₀_compact.bddAbove
      have hψt_ne : ψ t ≠ 0 := fun h0 ↦ ht_not ⟨ht_Icc, h0⟩
      have hSt_ne : traceFreeRicci g (γ t) ≠ 0 := by
        intro hSt0
        apply hψt_ne
        ext v w
        simp [ψ, Φ, hSt0]
      exact hderiv_of_par t ht_Icc (hpar_of_ne (γ t) (hγ_V t ht_Icc) hSt_ne)
    have hderiv_t₀ : derivWithin ψ (Icc 0 1) t₀ = ψ' t₀ := by
      have hd_cont : ContinuousOn (derivWithin ψ (Icc 0 1)) (Icc 0 1) :=
        hψ_smooth.continuousOn_derivWithin huniq le_rfl
      have hsub_Ioc : Ioc t₀ 1 ⊆ Icc (0 : ℝ) 1 :=
        fun t ht ↦ ⟨ht₀_Icc.1.trans ht.1.le, ht.2⟩
      have ht₁ : Tendsto (derivWithin ψ (Icc 0 1)) (𝓝[Ioc t₀ 1] t₀)
          (𝓝 (derivWithin ψ (Icc 0 1) t₀)) :=
        (hd_cont t₀ ht₀_Icc).mono hsub_Ioc
      have ht₂ : Tendsto ψ' (𝓝[Ioc t₀ 1] t₀) (𝓝 (ψ' t₀)) :=
        (hψ'_cont t₀ ht₀_Icc).mono hsub_Ioc
      have heq_ev : derivWithin ψ (Icc 0 1) =ᶠ[𝓝[Ioc t₀ 1] t₀] ψ' :=
        eventually_nhdsWithin_of_forall hderiv_Ioc
      have hneBot : (𝓝[Ioc t₀ 1] t₀).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp
          (by rw [closure_Ioc ht₀_lt.ne]; exact ⟨le_rfl, ht₀_lt.le⟩)
      exact tendsto_nhds_unique (ht₁.congr' heq_ev) ht₂
    have hsub_t₀ : Icc t₀ 1 ⊆ Icc (0 : ℝ) 1 :=
      fun t ht ↦ ⟨ht₀_Icc.1.trans ht.1, ht.2⟩
    have hhasDeriv_t₀ (t : ℝ) (ht : t ∈ Icc t₀ 1) :
        HasDerivWithinAt ψ (ψ' t) (Icc t₀ 1) t := by
      have ht_Icc : t ∈ Icc (0 : ℝ) 1 := hsub_t₀ ht
      have hderiv_t : derivWithin ψ (Icc 0 1) t = ψ' t := by
        rcases eq_or_lt_of_le ht.1 with rfl | hgt
        · exact hderiv_t₀
        · exact hderiv_Ioc t ⟨hgt, ht.2⟩
      rw [← hderiv_t]
      exact (hψ_diff t ht_Icc).hasDerivWithinAt.mono hsub_t₀
    have hbound_t₀ (t : ℝ) (ht : t ∈ Icc t₀ 1) : ‖ψ' t‖ ≤ K * ‖ψ t‖ :=
      hbound t (hsub_t₀ ht)
    have hψ1_eq : ψ 1 = 0 :=
      TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc hhasDeriv_t₀ hbound_t₀
        ⟨le_rfl, ht₀_lt.le⟩ hψt₀ 1 ⟨ht₀_lt.le, le_rfl⟩
    exact hψ1_ne hψ1_eq
  -- Schur / Bianchi constancy on the open preconnected set `V` gives `R / n = c` on `V`.
  let a : M → ℝ := fun y ↦ g.scalarCurvature cov y / (Module.finrank ℝ E : ℝ)
  have ha_V : ∀ y ∈ V, ∀ u v : TangentSpace I y, cov.ricciTensor y u v = a y * g y u v :=
    fun y hy ↦ (traceFreeRicci_eq_zero_iff g y).mp (hS_zero_on_V y hy)
  have hap : a p = c := by
    dsimp only [a]
    rw [hRp_eq, mul_div_cancel_left₀ _ hn0]
  filter_upwards [hV_open.mem_nhds hpV] with y hyV u v
  have hay : a y = c :=
    (eq_of_isOpen_isPreconnected_ricciTensor_eq_smul g (by omega) hV_open hV_preconn
      ha_V y hyV p hpV).trans hap
  rw [ha_V y hyV u v, hay]

end GlobalGluingHelpers

/-! ### 2. Main Pseudo-Riemannian and Lorentzian Spacetime Classification Theorems -/

section ClassificationTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]

/-- Every preconnected locally conformally flat generalized Ricci recurrent smooth pseudo-Riemannian
manifold of dimension at least `3` is Einstein with a non-zero global Einstein constant `c ≠ 0`. -/
theorem exists_isEinsteinWith_ne_zero_of_conformallyFlat_ricciRecurrent
    [PreconnectedSpace M] {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hn : 3 ≤ Module.finrank ℝ E)
    (hcf : IsLocallyConformallyFlat g) (hgr : IsGeneralizedRicciRecurrent g) :
    ∃ c : ℝ, c ≠ 0 ∧ IsEinsteinWith g c := by
  obtain ⟨A, B, hAB⟩ := (isGeneralizedRicciRecurrent_iff g).mp hgr
  obtain ⟨_, _, hB_ne, hgr_eq⟩ := (isGeneralizedRicciRecurrentWith_iff g A B).mp hAB
  obtain ⟨x₀, c, hc_ne, hx₀⟩ := exists_einstein_point_ne_zero hn hcf hB_ne hgr_eq
  let E_c : Set M := {x : M | ∀ u v : TangentSpace I x,
    g.leviCivitaConnection.ricciTensor x u v = c * g x u v}
  have hEc_closed : IsClosed E_c := isClosed_setOf_ricciTensor_eq_smul g c
  have hEc_open : IsOpen E_c :=
    isOpen_setOf_ricciTensor_eq_smul_of_ne_zero hn hcf hgr_eq hc_ne
  have hEc_univ : E_c = univ := IsClopen.eq_univ ⟨hEc_closed, hEc_open⟩ ⟨x₀, hx₀⟩
  refine ⟨c, hc_ne, (isEinsteinWith_iff g c).mpr fun x u v ↦ ?_⟩
  have hx : x ∈ E_c := hEc_univ ▸ mem_univ x
  exact hx u v

/-- Every preconnected locally conformally flat generalized Ricci recurrent smooth pseudo-Riemannian
manifold of dimension at least `3` is an Einstein manifold. -/
theorem isEinstein_of_isLocallyConformallyFlat_isGeneralizedRicciRecurrent
    [PreconnectedSpace M] {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hn : 3 ≤ Module.finrank ℝ E)
    (hcf : IsLocallyConformallyFlat g) (hgr : IsGeneralizedRicciRecurrent g) :
    IsEinstein g := by
  obtain ⟨c, _, hc⟩ := exists_isEinsteinWith_ne_zero_of_conformallyFlat_ricciRecurrent hn hcf hgr
  exact (isEinstein_iff g).mpr ⟨c, hc⟩

/-- Every preconnected locally conformally flat generalized Ricci recurrent smooth pseudo-Riemannian
manifold of dimension at least `3` has non-zero constant sectional curvature `κ ≠ 0` on all
non-degenerate tangent 2-planes. -/
theorem exists_constantSectionalCurvature_of_conformallyFlat_ricciRecurrent
    [PreconnectedSpace M] {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hn : 3 ≤ Module.finrank ℝ E)
    (hcf : IsLocallyConformallyFlat g) (hgr : IsGeneralizedRicciRecurrent g) :
    ∃ κ : ℝ, κ ≠ 0 ∧ HasConstantSectionalCurvature g κ := by
  obtain ⟨c, hc_ne, hc⟩ :=
    exists_isEinsteinWith_ne_zero_of_conformallyFlat_ricciRecurrent hn hcf hgr
  have hn' : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hn
  have hn0 : (Module.finrank ℝ E : ℝ) ≠ 0 := by linarith
  have hn1 : (Module.finrank ℝ E : ℝ) - 1 ≠ 0 := by linarith
  refine ⟨c / ((Module.finrank ℝ E : ℝ) - 1), div_ne_zero hc_ne hn1,
    (hasConstantSectionalCurvature_iff g _).mpr fun x u v hnd ↦ ?_⟩
  have hcx := (isEinsteinWith_iff g c).mp hc x
  rw [sectionalCurvature_eq_of_isLocallyConformallyFlat_of_ricciTensor_eq g hcf hn hcx hnd,
    scalarCurvature_eq_of_isEinsteinWith hc x, mul_div_mul_left _ _ hn0]

/-- **Classification of conformally flat generalized Ricci recurrent pseudo-Riemannian manifolds**:
every preconnected locally conformally flat generalized Ricci recurrent smooth pseudo-Riemannian
manifold of dimension at least `3` and arbitrary signature is an Einstein manifold and has constant
strictly positive (`κ > 0`) or strictly negative (`κ < 0`) sectional curvature. -/
theorem conformally_flat_generalizedRicciRecurrent_classification
    [PreconnectedSpace M] {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hn : 3 ≤ Module.finrank ℝ E)
    (hcf : IsLocallyConformallyFlat g) (hgr : IsGeneralizedRicciRecurrent g) :
    IsEinstein g ∧
      ((∃ κ : ℝ, 0 < κ ∧ HasConstantSectionalCurvature g κ) ∨
        (∃ κ : ℝ, κ < 0 ∧ HasConstantSectionalCurvature g κ)) := by
  obtain ⟨κ, hκ_ne, hsec⟩ :=
    exists_constantSectionalCurvature_of_conformallyFlat_ricciRecurrent hn hcf hgr
  refine ⟨isEinstein_of_hasConstantSectionalCurvature hsec, ?_⟩
  rcases lt_or_gt_of_ne hκ_ne with hneg | hpos
  · exact Or.inr ⟨κ, hneg, hsec⟩
  · exact Or.inl ⟨κ, hpos, hsec⟩

/-- **Classification of conformally flat generalized Ricci recurrent Lorentzian spacetimes**: every
preconnected locally conformally flat generalized Ricci recurrent Lorentzian manifold of signature
`(m, 1)` with spatial dimension `m ≥ 2` is either a locally de Sitter spacetime or a locally
anti-de Sitter spacetime. -/
theorem conformally_flat_generalizedRicciRecurrent_spacetime_classification
    [PreconnectedSpace M] {m : ℕ} (hm : 2 ≤ m)
    {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : TauCeti.Manifold.IsLorentzianMetric m g)
    (hcf : IsLocallyConformallyFlat g) (hgr : IsGeneralizedRicciRecurrent g) :
    IsLocallyDeSitterSpacetime m g ∨ IsLocallyAntiDeSitterSpacetime m g := by
  obtain ⟨A, B, hAB⟩ := (isGeneralizedRicciRecurrent_iff g).mp hgr
  obtain ⟨⟨x₀, hx₀⟩, _, _, _⟩ := (isGeneralizedRicciRecurrentWith_iff g A B).mp hAB
  let Q₀ := (g x₀).toBilinForm.toQuadraticMap
  have hsig := (isLorentzianMetric_iff m g).mp hg x₀
  have hsigPos : _root_.sigPos Q₀ = m := by rw [← g.signature_fst x₀, hsig]
  have hsigNeg : _root_.sigNeg Q₀ = 1 := by rw [← g.signature_snd x₀, hsig]
  have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q₀
    ((g.nondegenerate x₀).toQuadraticMap
      (LinearMap.BilinForm.isSymm_iff_flip.mp (g.symm x₀)))
  rw [TauCeti.finrank_tangentSpace, hsigPos, hsigNeg] at hsum
  have hn : 3 ≤ Module.finrank ℝ E := by omega
  obtain ⟨κ, _, hsec⟩ :=
    exists_constantSectionalCurvature_of_conformallyFlat_ricciRecurrent hn hcf hgr
  exact isLocallyDeSitter_or_antiDeSitter_of_hasConstantSectionalCurvature hg ⟨x₀, hx₀⟩ hsec

/-- **Classification of 4-dimensional conformally flat generalized Ricci recurrent spacetimes**:
every preconnected locally conformally flat generalized Ricci recurrent Lorentzian 4-manifold of
signature `(3, 1)` is either a locally de Sitter spacetime or a locally anti-de Sitter spacetime. -/
theorem conformally_flat_generalizedRicciRecurrent_spacetime4_classification
    [PreconnectedSpace M] {g : ContMDiffNondegenerateMetric (I := I) (M := M)}
    (hg : TauCeti.Manifold.IsLorentzianMetric 3 g)
    (hcf : IsLocallyConformallyFlat g) (hgr : IsGeneralizedRicciRecurrent g) :
    IsLocallyDeSitterSpacetime 3 g ∨ IsLocallyAntiDeSitterSpacetime 3 g :=
  conformally_flat_generalizedRicciRecurrent_spacetime_classification (by omega) hg hcf hgr

end ClassificationTheorems

end Papers.arxiv_2107_05389
