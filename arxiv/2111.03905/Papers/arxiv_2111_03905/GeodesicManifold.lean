module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre L. M. Levada, "Geodesic curves in
   Gaussian random field manifolds", arXiv:2111.03905 (v1), https://arxiv.org/abs/2111.03905.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_03905.ChristoffelFormulas
public import Papers.arxiv_2111_03905.Defs
public import Papers.arxiv_2111_03905.LengthEnergy
public import Papers.arxiv_2111_03905.SchurEntropy
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WithMetric.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Christoffel
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.ConstantSpeed
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Reparametrization
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Smooth GMRF Fisher Manifold, Levi-Civita Connection, and Geodesic ODEs

This module formalizes Section 4 (`elsarticle-template.tex:427-602, 754-765`) of Alexandre L. M.
Levada's *Geodesic curves in Gaussian random field manifolds* (`arXiv:2111.03905v1`) on
canonical manifold and Riemannian geometry infrastructure, using standard Lean axioms only:

1. **Smooth Fisher manifold (`gmrfSchurOpens`, `gmrfRiemannianMetric`, `GmrfManifold`)**:
   - Realizes the open Schur domain `gmrfSchurDomain ρ sigmaM ⊆ EuclideanSpace ℝ (Fin 3)` as an
     open submanifold `gmrfSchurOpens ρ sigmaM`, proves `C^∞` smoothness of `gmrfFisherMatrix` and
     `gmrfFisherBilin` there, constructs the smooth Riemannian metric `gmrfRiemannianMetric`, and
     installs it on `GmrfManifold ρ hM := TauCeti.WithMetric (gmrfRiemannianMetric (ρ := ρ) hM)`.
2. **Chart metric and Levi-Civita Christoffel identification (`elsarticle-template.tex:454`)**:
   - Identifies the chart metric of `GmrfManifold ρ hM` with `gmrfFisherBilin`, proves the
     coordinate derivative identity `fderiv_gmrfFisherBilin_basis`, matches
     `christoffelSecondKind` with `gmrfChristoffel`, and proves
     `leviCivita_christoffelSymbol_gmrf_eq`.
3. **Geodesic ODE equivalence and first-order 6D reduction (`elsarticle-template.tex:449-602`)**:
   - Equivalence of `TauCeti.Manifold.IsGeodesicCurveOn` (and `IsGeodesicCurve`) on
     `GmrfManifold` with the coordinate second-order geodesic ODE and its 6D first-order system
     `α' = gmrfGeodesicAccel ... = -(α ⬝ᵥ (gmrfChristoffelMatrix ... *ᵥ α))`, together with
     constant Fisher speed, energy, path length, and `L^2 = 2 * (b - a) * E`.
4. **Time-reversal symmetry and explicit non-constant witness (`elsarticle-template.tex:754-765`)**:
   - Exact time-reversal symmetry `t ↦ γ (a + b - t)` on `[a, b]` preserving geodesic status,
     speed, length, and energy, plus a non-constant analytical exponential geodesic on
     `GmrfManifold` for the non-diagonal `Fin 8` neighbor covariance `witnessSigmaM` with exact
     speed `1 / √2`, length `1 / √2`, and energy `1 / 4`.

## Main declarations

- `Papers.arxiv_2111_03905.gmrfSchurOpens`, `gmrfRiemannianMetric`, `GmrfManifold`,
  `contDiffOn_gmrfFisherBilin`: smooth Fisher statistical manifold on the open Schur domain.
- `Papers.arxiv_2111_03905.chartMetric_ofRiemannianBundle_gmrfManifold`,
  `christoffelSecondKind_gmrf_coord`, `leviCivita_christoffelSymbol_gmrf_eq`: Levi-Civita
  connection and Christoffel identification with `gmrfChristoffel`.
- `Papers.arxiv_2111_03905.isGeodesicCurveOn_gmrf_iff_ode`, `isGeodesicCurve_gmrf_iff_ode`,
  `isGeodesicCurveOn_gmrf_iff_firstOrder`, `isGeodesicCurveOn_gmrf_const_fisherSpeed`,
  `isGeodesicCurveOn_gmrf_pathELength_sq_eq_two_mul_energy`: geodesic ODE equivalence and metric
  speed/length/energy laws.
- `Papers.arxiv_2111_03905.isGeodesicCurveOn_gmrf_timeReversal`,
  `expGeodesicGmrfCurve_isGeodesicCurveOn`: exact time-reversal symmetry and non-constant witness.

## Source correspondence

- Section 4 (`elsarticle-template.tex:427-602, 754-765`).

## Formalization Notes

- `elsarticle-template.tex:458-460` writes `-` instead of `+` in the component geodesic ODEs;
  `isGeodesicCurveOn_gmrf_iff_ode` establishes the exact `+ ∑_{i,j} Γ_{ij}^k θ'_i θ'_j = 0`
  equivalence on `GmrfManifold`.
- `elsarticle-template.tex:754-765` discusses empirical time-reversal bifurcation; exact
  Riemannian geodesics satisfy `isGeodesicCurveOn_gmrf_timeReversal` with negated tangent velocity
  `-γ'(a + b - t)`.
-/

public section

open Bundle Matrix MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology

namespace Papers.arxiv_2111_03905

/-! ### 1. Smooth Fisher metric on the open Schur domain -/

section FisherManifold

/-- Open submanifold of `EuclideanSpace ℝ (Fin 3)` given by `gmrfSchurDomain ρ sigmaM`. -/
def gmrfSchurOpens {η : Type*} [Fintype η] [DecidableEq η]
    (ρ : η → ℝ) (sigmaM : Matrix η η ℝ) :
    Opens (EuclideanSpace ℝ (Fin 3)) :=
  ⟨gmrfSchurDomain ρ sigmaM, isOpen_gmrfSchurDomain ρ sigmaM⟩

/-- Definitional unfolding of `gmrfSchurOpens`. -/
lemma gmrfSchurOpens_def {η : Type*} [Fintype η] [DecidableEq η]
    (ρ : η → ℝ) (sigmaM : Matrix η η ℝ) :
    gmrfSchurOpens ρ sigmaM = ⟨gmrfSchurDomain ρ sigmaM, isOpen_gmrfSchurDomain ρ sigmaM⟩ := by
  rfl

/-- Underlying set coercion of `gmrfSchurOpens`. -/
@[simp, grind =] lemma coe_gmrfSchurOpens {η : Type*} [Fintype η] [DecidableEq η]
    (ρ : η → ℝ) (sigmaM : Matrix η η ℝ) :
    ((gmrfSchurOpens ρ sigmaM : Opens (EuclideanSpace ℝ (Fin 3))) :
      Set (EuclideanSpace ℝ (Fin 3))) = gmrfSchurDomain ρ sigmaM := by
  rfl

/-- Membership characterization for `gmrfSchurOpens`. -/
@[simp, grind =] lemma mem_gmrfSchurOpens_iff {η : Type*} [Fintype η] [DecidableEq η]
    {ρ : η → ℝ} {sigmaM : Matrix η η ℝ} {θ : EuclideanSpace ℝ (Fin 3)} :
    θ ∈ gmrfSchurOpens ρ sigmaM ↔ θ ∈ gmrfSchurDomain ρ sigmaM := by
  rfl

/-- On `gmrfSchurDomain ρ sigmaM` with `sigmaM.PosDef`, the variance coordinate `θ 1` is strictly
positive. -/
theorem gmrfSchurDomain_var_pos {η : Type*} [Fintype η] [DecidableEq η]
    {ρ : η → ℝ} {sigmaM : Matrix η η ℝ} (hM : sigmaM.PosDef)
    {θ : EuclideanSpace ℝ (Fin 3)} (hθ : θ ∈ gmrfSchurDomain ρ sigmaM) :
    0 < θ 1 :=
  patchCovMatrix_var_pos ((gmrfSchurDomain_iff_patchCovMatrix_posDef hM θ).mp hθ).1

private lemma contDiff_euclideanCoord (i : Fin 3) :
    ContDiff ℝ ∞ (fun θ : EuclideanSpace ℝ (Fin 3) ↦ θ i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

private def varNeZeroSet : Set (EuclideanSpace ℝ (Fin 3)) := {θ | θ 1 ≠ 0}

private lemma contDiffOn_coord_varNeZero (i : Fin 3) :
    ContDiffOn ℝ ∞ (fun θ : EuclideanSpace ℝ (Fin 3) ↦ θ i) varNeZeroSet :=
  (contDiff_euclideanCoord i).contDiffOn

private lemma contDiffOn_div_varPow {p : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hp : ContDiff ℝ ∞ p) {d : ℝ} (hd : d ≠ 0) (k : ℕ) :
    ContDiffOn ℝ ∞ (fun θ : EuclideanSpace ℝ (Fin 3) ↦ p θ / (d * (θ 1) ^ k)) varNeZeroSet :=
  hp.contDiffOn.div (contDiffOn_const.mul ((contDiffOn_coord_varNeZero 1).pow k))
    fun _ h ↦ mul_ne_zero hd (pow_ne_zero k h)

private lemma contDiffOn_gmrfFisher11_var_ne_zero (Δ : ℕ) (R₁ R₂ : ℝ) :
    ContDiffOn ℝ ∞ (fun θ : EuclideanSpace ℝ (Fin 3) ↦ gmrfFisher11 Δ R₁ R₂ θ)
      varNeZeroSet := by
  have hc2 := contDiff_euclideanCoord 2
  have hp1 : ContDiff ℝ ∞ (fun θ : EuclideanSpace ℝ (Fin 3) ↦ (1 - θ 2 * (Δ : ℝ)) ^ 2) :=
    (contDiff_const.sub (hc2.mul contDiff_const)).pow 2
  have hp2 : ContDiff ℝ ∞
      (fun θ : EuclideanSpace ℝ (Fin 3) ↦ 2 * θ 2 * R₁ - (θ 2) ^ 2 * R₂) :=
    ((contDiff_const.mul hc2).mul contDiff_const).sub ((hc2.pow 2).mul contDiff_const)
  have hf1 : ContDiffOn ℝ ∞
      (fun θ : EuclideanSpace ℝ (Fin 3) ↦ (1 - θ 2 * (Δ : ℝ)) ^ 2 / (1 * (θ 1) ^ 1))
      varNeZeroSet :=
    contDiffOn_div_varPow hp1 one_ne_zero 1
  have hf2 : ContDiffOn ℝ ∞
      (fun θ : EuclideanSpace ℝ (Fin 3) ↦
        1 - (2 * θ 2 * R₁ - (θ 2) ^ 2 * R₂) / (1 * (θ 1) ^ 1)) varNeZeroSet :=
    contDiffOn_const.sub (contDiffOn_div_varPow hp2 one_ne_zero 1)
  refine (hf1.mul hf2).congr fun θ _ ↦ ?_
  rw [gmrfFisher11_def, one_mul, pow_one]

private lemma contDiffOn_gmrfFisher22_var_ne_zero (R₁ R₂ : ℝ) :
    ContDiffOn ℝ ∞ (fun θ : EuclideanSpace ℝ (Fin 3) ↦ gmrfFisher22 R₁ R₂ θ)
      varNeZeroSet := by
  have hc2 := contDiff_euclideanCoord 2
  have hp2 : ContDiff ℝ ∞
      (fun θ : EuclideanSpace ℝ (Fin 3) ↦ 2 * θ 2 * R₁ - (θ 2) ^ 2 * R₂) :=
    ((contDiff_const.mul hc2).mul contDiff_const).sub ((hc2.pow 2).mul contDiff_const)
  have hp4 : ContDiff ℝ ∞ (fun θ : EuclideanSpace ℝ (Fin 3) ↦
      3 * (θ 2) ^ 2 * R₁ ^ 2 - 3 * (θ 2) ^ 3 * R₁ * R₂ + (3 / 4 : ℝ) * (θ 2) ^ 4 * R₂ ^ 2) :=
    (((contDiff_const.mul (hc2.pow 2)).mul contDiff_const).sub
      (((contDiff_const.mul (hc2.pow 3)).mul contDiff_const).mul contDiff_const)).add
      ((contDiff_const.mul (hc2.pow 4)).mul contDiff_const)
  have ht1 := contDiffOn_div_varPow (contDiff_const (c := (1 : ℝ))) two_ne_zero 2
  have ht2 := contDiffOn_div_varPow hp2 one_ne_zero 3
  have ht3 := contDiffOn_div_varPow hp4 one_ne_zero 4
  refine ((ht1.sub ht2).add ht3).congr fun θ _ ↦ ?_
  rw [gmrfFisher22_def, one_mul, one_mul]

private lemma contDiffOn_gmrfFisher23_var_ne_zero (R₁ R₂ : ℝ) :
    ContDiffOn ℝ ∞ (fun θ : EuclideanSpace ℝ (Fin 3) ↦ gmrfFisher23 R₁ R₂ θ)
      varNeZeroSet := by
  have hc2 := contDiff_euclideanCoord 2
  have hp1 : ContDiff ℝ ∞ (fun θ : EuclideanSpace ℝ (Fin 3) ↦ R₁ - θ 2 * R₂) :=
    contDiff_const.sub (hc2.mul contDiff_const)
  have hp2 : ContDiff ℝ ∞ (fun θ : EuclideanSpace ℝ (Fin 3) ↦
      6 * θ 2 * R₁ ^ 2 - 9 * (θ 2) ^ 2 * R₁ * R₂ + 3 * (θ 2) ^ 3 * R₂ ^ 2) :=
    (((contDiff_const.mul hc2).mul contDiff_const).sub
      (((contDiff_const.mul (hc2.pow 2)).mul contDiff_const).mul contDiff_const)).add
      ((contDiff_const.mul (hc2.pow 3)).mul contDiff_const)
  have ht1 := contDiffOn_div_varPow hp1 one_ne_zero 2
  have ht2 := contDiffOn_div_varPow hp2 two_ne_zero 3
  refine (ht1.sub ht2).congr fun θ _ ↦ ?_
  rw [gmrfFisher23_def, one_mul]

private lemma contDiffOn_gmrfFisher33_var_ne_zero (R₁ R₂ : ℝ) :
    ContDiffOn ℝ ∞ (fun θ : EuclideanSpace ℝ (Fin 3) ↦ gmrfFisher33 R₁ R₂ θ)
      varNeZeroSet := by
  have hc2 := contDiff_euclideanCoord 2
  have hp2 : ContDiff ℝ ∞ (fun θ : EuclideanSpace ℝ (Fin 3) ↦
      2 * R₁ ^ 2 - 6 * θ 2 * R₁ * R₂ + 3 * (θ 2) ^ 2 * R₂ ^ 2) :=
    (contDiff_const.sub (((contDiff_const.mul hc2).mul contDiff_const).mul contDiff_const)).add
      ((contDiff_const.mul (hc2.pow 2)).mul contDiff_const)
  have ht1 := contDiffOn_div_varPow (contDiff_const (c := R₂)) one_ne_zero 1
  have ht2 := contDiffOn_div_varPow hp2 one_ne_zero 2
  refine (ht1.add ht2).congr fun θ _ ↦ ?_
  rw [gmrfFisher33_def, one_mul, pow_one, one_mul]

private noncomputable def matrixOfCLM :
    (Fin 3 → Fin 3 → ℝ) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ where
  toFun A := Matrix.of A
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)

/-- Smoothness (`C^∞`) of the `3 × 3` Fisher matrix entries on `gmrfSchurDomain ρ sigmaM`. -/
theorem contDiffOn_gmrfFisherMatrix {η : Type*} [Fintype η] [DecidableEq η]
    {ρ : η → ℝ} {sigmaM : Matrix η η ℝ} (hM : sigmaM.PosDef) :
    ContDiffOn ℝ ∞
      (fun θ : EuclideanSpace ℝ (Fin 3) ↦ fun i j : Fin 3 ↦
        gmrfFisherMatrix (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM) θ i j)
      (gmrfSchurDomain ρ sigmaM) := by
  set Δ := Fintype.card η
  set R₁ := vecEntrySum ρ
  set R₂ := matEntrySum sigmaM
  have hsub : gmrfSchurDomain ρ sigmaM ⊆ {θ : EuclideanSpace ℝ (Fin 3) | θ 1 ≠ 0} :=
    fun _ hθ ↦ (gmrfSchurDomain_var_pos hM hθ).ne'
  rw [contDiffOn_pi]
  intro i
  rw [contDiffOn_pi]
  intro j
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> simp
  rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
  · simpa only [gmrfFisherMatrix_00] using (contDiffOn_gmrfFisher11_var_ne_zero Δ R₁ R₂).mono hsub
  · simpa only [gmrfFisherMatrix_01] using contDiffOn_const
  · simpa only [gmrfFisherMatrix_02] using contDiffOn_const
  · simpa only [gmrfFisherMatrix_10] using contDiffOn_const
  · simpa only [gmrfFisherMatrix_11] using (contDiffOn_gmrfFisher22_var_ne_zero R₁ R₂).mono hsub
  · simpa only [gmrfFisherMatrix_12] using (contDiffOn_gmrfFisher23_var_ne_zero R₁ R₂).mono hsub
  · simpa only [gmrfFisherMatrix_20] using contDiffOn_const
  · simpa only [gmrfFisherMatrix_21] using (contDiffOn_gmrfFisher23_var_ne_zero R₁ R₂).mono hsub
  · simpa only [gmrfFisherMatrix_22] using (contDiffOn_gmrfFisher33_var_ne_zero R₁ R₂).mono hsub

/-- Smoothness (`C^∞`) of the continuous bilinear Fisher metric form `gmrfFisherBilin` on
`gmrfSchurDomain ρ sigmaM`. -/
theorem contDiffOn_gmrfFisherBilin {η : Type*} [Fintype η] [DecidableEq η]
    {ρ : η → ℝ} {sigmaM : Matrix η η ℝ} (hM : sigmaM.PosDef) :
    ContDiffOn ℝ ∞
      (gmrfFisherBilin (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM))
      (gmrfSchurDomain ρ sigmaM) := by
  have heq :
      gmrfFisherBilin (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM) =
        ((TauCeti.PDE.matrixBilinearFormLinear (n := Fin 3)).comp matrixOfCLM) ∘
          fun θ : EuclideanSpace ℝ (Fin 3) ↦ fun i j : Fin 3 ↦
            gmrfFisherMatrix (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM) θ i j := by
    ext θ u v
    rw [Function.comp_apply, ContinuousLinearMap.comp_apply,
      TauCeti.PDE.matrixBilinearFormLinear_apply, gmrfFisherBilin_apply]
    dsimp [matrixOfCLM]
    rw [TauCeti.PDE.matrixBilinearForm_apply]
    rfl
  rw [heq]
  exact ((TauCeti.PDE.matrixBilinearFormLinear (n := Fin 3)).comp matrixOfCLM).contDiff
    |>.comp_contDiffOn (contDiffOn_gmrfFisherMatrix hM)

private noncomputable def ambientFisherField {η : Type*} [Fintype η]
    (ρ : η → ℝ) (sigmaM : Matrix η η ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →L[ℝ]
      TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x →L[ℝ] ℝ :=
  let e := tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x
  e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ))
    (gmrfFisherBilin (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM) x)

private lemma trivializationAt_symm_euclideanSpace (x y v : EuclideanSpace ℝ (Fin 3)) :
    (trivializationAt (EuclideanSpace ℝ (Fin 3))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) → Type _) x).symm y v =
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y).symm v := by
  rw [← Trivialization.symmL_apply (R := ℝ) _ (by simp),
    TangentBundle.symmL_trivializationAt_eq_core (by simp)]
  exact tangentCoordChange_self (x := y) (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (by simp)

/-- The smooth (`C^∞`) Riemannian metric on `gmrfSchurOpens ρ sigmaM` induced by the GMRF Fisher
information tensor (`elsarticle-template.tex:429-461`). -/
noncomputable def gmrfRiemannianMetric {η : Type*} [Fintype η] [DecidableEq η] [Nonempty η]
    {ρ : η → ℝ} {sigmaM : Matrix η η ℝ} (hM : sigmaM.PosDef) :
    ContMDiffRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (EuclideanSpace ℝ (Fin 3))
      (fun x : gmrfSchurOpens ρ sigmaM ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) where
  inner x := TauCeti.Manifold.restrictOpenTangentSpaceBilinear
    (ambientFisherField ρ sigmaM) (gmrfSchurOpens ρ sigmaM) x
  symm x v w := by
    rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply,
      TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply]
    simp only [ambientFisherField, ContinuousLinearEquiv.arrowCongr_apply,
      ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.refl_apply]
    exact gmrfFisherBilin_symm _ _ _ x.1 _ _
  pos x v hv := by
    have hpos := gmrfFisherMatrix_posDef_of_mem_schurDomain hM x.2
    have hcoer := isCoercive_gmrfFisherBilin hpos
    rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply]
    simp only [ambientFisherField, ContinuousLinearEquiv.arrowCongr_apply,
      ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.refl_apply]
    refine hcoer.apply_self_pos ?_
    exact (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x.1).map_ne_zero_iff.mpr
      ((TauCeti.Manifold.tangentSpaceOpenEquiv x).map_ne_zero_iff.mpr hv)
  isVonNBounded x := by
    obtain ⟨C, hC, hcoer⟩ := isCoercive_gmrfFisherBilin
      (gmrfFisherMatrix_posDef_of_mem_schurDomain hM x.2)
    let e := (TauCeti.Manifold.tangentSpaceOpenEquiv
        (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x).trans
      (tangentSpaceCastModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x.1)
    refine ((NormedSpace.isVonNBounded_ball ℝ (EuclideanSpace ℝ (Fin 3)) √(1 / C)).image
      e.symm.toContinuousLinearMap).subset ?_
    intro v hv
    refine ⟨e v, ?_, e.symm_apply_apply v⟩
    change TauCeti.Manifold.restrictOpenTangentSpaceBilinear (ambientFisherField ρ sigmaM)
      (gmrfSchurOpens ρ sigmaM) x v v < 1 at hv
    rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply] at hv
    simp only [ambientFisherField, ContinuousLinearEquiv.arrowCongr_apply,
      ContinuousLinearEquiv.symm_symm, ContinuousLinearEquiv.refl_apply] at hv
    have hv' : gmrfFisherBilin (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM)
        x.1 (e v) (e v) < 1 := hv
    rw [mem_ball_zero_iff, Real.lt_sqrt (norm_nonneg _), lt_div_iff₀' hC]
    linarith [hcoer (e v), sq ‖e v‖]
  contMDiff x := by
    refine TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear ?_
    rw [contMDiffAt_section_iff]
    have hg : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) ∞
        (gmrfFisherBilin (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM)) x.1 := by
      rw [contMDiffAt_iff_contDiffAt]
      exact (contDiffOn_gmrfFisherBilin hM).contDiffAt
        ((isOpen_gmrfSchurDomain ρ sigmaM).mem_nhds x.2)
    convert hg using 1
    ext y v w
    simp only [hom_trivializationAt_apply]
    rw [inCoordinates_apply_eq₂ (by simp) (by simp) (by simp)]
    simp [Trivial.fiberBundle_trivializationAt', Trivial.linearMapAt_trivialization,
      trivializationAt_symm_euclideanSpace, ambientFisherField,
      ContinuousLinearEquiv.arrowCongr_apply]

/-- Evaluation of the inner product of `gmrfRiemannianMetric` in terms of `gmrfFisherBilin`. -/
@[simp]
theorem gmrfRiemannianMetric_inner {η : Type*} [Fintype η] [DecidableEq η] [Nonempty η]
    {ρ : η → ℝ} {sigmaM : Matrix η η ℝ} (hM : sigmaM.PosDef)
    (x : gmrfSchurOpens ρ sigmaM)
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
    (gmrfRiemannianMetric hM).inner x v w =
      gmrfFisherBilin (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM) x.1 v w := by
  change TauCeti.Manifold.restrictOpenTangentSpaceBilinear (ambientFisherField ρ sigmaM)
    (gmrfSchurOpens ρ sigmaM) x v w = _
  rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply,
    TauCeti.Manifold.tangentSpaceOpenEquiv_apply]
  rfl

/-- Canonical `3`-dimensional GMRF Riemannian statistical manifold on the open Schur domain,
equipped with the smooth Fisher information metric `gmrfRiemannianMetric`. -/
abbrev GmrfManifold {η : Type*} [Fintype η] [DecidableEq η] [Nonempty η]
    (ρ : η → ℝ) {sigmaM : Matrix η η ℝ} (hM : sigmaM.PosDef) : Type _ :=
  TauCeti.WithMetric (gmrfRiemannianMetric (ρ := ρ) hM)

/-- Inner product of two tangent vectors on `GmrfManifold ρ hM` equals `gmrfFisherBilin`. -/
theorem gmrfManifold_inner_def {η : Type*} [Fintype η] [DecidableEq η] [Nonempty η]
    {ρ : η → ℝ} {sigmaM : Matrix η η ℝ} {hM : sigmaM.PosDef}
    (x : GmrfManifold ρ hM)
    (v w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :
    inner ℝ v w =
      gmrfFisherBilin (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM)
        x.ofWithMetric.1 v w := by
  rw [TauCeti.WithMetric.inner_def, gmrfRiemannianMetric_inner,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply,
    TauCeti.WithMetric.mfderiv_ofWithMetric_apply]

/-- `C^n` regularity of a curve into `GmrfManifold ρ hM` on `s` is equivalent to `C^n` regularity
of its coordinate curve `t ↦ (γ t).ofWithMetric.1` in `EuclideanSpace ℝ (Fin 3)`. -/
theorem contMDiffOn_gmrfManifold_iff_contDiffOn {η : Type*} [Fintype η] [DecidableEq η]
    [Nonempty η] {ρ : η → ℝ} {sigmaM : Matrix η η ℝ} {hM : sigmaM.PosDef}
    {n : ℕ∞ω} (γ : ℝ → GmrfManifold ρ hM) (s : Set ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) n γ s ↔
      ContDiffOn ℝ n (fun t ↦ (γ t).ofWithMetric.1) s := by
  rw [← contMDiffOn_iff_contDiffOn]
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) n γ s ↔
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) n
        (TauCeti.WithMetric.ofWithMetric ∘ γ) s := by
    constructor
    · intro h
      exact TauCeti.WithMetric.contMDiff_ofWithMetric.comp_contMDiffOn h
    · intro h
      have hcomp :=
        (TauCeti.WithMetric.contMDiff_toWithMetric
          (g := gmrfRiemannianMetric (ρ := ρ) hM)).comp_contMDiffOn h
      simpa [Function.comp_def] using hcomp
  rw [h1, ← TauCeti.ContMDiffOn.subtypeVal_comp_iff (gmrfSchurOpens ρ sigmaM)]
  rfl

/-- Global `C^n` regularity of a curve into `GmrfManifold ρ hM` is equivalent to global `C^n`
regularity of its coordinate curve `t ↦ (γ t).ofWithMetric.1`. -/
theorem contMDiff_gmrfManifold_iff_contDiff {η : Type*} [Fintype η] [DecidableEq η]
    [Nonempty η] {ρ : η → ℝ} {sigmaM : Matrix η η ℝ} {hM : sigmaM.PosDef}
    {n : ℕ∞ω} (γ : ℝ → GmrfManifold ρ hM) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) n γ ↔
      ContDiff ℝ n (fun t ↦ (γ t).ofWithMetric.1) := by
  rw [← contMDiffOn_univ, contMDiffOn_gmrfManifold_iff_contDiffOn, contDiffOn_univ]

end FisherManifold

/-! ### 2. Chart metric and Levi-Civita Christoffel identification -/

section ChartAndLeviCivita

variable {η : Type*} [Fintype η] [DecidableEq η] [Nonempty η]
  {ρ : η → ℝ} {sigmaM : Matrix η η ℝ} {hM : sigmaM.PosDef}

omit [Nonempty η] in
private lemma chartAt_gmrfSchurOpens_source (x₀ : gmrfSchurOpens ρ sigmaM) :
    (chartAt (EuclideanSpace ℝ (Fin 3)) x₀).source = Set.univ := by
  rw [Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
  simp

/-- The source of every preferred extended chart on `GmrfManifold ρ hM` is `Set.univ`. -/
theorem extChartAt_gmrfManifold_source (x₀ : GmrfManifold ρ hM) :
    (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x₀).source = Set.univ := by
  rw [extChartAt_source, TauCeti.WithMetric.chartAt_eq,
    Homeomorph.transOpenPartialHomeomorph_source, chartAt_gmrfSchurOpens_source]
  simp

/-- The target of every preferred extended chart on `GmrfManifold ρ hM` is
`gmrfSchurDomain ρ sigmaM`. -/
theorem extChartAt_gmrfManifold_target (x₀ : GmrfManifold ρ hM) :
    (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x₀).target = gmrfSchurDomain ρ sigmaM := by
  rw [extChartAt_target, TauCeti.WithMetric.chartAt_eq,
    Homeomorph.transOpenPartialHomeomorph_target, ModelWithCorners.range_eq_univ,
    Set.inter_univ]
  have h1 :
      (chartAt (EuclideanSpace ℝ (Fin 3)) x₀.ofWithMetric).target =
        (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x₀.ofWithMetric).target := by
    rw [extChartAt_target, ModelWithCorners.range_eq_univ, Set.inter_univ]
    rfl
  change (chartAt (EuclideanSpace ℝ (Fin 3)) x₀.ofWithMetric).target = gmrfSchurDomain ρ sigmaM
  rw [h1, Opens.extChartAt_opens_target (𝕜 := ℝ), coe_gmrfSchurOpens]

/-- Every preferred extended chart on `GmrfManifold ρ hM` acts as the coordinate map
`y ↦ y.ofWithMetric.1`. -/
theorem extChartAt_gmrfManifold_apply (x₀ y : GmrfManifold ρ hM) :
    extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x₀ y = y.ofWithMetric.1 := by
  rw [TauCeti.WithMetric.extChartAt_apply]
  simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_def]

/-- For `z ∈ gmrfSchurDomain ρ sigmaM`, the inverse extended chart on `GmrfManifold ρ hM` sends
`z` to the point with Euclidean coordinates `z`. -/
theorem ofWithMetric_extChartAt_symm_gmrfManifold (x₀ : GmrfManifold ρ hM)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ gmrfSchurDomain ρ sigmaM) :
    ((extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x₀).symm z).ofWithMetric.1 = z := by
  rw [TauCeti.WithMetric.extChartAt_symm_apply, TauCeti.WithMetric.ofWithMetric_toWithMetric]
  have hz' : z ∈ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x₀.ofWithMetric).target := by
    rw [Opens.extChartAt_opens_target (𝕜 := ℝ), coe_gmrfSchurOpens]
    exact hz
  rw [Opens.coe_extChartAt_symm_apply (gmrfSchurOpens ρ sigmaM) x₀.ofWithMetric hz']
  rfl

/-- Tangent-bundle trivializations on `GmrfManifold ρ hM` act as the identity on the model
space `EuclideanSpace ℝ (Fin 3)`. -/
theorem trivializationAt_symm_gmrfManifold (x₀ y : GmrfManifold ρ hM)
    (u : EuclideanSpace ℝ (Fin 3)) :
    (trivializationAt (EuclideanSpace ℝ (Fin 3))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x₀).symm y u = u := by
  have hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x₀).source := by
    rw [← extChartAt_source (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))),
      extChartAt_gmrfManifold_source]
    exact Set.mem_univ y
  have hbase : y ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x₀).baseSet := by
    simpa using hy
  have hy' : y.ofWithMetric ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x₀.ofWithMetric).source := by
    rw [chartAt_gmrfSchurOpens_source]
    exact Set.mem_univ _
  have hbase' : y.ofWithMetric ∈ (trivializationAt (EuclideanSpace ℝ (Fin 3))
      (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x₀.ofWithMetric).baseSet := by
    simpa using hy'
  have hstep :
      (trivializationAt (EuclideanSpace ℝ (Fin 3))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x₀).symm y u =
      (trivializationAt (EuclideanSpace ℝ (Fin 3))
        (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x₀.ofWithMetric).symm
          y.ofWithMetric u :=
    TauCeti.WithMetric.trivializationAt_linearEquivAt_symm_apply x₀ y hbase hbase' u
  refine hstep.trans ?_
  rw [← Trivialization.symmL_apply (R := ℝ) _ hbase',
    TangentBundle.symmL_trivializationAt_eq_core hy', tangentBundleCore_coordChange_achart]
  have hext : extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x₀.ofWithMetric y.ofWithMetric =
      y.ofWithMetric.1 := by
    simp [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe]
  have hev :
      (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) y.ofWithMetric ∘
        (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x₀.ofWithMetric).symm) =ᶠ[𝓝 y.ofWithMetric.1]
        id := by
    filter_upwards [(isOpen_gmrfSchurDomain ρ sigmaM).mem_nhds y.ofWithMetric.2] with z hz
    have hz_t : z ∈ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x₀.ofWithMetric).target := by
      rw [Opens.extChartAt_opens_target (𝕜 := ℝ), coe_gmrfSchurOpens]
      exact hz
    simp only [Function.comp_apply, id_eq]
    have hcoe := Opens.coe_extChartAt_symm_apply (gmrfSchurOpens ρ sigmaM) x₀.ofWithMetric hz_t
    simpa [extChartAt, Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_coe] using hcoe
  rw [hext, ModelWithCorners.range_eq_univ, fderivWithin_univ,
    ((hasFDerivAt_id y.ofWithMetric.1).congr_of_eventuallyEq hev).fderiv]
  rfl

/-- On any chart target `(extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x₀).target`, the chart
metric of `GmrfManifold ρ hM` equals `gmrfFisherBilin`. -/
theorem chartMetric_ofRiemannianBundle_gmrfManifold (x₀ : GmrfManifold ρ hM)
    {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x₀).target) :
    (TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (GmrfManifold ρ hM)).chartMetric x₀ z =
      gmrfFisherBilin (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM) z := by
  ext u w
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.chartMetric_apply _ hz,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle_apply,
    gmrfManifold_inner_def,
    trivializationAt_symm_gmrfManifold, trivializationAt_symm_gmrfManifold]
  have hzm : z ∈ gmrfSchurDomain ρ sigmaM := by
    rw [extChartAt_gmrfManifold_target] at hz
    exact hz
  rw [ofWithMetric_extChartAt_symm_gmrfManifold x₀ hzm]

/-- On `gmrfSchurDomain ρ sigmaM`, the Christoffel symbols of the second kind of the chart
metric of `GmrfManifold ρ hM` equal those of `gmrfFisherBilin`. -/
theorem christoffelSecondKind_chartMetric_gmrfManifold (x₀ : GmrfManifold ρ hM)
    {z : EuclideanSpace ℝ (Fin 3)} (hz : z ∈ gmrfSchurDomain ρ sigmaM) :
    TauCeti.Manifold.christoffelSecondKind
        ((TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (GmrfManifold ρ hM)).chartMetric x₀) z =
      TauCeti.Manifold.christoffelSecondKind
        (gmrfFisherBilin (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM)) z := by
  have hev :
      (TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (GmrfManifold ρ hM)).chartMetric x₀ =ᶠ[𝓝 z]
        gmrfFisherBilin (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM) := by
    filter_upwards [(isOpen_gmrfSchurDomain ρ sigmaM).mem_nhds hz] with w hw
    exact chartMetric_ofRiemannianBundle_gmrfManifold x₀
      (by rw [extChartAt_gmrfManifold_target]; exact hw)
  rw [TauCeti.Manifold.christoffelSecondKind_def, TauCeti.Manifold.christoffelSecondKind_def,
    hev.eq_of_nhds, hev.fderiv_eq]

omit [Nonempty η] in
/-- Coordinate derivative of `gmrfFisherBilin` along the standard basis `(b₀ a, b₀ c, b₀ d)`
equals `gmrfFisherPartial`. -/
theorem fderiv_gmrfFisherBilin_basis (hM : sigmaM.PosDef) {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ gmrfSchurDomain ρ sigmaM) (a c d : Fin 3) :
    let b₀ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    fderiv ℝ (gmrfFisherBilin (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM)) z
        (b₀ a) (b₀ c) (b₀ d) =
      gmrfFisherPartial (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM) z a c d := by
  intro b₀
  set Δ := Fintype.card η
  set R₁ := vecEntrySum ρ
  set R₂ := matEntrySum sigmaM
  set g := gmrfFisherBilin Δ R₁ R₂
  have hdiff : DifferentiableAt ℝ g z :=
    ((contDiffOn_gmrfFisherBilin hM).differentiableOn (by norm_num)).differentiableAt
      ((isOpen_gmrfSchurDomain ρ sigmaM).mem_nhds hz)
  have hgf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ g y (b₀ c) (b₀ d))
      (((fderiv ℝ g z).flip (b₀ c)).flip (b₀ d)) z := by
    have h1 := hdiff.hasFDerivAt.clm_apply (hasFDerivAt_const (b₀ c) z)
    have h2 := h1.clm_apply (hasFDerivAt_const (b₀ d) z)
    simpa only [ContinuousLinearMap.comp_zero, zero_add,
      ContinuousLinearMap.flip_apply] using h2
  let φ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ z + (t - z a) • b₀ a
  have hφ0 : φ (z a) = z := by simp [φ]
  have hφd : HasDerivAt φ (b₀ a) (z a) := by
    have hlin : HasDerivAt (fun t : ℝ ↦ t - z a) 1 (z a) := by
      simpa using (hasDerivAt_id (z a)).sub_const (z a)
    have hadd : HasDerivAt φ (0 + (1 : ℝ) • b₀ a) (z a) :=
      (hasDerivAt_const (z a) z).add (hlin.smul_const (b₀ a))
    simpa using hadd
  have hgf' : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ g y (b₀ c) (b₀ d))
      (((fderiv ℝ g z).flip (b₀ c)).flip (b₀ d)) (φ (z a)) := by
    simpa [hφ0] using hgf
  have hcomp := hgf'.comp_hasDerivAt (z a) hφd
  have hval : (fun t : ℝ ↦ g (φ t) (b₀ c) (b₀ d)) =
      fun t : ℝ ↦ gmrfFisherMatrix Δ R₁ R₂ (Function.update (z : Fin 3 → ℝ) a t) c d := by
    ext t
    have hφ_coord : (φ t : Fin 3 → ℝ) = Function.update (z : Fin 3 → ℝ) a t := by
      ext m
      by_cases hm : m = a
      · subst hm
        simp [φ, b₀, EuclideanSpace.basisFun_apply]
      · simp [φ, b₀, EuclideanSpace.basisFun_apply, hm]
    simp only [g, gmrfFisherBilin_apply, hφ_coord]
    simp only [b₀, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    simp [Matrix.mulVec, dotProduct, PiLp.single_apply, Finset.sum_ite_eq']
  have hmat := hasDerivAt_gmrfFisherMatrix_coord Δ R₁ R₂ (z : Fin 3 → ℝ)
    (gmrfSchurDomain_var_pos hM hz).ne' a c d
  change HasDerivAt (fun t ↦ g (φ t) (b₀ c) (b₀ d))
    ((((fderiv ℝ g z).flip (b₀ c)).flip (b₀ d)) (b₀ a)) (z a) at hcomp
  rw [hval] at hcomp
  have huniq := hcomp.unique hmat
  simpa [ContinuousLinearMap.flip_apply] using huniq

/-- Coordinate expansion of `christoffelSecondKind (gmrfFisherBilin ...)` in terms of
`gmrfChristoffel`. -/
theorem christoffelSecondKind_gmrf_coord (hM : sigmaM.PosDef) {z : EuclideanSpace ℝ (Fin 3)}
    (hz : z ∈ gmrfSchurDomain ρ sigmaM) (v w : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    TauCeti.Manifold.christoffelSecondKind
        (gmrfFisherBilin (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM)) z v w k =
      ∑ i : Fin 3, ∑ j : Fin 3,
        gmrfChristoffel (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM) z i j k *
          v i * w j := by
  set Δ := Fintype.card η
  set R₁ := vecEntrySum ρ
  set R₂ := matEntrySum sigmaM
  set g := gmrfFisherBilin Δ R₁ R₂
  let b₀ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hgPos := gmrfFisherMatrix_posDef_of_mem_schurDomain hM hz
  have hgSymm : (g z).toBilinForm.IsSymm :=
    LinearMap.BilinForm.isSymm_iff.mpr ⟨fun u v ↦ gmrfFisherBilin_symm Δ R₁ R₂ z u v⟩
  have hgNd : (g z).toBilinForm.Nondegenerate := by
    constructor <;>
    · intro u hu
      by_contra hu0
      exact ((isCoercive_gmrfFisherBilin hgPos).apply_self_pos hu0).ne' (hu u)
  have hmat_eq :
      LinearMap.toMatrix₂ b₀ b₀ (g z).toBilinForm = gmrfFisherMatrix Δ R₁ R₂ z := by
    ext i j
    rw [LinearMap.toMatrix₂_apply, ContinuousLinearMap.toBilinForm_apply, gmrfFisherBilin_apply]
    simp [b₀, EuclideanSpace.basisFun_apply, Matrix.mulVec, dotProduct, Finset.sum_ite_eq']
  have hinv_eq :
      (LinearMap.toMatrix₂ b₀ b₀ (g z).toBilinForm)⁻¹ = gmrfInvFisherMatrix Δ R₁ R₂ z := by
    rw [hmat_eq]
    exact gmrfFisherMatrix_inv (gmrfFisher11_pos hgPos).ne' (gmrfFisherSubDet_pos hgPos).ne'
  have hbasis (i j : Fin 3) :
      b₀.repr (TauCeti.Manifold.christoffelSecondKind g z (b₀ i) (b₀ j)) k =
        gmrfChristoffel Δ R₁ R₂ z i j k := by
    rw [TauCeti.Manifold.repr_christoffelSecondKind hgSymm hgNd b₀ i j k, hinv_eq,
      gmrfChristoffel_def]
    congr 1
    · norm_num
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [(gmrfInvFisherMatrix_isSymm Δ R₁ R₂ z).apply m k,
        fderiv_gmrfFisherBilin_basis hM hz i j m,
        fderiv_gmrfFisherBilin_basis hM hz j i m,
        fderiv_gmrfFisherBilin_basis hM hz m i j]
      ring
  have hv : v = ∑ i : Fin 3, v i • b₀ i := by
    simpa [b₀, EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v).symm
  have hw : w = ∑ j : Fin 3, w j • b₀ j := by
    simpa [b₀, EuclideanSpace.basisFun_repr] using
      ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w).symm
  have hproj (u : EuclideanSpace ℝ (Fin 3)) :
      u k = (EuclideanSpace.proj (𝕜 := ℝ) k) u := rfl
  conv_lhs =>
    rw [hv, hw]
    simp only [map_sum, map_smul, sum_apply, smul_apply]
  rw [hproj, map_sum]
  simp only [map_smul, map_sum, smul_eq_mul]
  rw [Finset.sum_comm]
  have hcoord (u : EuclideanSpace ℝ (Fin 3)) : u k = b₀.repr u k := by
    simp [b₀, EuclideanSpace.basisFun_repr]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← hproj, hcoord, hbasis j i]
  ring

open TauCeti.Manifold.ContMDiffNondegenerateMetric in
/-- The Levi-Civita scalar Christoffel symbols of `GmrfManifold ρ hM` in the standard coordinate
frame equal `gmrfChristoffel` (`elsarticle-template.tex:454, 511-565`). -/
theorem leviCivita_christoffelSymbol_gmrf_eq (x₀ y : GmrfManifold ρ hM) (i j k : Fin 3) :
    let b₀ := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    TauCeti.Manifold.christoffelSymbol 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b₀
        (trivializationAt (EuclideanSpace ℝ (Fin 3))
          (TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) x₀)
        (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (GmrfManifold ρ hM)) i j k y =
      gmrfChristoffel (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM)
        y.ofWithMetric.1 i j k := by
  intro b₀
  have hlc := isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (GmrfManifold ρ hM)
  have hy_src : y ∈ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x₀).source := by
    rw [extChartAt_gmrfManifold_source]; exact Set.mem_univ y
  have hy_int : extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x₀ y ∈
      interior (Set.range 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) := by
    simp
  have hev := hlc.christoffelSymbol_eventuallyEq b₀ hy_src hy_int i j k
  rw [hev.eq_of_nhds, extChartAt_gmrfManifold_apply,
    christoffelSecondKind_chartMetric_gmrfManifold x₀ y.ofWithMetric.2]
  have hcoord (u : EuclideanSpace ℝ (Fin 3)) : b₀.repr u k = u k := by
    simp [b₀, EuclideanSpace.basisFun_repr]
  rw [hcoord, christoffelSecondKind_gmrf_coord hM y.ofWithMetric.2]
  simp [b₀, EuclideanSpace.basisFun_apply]

end ChartAndLeviCivita

/-! ### 3. Geodesic ODE equivalence, 6D reduction, speed, length & energy -/

section GeodesicODE

variable {η : Type*} [Fintype η] [DecidableEq η] [Nonempty η]
  {ρ : η → ℝ} {sigmaM : Matrix η η ℝ} {hM : sigmaM.PosDef}

private lemma derivWithin_coord {f : ℝ → EuclideanSpace ℝ (Fin 3)} {s : Set ℝ} {r : ℝ}
    (hs : UniqueDiffWithinAt ℝ s r) (hf : DifferentiableWithinAt ℝ f s r) (k : Fin 3) :
    derivWithin f s r k = derivWithin (fun t ↦ f t k) s r := by
  have hd := hf.hasDerivWithinAt
  have hpk := (EuclideanSpace.proj k).hasFDerivAt.comp_hasDerivWithinAt r hd
  exact (hpk.derivWithin hs).symm

private lemma derivWithin_derivWithin_coord {γ : ℝ → GmrfManifold ρ hM} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 γ s)
    {r : ℝ} (hr : r ∈ s) (k : Fin 3) :
    derivWithin (derivWithin (fun t ↦ (γ t).ofWithMetric.1) s) s r k =
      derivWithin (derivWithin (fun t ↦ (γ t).ofWithMetric.1 k) s) s r := by
  set u : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ (γ t).ofWithMetric.1
  have huC2 : ContDiffOn ℝ 2 u s := (contMDiffOn_gmrfManifold_iff_contDiffOn γ s).mp hγ
  have hu1 : DifferentiableOn ℝ u s := huC2.differentiableOn (by norm_num)
  have hu2 : DifferentiableOn ℝ (derivWithin u s) s := by
    intro t ht
    have h2 := TauCeti.Manifold.hasDerivWithinAt_derivWithin_extChartAt_comp_curve
      (hγ t ht) hs ht
    have heq : extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (γ t) ∘ γ = u :=
      funext fun w ↦ extChartAt_gmrfManifold_apply (γ t) (γ w)
    rw [heq] at h2
    exact h2.differentiableWithinAt
  rw [derivWithin_coord (hs r hr) (hu2 r hr) k]
  refine derivWithin_congr (fun t ht ↦ ?_) (derivWithin_coord (hs r hr) (hu1 r hr) k)
  exact derivWithin_coord (hs t ht) (hu1 t ht) k

open TauCeti.Manifold.ContMDiffNondegenerateMetric in
/-- **Geodesic ODE equivalence on `GmrfManifold ρ hM`** (`elsarticle-template.tex:449-451`):
a curve `γ` is a geodesic on a `UniqueDiffOn` parameter set `s` if and only if it is `C²` on `s`
and solves `θ_k'' + ∑_{i,j} Γ_{ij}^k θ_i' θ_j' = 0` at every `r ∈ s`. -/
theorem isGeodesicCurveOn_gmrf_iff_ode {γ : ℝ → GmrfManifold ρ hM} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) :
    TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ s ↔
      ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 2 γ s ∧
        ∀ r ∈ s, ∀ k : Fin 3,
          derivWithin (derivWithin (fun t ↦ (γ t).ofWithMetric.1 k) s) s r +
            ∑ i : Fin 3, ∑ j : Fin 3,
              gmrfChristoffel (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM)
                (γ r).ofWithMetric.1 i j k *
              derivWithin (fun t ↦ (γ t).ofWithMetric.1 i) s r *
              derivWithin (fun t ↦ (γ t).ofWithMetric.1 j) s r = 0 := by
  rw [TauCeti.Manifold.isGeodesicCurveOn_iff_chart hs]
  refine and_congr_right fun hγ ↦ ?_
  set u : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦ (γ t).ofWithMetric.1
  have huC2 : ContDiffOn ℝ 2 u s := (contMDiffOn_gmrfManifold_iff_contDiffOn γ s).mp hγ
  have hu1 : DifferentiableOn ℝ u s := huC2.differentiableOn (by norm_num)
  have hlc := isLeviCivitaConnection_ofRiemannianBundle_leviCivitaConnection
    𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (GmrfManifold ρ hM)
  refine forall₂_congr fun r hr ↦ ?_
  have heq : extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (γ r) ∘ γ = u :=
    funext fun t ↦ extChartAt_gmrfManifold_apply (γ r) (γ t)
  rw [heq]
  have hγr_src : γ r ∈ (extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (γ r)).source := by
    rw [extChartAt_gmrfManifold_source]; exact Set.mem_univ _
  have hγr_int : extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (γ r) (γ r) ∈
      interior (Set.range 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) := by
    simp
  rw [hlc.christoffelMap_apply_eq_christoffelSecondKind _ hγr_src hγr_int,
    extChartAt_gmrfManifold_apply,
    christoffelSecondKind_chartMetric_gmrfManifold (γ r) (γ r).ofWithMetric.2]
  rw [PiLp.ext_iff]
  refine forall_congr' fun k ↦ ?_
  simp only [PiLp.add_apply, PiLp.zero_apply,
    christoffelSecondKind_gmrf_coord hM (γ r).ofWithMetric.2]
  dsimp only [u]
  rw [derivWithin_derivWithin_coord hs hγ hr k]
  have hcomp (m : Fin 3) :
      derivWithin (fun t ↦ (γ t).ofWithMetric.1) s r m =
        derivWithin (fun t ↦ (γ t).ofWithMetric.1 m) s r :=
    derivWithin_coord (hs r hr) (hu1 r hr) m
  simp_rw [hcomp]

/-- Coordinate `ContDiffOn ℝ 2` version of `isGeodesicCurveOn_gmrf_iff_ode`. -/
theorem isGeodesicCurveOn_gmrf_iff_contDiffOn_ode {γ : ℝ → GmrfManifold ρ hM} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) :
    TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ s ↔
      ContDiffOn ℝ 2 (fun t ↦ (γ t).ofWithMetric.1) s ∧
        ∀ r ∈ s, ∀ k : Fin 3,
          derivWithin (derivWithin (fun t ↦ (γ t).ofWithMetric.1 k) s) s r +
            ∑ i : Fin 3, ∑ j : Fin 3,
              gmrfChristoffel (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM)
                (γ r).ofWithMetric.1 i j k *
              derivWithin (fun t ↦ (γ t).ofWithMetric.1 i) s r *
              derivWithin (fun t ↦ (γ t).ofWithMetric.1 j) s r = 0 := by
  rw [isGeodesicCurveOn_gmrf_iff_ode hs, contMDiffOn_gmrfManifold_iff_contDiffOn]

/-- On an open parameter set `s`, `IsGeodesicCurveOn` reduces to the unrestricted second-order
geodesic ODE. -/
theorem isGeodesicCurveOn_gmrf_iff_of_isOpen {γ : ℝ → GmrfManifold ρ hM} {s : Set ℝ}
    (hs : IsOpen s) :
    TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ s ↔
      ContDiffOn ℝ 2 (fun t ↦ (γ t).ofWithMetric.1) s ∧
        ∀ r ∈ s, ∀ k : Fin 3,
          deriv (deriv (fun t ↦ (γ t).ofWithMetric.1 k)) r +
            ∑ i : Fin 3, ∑ j : Fin 3,
              gmrfChristoffel (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM)
                (γ r).ofWithMetric.1 i j k *
              deriv (fun t ↦ (γ t).ofWithMetric.1 i) r *
              deriv (fun t ↦ (γ t).ofWithMetric.1 j) r = 0 := by
  rw [isGeodesicCurveOn_gmrf_iff_contDiffOn_ode hs.uniqueDiffOn]
  refine and_congr_right fun _ ↦ forall₂_congr fun r hr ↦ forall_congr' fun k ↦ ?_
  have h1 (m : Fin 3) : derivWithin (fun t ↦ (γ t).ofWithMetric.1 m) s =ᶠ[𝓝 r]
      deriv (fun t ↦ (γ t).ofWithMetric.1 m) :=
    Filter.eventually_of_mem (hs.mem_nhds hr) fun t ht ↦ derivWithin_of_mem_nhds (hs.mem_nhds ht)
  rw [derivWithin_of_mem_nhds (hs.mem_nhds hr), (h1 k).deriv_eq]
  simp only [derivWithin_of_mem_nhds (hs.mem_nhds hr)]

/-- All-time geodesic ODE characterization on `GmrfManifold ρ hM` (`s = Set.univ`). -/
theorem isGeodesicCurve_gmrf_iff_ode (γ : ℝ → GmrfManifold ρ hM) :
    TauCeti.Manifold.IsGeodesicCurve 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ ↔
      ContDiff ℝ 2 (fun t ↦ (γ t).ofWithMetric.1) ∧
        ∀ r : ℝ, ∀ k : Fin 3,
          deriv (deriv (fun t ↦ (γ t).ofWithMetric.1 k)) r +
            ∑ i : Fin 3, ∑ j : Fin 3,
              gmrfChristoffel (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM)
                (γ r).ofWithMetric.1 i j k *
              deriv (fun t ↦ (γ t).ofWithMetric.1 i) r *
              deriv (fun t ↦ (γ t).ofWithMetric.1 j) r = 0 := by
  rw [← TauCeti.Manifold.isGeodesicCurveOn_univ,
    isGeodesicCurveOn_gmrf_iff_of_isOpen isOpen_univ, contDiffOn_univ]
  simp

/-- **6D first-order geodesic system** (`elsarticle-template.tex:577-594`): a `C²` curve on `s`
(`UniqueDiffOn ℝ s`) is a geodesic on `GmrfManifold ρ hM` if and only if its coordinate derivative
`α` satisfies `α_k' = gmrfGeodesicAccel ... θ α k = -(α ⬝ᵥ (gmrfChristoffelMatrix ... k *ᵥ α))`. -/
theorem isGeodesicCurveOn_gmrf_iff_firstOrder {γ : ℝ → GmrfManifold ρ hM} {s : Set ℝ}
    (hs : UniqueDiffOn ℝ s) :
    TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ s ↔
      ContDiffOn ℝ 2 (fun t ↦ (γ t).ofWithMetric.1) s ∧
        ∃ α : ℝ → Fin 3 → ℝ,
          (∀ t ∈ s, ∀ k : Fin 3,
            derivWithin (fun u ↦ (γ u).ofWithMetric.1 k) s t = α t k) ∧
          (∀ t ∈ s, ∀ k : Fin 3,
            derivWithin (fun u ↦ α u k) s t =
              -(α t ⬝ᵥ
                (gmrfChristoffelMatrix (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM)
                  (γ t).ofWithMetric.1 k *ᵥ α t))) := by
  rw [isGeodesicCurveOn_gmrf_iff_contDiffOn_ode hs]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro hode
    refine ⟨fun t k ↦ derivWithin (fun u ↦ (γ u).ofWithMetric.1 k) s t,
      fun _ _ _ ↦ rfl, fun t ht k ↦ ?_⟩
    rw [← gmrfGeodesicAccel_eq_quad, gmrfGeodesicAccel_apply]
    exact eq_neg_of_add_eq_zero_left (hode t ht k)
  · rintro ⟨α, hα1, hα2⟩ r hr k
    have hd : derivWithin (derivWithin (fun u ↦ (γ u).ofWithMetric.1 k) s) s r =
        derivWithin (fun u ↦ α u k) s r :=
      derivWithin_congr (fun t ht ↦ hα1 t ht k) (hα1 r hr k)
    rw [hd, hα2 r hr k, ← gmrfGeodesicAccel_eq_quad, gmrfGeodesicAccel_apply]
    simp_rw [hα1 r hr]
    ring

/-- All-time 6D first-order geodesic system (`elsarticle-template.tex:577-594`). -/
theorem isGeodesicCurve_gmrf_iff_firstOrder (γ : ℝ → GmrfManifold ρ hM) :
    TauCeti.Manifold.IsGeodesicCurve 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ ↔
      ContDiff ℝ 2 (fun t ↦ (γ t).ofWithMetric.1) ∧
        ∃ α : ℝ → Fin 3 → ℝ,
          (∀ t : ℝ, ∀ k : Fin 3, deriv (fun u ↦ (γ u).ofWithMetric.1 k) t = α t k) ∧
          (∀ t : ℝ, ∀ k : Fin 3,
            deriv (fun u ↦ α u k) t =
              gmrfGeodesicAccel (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM)
                (γ t).ofWithMetric.1 (α t) k) := by
  rw [← TauCeti.Manifold.isGeodesicCurveOn_univ,
    isGeodesicCurveOn_gmrf_iff_firstOrder uniqueDiffOn_univ, contDiffOn_univ]
  refine and_congr_right fun _ ↦ exists_congr fun α ↦ ?_
  simp only [Set.mem_univ, forall_const, derivWithin_univ]
  simp_rw [gmrfGeodesicAccel_eq_quad]

/-- Within-set velocity of a differentiable curve on `GmrfManifold ρ hM` equals the within-set
coordinate derivative of `t ↦ (γ t).ofWithMetric.1`. -/
theorem curveVelocityWithin_gmrfManifold {γ : ℝ → GmrfManifold ρ hM} {s : Set ℝ} {t : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ s t)
    (hs : UniqueDiffWithinAt ℝ s t) :
    TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ s t =
      derivWithin (fun u ↦ (γ u).ofWithMetric.1) s t :=
  (TauCeti.Manifold.derivWithin_extChartAt_comp_curve hγ hs).symm.trans
    (congrArg (fun f ↦ derivWithin f s t)
      (funext fun u ↦ extChartAt_gmrfManifold_apply (γ t) (γ u)))

/-- Squared Riemannian speed of a differentiable curve on `GmrfManifold ρ hM` equals the Fisher
quadratic form `gmrfFisherBilin ... (γ t) (γ'(t)) (γ'(t))`. -/
theorem norm_curveVelocityWithin_gmrf_sq {γ : ℝ → GmrfManifold ρ hM} {s : Set ℝ} {t : ℝ}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ s t)
    (hs : UniqueDiffWithinAt ℝ s t) :
    ‖TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ s t‖ ^ 2 =
      gmrfFisherBilin (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM)
        (γ t).ofWithMetric.1
        (derivWithin (fun u ↦ (γ u).ofWithMetric.1) s t)
        (derivWithin (fun u ↦ (γ u).ofWithMetric.1) s t) := by
  rw [norm_curveVelocityWithin_sq_eq_inner, gmrfManifold_inner_def,
    curveVelocityWithin_gmrfManifold hγ hs]

/-- A geodesic on a preconnected parameter set `s ⊆ ℝ` in `GmrfManifold ρ hM` has constant
Fisher speed along `s`. -/
theorem isGeodesicCurveOn_gmrf_const_fisherSpeed {γ : ℝ → GmrfManifold ρ hM} {s : Set ℝ}
    (h : TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ s)
    (hconn : IsPreconnected s) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    gmrfFisherBilin (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM)
        (γ a).ofWithMetric.1
        (derivWithin (fun u ↦ (γ u).ofWithMetric.1) s a)
        (derivWithin (fun u ↦ (γ u).ofWithMetric.1) s a) =
      gmrfFisherBilin (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM)
        (γ b).ofWithMetric.1
        (derivWithin (fun u ↦ (γ u).ofWithMetric.1) s b)
        (derivWithin (fun u ↦ (γ u).ofWithMetric.1) s b) := by
  rw [← norm_curveVelocityWithin_gmrf_sq (h.mdifferentiableOn a ha) (h.uniqueDiffOn a ha),
    ← norm_curveVelocityWithin_gmrf_sq (h.mdifferentiableOn b hb) (h.uniqueDiffOn b hb),
    h.norm_curveVelocityWithin_eq hconn ha hb]

/-- Energy evaluation for a geodesic segment in `GmrfManifold ρ hM`. -/
theorem isGeodesicCurveOn_gmrf_energy_eq {γ : ℝ → GmrfManifold ρ hM} {s : Set ℝ}
    (h : TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ s)
    {a b : ℝ} (hsub : Set.uIcc a b ⊆ s) :
    TauCeti.Manifold.energy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ a b =
      (b - a) *
        gmrfFisherBilin (Fintype.card η) (vecEntrySum ρ) (matEntrySum sigmaM)
          (γ a).ofWithMetric.1
          (derivWithin (fun u ↦ (γ u).ofWithMetric.1) s a)
          (derivWithin (fun u ↦ (γ u).ofWithMetric.1) s a) / 2 := by
  have ha : a ∈ s := hsub left_mem_uIcc
  rw [h.energy_eq hsub,
    norm_curveVelocityWithin_gmrf_sq (h.mdifferentiableOn a ha) (h.uniqueDiffOn a ha)]

/-- Path length evaluation for a geodesic segment in `GmrfManifold ρ hM`. -/
theorem isGeodesicCurveOn_gmrf_pathELength_eq {γ : ℝ → GmrfManifold ρ hM} {s : Set ℝ}
    (h : TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ s)
    (hconn : IsPreconnected s) {a b c : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
    Manifold.pathELength 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ a b =
      ‖TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ s c‖ₑ *
        ENNReal.ofReal (b - a) :=
  h.pathELength_eq hconn ha hb hc

/-- Geodesic segments on `[a, b]` in `GmrfManifold ρ hM` achieve equality
`L(γ)² = 2 (b - a) E(γ)` in the Riemannian length-energy Cauchy-Schwarz inequality. -/
theorem isGeodesicCurveOn_gmrf_pathELength_sq_eq_two_mul_energy {γ : ℝ → GmrfManifold ρ hM}
    {a b : ℝ} (hab : a ≤ b)
    (h : TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ (Set.Icc a b)) :
    (Manifold.pathELength 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ a b).toReal ^ 2 =
      2 * (b - a) * TauCeti.Manifold.energy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ a b := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 1 γ (Set.Icc a b) :=
    h.contMDiffOn.of_le (by norm_num)
  have hspeed : ∀ t ∈ Set.Icc a b,
      ‖TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ (Set.Icc a b) t‖ =
        ‖TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ
          (Set.Icc a b) a‖ :=
    fun t ht ↦ h.norm_curveVelocityWithin_eq isPreconnected_Icc ht (Set.left_mem_Icc.mpr hab)
  exact (riemannian_const_speed_length_energy hab h1 (norm_nonneg _) hspeed).2.2

end GeodesicODE

/-! ### 4. Time-reversal symmetry & explicit non-constant `GmrfManifold` geodesic witness -/

section TimeReversalAndWitness

/-- **Time-reversal symmetry on `GmrfManifold`**: if `γ` is a geodesic on `[a, b]` (`a < b`),
then the time-reversed curve `t ↦ γ (a + b - t)` is also a geodesic on `[a, b]` with negated
tangent velocity `-γ'(a + b - t)`, identical speed, identical energy, and identical path length.
(Numerical bifurcation arises from re-integrating with the un-negated tangent vector `+α(B)` or
discretization error, not from the exact Riemannian geodesic equation.) -/
theorem isGeodesicCurveOn_gmrf_timeReversal {η : Type*} [Fintype η] [DecidableEq η]
    [Nonempty η] {ρ : η → ℝ} {sigmaM : Matrix η η ℝ} {hM : sigmaM.PosDef}
    {γ : ℝ → GmrfManifold ρ hM} {a b : ℝ} (hab : a < b)
    (h : TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ (Set.Icc a b)) :
    TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (fun t ↦ γ (a + b - t)) (Set.Icc a b) ∧
      (∀ t ∈ Set.Icc a b,
        TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            (fun u ↦ γ (a + b - u)) (Set.Icc a b) t =
          -TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
            γ (Set.Icc a b) (a + b - t)) ∧
      TauCeti.Manifold.energy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun t ↦ γ (a + b - t)) a b =
        TauCeti.Manifold.energy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ a b ∧
      Manifold.pathELength 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun t ↦ γ (a + b - t)) a b =
        Manifold.pathELength 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ a b := by
  let rev : ℝ → ℝ := fun t ↦ (-1 : ℝ) * t + (a + b)
  have hrev_eq : (fun t ↦ γ (a + b - t)) = γ ∘ rev :=
    funext fun t ↦ congrArg γ (by dsimp [rev]; ring)
  have hmaps : Set.MapsTo rev (Set.Icc a b) (Set.Icc a b) := fun t ht ↦ by
    simp only [Set.mem_Icc, rev] at ht ⊢; constructor <;> linarith
  have hu : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  have hgeo_rev : TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (fun t ↦ γ (a + b - t)) (Set.Icc a b) := by
    rw [hrev_eq]
    exact h.comp_affine (-1) (a + b) hu hmaps
  have hvel : ∀ t ∈ Set.Icc a b,
      TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun u ↦ γ (a + b - u)) (Set.Icc a b) t =
        -TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          γ (Set.Icc a b) (a + b - t) := by
    intro t ht
    have hderiv : HasDerivWithinAt rev (-1) (Set.Icc a b) t := by
      have hid := (hasDerivAt_id t).const_mul (-1 : ℝ) |>.add_const (a + b)
      simpa [rev] using hid.hasDerivWithinAt
    have hcomp := TauCeti.Manifold.curveVelocityWithin_comp
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) hderiv hmaps
      (h.mdifferentiableOn (rev t) (hmaps ht)) (hu t ht)
    have hrev_t : rev t = a + b - t := by dsimp [rev]; ring
    rw [hrev_eq]
    rw [hrev_t, neg_one_smul] at hcomp
    exact hcomp
  have hnorm_a :
      ‖TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (fun u ↦ γ (a + b - u)) (Set.Icc a b) a‖ =
        ‖TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          γ (Set.Icc a b) a‖ := by
    rw [hvel a (Set.left_mem_Icc.mpr hab.le), norm_neg,
      h.norm_curveVelocityWithin_eq isPreconnected_Icc (by constructor <;> linarith)
        (Set.left_mem_Icc.mpr hab.le)]
  have hE : TauCeti.Manifold.energy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun t ↦ γ (a + b - t)) a b =
      TauCeti.Manifold.energy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ a b := by
    rw [hgeo_rev.energy_eq (by rw [Set.uIcc_of_le hab.le]),
      h.energy_eq (by rw [Set.uIcc_of_le hab.le]), hnorm_a]
  have hL : Manifold.pathELength 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (fun t ↦ γ (a + b - t)) a b =
      Manifold.pathELength 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) γ a b := by
    have ha := Set.left_mem_Icc.mpr hab.le
    have hb := Set.right_mem_Icc.mpr hab.le
    rw [hgeo_rev.pathELength_eq isPreconnected_Icc ha hb ha,
      h.pathELength_eq isPreconnected_Icc ha hb ha, ← ofReal_norm, ← ofReal_norm, hnorm_a]
  exact ⟨hgeo_rev, hvel, hE, hL⟩

/-- Alternating zero-sum nonzero cross-covariance vector `ρ = (±1/5)` on `Fin 8` pairing with
the non-diagonal neighbor covariance `witnessSigmaM`. -/
noncomputable def witnessZeroSumRho : Fin 8 → ℝ :=
  fun k : Fin 8 ↦ if k.1 % 2 = 0 then (1 / 5 : ℝ) else -(1 / 5 : ℝ)

/-- Definitional unfolding of `witnessZeroSumRho`. -/
lemma witnessZeroSumRho_def :
    witnessZeroSumRho = fun k : Fin 8 ↦ if k.1 % 2 = 0 then (1 / 5 : ℝ) else -(1 / 5 : ℝ) := by
  rfl

/-- Pointwise evaluation of `witnessZeroSumRho`. -/
@[simp, grind =] lemma witnessZeroSumRho_apply (k : Fin 8) :
    witnessZeroSumRho k = if k.1 % 2 = 0 then (1 / 5 : ℝ) else -(1 / 5 : ℝ) := by
  rfl

/-- `witnessZeroSumRho` is nonzero (`witnessZeroSumRho 0 = 1 / 5`). -/
theorem witnessZeroSumRho_ne_zero : witnessZeroSumRho ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  norm_num at h0

/-- The entry sum `‖witnessZeroSumRho‖₊` vanishes. -/
@[simp]
theorem vecEntrySum_witnessZeroSumRho : vecEntrySum witnessZeroSumRho = 0 := by
  rw [vecEntrySum_def]
  norm_num [Fin.sum_univ_eight]

/-- The entry sum `‖witnessSigmaM‖₊` equals `16`. -/
@[simp]
theorem matEntrySum_witnessSigmaM : matEntrySum witnessSigmaM = 16 := by
  rw [matEntrySum_def]
  norm_num [Fin.sum_univ_eight]

/-- `witnessZeroSumRho` is an eigenvector of `witnessSigmaM` with eigenvalue `1`. -/
theorem witnessSigmaM_mulVec_witnessZeroSumRho :
    witnessSigmaM *ᵥ witnessZeroSumRho = witnessZeroSumRho := by
  ext i
  simp only [Matrix.mulVec, dotProduct, witnessSigmaM_apply, add_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum]
  have hsum : ∑ j : Fin 8, witnessZeroSumRho j = 0 := by
    simpa [vecEntrySum_def] using vecEntrySum_witnessZeroSumRho
  rw [hsum, mul_zero, add_zero]

/-- `witnessSigmaM⁻¹ *ᵥ witnessZeroSumRho = witnessZeroSumRho`. -/
theorem witnessSigmaM_inv_mulVec_witnessZeroSumRho :
    witnessSigmaM⁻¹ *ᵥ witnessZeroSumRho = witnessZeroSumRho := by
  have hunit : IsUnit witnessSigmaM.det :=
    (Matrix.isUnit_iff_isUnit_det witnessSigmaM).mp witnessSigmaM_posDef.isUnit
  calc witnessSigmaM⁻¹ *ᵥ witnessZeroSumRho
      = witnessSigmaM⁻¹ *ᵥ (witnessSigmaM *ᵥ witnessZeroSumRho) := by
          rw [witnessSigmaM_mulVec_witnessZeroSumRho]
    _ = (witnessSigmaM⁻¹ * witnessSigmaM) *ᵥ witnessZeroSumRho := by
          rw [Matrix.mulVec_mulVec]
    _ = 1 *ᵥ witnessZeroSumRho := by rw [Matrix.nonsing_inv_mul _ hunit]
    _ = witnessZeroSumRho := one_mulVec _

/-- Schur-complement quadratic form `ρ ⬝ᵥ (witnessSigmaM⁻¹ *ᵥ ρ) = 8 / 25` for
`witnessZeroSumRho`. -/
theorem witnessZeroSumRho_dotProduct_inv :
    witnessZeroSumRho ⬝ᵥ (witnessSigmaM⁻¹ *ᵥ witnessZeroSumRho) = (8 / 25 : ℝ) := by
  rw [witnessSigmaM_inv_mulVec_witnessZeroSumRho, dotProduct]
  norm_num [Fin.sum_univ_eight]

/-- Any parameter point `(μ, σ², 0)` with `8 / 25 < σ²` belongs to
`gmrfSchurDomain witnessZeroSumRho witnessSigmaM`. -/
theorem witnessZeroSumRho_mem_schurDomain (μ : ℝ) {σ2 : ℝ} (hσ : (8 / 25 : ℝ) < σ2) :
    WithLp.toLp 2 ![μ, σ2, 0] ∈ gmrfSchurDomain witnessZeroSumRho witnessSigmaM := by
  rw [mem_gmrfSchurDomain_iff, witnessZeroSumRho_dotProduct_inv]
  refine ⟨?_, ?_⟩
  · simpa using hσ
  · norm_num

/-- Exponential curve `t ↦ (μ₀, σ₀ exp(a t), 0)` in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def expGeodesicCurve (μ₀ σ₀ a : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![μ₀, σ₀ * Real.exp (a * t), 0]

/-- Definitional unfolding of `expGeodesicCurve`. -/
lemma expGeodesicCurve_def (μ₀ σ₀ a : ℝ) :
    expGeodesicCurve μ₀ σ₀ a = fun t ↦ WithLp.toLp 2 ![μ₀, σ₀ * Real.exp (a * t), 0] := by
  rfl

/-- Coordinate evaluations of `expGeodesicCurve`. -/
@[simp, grind =] lemma expGeodesicCurve_zero (μ₀ σ₀ a t : ℝ) :
    expGeodesicCurve μ₀ σ₀ a t 0 = μ₀ := by rfl
@[simp, grind =] lemma expGeodesicCurve_one (μ₀ σ₀ a t : ℝ) :
    expGeodesicCurve μ₀ σ₀ a t 1 = σ₀ * Real.exp (a * t) := by rfl
@[simp, grind =] lemma expGeodesicCurve_two (μ₀ σ₀ a t : ℝ) :
    expGeodesicCurve μ₀ σ₀ a t 2 = 0 := by rfl

/-- Whenever `0 ≤ t`, `expGeodesicCurve 0 1 1 t` lies inside
`gmrfSchurDomain witnessZeroSumRho witnessSigmaM`. -/
theorem expGeodesicCurve_mem_schurDomain {t : ℝ} (ht : 0 ≤ t) :
    expGeodesicCurve 0 1 1 t ∈ gmrfSchurDomain witnessZeroSumRho witnessSigmaM := by
  have h1 : (8 / 25 : ℝ) < 1 * Real.exp (1 * t) := by
    rw [one_mul, one_mul]
    linarith [Real.one_le_exp ht]
  simpa [expGeodesicCurve_def] using witnessZeroSumRho_mem_schurDomain 0 h1

/-- Explicit non-constant analytical curve `t ↦ (0, exp(max t 0), 0)` on `GmrfManifold` with
non-diagonal `witnessSigmaM` and `witnessZeroSumRho`, agreeing with `(0, exp(t), 0)` on `[0, 1]`. -/
noncomputable def expGeodesicGmrfCurve :
    ℝ → GmrfManifold witnessZeroSumRho witnessSigmaM_posDef :=
  fun t ↦ TauCeti.WithMetric.toWithMetric
    (gmrfRiemannianMetric (ρ := witnessZeroSumRho) witnessSigmaM_posDef)
    ⟨expGeodesicCurve 0 1 1 (max t 0),
      (mem_gmrfSchurOpens_iff).mpr (expGeodesicCurve_mem_schurDomain (le_max_right t 0))⟩

/-- Definitional unfolding of `expGeodesicGmrfCurve`. -/
lemma expGeodesicGmrfCurve_def (t : ℝ) :
    expGeodesicGmrfCurve t = TauCeti.WithMetric.toWithMetric
      (gmrfRiemannianMetric (ρ := witnessZeroSumRho) witnessSigmaM_posDef)
      ⟨expGeodesicCurve 0 1 1 (max t 0),
        (mem_gmrfSchurOpens_iff).mpr (expGeodesicCurve_mem_schurDomain (le_max_right t 0))⟩ := by
  rfl

/-- On `t ∈ Set.Icc 0 1`, the coordinates of `expGeodesicGmrfCurve t` equal `(0, exp(t), 0)`. -/
theorem expGeodesicGmrfCurve_coord_eqOn :
    Set.EqOn (fun t ↦ (expGeodesicGmrfCurve t).ofWithMetric.1)
      (expGeodesicCurve 0 1 1) (Set.Icc 0 1) := by
  intro t ht
  simp [expGeodesicGmrfCurve_def, max_eq_left ht.1]

/-- `expGeodesicGmrfCurve` is genuinely non-constant (`expGeodesicGmrfCurve 0 ≠
expGeodesicGmrfCurve 1`). -/
theorem expGeodesicGmrfCurve_ne_const :
    expGeodesicGmrfCurve 0 ≠ expGeodesicGmrfCurve 1 := by
  intro h
  have h1 := congrArg (fun x : GmrfManifold witnessZeroSumRho witnessSigmaM_posDef ↦
    x.ofWithMetric.1 1) h
  simp only [expGeodesicGmrfCurve_def, TauCeti.WithMetric.ofWithMetric_toWithMetric,
    expGeodesicCurve_one, max_self, max_eq_left zero_le_one, one_mul, Real.exp_zero] at h1
  exact (Real.one_lt_exp_iff.mpr zero_lt_one).ne h1

private lemma expGeodesic_derivWithin_coord (k : Fin 3) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    derivWithin (fun u ↦ (expGeodesicGmrfCurve u).ofWithMetric.1 k) (Set.Icc 0 1) t =
      if k = 1 then Real.exp t else 0 := by
  have hcongr : Set.EqOn (fun u ↦ (expGeodesicGmrfCurve u).ofWithMetric.1 k)
      (fun u ↦ if k = 1 then Real.exp u else 0) (Set.Icc 0 1) := fun u hu ↦ by
    have := expGeodesicGmrfCurve_coord_eqOn hu
    fin_cases k <;> simp [this]
  rw [derivWithin_congr hcongr (hcongr ht)]
  have hu : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) t :=
    uniqueDiffOn_Icc zero_lt_one t ht
  fin_cases k
  · simp
  · simp [(Real.hasDerivAt_exp t).hasDerivWithinAt.derivWithin hu]
  · simp

/-- **Explicit non-constant `GmrfManifold` geodesic witness**: `expGeodesicGmrfCurve` is a
geodesic on `[0, 1]` in `GmrfManifold witnessZeroSumRho witnessSigmaM_posDef` (with non-diagonal
`witnessSigmaM` and nonzero `witnessZeroSumRho`). -/
theorem expGeodesicGmrfCurve_isGeodesicCurveOn :
    TauCeti.Manifold.IsGeodesicCurveOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      expGeodesicGmrfCurve (Set.Icc 0 1) := by
  rw [isGeodesicCurveOn_gmrf_iff_contDiffOn_ode (uniqueDiffOn_Icc zero_lt_one)]
  have hcoord : ContDiffOn ℝ 2 (fun t ↦ (expGeodesicGmrfCurve t).ofWithMetric.1)
      (Set.Icc 0 1) := by
    have hsm : ContDiff ℝ 2 (expGeodesicCurve 0 1 1) := by
      have heq : expGeodesicCurve 0 1 1 =
          fun t : ℝ ↦ Real.exp t • (EuclideanSpace.basisFun (Fin 3) ℝ 1) := by
        ext t k
        fin_cases k <;> simp [EuclideanSpace.basisFun_apply]
      rw [heq]
      exact Real.contDiff_exp.smul contDiff_const
    exact hsm.contDiffOn.congr expGeodesicGmrfCurve_coord_eqOn
  refine ⟨hcoord, fun r hr k ↦ ?_⟩
  have hr_eq : (expGeodesicGmrfCurve r).ofWithMetric.1 = expGeodesicCurve 0 1 1 r :=
    expGeodesicGmrfCurve_coord_eqOn hr
  have hparam : (expGeodesicGmrfCurve r).ofWithMetric.1 =
      (gmrfParamVec 0 (Real.exp r) 0 : Fin 3 → ℝ) := by
    ext m
    rw [hr_eq]
    fin_cases m <;> simp
  have hd2 : derivWithin (derivWithin (fun t ↦ (expGeodesicGmrfCurve t).ofWithMetric.1 k)
      (Set.Icc 0 1)) (Set.Icc 0 1) r = if k = 1 then Real.exp r else 0 := by
    have hc : Set.EqOn (derivWithin (fun t ↦ (expGeodesicGmrfCurve t).ofWithMetric.1 k)
        (Set.Icc 0 1)) (fun t ↦ if k = 1 then Real.exp t else 0) (Set.Icc 0 1) :=
      fun t ht ↦ expGeodesic_derivWithin_coord k ht
    rw [derivWithin_congr hc (hc hr)]
    have hu : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) r :=
      uniqueDiffOn_Icc zero_lt_one r hr
    fin_cases k
    · simp
    · simp [(Real.hasDerivAt_exp r).hasDerivWithinAt.derivWithin hu]
    · simp
  rw [hd2]
  simp_rw [expGeodesic_derivWithin_coord _ hr]
  simp only [Fin.sum_univ_three, Fin.isValue, Fin.reduceEq, ite_true, ite_false,
    mul_zero, zero_mul, add_zero, zero_add]
  have hgam : gmrfChristoffel (Fintype.card (Fin 8)) (vecEntrySum witnessZeroSumRho)
      (matEntrySum witnessSigmaM) (expGeodesicGmrfCurve r).ofWithMetric.1 1 1 k =
      if k = 1 then -(1 / Real.exp r) else 0 := by
    rw [vecEntrySum_witnessZeroSumRho, matEntrySum_witnessSigmaM, hparam]
    have hfin3 : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    rcases hfin3 with rfl | rfl | rfl
    · simpa using gmrfChristoffel_110 (Fintype.card (Fin 8)) 0 16
        (gmrfParamVec 0 (Real.exp r) 0)
    · simpa using gmrfChristoffel_111_beta_zero (Fintype.card (Fin 8))
        (by norm_num : (16 : ℝ) ≠ 0) 0 (Real.exp_ne_zero r)
    · simpa using gmrfChristoffel_112_beta_zero (Fintype.card (Fin 8)) 16 0 (Real.exp r)
  rw [hgam]
  have hfin3 : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hfin3 with rfl | rfl | rfl
  · simp
  · simp only [ite_true]
    field_simp [Real.exp_ne_zero r]
    ring
  · simp

/-- Exact Riemannian speed `1 / √2` along `expGeodesicGmrfCurve` on `[0, 1]`. -/
theorem expGeodesicGmrfCurve_speed {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        expGeodesicGmrfCurve (Set.Icc 0 1) t‖ = 1 / √2 := by
  have hsq := norm_curveVelocityWithin_gmrf_sq
    (expGeodesicGmrfCurve_isGeodesicCurveOn.mdifferentiableOn t ht)
    (uniqueDiffOn_Icc zero_lt_one t ht)
  have hvel_eq :
      derivWithin (fun u ↦ (expGeodesicGmrfCurve u).ofWithMetric.1) (Set.Icc 0 1) t =
        Real.exp t • EuclideanSpace.basisFun (Fin 3) ℝ 1 := by
    ext k
    have hdiff :
        DifferentiableWithinAt ℝ (fun u ↦ (expGeodesicGmrfCurve u).ofWithMetric.1)
          (Set.Icc 0 1) t :=
      ((contMDiffOn_gmrfManifold_iff_contDiffOn expGeodesicGmrfCurve
        (Set.Icc 0 1)).mp expGeodesicGmrfCurve_isGeodesicCurveOn.contMDiffOn).differentiableOn
          (by norm_num) t ht
    rw [derivWithin_coord (uniqueDiffOn_Icc zero_lt_one t ht) hdiff k,
      expGeodesic_derivWithin_coord k ht]
    fin_cases k <;> simp [EuclideanSpace.basisFun_apply]
  have hpt : (expGeodesicGmrfCurve t).ofWithMetric.1 =
      (gmrfParamVec 0 (Real.exp t) 0 : Fin 3 → ℝ) := by
    have ht_eq : (expGeodesicGmrfCurve t).ofWithMetric.1 = expGeodesicCurve 0 1 1 t :=
      expGeodesicGmrfCurve_coord_eqOn ht
    ext k
    rw [ht_eq]
    fin_cases k <;> simp
  have hbilin : gmrfFisherBilin (Fintype.card (Fin 8)) (vecEntrySum witnessZeroSumRho)
      (matEntrySum witnessSigmaM) (expGeodesicGmrfCurve t).ofWithMetric.1
      (derivWithin (fun u ↦ (expGeodesicGmrfCurve u).ofWithMetric.1) (Set.Icc 0 1) t)
      (derivWithin (fun u ↦ (expGeodesicGmrfCurve u).ofWithMetric.1) (Set.Icc 0 1) t) =
      (1 / 2 : ℝ) := by
    rw [hvel_eq, gmrfFisherBilin_apply]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, PiLp.smul_apply, smul_eq_mul,
      EuclideanSpace.basisFun_apply, PiLp.single_apply, Fin.isValue, Fin.reduceEq,
      ite_true, ite_false, mul_zero, zero_mul, add_zero, zero_add, mul_one,
      gmrfFisherMatrix_11]
    rw [vecEntrySum_witnessZeroSumRho, matEntrySum_witnessSigmaM, hpt, gmrfFisher22_def]
    simp only [gmrfParamVec_one, gmrfParamVec_two]
    field_simp [Real.exp_ne_zero t]
    ring
  rw [hbilin] at hsq
  have hpos : 0 ≤ ‖TauCeti.Manifold.curveVelocityWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      expGeodesicGmrfCurve (Set.Icc 0 1) t‖ := norm_nonneg _
  rw [← Real.sqrt_sq hpos, hsq, Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- Exact Riemannian path length `1 / √2` of `expGeodesicGmrfCurve` on `[0, 1]`. -/
theorem expGeodesicGmrfCurve_pathELength :
    (Manifold.pathELength 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      expGeodesicGmrfCurve 0 1).toReal = 1 / √2 := by
  rw [expGeodesicGmrfCurve_isGeodesicCurveOn.pathELength_eq isPreconnected_Icc
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
      (Set.left_mem_Icc.mpr zero_le_one),
    ENNReal.toReal_mul, toReal_eNorm,
    expGeodesicGmrfCurve_speed (Set.left_mem_Icc.mpr zero_le_one),
    ENNReal.toReal_ofReal (by norm_num)]
  norm_num

/-- Exact Riemannian energy `1 / 4` of `expGeodesicGmrfCurve` on `[0, 1]`. -/
theorem expGeodesicGmrfCurve_energy :
    TauCeti.Manifold.energy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) expGeodesicGmrfCurve 0 1 = 1 / 4 := by
  rw [expGeodesicGmrfCurve_isGeodesicCurveOn.energy_eq (by rw [Set.uIcc_of_le zero_le_one]),
    expGeodesicGmrfCurve_speed (Set.left_mem_Icc.mpr zero_le_one)]
  norm_num [div_pow]

/-- Exact equality `L(γ)² = 2 (1 - 0) E(γ)` on the `expGeodesicGmrfCurve` witness. -/
theorem expGeodesicGmrfCurve_length_sq_eq :
    (Manifold.pathELength 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      expGeodesicGmrfCurve 0 1).toReal ^ 2 =
      2 * (1 - 0) *
        TauCeti.Manifold.energy 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) expGeodesicGmrfCurve 0 1 :=
  isGeodesicCurveOn_gmrf_pathELength_sq_eq_two_mul_energy zero_le_one
    expGeodesicGmrfCurve_isGeodesicCurveOn

end TimeReversalAndWitness

end Papers.arxiv_2111_03905
