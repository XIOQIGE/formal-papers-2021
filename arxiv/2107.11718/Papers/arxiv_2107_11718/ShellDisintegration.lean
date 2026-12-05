module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Davies, Tongseok Lim, Robert J.
   McCann, "Classifying Minimum Energy States for Interacting Particles: Spherical Shells",
   arXiv:2107.11718, https://arxiv.org/abs/2107.11718, DOI: https://doi.org/10.1137/21m1455309.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Papers.arxiv_2107_11718.Defs
public import TauCeti.Geometry.Euclidean.Volume.OrthogonalGroup
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.Convex.Topology
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Infinity.Basic

/-!
# Centered Spherical Shells, Radial Disintegration, Simplices, and Minimizer Predicates

Formalizes centered spherical shells (`sphericalShell`) via
`TauCeti.Probability.uniformSphereMeasure`, radial disintegration via
`TauCeti.orthogonalGroupMeasure`, `steadyStateShellRadius`, unit regular simplices
(`IsUnitRegularSimplexSet`, `IsUnitSimplexUniform`),
and global / `$d_\infty$`-local minimizer predicates for `main.tex`.

## Main declarations

* Centered spherical shells and radial disintegration: `Papers.«arxiv-2107.11718».sphericalShell`,
  `Papers.«arxiv-2107.11718».integral_sphericalShell`,
  `Papers.«arxiv-2107.11718».support_sphericalShell`,
  `Papers.«arxiv-2107.11718».map_orthogonalGroup_apply_eq_sphericalShell`,
  `Papers.«arxiv-2107.11718».lintegral_eq_lintegral_sphericalShell_of_isSphericallySymmetric`,
  `Papers.«arxiv-2107.11718».integral_eq_integral_sphericalShell_of_isSphericallySymmetric`.
* Steady-state radius, simplices, and minimizers:
  `Papers.«arxiv-2107.11718».steadyStateShellRadius`,
  `Papers.«arxiv-2107.11718».IsUnitRegularSimplexSet`,
  `Papers.«arxiv-2107.11718».IsUnitSimplexUniform`,
  `Papers.«arxiv-2107.11718».IsGlobalMinimizer`,
  `Papers.«arxiv-2107.11718».IsWInftyLocalMinimizer`.

## Source correspondence

* `main.tex`: Section 3 radial disintegration, `\eqref{Rab}`,
  `\eqref{simplex}`, Corollary `\ref{C:abc}`, Theorem `\ref{b=2}`, and `$d_\infty$`-local
  minima.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_11718

private lemma isProbabilityMeasure_map_of_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β}
    (hf : Measurable f) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-! ### Section 4: Centered spherical shells and radial disintegration -/

section SphericalShellsDefs

private lemma nontrivial_euclideanSpace {n : ℕ} [NeZero n] :
    Nontrivial (EuclideanSpace ℝ (Fin n)) := by
  let i₀ : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  exact ⟨⟨EuclideanSpace.single i₀ (1 : ℝ), 0, fun h ↦ by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i₀) h⟩⟩

private lemma continuous_smul_sphere_coe {n : ℕ} (R : ℝ) :
    Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      R • (u : EuclideanSpace ℝ (Fin n))) := by fun_prop

/-- Centered spherical shell $\sigma_R$ of radius $R$ in $\mathbb{R}^n$. -/
def sphericalShell (n : ℕ) (R : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  if R = 0 then Measure.dirac 0
  else (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
    (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ R • (u : EuclideanSpace ℝ (Fin n)))
theorem sphericalShell_def (n : ℕ) (R : ℝ) :
    sphericalShell n R = if R = 0 then Measure.dirac 0
      else (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          R • (u : EuclideanSpace ℝ (Fin n))) := by
  rw [sphericalShell]
@[simp, grind =] theorem sphericalShell_zero (n : ℕ) :
    sphericalShell n 0 = Measure.dirac 0 := by simp [sphericalShell_def]
theorem sphericalShell_of_ne_zero (n : ℕ) {R : ℝ} (hR : R ≠ 0) :
    sphericalShell n R = (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        R • (u : EuclideanSpace ℝ (Fin n))) := by simp [sphericalShell_def, hR]

theorem sphericalShell_eq_map_uniformSphereMeasure (n : ℕ) [NeZero n] (R : ℝ) :
    sphericalShell n R = (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))).map
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ R • (u : EuclideanSpace ℝ (Fin n))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace
  by_cases hR : R = 0
  · subst hR; simp only [sphericalShell_zero, zero_smul]
    rw [Measure.map_const, measure_univ, one_smul]
  · exact sphericalShell_of_ne_zero n hR

theorem sphericalShell_neg (n : ℕ) (R : ℝ) : sphericalShell n (-R) = sphericalShell n R := by
  by_cases hR : R = 0
  · subst hR; simp
  · rw [sphericalShell_of_ne_zero n (neg_ne_zero.mpr hR), sphericalShell_of_ne_zero n hR]
    let f : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := LinearIsometryEquiv.neg ℝ
    let g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      Subtype.map f fun x hx ↦ by simpa using hx
    have hcomp : (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          (-R) • (u : EuclideanSpace ℝ (Fin n))) =
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          R • (u : EuclideanSpace ℝ (Fin n))) ∘ g := by
      ext u i; dsimp only [Function.comp_apply, g, f]; simp only [PiLp.smul_apply, smul_eq_mul]
      change (-R) * (u : EuclideanSpace ℝ (Fin n)).ofLp i =
        R * (-((u : EuclideanSpace ℝ (Fin n)).ofLp i)); ring
    rw [hcomp, ← Measure.map_map (continuous_smul_sphere_coe R).measurable
      (f.continuous.measurable.subtype_map _), f.map_uniformSphereMeasure]

instance isProbabilityMeasure_sphericalShell (n : ℕ) [NeZero n] (R : ℝ) :
    IsProbabilityMeasure (sphericalShell n R) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace
  rw [sphericalShell_eq_map_uniformSphereMeasure]
  exact isProbabilityMeasure_map_of_measurable (continuous_smul_sphere_coe R).measurable
theorem isProbabilityMeasure_sphericalShell_zero (n : ℕ) :
    IsProbabilityMeasure (sphericalShell n 0) := by rw [sphericalShell_zero]; infer_instance

theorem isSphericallySymmetric_sphericalShell (n : ℕ) (R : ℝ) :
    IsSphericallySymmetric (sphericalShell n R) := by
  rw [isSphericallySymmetric_iff]; intro U; by_cases hR : R = 0
  · subst hR; rw [sphericalShell_zero, Measure.map_dirac' U.continuous.measurable, map_zero]
  · rw [sphericalShell_of_ne_zero n hR]
    let g : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      Subtype.map U fun x hx ↦ by simpa using hx
    have hcomp : (U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) ∘
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦ R • (u : EuclideanSpace ℝ (Fin n))) =
        (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          R • (u : EuclideanSpace ℝ (Fin n))) ∘ g := by ext u i; simp [g]
    rw [Measure.map_map U.continuous.measurable (continuous_smul_sphere_coe R).measurable, hcomp,
      ← Measure.map_map (continuous_smul_sphere_coe R).measurable
        (U.continuous.measurable.subtype_map _), U.map_uniformSphereMeasure]

theorem support_sphericalShell (n : ℕ) [NeZero n] {R : ℝ} (hR : 0 ≤ R) :
    (sphericalShell n R).support = sphere (0 : EuclideanSpace ℝ (Fin n)) R := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace
  rcases hR.eq_or_lt with rfl | hRpos
  · rw [sphericalShell_zero, Metric.sphere_zero]
    refine le_antisymm (Measure.support_subset_of_isClosed (t := {0}) isClosed_singleton ?_) ?_
    · rw [mem_ae_iff, Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet,
        Set.indicator_of_notMem (by simp)]
    · rintro x (rfl : x = 0); rw [Measure.mem_support_iff_forall]; intro U hU
      obtain ⟨V, hVU, hVopen, hVx⟩ := _root_.mem_nhds_iff.mp hU
      refine lt_of_lt_of_le ?_ (measure_mono hVU)
      rw [Measure.dirac_apply' _ hVopen.measurableSet, Set.indicator_of_mem hVx]; exact zero_lt_one
  · rw [sphericalShell_of_ne_zero n hRpos.ne',
      Measure.support_map_eq_closure_image _ Measure.support_mem_ae (continuous_smul_sphere_coe R),
      TauCeti.Probability.support_uniformSphereMeasure, image_univ]
    have hrange : Set.range (fun u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          R • (u : EuclideanSpace ℝ (Fin n))) = sphere (0 : EuclideanSpace ℝ (Fin n)) R := by
      ext x; simp only [mem_range, mem_sphere_zero_iff_norm]
      refine ⟨fun ⟨u, hu⟩ ↦ by rw [← hu, norm_smul, Real.norm_of_nonneg hRpos.le,
          norm_eq_of_mem_sphere u, mul_one], fun hx ↦ ⟨⟨R⁻¹ • x, mem_sphere_zero_iff_norm.mpr ?_⟩,
        by simp [smul_smul, mul_inv_cancel₀ hRpos.ne']⟩⟩
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le), hx, inv_mul_cancel₀ hRpos.ne']
    rw [hrange, isClosed_sphere.closure_eq]

theorem sphericalShell_compl_sphere_eq_zero (n : ℕ) [NeZero n] {R : ℝ} (hR : 0 ≤ R) :
    sphericalShell n R (sphere (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ = 0 := by
  rw [← support_sphericalShell n hR]; exact Measure.measure_compl_support
theorem hasCompactSupportMeasure_sphericalShell (n : ℕ) [NeZero n] (R : ℝ) :
    HasCompactSupportMeasure (sphericalShell n R) := by
  rcases le_total 0 R with hR | hR
  · rw [hasCompactSupportMeasure_iff]
    exact ⟨inferInstance, (support_sphericalShell n hR) ▸ isBounded_sphere⟩
  · rw [← sphericalShell_neg, hasCompactSupportMeasure_iff]
    exact ⟨inferInstance, (support_sphericalShell n (neg_nonneg.mpr hR)) ▸ isBounded_sphere⟩
theorem isCentered_sphericalShell (n : ℕ) [NeZero n] (R : ℝ) : IsCentered (sphericalShell n R) :=
  (isSphericallySymmetric_sphericalShell n R).isCentered_of_hasCompactSupportMeasure
    (hasCompactSupportMeasure_sphericalShell n R)

theorem integral_sphericalShell {n : ℕ} [NeZero n] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (R : ℝ) {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : AEStronglyMeasurable f (sphericalShell n R)) :
    ∫ x, f x ∂sphericalShell n R =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (R • (u : EuclideanSpace ℝ (Fin n)))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  rw [sphericalShell_eq_map_uniformSphereMeasure] at hf ⊢
  exact integral_map (continuous_smul_sphere_coe R).measurable.aemeasurable hf
theorem integral_sphericalShell_of_continuous {n : ℕ} [NeZero n] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (R : ℝ) {f : EuclideanSpace ℝ (Fin n) → F}
    (hf : Continuous f) :
    ∫ x, f x ∂sphericalShell n R =
      ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (R • (u : EuclideanSpace ℝ (Fin n)))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) :=
  integral_sphericalShell R hf.aestronglyMeasurable
theorem lintegral_sphericalShell {n : ℕ} [NeZero n] (R : ℝ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂sphericalShell n R =
      ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (R • (u : EuclideanSpace ℝ (Fin n)))
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) := by
  rw [sphericalShell_eq_map_uniformSphereMeasure]
  exact lintegral_map hf (continuous_smul_sphere_coe R).measurable

/-! #### Radial disintegration via `TauCeti.orthogonalGroupMeasure` -/

private def orthogonalGroupProb (n : ℕ) : Measure (Matrix.orthogonalGroup (Fin n) ℝ) :=
  (TauCeti.orthogonalGroupMeasure n Set.univ)⁻¹ • TauCeti.orthogonalGroupMeasure n
private lemma orthogonalGroupMeasure_univ_ne_zero (n : ℕ) :
    TauCeti.orthogonalGroupMeasure n Set.univ ≠ 0 := fun h ↦ by
  have hpos := TauCeti.orthogonalGroupVolume_pos n
  rw [TauCeti.orthogonalGroupVolume_def, Measure.real_def, h, ENNReal.toReal_zero] at hpos
  exact hpos.false
private instance instIsProbabilityMeasureOrthogonalGroupProb (n : ℕ) :
    IsProbabilityMeasure (orthogonalGroupProb n) :=
  ⟨by rw [orthogonalGroupProb, smul_apply, smul_eq_mul]
      exact ENNReal.inv_mul_cancel (orthogonalGroupMeasure_univ_ne_zero n) (measure_ne_top _ _)⟩
private instance instIsHaarMeasureOrthogonalGroupProb (n : ℕ) :
    (orthogonalGroupProb n).IsHaarMeasure :=
  Measure.IsHaarMeasure.smul _ (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _))
    (ENNReal.inv_ne_top.mpr (orthogonalGroupMeasure_univ_ne_zero n))
private instance instIsMulRightInvariantOrthogonalGroupProb (n : ℕ) :
    (orthogonalGroupProb n).IsMulRightInvariant :=
  Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure _
private lemma map_orthogonalGroupLastColumn_orthogonalGroupProb (m : ℕ) :
    (orthogonalGroupProb (m + 1)).map (TauCeti.orthogonalGroupLastColumn m) =
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (m + 1))) := by
  have hS_ne_zero : (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere Set.univ ≠ 0 :=
    fun h ↦ orthogonalGroupMeasure_univ_ne_zero (m + 1)
      (by rw [TauCeti.orthogonalGroupMeasure_univ_succ, h, zero_mul])
  rw [orthogonalGroupProb,
    Measure.map_smul _ (TauCeti.continuous_orthogonalGroupLastColumn m).measurable.aemeasurable,
    TauCeti.map_orthogonalGroupLastColumn_orthogonalGroupMeasure, smul_smul,
    TauCeti.orthogonalGroupMeasure_univ_succ,
    ENNReal.mul_inv (Or.inl hS_ne_zero) (Or.inl (measure_ne_top _ _)), mul_assoc,
    ENNReal.inv_mul_cancel (orthogonalGroupMeasure_univ_ne_zero m) (measure_ne_top _ _),
    mul_one, ← TauCeti.Probability.uniformSphereMeasure_def]
private lemma continuous_orthogonalGroupAction (n : ℕ) :
    Continuous fun p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
      Matrix.UnitaryGroup.toLinearIsometryEquiv p.1 p.2 := by
  simp only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  exact (PiLp.continuous_toLp 2 _).comp ((continuous_subtype_val.comp continuous_fst).matrix_mulVec
    ((PiLp.continuous_ofLp 2 _).comp continuous_snd))

/-- Orbit pushforward of normalized Haar measure on `O(n)` at `x` equals `sphericalShell n ‖x‖`. -/
theorem map_orthogonalGroup_apply_eq_sphericalShell {n : ℕ} [NeZero n]
    (x : EuclideanSpace ℝ (Fin n)) :
    ((TauCeti.orthogonalGroupMeasure n Set.univ)⁻¹ • TauCeti.orthogonalGroupMeasure n).map
        (fun g : Matrix.orthogonalGroup (Fin n) ℝ ↦
          Matrix.UnitaryGroup.toLinearIsometryEquiv g x) = sphericalShell n ‖x‖ := by
  change (orthogonalGroupProb n).map (fun g ↦ Matrix.UnitaryGroup.toLinearIsometryEquiv g x) =
    sphericalShell n ‖x‖
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  by_cases hx : x = 0
  · subst hx; simp only [map_zero, norm_zero, sphericalShell_zero]
    rw [Measure.map_const, measure_univ, one_smul]
  · let u : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 := ⟨‖x‖⁻¹ • x,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_smul, Real.norm_of_nonneg
        (inv_nonneg.mpr (norm_nonneg x)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩
    obtain ⟨h_mat, hh_mat⟩ := TauCeti.orthogonalGroupLastColumn_surjective m u
    have hx_eq : x = ‖x‖ • Matrix.UnitaryGroup.toLinearIsometryEquiv h_mat
        (EuclideanSpace.single (Fin.last m) 1) := by
      have hcol : Matrix.UnitaryGroup.toLinearIsometryEquiv h_mat
          (EuclideanSpace.single (Fin.last m) 1) = ‖x‖⁻¹ • x := by
        simpa [TauCeti.coe_orthogonalGroupLastColumn] using congrArg Subtype.val hh_mat
      rw [hcol, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hx), one_smul]
    have hcomp : (fun g : Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦
          Matrix.UnitaryGroup.toLinearIsometryEquiv g x) =
        (fun v : sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ↦
          ‖x‖ • (v : EuclideanSpace ℝ (Fin (m + 1)))) ∘
          TauCeti.orthogonalGroupLastColumn m ∘ (fun g ↦ g * h_mat) := by
      funext g; dsimp only [Function.comp_apply]
      rw [TauCeti.coe_orthogonalGroupLastColumn,
        Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply, ← map_smul, ← hx_eq]
    have hmul_meas : Measurable (fun g : Matrix.orthogonalGroup (Fin (m + 1)) ℝ ↦ g * h_mat) :=
      (continuous_id.mul continuous_const).measurable
    rw [hcomp, ← Measure.map_map (continuous_smul_sphere_coe ‖x‖).measurable
        ((TauCeti.continuous_orthogonalGroupLastColumn m).measurable.comp hmul_meas),
      ← Measure.map_map (TauCeti.continuous_orthogonalGroupLastColumn m).measurable hmul_meas,
      map_mul_right_eq_self (orthogonalGroupProb (m + 1)) h_mat,
      map_orthogonalGroupLastColumn_orthogonalGroupProb m,
      ← sphericalShell_eq_map_uniformSphereMeasure]

/-- **Radial disintegration (Tonelli form).** -/
theorem lintegral_eq_lintegral_sphericalShell_of_isSphericallySymmetric {n : ℕ} [NeZero n]
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [SFinite μ] (hμ : IsSphericallySymmetric μ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ = ∫⁻ r, (∫⁻ y, f y ∂sphericalShell n r) ∂(μ.map norm) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace
  set σO := orthogonalGroupProb n; have hΦ_cont := continuous_orthogonalGroupAction n
  have hstep1 : ∫⁻ x, f x ∂μ =
      ∫⁻ g, (∫⁻ x, f (Matrix.UnitaryGroup.toLinearIsometryEquiv g x) ∂μ) ∂σO := by
    have hinner (g : Matrix.orthogonalGroup (Fin n) ℝ) :
        ∫⁻ x, f (Matrix.UnitaryGroup.toLinearIsometryEquiv g x) ∂μ = ∫⁻ x, f x ∂μ := by
      rw [← lintegral_map hf (Matrix.UnitaryGroup.toLinearIsometryEquiv g).continuous.measurable,
        hμ.map_eq (Matrix.UnitaryGroup.toLinearIsometryEquiv g)]
    simp_rw [hinner, lintegral_const, measure_univ, mul_one]
  have hstep2 : ∫⁻ g, (∫⁻ x, f (Matrix.UnitaryGroup.toLinearIsometryEquiv g x) ∂μ) ∂σO =
      ∫⁻ x, (∫⁻ y, f y ∂sphericalShell n ‖x‖) ∂μ := by
    rw [lintegral_lintegral_swap (f := fun g x ↦ f (Matrix.UnitaryGroup.toLinearIsometryEquiv g x))
      (hf.comp hΦ_cont.measurable).aemeasurable]
    refine lintegral_congr fun x ↦ ?_
    have horb : (σO.map fun g ↦ Matrix.UnitaryGroup.toLinearIsometryEquiv g x) =
        sphericalShell n ‖x‖ := map_orthogonalGroup_apply_eq_sphericalShell x
    rw [← horb, lintegral_map (g := fun g ↦ Matrix.UnitaryGroup.toLinearIsometryEquiv g x) hf
      (hΦ_cont.comp (continuous_id.prodMk continuous_const)).measurable]
  have hrad_meas : Measurable fun r : ℝ ↦ ∫⁻ y, f y ∂sphericalShell n r := by
    have hsm := (hf.comp (by fun_prop : Continuous fun p : ℝ ×
        sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          p.1 • (p.2 : EuclideanSpace ℝ (Fin n))).measurable).lintegral_prod_right'
        (ν := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
    have heq : (fun r : ℝ ↦ ∫⁻ y, f y ∂sphericalShell n r) = fun r : ℝ ↦
        ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f (r • (u : EuclideanSpace ℝ (Fin n)))
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) :=
      funext fun r ↦ lintegral_sphericalShell r hf
    rwa [heq]
  rw [hstep1, hstep2, ← lintegral_map hrad_meas continuous_norm.measurable]

/-- **Radial disintegration (measure form).** -/
theorem measure_eq_lintegral_sphericalShell_of_isSphericallySymmetric {n : ℕ} [NeZero n]
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [SFinite μ] (hμ : IsSphericallySymmetric μ)
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : MeasurableSet s) :
    μ s = ∫⁻ r, sphericalShell n r s ∂(μ.map norm) := by
  simpa [lintegral_indicator hs] using
    lintegral_eq_lintegral_sphericalShell_of_isSphericallySymmetric
      hμ (f := fun x ↦ s.indicator (fun _ ↦ (1 : ℝ≥0∞)) x) (measurable_const.indicator hs)

/-- **Radial disintegration (Bochner form).** -/
theorem integral_eq_integral_sphericalShell_of_isSphericallySymmetric {n : ℕ} [NeZero n]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (hμ : IsSphericallySymmetric μ) {f : EuclideanSpace ℝ (Fin n) → F} (hf : Integrable f μ) :
    ∫ x, f x ∂μ = ∫ r, (∫ y, f y ∂sphericalShell n r) ∂(μ.map norm) := by
  by_cases hF : CompleteSpace F; swap; · simp only [integral_of_not_completeSpace hF]
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := nontrivial_euclideanSpace
  set f₀ : EuclideanSpace ℝ (Fin n) → F := hf.1.mk f
  have hf₀_sm : StronglyMeasurable f₀ := hf.1.stronglyMeasurable_mk
  have hf_eq : f =ᵐ[μ] f₀ := hf.1.ae_eq_mk; have hf₀_int : Integrable f₀ μ := hf.congr hf_eq
  obtain ⟨N, hN_sub, hN_meas, hN_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hf_eq)
  have hN_shell : ∀ᵐ r ∂(μ.map norm), sphericalShell n r N = 0 := by
    have hdis := measure_eq_lintegral_sphericalShell_of_isSphericallySymmetric hμ hN_meas
    rw [hN_null] at hdis
    have hsm : Measurable fun r : ℝ ↦ sphericalShell n r N := by
      have hsm' := ((measurable_const (a := (1 : ℝ≥0∞))).indicator hN_meas |>.comp
        (by fun_prop : Continuous fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          p.1 • (p.2 : EuclideanSpace ℝ (Fin n))).measurable).lintegral_prod_right'
          (ν := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
      have heq : (fun r : ℝ ↦ sphericalShell n r N) = fun r : ℝ ↦
          ∫⁻ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
            N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (r • (u : EuclideanSpace ℝ (Fin n)))
              ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) :=
        funext fun r ↦ by rw [← lintegral_sphericalShell r (measurable_const.indicator hN_meas),
          lintegral_indicator hN_meas, lintegral_const, Measure.restrict_apply_univ, one_mul]
      rwa [heq]
    exact (lintegral_eq_zero_iff hsm).mp hdis.symm
  have hae_shell : ∀ᵐ r ∂(μ.map norm), f =ᵐ[sphericalShell n r] f₀ :=
    hN_shell.mono fun r hr ↦ ae_iff.mpr (measure_mono_null hN_sub hr)
  set σO := orthogonalGroupProb n; have hΦ_cont := continuous_orthogonalGroupAction n
  have hf₀Φ_sm : StronglyMeasurable
      (fun p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n) ↦
        f₀ (Matrix.UnitaryGroup.toLinearIsometryEquiv p.1 p.2)) :=
    hf₀_sm.comp_measurable hΦ_cont.measurable
  have hprod_int : Integrable (fun p : Matrix.orthogonalGroup (Fin n) ℝ × EuclideanSpace ℝ (Fin n)
      ↦ f₀ (Matrix.UnitaryGroup.toLinearIsometryEquiv p.1 p.2)) (σO.prod μ) := by
    rw [integrable_prod_iff hf₀Φ_sm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun g ↦
      (integrable_map_measure (g := f₀) (f := Matrix.UnitaryGroup.toLinearIsometryEquiv g)
        hf₀_sm.aestronglyMeasurable
        (Matrix.UnitaryGroup.toLinearIsometryEquiv g).continuous.measurable.aemeasurable).mp
        (by rwa [hμ.map_eq (Matrix.UnitaryGroup.toLinearIsometryEquiv g)]), ?_⟩
    have hnorm_eq (g : Matrix.orthogonalGroup (Fin n) ℝ) :
        ∫ x, ‖f₀ (Matrix.UnitaryGroup.toLinearIsometryEquiv g x)‖ ∂μ = ∫ x, ‖f₀ x‖ ∂μ := by
      rw [← integral_map (f := fun x ↦ ‖f₀ x‖)
        (Matrix.UnitaryGroup.toLinearIsometryEquiv g).continuous.measurable.aemeasurable
        hf₀_sm.norm.aestronglyMeasurable,
        hμ.map_eq (Matrix.UnitaryGroup.toLinearIsometryEquiv g)]
    simp_rw [hnorm_eq]; exact integrable_const _
  have hinner_eq (g : Matrix.orthogonalGroup (Fin n) ℝ) :
      ∫ x, f₀ (Matrix.UnitaryGroup.toLinearIsometryEquiv g x) ∂μ = ∫ x, f₀ x ∂μ := by
    rw [← integral_map (f := f₀)
      (Matrix.UnitaryGroup.toLinearIsometryEquiv g).continuous.measurable.aemeasurable
      hf₀_sm.aestronglyMeasurable, hμ.map_eq (Matrix.UnitaryGroup.toLinearIsometryEquiv g)]
  have hswap : ∫ g, (∫ x, f₀ (Matrix.UnitaryGroup.toLinearIsometryEquiv g x) ∂μ) ∂σO =
      ∫ x, (∫ g, f₀ (Matrix.UnitaryGroup.toLinearIsometryEquiv g x) ∂σO) ∂μ :=
    (integral_prod _ hprod_int).symm.trans (integral_prod_symm _ hprod_int)
  simp_rw [hinner_eq] at hswap; rw [integral_const, probReal_univ, one_smul] at hswap
  have horb_eq (x : EuclideanSpace ℝ (Fin n)) :
      ∫ g, f₀ (Matrix.UnitaryGroup.toLinearIsometryEquiv g x) ∂σO =
        ∫ y, f₀ y ∂sphericalShell n ‖x‖ := by
    have horb : (σO.map fun g ↦ Matrix.UnitaryGroup.toLinearIsometryEquiv g x) =
        sphericalShell n ‖x‖ := map_orthogonalGroup_apply_eq_sphericalShell x
    rw [← horb, integral_map (φ := fun g ↦ Matrix.UnitaryGroup.toLinearIsometryEquiv g x)
      (hΦ_cont.comp (continuous_id.prodMk continuous_const)).measurable.aemeasurable
      hf₀_sm.aestronglyMeasurable]
  simp_rw [horb_eq] at hswap
  have hrad_sm : StronglyMeasurable fun r : ℝ ↦ ∫ y, f₀ y ∂sphericalShell n r := by
    have hsm := (hf₀_sm.comp_measurable
      (by fun_prop : Continuous fun p : ℝ × sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
        p.1 • (p.2 : EuclideanSpace ℝ (Fin n))).measurable).integral_prod_right'
        (ν := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)))
    have heq : (fun r : ℝ ↦ ∫ y, f₀ y ∂sphericalShell n r) = fun r : ℝ ↦
        ∫ u : sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f₀ (r • (u : EuclideanSpace ℝ (Fin n)))
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n)) :=
      funext fun r ↦ integral_sphericalShell r hf₀_sm.aestronglyMeasurable
    rwa [heq]
  calc ∫ x, f x ∂μ = ∫ x, f₀ x ∂μ := integral_congr_ae hf_eq
    _ = ∫ x, (∫ y, f₀ y ∂sphericalShell n ‖x‖) ∂μ := hswap
    _ = ∫ r, (∫ y, f₀ y ∂sphericalShell n r) ∂(μ.map norm) :=
        (integral_map continuous_norm.measurable.aemeasurable hrad_sm.aestronglyMeasurable).symm
    _ = ∫ r, (∫ y, f y ∂sphericalShell n r) ∂(μ.map norm) :=
        integral_congr_ae (hae_shell.mono fun r hr ↦ (integral_congr_ae hr).symm)

theorem potentialConv_eq_integral_sphericalShell_of_isSphericallySymmetric {n : ℕ} [NeZero n]
    {W : EuclideanSpace ℝ (Fin n) → ℝ} {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (hμ : IsSphericallySymmetric μ) {x : EuclideanSpace ℝ (Fin n)}
    (hint : Integrable (fun y ↦ W (x - y)) μ) :
    potentialConv W μ x = ∫ r, potentialConv W (sphericalShell n r) x ∂(μ.map norm) := by
  simp_rw [potentialConv_apply]
  exact integral_eq_integral_sphericalShell_of_isSphericallySymmetric hμ hint

end SphericalShellsDefs

/-! ### Section 5: Steady-state shell radius, unit regular simplices, and minimizers -/

section RadiusSimplicesMinimizers

/-- Steady-state spherical shell radius $R_{\alpha,\beta}$ in terms of Euler Gamma values. -/
def steadyStateShellRadius (n : ℕ) (α β : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    ((Real.Gamma ((β + (n : ℝ) - 1) / 2) * Real.Gamma (α / 2 + (n : ℝ) - 1)) /
      (Real.Gamma (β / 2 + (n : ℝ) - 1) * Real.Gamma ((α + (n : ℝ) - 1) / 2))) ^ (1 / (α - β))
theorem steadyStateShellRadius_def (n : ℕ) (α β : ℝ) :
    steadyStateShellRadius n α β = (1 / 2 : ℝ) *
      ((Real.Gamma ((β + (n : ℝ) - 1) / 2) * Real.Gamma (α / 2 + (n : ℝ) - 1)) /
        (Real.Gamma (β / 2 + (n : ℝ) - 1) * Real.Gamma ((α + (n : ℝ) - 1) / 2))) ^
        (1 / (α - β)) := by
  rw [steadyStateShellRadius]

theorem steadyStateShellRadius_pos {n : ℕ} [NeZero n] {α β : ℝ} (hβ : 0 < β) (hβα : β < α) :
    0 < steadyStateShellRadius n α β := by
  have hn : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  rw [steadyStateShellRadius_def]
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (div_pos
    (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
    (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))) _)

theorem steadyStateShellRadius_one_two {α : ℝ} (hα : 2 < α) :
    steadyStateShellRadius 1 α 2 = 1 / 2 := by
  have hGne : Real.Gamma (α / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [steadyStateShellRadius_def]; norm_num [Real.Gamma_one]; rw [div_self hGne, Real.one_rpow]

theorem steadyStateShellRadius_four_two (n : ℕ) [NeZero n] :
    steadyStateShellRadius n 4 2 = √((n : ℝ) / (2 * (n : ℝ) + 2)) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hn1 : (0 : ℝ) < ((n : ℝ) + 1) / 2 := by positivity
  rw [steadyStateShellRadius_def, show (2 + (n : ℝ) - 1) / 2 = ((n : ℝ) + 1) / 2 by ring,
    show (4 : ℝ) / 2 + (n : ℝ) - 1 = (n : ℝ) + 1 by ring,
    show (2 : ℝ) / 2 + (n : ℝ) - 1 = (n : ℝ) by ring,
    show (4 + (n : ℝ) - 1) / 2 = ((n : ℝ) + 1) / 2 + 1 by ring,
    show (1 : ℝ) / (4 - 2) = 1 / 2 by norm_num, Real.Gamma_add_one hn.ne',
    Real.Gamma_add_one hn1.ne']
  have hG1 := (Real.Gamma_pos_of_pos hn1).ne'; have hG2 := (Real.Gamma_pos_of_pos hn).ne'
  rw [show (Real.Gamma (((n : ℝ) + 1) / 2) * ((n : ℝ) * Real.Gamma (n : ℝ))) /
        (Real.Gamma (n : ℝ) * ((((n : ℝ) + 1) / 2) * Real.Gamma (((n : ℝ) + 1) / 2))) =
        (2 * (n : ℝ)) / ((n : ℝ) + 1) by field_simp, ← Real.sqrt_eq_rpow,
    show (1 / 2 : ℝ) = √(1 / 4 : ℝ) by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num,
    ← Real.sqrt_mul (by norm_num)]
  congr 1; field_simp; ring

/-- Unit regular $n$-simplex set, the convex hull of $n+1$ pairwise unit-distance points. -/
def IsUnitRegularSimplexSet {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ x : Fin (n + 1) → EuclideanSpace ℝ (Fin n),
    (∀ i j, i ≠ j → ‖x i - x j‖ = 1) ∧ K = convexHull ℝ (Set.range x)
theorem isUnitRegularSimplexSet_def {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    IsUnitRegularSimplexSet K ↔ ∃ x : Fin (n + 1) → EuclideanSpace ℝ (Fin n),
      (∀ i j, i ≠ j → ‖x i - x j‖ = 1) ∧ K = convexHull ℝ (Set.range x) := by
  rw [IsUnitRegularSimplexSet]
@[simp, grind =] theorem isUnitRegularSimplexSet_iff {n : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin n))} : IsUnitRegularSimplexSet K ↔
      ∃ x : Fin (n + 1) → EuclideanSpace ℝ (Fin n),
        (∀ i j, i ≠ j → ‖x i - x j‖ = 1) ∧ K = convexHull ℝ (Set.range x) := by
  rw [IsUnitRegularSimplexSet]
theorem IsUnitRegularSimplexSet.isCompact {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (h : IsUnitRegularSimplexSet K) : IsCompact K := by
  obtain ⟨x, _, rfl⟩ := h; exact (Set.finite_range x).isCompact_convexHull ℝ

/-- Probability measures $\mathcal{P}_{\Delta^n}$ uniform over the vertices of a unit regular
$n$-simplex. -/
def IsUnitSimplexUniform {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ x : Fin (n + 1) → EuclideanSpace ℝ (Fin n), (∀ i j, i ≠ j → ‖x i - x j‖ = 1) ∧
    μ = ((n + 1 : ℝ≥0∞)⁻¹) • ∑ i : Fin (n + 1), Measure.dirac (x i)
theorem isUnitSimplexUniform_def {n : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    IsUnitSimplexUniform μ ↔ ∃ x : Fin (n + 1) → EuclideanSpace ℝ (Fin n),
      (∀ i j, i ≠ j → ‖x i - x j‖ = 1) ∧
      μ = ((n + 1 : ℝ≥0∞)⁻¹) • ∑ i : Fin (n + 1), Measure.dirac (x i) := by
  rw [IsUnitSimplexUniform]
@[simp, grind =] theorem isUnitSimplexUniform_iff {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} : IsUnitSimplexUniform μ ↔
      ∃ x : Fin (n + 1) → EuclideanSpace ℝ (Fin n), (∀ i j, i ≠ j → ‖x i - x j‖ = 1) ∧
        μ = ((n + 1 : ℝ≥0∞)⁻¹) • ∑ i : Fin (n + 1), Measure.dirac (x i) := by
  rw [IsUnitSimplexUniform]

theorem IsUnitSimplexUniform.isProbabilityMeasure {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : IsUnitSimplexUniform μ) :
    IsProbabilityMeasure μ := by
  obtain ⟨x, _, rfl⟩ := h; refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul, ← Measure.sum_fintype, Measure.sum_apply _ MeasurableSet.univ]
  simp only [measure_univ, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)

theorem IsUnitSimplexUniform.hasCompactSupportMeasure {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : IsUnitSimplexUniform μ) :
    HasCompactSupportMeasure μ := by
  have := h.isProbabilityMeasure; obtain ⟨x, _, rfl⟩ := h
  rw [hasCompactSupportMeasure_iff_exists_isCompact]
  refine ⟨inferInstance, Set.range x, (Set.finite_range x).isCompact, ?_⟩
  rw [smul_apply, ← Measure.sum_fintype,
    Measure.sum_apply _ (Set.finite_range x).isClosed.measurableSet.compl]
  simp [Measure.dirac_apply' _ (Set.finite_range x).isClosed.measurableSet.compl]

theorem IsUnitSimplexUniform.isUnitRegularSimplexSet_convexHull_support {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : IsUnitSimplexUniform μ) :
    IsUnitRegularSimplexSet (convexHull ℝ μ.support) := by
  obtain ⟨x, hx, rfl⟩ := h; refine ⟨x, hx, congrArg (convexHull ℝ) ?_⟩
  rw [Measure.support_smul_measure _ _ (ENNReal.inv_ne_zero.mpr (by simp)), ← Measure.sum_fintype]
  ext y; rw [Measure.mem_support_iff_forall]; refine ⟨fun hy ↦ ?_, fun ⟨i, hi⟩ U hU ↦ ?_⟩
  · by_contra hnot
    have hopen : IsOpen (Set.range x)ᶜ := (Set.finite_range x).isClosed.isOpen_compl
    have h0 : Measure.sum (fun i : Fin (n + 1) ↦ Measure.dirac (x i)) (Set.range x)ᶜ = 0 := by
      rw [Measure.sum_apply _ hopen.measurableSet]
      simp [Measure.dirac_apply' _ hopen.measurableSet]
    exact (hy (Set.range x)ᶜ (hopen.mem_nhds hnot)).ne' h0
  · subst hi; obtain ⟨V, hVU, hVopen, hVx⟩ := _root_.mem_nhds_iff.mp hU
    refine lt_of_lt_of_le ?_ (measure_mono hVU)
    rw [Measure.sum_apply _ hVopen.measurableSet, tsum_fintype]
    have hpos : (0 : ℝ≥0∞) < Measure.dirac (x i) V := by
      rw [Measure.dirac_apply' _ hVopen.measurableSet, Set.indicator_of_mem hVx]; exact zero_lt_one
    exact hpos.trans_le
      (Finset.single_le_sum_of_canonicallyOrdered (f := fun b ↦ Measure.dirac (x b) V)
        (Finset.mem_univ i))

theorem IsUnitSimplexUniform.map_linearIsometryEquiv {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : IsUnitSimplexUniform μ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    IsUnitSimplexUniform (μ.map U) := by
  obtain ⟨x, hx, rfl⟩ := h
  refine ⟨fun i ↦ U (x i), fun i j hij ↦ by rw [← map_sub, U.norm_map, hx i j hij], ?_⟩
  rw [Measure.map_smul _ U.continuous.measurable.aemeasurable,
    Measure.map_finset_sum' U.continuous.measurable.aemeasurable]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ Measure.map_dirac' U.continuous.measurable (x i)

theorem IsUnitSimplexUniform.map_add_const {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : IsUnitSimplexUniform μ)
    (a : EuclideanSpace ℝ (Fin n)) : IsUnitSimplexUniform (μ.map (· + a)) := by
  obtain ⟨x, hx, rfl⟩ := h
  refine ⟨fun i ↦ x i + a, fun i j hij ↦ by simpa [add_sub_add_right_eq_sub] using hx i j hij, ?_⟩
  rw [Measure.map_smul _ (measurable_add_const a).aemeasurable,
    Measure.map_finset_sum' (measurable_add_const a).aemeasurable]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ Measure.map_dirac' (measurable_add_const a) (x i)

/-- Every vertex of a centered unit regular $n$-simplex lies at squared radius `n / (2n + 2)`. -/
theorem norm_sq_eq_of_unitSimplex_sum_eq_zero {n : ℕ}
    {x : Fin (n + 1) → EuclideanSpace ℝ (Fin n)}
    (hx : ∀ i j, i ≠ j → ‖x i - x j‖ = 1) (hsum : ∑ i, x i = 0) (i : Fin (n + 1)) :
    ‖x i‖ ^ 2 = (n : ℝ) / (2 * (n : ℝ) + 2) := by
  have hrow (k : Fin (n + 1)) : ∑ j : Fin (n + 1), ‖x k - x j‖ ^ 2 = (n : ℝ) := by
    have hkj (j : Fin (n + 1)) : ‖x k - x j‖ ^ 2 = if k = j then 0 else 1 := by
      by_cases h : k = j <;> simp [h, hx k j]
    simp_rw [hkj, Finset.sum_ite, Finset.sum_const, nsmul_zero, zero_add, nsmul_eq_mul, mul_one]
    rw [show (Finset.univ.filter (fun j : Fin (n + 1) ↦ ¬ k = j)).card = n by
      rw [show Finset.univ.filter (fun j : Fin (n + 1) ↦ ¬ k = j) = Finset.univ.erase k by
        ext j; simp [eq_comm]]; simp]
  have hexpand (k : Fin (n + 1)) : ∑ j : Fin (n + 1), ‖x k - x j‖ ^ 2 =
      ((n : ℝ) + 1) * ‖x k‖ ^ 2 + ∑ j : Fin (n + 1), ‖x j‖ ^ 2 := by
    simp_rw [show ∀ j, ‖x k - x j‖ ^ 2 = ‖x k‖ ^ 2 + ‖x j‖ ^ 2 - 2 * ⟪x k, x j⟫ from
      fun j ↦ by rw [norm_sub_sq_real]; ring]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← inner_sum, hsum, inner_zero_right,
      mul_zero, sub_zero]
    push_cast; ring
  have hsum_all : (n : ℝ) * ((n : ℝ) + 1) =
      2 * ((n : ℝ) + 1) * ∑ j : Fin (n + 1), ‖x j‖ ^ 2 := by
    have h1 := Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) ↦ (hrow k).symm.trans (hexpand k)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum] at h1
    push_cast at h1; linarith
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hS : ∑ j : Fin (n + 1), ‖x j‖ ^ 2 = (n : ℝ) / 2 := mul_left_cancel₀ hn1 (by linarith)
  have hi := (hrow i).symm.trans (hexpand i); rw [hS] at hi
  calc ‖x i‖ ^ 2 = ((n : ℝ) / 2) / ((n : ℝ) + 1) := eq_div_of_mul_eq hn1 (by linarith)
    _ = (n : ℝ) / (2 * (n : ℝ) + 2) := by field_simp

/-- Global minimizer predicate for `interactionEnergy W` over an admissible class `S`. -/
def IsGlobalMinimizer {n : ℕ} (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (Measure (EuclideanSpace ℝ (Fin n))))
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  μ ∈ S ∧ ∀ ν ∈ S, interactionEnergy W μ ≤ interactionEnergy W ν
theorem isGlobalMinimizer_def {n : ℕ} (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (Measure (EuclideanSpace ℝ (Fin n)))) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    IsGlobalMinimizer W S μ ↔ μ ∈ S ∧ ∀ ν ∈ S, interactionEnergy W μ ≤ interactionEnergy W ν :=
  by rw [IsGlobalMinimizer]
@[simp, grind =] theorem isGlobalMinimizer_iff {n : ℕ} {W : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    IsGlobalMinimizer W S μ ↔ μ ∈ S ∧ ∀ ν ∈ S, interactionEnergy W μ ≤ interactionEnergy W ν :=
  by rw [IsGlobalMinimizer]
theorem IsGlobalMinimizer.mem {n : ℕ} {W : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (h : IsGlobalMinimizer W S μ) : μ ∈ S := h.1
theorem IsGlobalMinimizer.le {n : ℕ} {W : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (h : IsGlobalMinimizer W S μ) {ν : Measure (EuclideanSpace ℝ (Fin n))} (hν : ν ∈ S) :
    interactionEnergy W μ ≤ interactionEnergy W ν := h.2 ν hν
theorem IsGlobalMinimizer.mono {n : ℕ} {W : EuclideanSpace ℝ (Fin n) → ℝ}
    {S S' : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hsub : S' ⊆ S)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : IsGlobalMinimizer W S μ) (hμ : μ ∈ S') :
    IsGlobalMinimizer W S' μ := ⟨hμ, fun _ hν ↦ h.le (hsub hν)⟩

/-- Local minimizer predicate in $d_\infty$-Wasserstein metric (`TauCeti.wassersteinEDist ⊤`). -/
def IsWInftyLocalMinimizer {n : ℕ} (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (Measure (EuclideanSpace ℝ (Fin n))))
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  μ ∈ S ∧ ∃ ε : ℝ≥0∞, 0 < ε ∧
    ∀ ν ∈ S, TauCeti.wassersteinEDist ⊤ μ ν < ε → interactionEnergy W μ ≤ interactionEnergy W ν
theorem isWInftyLocalMinimizer_def {n : ℕ} (W : EuclideanSpace ℝ (Fin n) → ℝ)
    (S : Set (Measure (EuclideanSpace ℝ (Fin n)))) (μ : Measure (EuclideanSpace ℝ (Fin n))) :
    IsWInftyLocalMinimizer W S μ ↔ μ ∈ S ∧ ∃ ε : ℝ≥0∞, 0 < ε ∧
      ∀ ν ∈ S, TauCeti.wassersteinEDist ⊤ μ ν < ε →
        interactionEnergy W μ ≤ interactionEnergy W ν := by
  rw [IsWInftyLocalMinimizer]
@[simp, grind =] theorem isWInftyLocalMinimizer_iff {n : ℕ} {W : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    IsWInftyLocalMinimizer W S μ ↔ μ ∈ S ∧ ∃ ε : ℝ≥0∞, 0 < ε ∧
      ∀ ν ∈ S, TauCeti.wassersteinEDist ⊤ μ ν < ε →
        interactionEnergy W μ ≤ interactionEnergy W ν := by
  rw [IsWInftyLocalMinimizer]
theorem IsWInftyLocalMinimizer.mem {n : ℕ} {W : EuclideanSpace ℝ (Fin n) → ℝ}
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (h : IsWInftyLocalMinimizer W S μ) : μ ∈ S := h.1
theorem IsWInftyLocalMinimizer.mono {n : ℕ} {W : EuclideanSpace ℝ (Fin n) → ℝ}
    {S S' : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hsub : S' ⊆ S)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : IsWInftyLocalMinimizer W S μ) (hμ : μ ∈ S') :
    IsWInftyLocalMinimizer W S' μ :=
  ⟨hμ, let ⟨ε, hε, hmin⟩ := h.2; ⟨ε, hε, fun ν hν hd ↦ hmin ν (hsub hν) hd⟩⟩

theorem isWInftyLocalMinimizer_iff_exists_pos_real {n : ℕ}
    {W : EuclideanSpace ℝ (Fin n) → ℝ} {S : Set (Measure (EuclideanSpace ℝ (Fin n)))}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} :
    IsWInftyLocalMinimizer W S μ ↔ μ ∈ S ∧ ∃ r : ℝ, 0 < r ∧
      ∀ ν ∈ S, TauCeti.wassersteinEDist ⊤ μ ν < ENNReal.ofReal r →
        interactionEnergy W μ ≤ interactionEnergy W ν := by
  refine ⟨?_, fun ⟨hμ, r, hr, hmin⟩ ↦ ⟨hμ, ENNReal.ofReal r, ENNReal.ofReal_pos.mpr hr, hmin⟩⟩
  rintro ⟨hμ, ε, hε, hmin⟩; refine ⟨hμ, ?_⟩
  by_cases htop : ε = ⊤
  · subst htop; exact ⟨1, zero_lt_one, fun ν hν hd ↦ hmin ν hν (hd.trans ENNReal.ofReal_lt_top)⟩
  · refine ⟨ε.toReal, ENNReal.toReal_pos hε.ne' htop, fun ν hν hd ↦ hmin ν hν ?_⟩
    rwa [ENNReal.ofReal_toReal htop] at hd
theorem IsGlobalMinimizer.isWInftyLocalMinimizer {n : ℕ}
    {W : EuclideanSpace ℝ (Fin n) → ℝ} {S : Set (Measure (EuclideanSpace ℝ (Fin n)))}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (h : IsGlobalMinimizer W S μ) :
    IsWInftyLocalMinimizer W S μ := ⟨h.mem, 1, zero_lt_one, fun _ hν _ ↦ h.le hν⟩

end RadiusSimplicesMinimizers

end Papers.arxiv_2107_11718
