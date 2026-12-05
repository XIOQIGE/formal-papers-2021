module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanting Lu, Heping Wang, "Approximation and
   quadrature by weighted least squares polynomials on the sphere", arXiv:2101.03658,
   https://arxiv.org/abs/2101.03658. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.SphereLaplacian
public import Papers.arxiv_2101_03658.DaiSampling
public import Papers.arxiv_2101_03658.SphereSobolevPaper

import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Sphere.Gradient

/-!
# Sobolev Lower-Bound Witness Construction on $\mathbb{S}^d$

Constructs localized smooth bump witnesses on $\mathbb{S}^d$ for the lower bounds on sampling
numbers and optimal quadrature errors in `H^σ(𝕊^d)` (`σ > d/2`):

1. Intrinsic Helmholtz operator `helmholtzOp d f = f - Δ_{𝕊^d} f` and exact norm identity
   `‖f‖_{H^{2m}}² = ‖(I - Δ)^m f‖₂²` for smooth functions `f : C^∞(𝕊^d, ℝ)`.
2. Log-convex Sobolev interpolation `‖f‖_{H^σ} ≤ ‖f‖_{H^{2m}}^{σ/(2m)} ‖f‖₂^{1 - σ/(2m)}` for
   `0 < σ < 2m`.
3. Zonal Laplace–Beltrami formula `Δ_{𝕊^d} ⟨z, ·⟩ = -d ⟨z, ·⟩` and rescaled iterated Helmholtz
   expansion for radial bumps `φ ((1 - ⟨z, ·⟩) / ε)`.
4. Disjoint-cap witness constructor `exists_missed_sobolev_witness` vanishing on any prescribed
   `N`-point set `ξ : Fin N → 𝕊^d` with `‖G‖_{H^σ} ≤ 1` and `∫ G dσ, ‖G‖₂ ≥ c N^{-σ/d}`.

## Main declarations

* `Papers.arxiv_2101_03658.helmholtzOp`,
  `Papers.arxiv_2101_03658.hasSobolev_two_mul_of_contMDiff`,
  `Papers.arxiv_2101_03658.sobolevNormSq_two_mul_of_contMDiff`
* `Papers.arxiv_2101_03658.hasSobolev_of_le`,
  `Papers.arxiv_2101_03658.sobolevNorm_le_rpow_mul_rpow`
* `Papers.arxiv_2101_03658.laplaceBeltrami_inner_sphere`,
  `Papers.arxiv_2101_03658.zonalHelmholtz1D`, `Papers.arxiv_2101_03658.helmholtzOp_comp_inner`,
  `Papers.arxiv_2101_03658.radialBump`, `Papers.arxiv_2101_03658.iteratedZonalProfile`,
  `Papers.arxiv_2101_03658.iterate_helmholtzOp_radialBump_eq`
* `Papers.arxiv_2101_03658.exists_missed_sobolev_witness`
-/

public section

noncomputable section

namespace Papers.arxiv_2101_03658

open MeasureTheory Metric MvPolynomial Set TauCeti TauCeti.Manifold TauCeti.Probability
open scoped Bundle ContDiff ENNReal InnerProductSpace Laplacian Manifold
open scoped RealInnerProductSpace Topology

section SobolevLowerBound

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### 1. Intrinsic Helmholtz operator `(I - Δ)^m` and `H^{2m}` norm identity -/

/-- Intrinsic Helmholtz operator `(I - Δ_{𝕊^d}) f` on the unit round sphere `𝕊^d`. -/
def helmholtzOp (d : ℕ) (f : Sphere d → ℝ) : Sphere d → ℝ :=
  fun p ↦ f p - TauCeti.Manifold.laplaceBeltrami (𝓡 d) f p

theorem helmholtzOp_def (d : ℕ) (f : Sphere d → ℝ) :
    helmholtzOp d f = fun p ↦ f p - TauCeti.Manifold.laplaceBeltrami (𝓡 d) f p := (rfl)

@[simp]
theorem helmholtzOp_apply (d : ℕ) (f : Sphere d → ℝ) (p : Sphere d) :
    helmholtzOp d f p = f p - TauCeti.Manifold.laplaceBeltrami (𝓡 d) f p := (rfl)

theorem contMDiff_helmholtzOp {d : ℕ} {f : Sphere d → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ f) :
    ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (helmholtzOp d f) := by
  have hΔ : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (TauCeti.Manifold.laplaceBeltrami (𝓡 d) f) :=
    TauCeti.Manifold.contMDiff_laplaceBeltrami (n := ∞) (m := ω) (k := ω) le_top le_top hf
  simpa only [helmholtzOp_def] using hf.sub hΔ

theorem contMDiff_iterate_helmholtzOp {d : ℕ} (m : ℕ) {f : Sphere d → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ f) :
    ContMDiff (𝓡 d) 𝓘(ℝ) ∞ ((helmholtzOp d)^[m] f) := by
  induction m generalizing f with
  | zero => simpa using hf
  | succ m ih => simpa only [Function.iterate_succ_apply] using ih (contMDiff_helmholtzOp hf)

theorem helmholtzOp_add {d : ℕ} {f g : Sphere d → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ) 2 f) (hg : ContMDiff (𝓡 d) 𝓘(ℝ) 2 g) :
    helmholtzOp d (f + g) = helmholtzOp d f + helmholtzOp d g := by
  ext p
  simp only [helmholtzOp_apply, Pi.add_apply,
    TauCeti.Manifold.laplaceBeltrami_add (𝓡 d) hf hg]
  ring

theorem helmholtzOp_smul {d : ℕ} (c : ℝ) {f : Sphere d → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ) 2 f) :
    helmholtzOp d (c • f) = c • helmholtzOp d f := by
  ext p
  simp only [helmholtzOp_apply, Pi.smul_apply, smul_eq_mul,
    TauCeti.Manifold.laplaceBeltrami_smul (𝓡 d) c hf]
  ring

theorem helmholtzOp_finsetSum {ι : Type*} (s : Finset ι) {d : ℕ} (f : ι → Sphere d → ℝ)
    (hf : ∀ i ∈ s, ContMDiff (𝓡 d) 𝓘(ℝ) 2 (f i)) :
    helmholtzOp d (fun p ↦ ∑ i ∈ s, f i p) = fun p ↦ ∑ i ∈ s, helmholtzOp d (f i) p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext p
    simp only [Finset.sum_empty, helmholtzOp_apply]
    change (0 : ℝ) - TauCeti.Manifold.laplaceBeltrami (𝓡 d) (0 : Sphere d → ℝ) p = 0
    rw [TauCeti.Manifold.laplaceBeltrami_zero, sub_zero]
  | insert a s ha ih =>
    have hfa : ContMDiff (𝓡 d) 𝓘(ℝ) 2 (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ContMDiff (𝓡 d) 𝓘(ℝ) 2 (fun p ↦ ∑ i ∈ s, f i p) :=
      ContMDiff.sum fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum_eq : (fun p ↦ ∑ i ∈ insert a s, f i p) = f a + fun p ↦ ∑ i ∈ s, f i p := by
      ext p; simp [Finset.sum_insert ha]
    rw [hsum_eq, helmholtzOp_add hfa hfs]
    ext p
    simp only [Pi.add_apply, Finset.sum_insert ha]
    congr 1
    exact congrFun (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) p

private lemma helmholtzOp_of_mem_sphericalHarmonicSubmodule {d ℓ : ℕ}
    {Y : C(Sphere d, ℝ)} (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ)
    (p : Sphere d) :
    helmholtzOp d (Y : Sphere d → ℝ) p = sobolevWeight d 1 ℓ * Y p := by
  rw [helmholtzOp_apply, MvPolynomial.laplaceBeltrami_of_mem_sphericalHarmonicSubmodule hY p,
    sobolevWeight_def, Real.rpow_one]
  ring

private lemma sphereMeasure_eq_smul_riemannianVolume (d : ℕ) :
    sphereMeasure d =
      (ENNReal.ofReal (TauCeti.roundSphereVolume d))⁻¹ •
        TauCeti.riemannianVolume (𝓡 d) (Sphere d) := by
  have hvol :
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) =
        (ENNReal.ofReal (TauCeti.roundSphereVolume d))⁻¹ •
          TauCeti.riemannianVolume (𝓡 d) (Sphere d) := by
    rw [TauCeti.Probability.uniformSphereMeasure_def,
      ← TauCeti.riemannianVolume_sphere_eq_toSphere (n := d),
      TauCeti.riemannianVolume_sphere_univ (n := d)]
  exact hvol

private lemma integral_mul_helmholtzOp_right_eq_left {d : ℕ} {f g : Sphere d → ℝ}
    (hf : ContMDiff (𝓡 d) 𝓘(ℝ) 2 f) (hg : ContMDiff (𝓡 d) 𝓘(ℝ) 2 g) :
    ∫ x : Sphere d, f x * helmholtzOp d g x ∂sphereMeasure d =
      ∫ x : Sphere d, helmholtzOp d f x * g x ∂sphereMeasure d := by
  have hcont_f : Continuous f := hf.continuous
  have hcont_g : Continuous g := hg.continuous
  have hcont_Δf : Continuous (TauCeti.Manifold.laplaceBeltrami (𝓡 d) f) :=
    TauCeti.Manifold.continuous_laplaceBeltrami hf
  have hcont_Δg : Continuous (TauCeti.Manifold.laplaceBeltrami (𝓡 d) g) :=
    TauCeti.Manifold.continuous_laplaceBeltrami hg
  have hint (u v : Sphere d → ℝ) (hu : Continuous u) (hv : Continuous v) :
      Integrable (fun x : Sphere d ↦ u x * v x) (sphereMeasure d) :=
    (hu.mul hv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hΔ_riem := TauCeti.Manifold.integral_mul_laplaceBeltrami_right_eq_left (I := 𝓡 d)
    (M := Sphere d) hf (HasCompactSupport.of_compactSpace _) hg
  have hΔ_sph :
      ∫ x : Sphere d, f x * TauCeti.Manifold.laplaceBeltrami (𝓡 d) g x ∂sphereMeasure d =
        ∫ x : Sphere d, TauCeti.Manifold.laplaceBeltrami (𝓡 d) f x * g x ∂sphereMeasure d := by
    rw [sphereMeasure_eq_smul_riemannianVolume d, integral_smul_measure, integral_smul_measure,
      hΔ_riem]
  have hlhs : (fun x : Sphere d ↦ f x * helmholtzOp d g x) =
      fun x ↦ f x * g x - f x * TauCeti.Manifold.laplaceBeltrami (𝓡 d) g x := by
    ext x; simp only [helmholtzOp_apply]; ring
  have hrhs : (fun x : Sphere d ↦ helmholtzOp d f x * g x) =
      fun x ↦ f x * g x - TauCeti.Manifold.laplaceBeltrami (𝓡 d) f x * g x := by
    ext x; simp only [helmholtzOp_apply]; ring
  rw [hlhs, hrhs,
    integral_sub (hint f g hcont_f hcont_g) (hint f _ hcont_f hcont_Δg),
    integral_sub (hint f g hcont_f hcont_g) (hint _ g hcont_Δf hcont_g), hΔ_sph]

private lemma integral_iterate_helmholtzOp_mul_harmonic {d ℓ : ℕ} (m : ℕ)
    {f : Sphere d → ℝ} (hf : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ f)
    {Y : C(Sphere d, ℝ)} (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) ℓ) :
    ∫ x : Sphere d, ((helmholtzOp d)^[m] f x) * Y x ∂sphereMeasure d =
      sobolevWeight d 1 ℓ ^ m * ∫ x : Sphere d, f x * Y x ∂sphereMeasure d := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    have hmf : ContMDiff (𝓡 d) 𝓘(ℝ) 2 ((helmholtzOp d)^[m] f) :=
      (contMDiff_iterate_helmholtzOp m hf).of_le (by simp)
    have hYc : ContMDiff (𝓡 d) 𝓘(ℝ) 2 (Y : Sphere d → ℝ) :=
      (MvPolynomial.contMDiff_of_mem_sphericalHarmonicSubmodule hY).of_le (by simp)
    have hrew : (fun x : Sphere d ↦ ((helmholtzOp d)^[m] f x) * helmholtzOp d Y x) =
        fun x ↦ sobolevWeight d 1 ℓ * (((helmholtzOp d)^[m] f x) * Y x) := by
      ext x
      rw [helmholtzOp_of_mem_sphericalHarmonicSubmodule hY x]
      ring
    calc ∫ x : Sphere d, helmholtzOp d ((helmholtzOp d)^[m] f) x * Y x ∂sphereMeasure d
        = ∫ x : Sphere d, (Y : Sphere d → ℝ) x *
            helmholtzOp d ((helmholtzOp d)^[m] f) x ∂sphereMeasure d := by
          simp_rw [mul_comm]
      _ = ∫ x : Sphere d, helmholtzOp d (Y : Sphere d → ℝ) x *
            ((helmholtzOp d)^[m] f x) ∂sphereMeasure d :=
          integral_mul_helmholtzOp_right_eq_left hYc hmf
      _ = ∫ x : Sphere d, ((helmholtzOp d)^[m] f x) * helmholtzOp d Y x ∂sphereMeasure d := by
          simp_rw [mul_comm]
      _ = ∫ x : Sphere d, sobolevWeight d 1 ℓ *
            (((helmholtzOp d)^[m] f x) * Y x) ∂sphereMeasure d := by rw [hrew]
      _ = sobolevWeight d 1 ℓ *
            ∫ x : Sphere d, ((helmholtzOp d)^[m] f x) * Y x ∂sphereMeasure d :=
          integral_const_mul _ _
      _ = sobolevWeight d 1 ℓ ^ (m + 1) * ∫ x : Sphere d, f x * Y x ∂sphereMeasure d := by
          rw [ih, pow_succ']; ring

private lemma sphereHarmonicProj_iterate_helmholtzOp {d : ℕ} (m ℓ : ℕ)
    {f g : C(Sphere d, ℝ)} (hf : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (f : Sphere d → ℝ))
    (hg : (g : Sphere d → ℝ) = (helmholtzOp d)^[m] (f : Sphere d → ℝ)) :
    MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ
        (ContinuousMap.toLp 2 (sphereMeasure d) ℝ g) =
      sobolevWeight d 1 ℓ ^ m •
        MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ
          (ContinuousMap.toLp 2 (sphereMeasure d) ℝ f) := by
  let F := ContinuousMap.toLp 2 (sphereMeasure d) ℝ f
  let G := ContinuousMap.toLp 2 (sphereMeasure d) ℝ g
  let L := MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ G
  let R := sobolevWeight d 1 ℓ ^ m • MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ F
  have hL_mem : L ∈ MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) ℓ :=
    MvPolynomial.sphereHarmonicProj_apply_mem ℓ G
  have hR_mem : R ∈ MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) ℓ :=
    Submodule.smul_mem _ _ (MvPolynomial.sphereHarmonicProj_apply_mem ℓ F)
  have horth : ∀ W ∈ MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) ℓ,
      ⟪L - R, W⟫ = 0 := by
    intro W hW
    rcases MvPolynomial.mem_sphericalHarmonicLpSubmodule_iff.mp hW with ⟨Y, hY, rfl⟩
    have hL_in : ⟪L, ContinuousMap.toLp 2 (sphereMeasure d) ℝ Y⟫ =
        ⟪G, ContinuousMap.toLp 2 (sphereMeasure d) ℝ Y⟫ := by
      dsimp only [L]
      rw [MvPolynomial.inner_sphereHarmonicProj_left,
        MvPolynomial.sphereHarmonicProj_of_mem hW]
    have hR_in : ⟪R, ContinuousMap.toLp 2 (sphereMeasure d) ℝ Y⟫ =
        sobolevWeight d 1 ℓ ^ m * ⟪F, ContinuousMap.toLp 2 (sphereMeasure d) ℝ Y⟫ := by
      dsimp only [R]
      rw [inner_smul_left, starRingEnd_apply, star_trivial,
        MvPolynomial.inner_sphereHarmonicProj_left,
        MvPolynomial.sphereHarmonicProj_of_mem hW]
    have hG_in : ⟪G, ContinuousMap.toLp 2 (sphereMeasure d) ℝ Y⟫ =
        sobolevWeight d 1 ℓ ^ m * ⟪F, ContinuousMap.toLp 2 (sphereMeasure d) ℝ Y⟫ := by
      rw [← sphereL2Inner_cont_eq_inner_toLp, ← sphereL2Inner_cont_eq_inner_toLp,
        sphereL2Inner_def, sphereL2Inner_def]
      simp_rw [hg]
      exact integral_iterate_helmholtzOp_mul_harmonic m hf hY
    rw [inner_sub_left, hL_in, hR_in, hG_in, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp
    (horth (L - R) ((MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) ℓ).sub_mem
      hL_mem hR_mem)))

theorem hasSobolev_two_mul_of_contMDiff {d : ℕ} (hd : 1 ≤ d) (m : ℕ)
    {f : C(Sphere d, ℝ)} (hf : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (f : Sphere d → ℝ)) :
    HasSobolev d (2 * (m : ℝ)) (ContinuousMap.toLp 2 (sphereMeasure d) ℝ f) := by
  let g : C(Sphere d, ℝ) := ⟨(helmholtzOp d)^[m] (f : Sphere d → ℝ),
    (contMDiff_iterate_helmholtzOp m hf).continuous⟩
  have hsumm := MvPolynomial.summable_norm_sq_sphereHarmonicProj
    (ContinuousMap.toLp 2 (sphereMeasure d) ℝ g)
  rw [hasSobolev_iff]
  refine hsumm.congr fun ℓ ↦ ?_
  rw [sphereHarmonicProj_iterate_helmholtzOp m ℓ hf rfl, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (sobolevWeight_nonneg hd 1 ℓ) m), mul_pow, ← pow_mul]
  congr 1
  rw [sobolevWeight_def, sobolevWeight_def, Real.rpow_one, ← Real.rpow_natCast _ (m * 2)]
  congr 1
  push_cast
  ring

theorem sobolevNormSq_two_mul_of_contMDiff {d : ℕ} (hd : 1 ≤ d) (m : ℕ)
    {f g : C(Sphere d, ℝ)} (hf : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (f : Sphere d → ℝ))
    (hg : (g : Sphere d → ℝ) = (helmholtzOp d)^[m] (f : Sphere d → ℝ)) :
    sobolevNormSq d (2 * (m : ℝ)) (ContinuousMap.toLp 2 (sphereMeasure d) ℝ f) =
      ‖ContinuousMap.toLp 2 (sphereMeasure d) ℝ g‖ ^ 2 := by
  rw [sobolevNormSq_def, ← MvPolynomial.tsum_norm_sq_sphereHarmonicProj
    (ContinuousMap.toLp 2 (sphereMeasure d) ℝ g)]
  refine tsum_congr fun ℓ ↦ ?_
  rw [sphereHarmonicProj_iterate_helmholtzOp m ℓ hf hg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (sobolevWeight_nonneg hd 1 ℓ) m), mul_pow, ← pow_mul]
  congr 1
  rw [sobolevWeight_def, sobolevWeight_def, Real.rpow_one, ← Real.rpow_natCast _ (m * 2)]
  congr 1
  push_cast
  ring

/-! ### 2. Log-convex Sobolev interpolation -/

theorem hasSobolev_of_le {d : ℕ} (hd : 1 ≤ d) {σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂)
    {f : Lp ℝ 2 (sphereMeasure d)} (hf : HasSobolev d σ₂ f) :
    HasSobolev d σ₁ f := by
  rw [hasSobolev_iff] at hf ⊢
  refine Summable.of_nonneg_of_le (fun ℓ ↦ mul_nonneg (sobolevWeight_nonneg hd σ₁ ℓ)
    (sq_nonneg _)) (fun ℓ ↦ ?_) hf
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have hbase : 1 ≤ 1 + (ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1) := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hℓ : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg ℓ
    nlinarith
  rw [sobolevWeight_def, sobolevWeight_def]
  exact Real.rpow_le_rpow_of_exponent_le hbase hσ

theorem sobolevNorm_le_rpow_mul_rpow {d : ℕ} (hd : 1 ≤ d) {m : ℕ} {σ : ℝ}
    (hσ0 : 0 < σ) (hσm : σ < 2 * (m : ℝ)) {f : Lp ℝ 2 (sphereMeasure d)}
    (hf : HasSobolev d (2 * (m : ℝ)) f) :
    sobolevNorm d σ f ≤
      sobolevNorm d (2 * (m : ℝ)) f ^ (σ / (2 * (m : ℝ))) *
        ‖f‖ ^ (1 - σ / (2 * (m : ℝ))) := by
  set τ : ℝ := 2 * (m : ℝ)
  have hτ_pos : 0 < τ := hσ0.trans hσm
  set θ : ℝ := σ / τ
  have hθ_pos : 0 < θ := div_pos hσ0 hτ_pos
  have hθ_lt : θ < 1 := (div_lt_one hτ_pos).mpr hσm
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt
  by_cases hf0 : f = 0
  · subst hf0
    simp only [sobolevNorm_def, sobolevNormSq_def, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, tsum_zero, Real.sqrt_zero]
    rw [Real.zero_rpow hθ_pos.ne', Real.zero_rpow h1θ_pos.ne', mul_zero]
  · set A : ℝ := sobolevNorm d τ f
    set B : ℝ := ‖f‖
    have hB_pos : 0 < B := norm_pos_iff.mpr hf0
    have hB_le_A : B ≤ A := norm_le_sobolevNorm hd hτ_pos.le hf
    have hA_pos : 0 < A := hB_pos.trans_le hB_le_A
    have hA2_pos : 0 < A ^ 2 := sq_pos_of_pos hA_pos
    have hB2_pos : 0 < B ^ 2 := sq_pos_of_pos hB_pos
    let M : ℝ := A ^ θ * B ^ (1 - θ)
    have hM_pos : 0 < M := mul_pos (Real.rpow_pos_of_pos hA_pos _) (Real.rpow_pos_of_pos hB_pos _)
    let c (ℓ : ℕ) : ℝ := ‖MvPolynomial.sphereHarmonicProj (Fin (d + 1)) ℓ f‖ ^ 2
    have hpt (ℓ : ℕ) :
        sobolevWeight d σ ℓ * c ℓ / M ^ 2 ≤
          θ * (sobolevWeight d τ ℓ * c ℓ / A ^ 2) + (1 - θ) * (c ℓ / B ^ 2) := by
      have hc_nn : 0 ≤ c ℓ := sq_nonneg _
      have hgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := θ) (w₂ := 1 - θ)
        (p₁ := sobolevWeight d τ ℓ * c ℓ / A ^ 2) (p₂ := c ℓ / B ^ 2)
        hθ_pos.le h1θ_pos.le (div_nonneg (mul_nonneg (sobolevWeight_nonneg hd τ ℓ) hc_nn)
          hA2_pos.le) (div_nonneg hc_nn hB2_pos.le) (by ring)
      refine le_trans (le_of_eq ?_) hgm
      have hc_split : c ℓ ^ θ * c ℓ ^ (1 - θ) = c ℓ := by
        rw [← Real.rpow_add' hc_nn (by linarith : θ + (1 - θ) ≠ 0), add_sub_cancel,
          Real.rpow_one]
      have hw_pow : (sobolevWeight d τ ℓ) ^ θ = sobolevWeight d σ ℓ := by
        have hbase : 0 < 1 + (ℓ : ℝ) * ((ℓ : ℝ) + (d : ℝ) - 1) := sobolevWeight_base_pos hd ℓ
        rw [sobolevWeight_def, sobolevWeight_def, ← Real.rpow_mul hbase.le]
        congr 1
        dsimp only [θ]; field_simp [hτ_pos.ne']
      have hM_pow : (A ^ 2) ^ θ * (B ^ 2) ^ (1 - θ) = M ^ 2 := by
        dsimp only [M]
        have hA_swap : (A ^ 2) ^ θ = (A ^ θ) ^ 2 := by
          rw [← Real.rpow_natCast A 2, ← Real.rpow_mul hA_pos.le,
            ← Real.rpow_natCast (A ^ θ) 2, ← Real.rpow_mul hA_pos.le]
          congr 1; ring
        have hB_swap : (B ^ 2) ^ (1 - θ) = (B ^ (1 - θ)) ^ 2 := by
          rw [← Real.rpow_natCast B 2, ← Real.rpow_mul hB_pos.le,
            ← Real.rpow_natCast (B ^ (1 - θ)) 2, ← Real.rpow_mul hB_pos.le]
          congr 1; ring
        rw [hA_swap, hB_swap, ← mul_pow]
      rw [Real.div_rpow (mul_nonneg (sobolevWeight_nonneg hd τ ℓ) hc_nn) hA2_pos.le,
        Real.div_rpow hc_nn hB2_pos.le,
        Real.mul_rpow (sobolevWeight_nonneg hd τ ℓ) hc_nn,
        hw_pow]
      calc sobolevWeight d σ ℓ * c ℓ / M ^ 2
          = (sobolevWeight d σ ℓ * (c ℓ ^ θ * c ℓ ^ (1 - θ))) /
              ((A ^ 2) ^ θ * (B ^ 2) ^ (1 - θ)) := by rw [hc_split, hM_pow]
        _ = sobolevWeight d σ ℓ * c ℓ ^ θ / (A ^ 2) ^ θ * (c ℓ ^ (1 - θ) / (B ^ 2) ^ (1 - θ)) :=
            by ring
    have hsum_A : Summable fun ℓ ↦ θ * (sobolevWeight d τ ℓ * c ℓ / A ^ 2) := by
      have h1 : Summable fun ℓ ↦ sobolevWeight d τ ℓ * c ℓ := (hasSobolev_iff d τ f).mp hf
      simpa [div_eq_mul_inv, mul_assoc] using (h1.mul_right (A ^ 2)⁻¹).mul_left θ
    have hsum_B : Summable fun ℓ ↦ (1 - θ) * (c ℓ / B ^ 2) := by
      have h2 := MvPolynomial.summable_norm_sq_sphereHarmonicProj f
      simpa [c, div_eq_mul_inv, mul_assoc] using (h2.mul_right (B ^ 2)⁻¹).mul_left (1 - θ)
    have hsum_lhs : Summable fun ℓ ↦ sobolevWeight d σ ℓ * c ℓ / M ^ 2 := by
      have hσ_sum : Summable fun ℓ ↦ sobolevWeight d σ ℓ * c ℓ :=
        (hasSobolev_iff d σ f).mp (hasSobolev_of_le hd hσm.le hf)
      simpa only [div_eq_mul_inv] using hσ_sum.mul_right (M ^ 2)⁻¹
    have htsum := hsum_lhs.tsum_le_tsum hpt (hsum_A.add hsum_B)
    have hrhs : (∑' ℓ : ℕ, (θ * (sobolevWeight d τ ℓ * c ℓ / A ^ 2) +
          (1 - θ) * (c ℓ / B ^ 2))) = 1 := by
      rw [hsum_A.tsum_add hsum_B, tsum_mul_left, tsum_mul_left, tsum_div_const, tsum_div_const,
        ← sobolevNormSq_def, MvPolynomial.tsum_norm_sq_sphereHarmonicProj f]
      have hA_sq : sobolevNormSq d τ f = A ^ 2 := by
        dsimp only [A]; rw [sobolevNorm_def, Real.sq_sqrt (sobolevNormSq_nonneg hd τ f)]
      rw [hA_sq, div_self hA2_pos.ne', div_self hB2_pos.ne']
      ring
    rw [tsum_div_const, ← sobolevNormSq_def, hrhs, div_le_one (sq_pos_of_pos hM_pos)] at htsum
    rw [sobolevNorm_def]
    exact (Real.sqrt_le_sqrt htsum).trans_eq (Real.sqrt_sq hM_pos.le)

/-! ### 3. Zonal Laplace–Beltrami formula and rescaled radial bumps -/

theorem laplaceBeltrami_inner_sphere {d : ℕ} (z p : Sphere d) :
    TauCeti.Manifold.laplaceBeltrami (𝓡 d)
        (fun q : Sphere d ↦
          ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (q : EuclideanSpace ℝ (Fin (d + 1)))⟫) p =
      -(d : ℝ) * ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (p : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let L : E →L[ℝ] ℝ := innerSL ℝ (z : E)
  have hcomp : (fun q : Sphere d ↦ ⟪(z : E), (q : E)⟫) = (L : E → ℝ) ∘ Subtype.val := rfl
  have hsph := TauCeti.laplaceBeltrami_comp_coe_sphere (n := d) (F := L) (p := p)
    L.contDiff.contDiffAt
  have hfderiv : fderiv ℝ (L : E → ℝ) = fun _ ↦ L := funext fun _ ↦ L.fderiv
  have hfderiv2 : fderiv ℝ (fderiv ℝ (L : E → ℝ)) (p : E) = 0 := by
    rw [hfderiv]
    exact fderiv_const_apply L
  have hΔ : Δ (L : E → ℝ) (p : E) = 0 := by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [iteratedFDeriv_two_apply, hfderiv2]
    simp
  rw [hcomp, hsph, hΔ, hfderiv2, hfderiv]
  simp only [zero_apply, sub_zero, zero_sub, L, innerSL_apply_apply]
  ring

/-- 1D differential operator representing `I - Δ_{𝕊^d}` on zonal functions `g(⟨z, ·⟩)`. -/
def zonalHelmholtz1D (d : ℕ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  g t - (1 - t ^ 2) * deriv (deriv g) t + (d : ℝ) * t * deriv g t

theorem zonalHelmholtz1D_def (d : ℕ) (g : ℝ → ℝ) :
    zonalHelmholtz1D d g = fun t ↦
      g t - (1 - t ^ 2) * deriv (deriv g) t + (d : ℝ) * t * deriv g t := (rfl)

@[simp]
theorem zonalHelmholtz1D_apply (d : ℕ) (g : ℝ → ℝ) (t : ℝ) :
    zonalHelmholtz1D d g t =
      g t - (1 - t ^ 2) * deriv (deriv g) t + (d : ℝ) * t * deriv g t := (rfl)

theorem helmholtzOp_comp_inner {d : ℕ} {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (z p : Sphere d) :
    helmholtzOp d
        (fun q : Sphere d ↦
          g ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (q : EuclideanSpace ℝ (Fin (d + 1)))⟫) p =
      zonalHelmholtz1D d g
        ⟪(z : EuclideanSpace ℝ (Fin (d + 1))), (p : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let f : Sphere d → ℝ := fun q ↦ ⟪(z : E), (q : E)⟫
  have hf_cont : ContMDiff (𝓡 d) 𝓘(ℝ) 2 f :=
    (innerSL ℝ (z : E)).contDiff.contMDiff.comp contMDiff_coe_sphere
  have hΔ := TauCeti.Manifold.laplaceBeltrami_comp (𝓡 d) isOpen_univ hg.contDiffOn hf_cont
    (fun _ ↦ Set.mem_univ _) p
  have hgrad : ‖TauCeti.Manifold.mgradient (𝓡 d) f p‖ ^ 2 = 1 - f p ^ 2 := by
    simpa only [f, norm_eq_of_mem_sphere z, one_pow] using
      TauCeti.norm_mgradient_inner_coe_sphere_sq (n := d) (z : E) p
  rw [helmholtzOp_apply, show (fun q : Sphere d ↦ g ⟪(z : E), (q : E)⟫) = g ∘ f from rfl, hΔ,
    laplaceBeltrami_inner_sphere z p, hgrad, zonalHelmholtz1D_apply]
  dsimp only [f]
  ring

/-- Order-`0` term in the rescaled 1D Helmholtz operator at scale `ε > 0`. -/
def zonalHelmholtzRescale0 (d : ℕ) (h : ℝ → ℝ) (u : ℝ) : ℝ :=
  h u + u ^ 2 * deriv (deriv h) u + (d : ℝ) * u * deriv h u

theorem zonalHelmholtzRescale0_def (d : ℕ) (h : ℝ → ℝ) :
    zonalHelmholtzRescale0 d h = fun u ↦
      h u + u ^ 2 * deriv (deriv h) u + (d : ℝ) * u * deriv h u := (rfl)

@[simp]
theorem zonalHelmholtzRescale0_apply (d : ℕ) (h : ℝ → ℝ) (u : ℝ) :
    zonalHelmholtzRescale0 d h u =
      h u + u ^ 2 * deriv (deriv h) u + (d : ℝ) * u * deriv h u := (rfl)

/-- Order-`ε⁻¹` term in the rescaled 1D Helmholtz operator at scale `ε > 0`. -/
def zonalHelmholtzRescale1 (d : ℕ) (h : ℝ → ℝ) (u : ℝ) : ℝ :=
  -(2 * u * deriv (deriv h) u + (d : ℝ) * deriv h u)

theorem zonalHelmholtzRescale1_def (d : ℕ) (h : ℝ → ℝ) :
    zonalHelmholtzRescale1 d h = fun u ↦
      -(2 * u * deriv (deriv h) u + (d : ℝ) * deriv h u) := (rfl)

@[simp]
theorem zonalHelmholtzRescale1_apply (d : ℕ) (h : ℝ → ℝ) (u : ℝ) :
    zonalHelmholtzRescale1 d h u =
      -(2 * u * deriv (deriv h) u + (d : ℝ) * deriv h u) := (rfl)

private lemma contDiff_zonalHelmholtzRescale0 {d : ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (zonalHelmholtzRescale0 d h) := by
  have h1 : ContDiff ℝ ∞ (deriv h) := (contDiff_infty_iff_deriv.mp hh).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv h)) := (contDiff_infty_iff_deriv.mp h1).2
  rw [zonalHelmholtzRescale0_def]
  exact ((hh.add ((contDiff_id.pow 2).mul h2)).add ((contDiff_const.mul contDiff_id).mul h1))

private lemma contDiff_zonalHelmholtzRescale1 {d : ℕ} {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (zonalHelmholtzRescale1 d h) := by
  have h1 : ContDiff ℝ ∞ (deriv h) := (contDiff_infty_iff_deriv.mp hh).2
  have h2 : ContDiff ℝ ∞ (deriv (deriv h)) := (contDiff_infty_iff_deriv.mp h1).2
  rw [zonalHelmholtzRescale1_def]
  exact (((contDiff_const.mul contDiff_id).mul h2).add (contDiff_const.mul h1)).neg

private lemma deriv_eq_zero_of_eq_zero_on_ge {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf0 : ∀ u ≥ (1 : ℝ), f u = 0) {u : ℝ} (hu : 1 ≤ u) : deriv f u = 0 := by
  have hgt : ∀ v > (1 : ℝ), deriv f v = 0 := fun v hv ↦ by
    have hev : f =ᶠ[𝓝 v] 0 := by
      filter_upwards [isOpen_Ioi.mem_nhds hv] with w hw
      exact hf0 w hw.le
    simpa using hev.deriv_eq
  rcases eq_or_lt_of_le hu with rfl | hlt
  · have hcont : Continuous (deriv f) := (contDiff_infty_iff_deriv.mp hf).2.continuous
    have hev : deriv f =ᶠ[𝓝[>] (1 : ℝ)] 0 := by
      filter_upwards [self_mem_nhdsWithin] with v hv
      exact hgt v hv
    exact tendsto_nhds_unique (hcont.continuousWithinAt) (tendsto_const_nhds.congr' hev.symm)
  · exact hgt u hlt

private lemma zonalHelmholtzRescale0_eq_zero_of_one_le {d : ℕ} {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hh0 : ∀ u ≥ (1 : ℝ), h u = 0) {u : ℝ} (hu : 1 ≤ u) :
    zonalHelmholtzRescale0 d h u = 0 := by
  have h1 : ContDiff ℝ ∞ (deriv h) := (contDiff_infty_iff_deriv.mp hh).2
  have hd1 : deriv h u = 0 := deriv_eq_zero_of_eq_zero_on_ge hh hh0 hu
  have hd2 : deriv (deriv h) u = 0 :=
    deriv_eq_zero_of_eq_zero_on_ge h1 (fun v hv ↦ deriv_eq_zero_of_eq_zero_on_ge hh hh0 hv) hu
  simp only [zonalHelmholtzRescale0_apply, hh0 u hu, hd1, hd2]
  ring

private lemma zonalHelmholtzRescale1_eq_zero_of_one_le {d : ℕ} {h : ℝ → ℝ}
    (hh : ContDiff ℝ ∞ h) (hh0 : ∀ u ≥ (1 : ℝ), h u = 0) {u : ℝ} (hu : 1 ≤ u) :
    zonalHelmholtzRescale1 d h u = 0 := by
  have h1 : ContDiff ℝ ∞ (deriv h) := (contDiff_infty_iff_deriv.mp hh).2
  have hd1 : deriv h u = 0 := deriv_eq_zero_of_eq_zero_on_ge hh hh0 hu
  have hd2 : deriv (deriv h) u = 0 :=
    deriv_eq_zero_of_eq_zero_on_ge h1 (fun v hv ↦ deriv_eq_zero_of_eq_zero_on_ge hh hh0 hv) hu
  simp only [zonalHelmholtzRescale1_apply, hd1, hd2]
  ring

theorem zonalHelmholtz1D_comp_sub_div {d : ℕ} {ε : ℝ} (hε : ε ≠ 0) {h : ℝ → ℝ}
    (hh : ContDiff ℝ 2 h) (t : ℝ) :
    zonalHelmholtz1D d (fun s ↦ h ((1 - s) / ε)) t =
      zonalHelmholtzRescale0 d h ((1 - t) / ε) +
        ε⁻¹ * zonalHelmholtzRescale1 d h ((1 - t) / ε) := by
  have hh_diff : Differentiable ℝ h := hh.differentiable (by simp)
  have hh1_cont : ContDiff ℝ 1 (deriv h) := hh.deriv'
  have hh1_diff : Differentiable ℝ (deriv h) := hh1_cont.differentiable one_ne_zero
  have hderiv_fun : deriv (fun s ↦ h ((1 - s) / ε)) =
      fun s ↦ (-ε⁻¹) * deriv h ((1 - s) / ε) := by
    ext s
    have hlin : HasDerivAt (fun x : ℝ ↦ (1 - x) / ε) (-ε⁻¹) s := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).div_const ε
    exact ((hh_diff ((1 - s) / ε)).hasDerivAt.comp s hlin).deriv.trans (by ring)
  have hderiv2 : deriv (deriv (fun s ↦ h ((1 - s) / ε))) t =
      (ε⁻¹) ^ 2 * deriv (deriv h) ((1 - t) / ε) := by
    rw [hderiv_fun]
    have hlin : HasDerivAt (fun x : ℝ ↦ (1 - x) / ε) (-ε⁻¹) t := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).div_const ε
    have hcomp := ((hh1_diff ((1 - t) / ε)).hasDerivAt.comp t hlin).const_mul (-ε⁻¹)
    exact hcomp.deriv.trans (by ring)
  have hderiv1 : deriv (fun s ↦ h ((1 - s) / ε)) t = (-ε⁻¹) * deriv h ((1 - t) / ε) :=
    congrFun hderiv_fun t
  rw [zonalHelmholtz1D_apply, hderiv1, hderiv2, zonalHelmholtzRescale0_apply,
    zonalHelmholtzRescale1_apply]
  set u : ℝ := (1 - t) / ε
  have ht : t = 1 - ε * u := by dsimp only [u]; field_simp [hε]; ring
  rw [ht]
  field_simp [hε]
  ring

/-- Smooth cutoff profile `φ u = Real.smoothTransition (2 - 2 * u)` equal to `1` on `(-∞, 1/2]`
and `0` on `[1, ∞)`. -/
def radialProfile (u : ℝ) : ℝ := Real.smoothTransition (2 - 2 * u)

theorem radialProfile_def : radialProfile = fun u ↦ Real.smoothTransition (2 - 2 * u) := (rfl)

@[simp]
theorem radialProfile_apply (u : ℝ) :
    radialProfile u = Real.smoothTransition (2 - 2 * u) := (rfl)

private lemma contDiff_radialProfile : ContDiff ℝ ∞ radialProfile := by
  rw [radialProfile_def]
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

private lemma radialProfile_eq_zero_of_one_le {u : ℝ} (hu : 1 ≤ u) : radialProfile u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma radialProfile_eq_one_of_le_half {u : ℝ} (hu : u ≤ 1 / 2) : radialProfile u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Smooth radial bump `p ↦ φ ((1 - ⟨z, p⟩) / ε)` centered at `z : Sphere d`. -/
def radialBump (d : ℕ) (ε : ℝ) (z p : Sphere d) : ℝ :=
  radialProfile ((1 - ⟪(z : EuclideanSpace ℝ (Fin (d + 1))),
    (p : EuclideanSpace ℝ (Fin (d + 1)))⟫) / ε)

theorem radialBump_def (d : ℕ) (ε : ℝ) (z : Sphere d) :
    radialBump d ε z = fun p : Sphere d ↦ radialProfile ((1 - ⟪(z : EuclideanSpace ℝ (Fin (d + 1))),
      (p : EuclideanSpace ℝ (Fin (d + 1)))⟫) / ε) := (rfl)

@[simp]
theorem radialBump_apply (d : ℕ) (ε : ℝ) (z p : Sphere d) :
    radialBump d ε z p = radialProfile ((1 - ⟪(z : EuclideanSpace ℝ (Fin (d + 1))),
      (p : EuclideanSpace ℝ (Fin (d + 1)))⟫) / ε) := (rfl)

theorem contMDiff_radialBump (d : ℕ) (ε : ℝ) (z : Sphere d) :
    ContMDiff (𝓡 d) 𝓘(ℝ) ∞ (radialBump d ε z) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  have hinner : ContMDiff (𝓡 d) 𝓘(ℝ) ∞
      (fun p : Sphere d ↦ ⟪(z : E), (p : E)⟫) :=
    ((innerSL ℝ (z : E)).contDiff.contMDiff.comp contMDiff_coe_sphere).of_le le_top
  have hscale : ContDiff ℝ ∞ (fun t : ℝ ↦ radialProfile ((1 - t) / ε)) :=
    contDiff_radialProfile.comp ((contDiff_const.sub contDiff_id).div_const ε)
  exact hscale.contMDiff.comp hinner

/-- Recursive family of 1D profiles `H_k^j` in the rescaled expansion of `(I - Δ)^k`. -/
def iteratedZonalProfile (d : ℕ) (φ : ℝ → ℝ) : ℕ → ℕ → (ℝ → ℝ)
  | 0 => fun j ↦ if j = 0 then φ else 0
  | k + 1 => fun j u ↦
      (if j ≤ k then zonalHelmholtzRescale0 d (iteratedZonalProfile d φ k j) u else 0) +
        (if 1 ≤ j then zonalHelmholtzRescale1 d (iteratedZonalProfile d φ k (j - 1)) u else 0)

theorem iteratedZonalProfile_zero (d : ℕ) (φ : ℝ → ℝ) (j : ℕ) :
    iteratedZonalProfile d φ 0 j = if j = 0 then φ else 0 := (rfl)

theorem iteratedZonalProfile_succ (d : ℕ) (φ : ℝ → ℝ) (k j : ℕ) (u : ℝ) :
    iteratedZonalProfile d φ (k + 1) j u =
      (if j ≤ k then zonalHelmholtzRescale0 d (iteratedZonalProfile d φ k j) u else 0) +
        (if 1 ≤ j then zonalHelmholtzRescale1 d (iteratedZonalProfile d φ k (j - 1)) u else 0) :=
  (rfl)

theorem contDiff_iteratedZonalProfile (d : ℕ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ∀ k j : ℕ, ContDiff ℝ ∞ (iteratedZonalProfile d φ k j)
  | 0, j => by
    rw [iteratedZonalProfile_zero]
    split_ifs
    · exact hφ
    · exact contDiff_const
  | k + 1, j => by
    have hfun : iteratedZonalProfile d φ (k + 1) j =
        (if j ≤ k then zonalHelmholtzRescale0 d (iteratedZonalProfile d φ k j) else 0) +
          (if 1 ≤ j then zonalHelmholtzRescale1 d (iteratedZonalProfile d φ k (j - 1)) else 0) := by
      ext u; rw [iteratedZonalProfile_succ]; split_ifs <;> simp
    rw [hfun]
    have hA : ContDiff ℝ ∞
        (if j ≤ k then zonalHelmholtzRescale0 d (iteratedZonalProfile d φ k j) else 0) := by
      split_ifs
      · exact contDiff_zonalHelmholtzRescale0 (contDiff_iteratedZonalProfile d hφ k j)
      · exact contDiff_const
    have hB : ContDiff ℝ ∞
        (if 1 ≤ j then zonalHelmholtzRescale1 d (iteratedZonalProfile d φ k (j - 1)) else 0) := by
      split_ifs
      · exact contDiff_zonalHelmholtzRescale1 (contDiff_iteratedZonalProfile d hφ k (j - 1))
      · exact contDiff_const
    exact hA.add hB

theorem iteratedZonalProfile_eq_zero_of_one_le (d : ℕ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφ0 : ∀ u ≥ (1 : ℝ), φ u = 0) :
    ∀ k j : ℕ, ∀ u ≥ (1 : ℝ), iteratedZonalProfile d φ k j u = 0
  | 0, j, u, hu => by
    rw [iteratedZonalProfile_zero]
    split_ifs
    · exact hφ0 u hu
    · rfl
  | k + 1, j, u, hu => by
    rw [iteratedZonalProfile_succ]
    have hA : (if j ≤ k then zonalHelmholtzRescale0 d (iteratedZonalProfile d φ k j) u else 0) =
        0 := by
      split_ifs
      · exact zonalHelmholtzRescale0_eq_zero_of_one_le (contDiff_iteratedZonalProfile d hφ k j)
          (iteratedZonalProfile_eq_zero_of_one_le d hφ hφ0 k j) hu
      · rfl
    have hB : (if 1 ≤ j then zonalHelmholtzRescale1 d
        (iteratedZonalProfile d φ k (j - 1)) u else 0) = 0 := by
      split_ifs
      · exact zonalHelmholtzRescale1_eq_zero_of_one_le
          (contDiff_iteratedZonalProfile d hφ k (j - 1))
          (iteratedZonalProfile_eq_zero_of_one_le d hφ hφ0 k (j - 1)) hu
      · rfl
    rw [hA, hB, add_zero]

theorem iterate_helmholtzOp_comp_inner_sub_div {d : ℕ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {ε : ℝ} (hε : ε ≠ 0) (z : Sphere d) (k : ℕ) (p : Sphere d) :
    (helmholtzOp d)^[k] (fun q : Sphere d ↦
        φ ((1 - ⟪(z : EuclideanSpace ℝ (Fin (d + 1))),
          (q : EuclideanSpace ℝ (Fin (d + 1)))⟫) / ε)) p =
      ∑ j ∈ Finset.range (k + 1),
        ε⁻¹ ^ j * iteratedZonalProfile d φ k j
          ((1 - ⟪(z : EuclideanSpace ℝ (Fin (d + 1))),
            (p : EuclideanSpace ℝ (Fin (d + 1)))⟫) / ε) := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  induction k generalizing p with
  | zero =>
    simp [iteratedZonalProfile_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hfun : (helmholtzOp d)^[k] (fun q : Sphere d ↦ φ ((1 - ⟪(z : E), (q : E)⟫) / ε)) =
        fun q : Sphere d ↦ ∑ j ∈ Finset.range (k + 1),
          ε⁻¹ ^ j * iteratedZonalProfile d φ k j ((1 - ⟪(z : E), (q : E)⟫) / ε) :=
      funext ih
    rw [hfun]
    have hinner : ContMDiff (𝓡 d) 𝓘(ℝ) 2 (fun q : Sphere d ↦ ⟪(z : E), (q : E)⟫) :=
      (innerSL ℝ (z : E)).contDiff.contMDiff.comp contMDiff_coe_sphere
    have hterm_md (j : ℕ) : ContMDiff (𝓡 d) 𝓘(ℝ) 2 (fun q : Sphere d ↦
        ε⁻¹ ^ j * iteratedZonalProfile d φ k j ((1 - ⟪(z : E), (q : E)⟫) / ε)) := by
      have h1 : ContDiff ℝ 2 (fun t : ℝ ↦
          ε⁻¹ ^ j * iteratedZonalProfile d φ k j ((1 - t) / ε)) :=
        contDiff_const.mul (((contDiff_iteratedZonalProfile d hφ k j).of_le (by simp)).comp
          ((contDiff_const.sub contDiff_id).div_const ε))
      exact h1.contMDiff.comp hinner
    rw [congrFun (helmholtzOp_finsetSum (Finset.range (k + 1)) _ fun j _ ↦ hterm_md j) p]
    have hstep (j : ℕ) :
        helmholtzOp d (fun q : Sphere d ↦
            ε⁻¹ ^ j * iteratedZonalProfile d φ k j ((1 - ⟪(z : E), (q : E)⟫) / ε)) p =
          ε⁻¹ ^ j * zonalHelmholtzRescale0 d (iteratedZonalProfile d φ k j)
              ((1 - ⟪(z : E), (p : E)⟫) / ε) +
            ε⁻¹ ^ (j + 1) * zonalHelmholtzRescale1 d (iteratedZonalProfile d φ k j)
              ((1 - ⟪(z : E), (p : E)⟫) / ε) := by
      have hcomp_md : ContMDiff (𝓡 d) 𝓘(ℝ) 2 (fun q : Sphere d ↦
          iteratedZonalProfile d φ k j ((1 - ⟪(z : E), (q : E)⟫) / ε)) :=
        (((contDiff_iteratedZonalProfile d hφ k j).of_le (by simp)).comp
          ((contDiff_const.sub contDiff_id).div_const ε)).contMDiff.comp hinner
      have hsm : (fun q : Sphere d ↦
          ε⁻¹ ^ j * iteratedZonalProfile d φ k j ((1 - ⟪(z : E), (q : E)⟫) / ε)) =
          (ε⁻¹ ^ j) • fun q : Sphere d ↦
            iteratedZonalProfile d φ k j ((1 - ⟪(z : E), (q : E)⟫) / ε) := rfl
      rw [hsm, congrFun (helmholtzOp_smul (ε⁻¹ ^ j) hcomp_md) p, Pi.smul_apply, smul_eq_mul]
      have hg2 : ContDiff ℝ 2 (fun s : ℝ ↦ iteratedZonalProfile d φ k j ((1 - s) / ε)) :=
        ((contDiff_iteratedZonalProfile d hφ k j).of_le (by simp)).comp
          ((contDiff_const.sub contDiff_id).div_const ε)
      rw [helmholtzOp_comp_inner hg2 z p,
        zonalHelmholtz1D_comp_sub_div hε ((contDiff_iteratedZonalProfile d hφ k j).of_le (by simp))]
      rw [pow_succ']
      ring
    simp_rw [hstep, Finset.sum_add_distrib]
    set u : ℝ := (1 - ⟪(z : E), (p : E)⟫) / ε
    have hrhs_split :
        ∑ j ∈ Finset.range (k + 2), ε⁻¹ ^ j * iteratedZonalProfile d φ (k + 1) j u =
          ∑ j ∈ Finset.range (k + 2), (if j ≤ k then
              ε⁻¹ ^ j * zonalHelmholtzRescale0 d (iteratedZonalProfile d φ k j) u else 0) +
            ∑ j ∈ Finset.range (k + 2), (if 1 ≤ j then
              ε⁻¹ ^ j * zonalHelmholtzRescale1 d (iteratedZonalProfile d φ k (j - 1)) u
              else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [iteratedZonalProfile_succ, mul_add]
      congr 1 <;> split_ifs <;> simp
    rw [hrhs_split]
    congr 1
    · conv_rhs => rw [Finset.sum_range_succ]
      have hlast : (if k + 1 ≤ k then
          ε⁻¹ ^ (k + 1) * zonalHelmholtzRescale0 d (iteratedZonalProfile d φ k (k + 1)) u
          else 0) = 0 := ite_eq_right_iff.mpr fun h ↦ by omega
      rw [hlast, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact (ite_eq_left_iff.mpr fun h ↦ (h hj').elim).symm
    · conv_rhs => rw [Finset.sum_range_succ']
      rw [ite_eq_right_iff.mpr fun h ↦ by omega, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.add_sub_cancel]
      exact (ite_eq_left_iff.mpr fun h ↦ by omega).symm

theorem iterate_helmholtzOp_radialBump_eq {d : ℕ} {ε : ℝ} (hε : ε ≠ 0) (z : Sphere d)
    (k : ℕ) (p : Sphere d) :
    (helmholtzOp d)^[k] (radialBump d ε z) p =
      ∑ j ∈ Finset.range (k + 1),
        ε⁻¹ ^ j * iteratedZonalProfile d radialProfile k j
          ((1 - ⟪(z : EuclideanSpace ℝ (Fin (d + 1))),
            (p : EuclideanSpace ℝ (Fin (d + 1)))⟫) / ε) := by
  rw [radialBump_def]
  exact iterate_helmholtzOp_comp_inner_sub_div contDiff_radialProfile hε z k p

/-! ### 4. Disjoint-cap witness constructor `exists_missed_sobolev_witness` -/

private lemma exists_separated_points_sphere {d : ℕ} (hd : 2 ≤ d) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ c_r > 0, c_r ≤ Real.pi / 4 ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ (ξ : Fin N → Sphere d),
        let r₀ : ℝ := c_r * (N : ℝ) ^ (-(1 / (d : ℝ)))
        0 < r₀ ∧ r₀ ≤ Real.pi / 4 ∧
        (∀ ξ₀ : Sphere d, ∀ {r : ℝ}, 0 ≤ r → r ≤ Real.pi →
          c₁ * r ^ d ≤ (sphereMeasure d).real
            (Metric.closedSphericalCap (ξ₀ : EuclideanSpace ℝ (Fin (d + 1))) (Real.cos r)) ∧
          (sphereMeasure d).real
            (Metric.closedSphericalCap (ξ₀ : EuclideanSpace ℝ (Fin (d + 1))) (Real.cos r)) ≤
            c₂ * r ^ d) ∧
        ∃ Z_miss : Finset (Sphere d),
          Z_miss.card = N ∧
          (∀ z₁ ∈ Z_miss, ∀ z₂ ∈ Z_miss, z₁ ≠ z₂ → 2 * r₀ < Metric.sphericalDist z₁ z₂) ∧
          (∀ z ∈ Z_miss, ∀ j : Fin N, r₀ < Metric.sphericalDist (ξ j) z) := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hcap⟩ :=
    MeasureTheory.uniformSphereMeasure_real_closedSphericalCap_bounds (d := d + 1) (by omega)
  have hcap' : ∀ (ξ₀ : Sphere d) {r : ℝ}, 0 ≤ r → r ≤ Real.pi →
      c₁ * r ^ d ≤ (sphereMeasure d).real
        (Metric.closedSphericalCap (ξ₀ : EuclideanSpace ℝ (Fin (d + 1))) (Real.cos r)) ∧
      (sphereMeasure d).real
        (Metric.closedSphericalCap (ξ₀ : EuclideanSpace ℝ (Fin (d + 1))) (Real.cos r)) ≤
        c₂ * r ^ d := fun ξ₀ {r} hr0 hrpi ↦ by
    have h := hcap ξ₀ ⟨hr0, hrpi⟩
    rwa [show (d + 1) - 1 = d by omega] at h
  let c_r : ℝ := min (Real.pi / 4) (min 1 (1 / (2 * c₂ * (3 * Real.pi) ^ d + 1)))
  have hc_r_pos : 0 < c_r := by positivity
  have hc_r_pi : c_r ≤ Real.pi / 4 := min_le_left _ _
  have hc_r_one : c_r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hc_r_bd : c_r ≤ 1 / (2 * c₂ * (3 * Real.pi) ^ d + 1) :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c₁, hc₁, c₂, hc₂, c_r, hc_r_pos, hc_r_pi, fun {N} hN ξ ↦ ?_⟩
  dsimp only
  let r₀ : ℝ := c_r * (N : ℝ) ^ (-(1 / (d : ℝ)))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN_ge : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hNrpow_le : (N : ℝ) ^ (-(1 / (d : ℝ))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN_ge (neg_nonpos.mpr (by positivity))
  have hr₀_pos : 0 < r₀ := mul_pos hc_r_pos (Real.rpow_pos_of_pos hN_pos _)
  have hr₀_le : r₀ ≤ Real.pi / 4 :=
    (mul_le_of_le_one_right hc_r_pos.le hNrpow_le).trans hc_r_pi
  refine ⟨hr₀_pos, hr₀_le, hcap', ?_⟩
  let ρ₁ : ℝ := 3 * r₀
  have hρ₁_pos : 0 < ρ₁ := by positivity
  obtain ⟨Z, _, hZ_sep, hZ_cov⟩ := maximal_separated_cover (d := d) Set.univ hρ₁_pos
  have hZ_geo_sep : ∀ z₁ ∈ Z, ∀ z₂ ∈ Z, z₁ ≠ z₂ → 2 * r₀ < Metric.sphericalDist z₁ z₂ := by
    intro z₁ hz₁ z₂ hz₂ hne
    have hdist : ρ₁ ≤ dist z₁ z₂ := hZ_sep z₁ hz₁ z₂ hz₂ hne
    have hnorm : dist z₁ z₂ ≤ Metric.sphericalDist z₁ z₂ := by
      rw [Subtype.dist_eq, dist_eq_norm, Metric.sphericalDist_def, ← TauCeti.sphereDist_def]
      exact TauCeti.norm_sub_le_sphereDist z₁ z₂
    linarith [hdist, hnorm]
  let R₀ : ℝ := min Real.pi (3 * Real.pi * r₀)
  have hR₀_nn : 0 ≤ R₀ := le_min Real.pi_pos.le (by positivity)
  have hR₀_pi : R₀ ≤ Real.pi := min_le_left _ _
  have huniv_cov : (Set.univ : Set (Sphere d)) ⊆ ⋃ z ∈ Z,
      Metric.closedSphericalCap (z : EuclideanSpace ℝ (Fin (d + 1))) (Real.cos R₀) := by
    intro x _
    obtain ⟨z, hzZ, hxz⟩ := hZ_cov x (Set.mem_univ x)
    have hgeo : Metric.sphericalDist x z ≤ (Real.pi / 2) * dist x z := by
      rw [Subtype.dist_eq, dist_eq_norm, Metric.sphericalDist_def, ← TauCeti.sphereDist_def]
      have h := TauCeti.two_div_pi_mul_sphereDist_le_norm_sub x z
      have hmul := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ Real.pi / 2)
      refine le_trans (le_of_eq ?_) hmul
      field_simp [Real.pi_pos.ne']
    have hxz_dist : Metric.sphericalDist x z ≤ R₀ := by
      refine le_min (Metric.sphericalDist_le_pi x z) ?_
      calc Metric.sphericalDist x z ≤ (Real.pi / 2) * (2 * ρ₁) :=
            hgeo.trans (mul_le_mul_of_nonneg_left hxz (by positivity))
        _ = 3 * Real.pi * r₀ := by dsimp only [ρ₁]; ring
    refine Set.mem_iUnion₂.mpr ⟨z, hzZ, ?_⟩
    rw [Metric.mem_closedSphericalCap, ← Metric.cos_sphericalDist x z]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨Metric.sphericalDist_nonneg x z, Metric.sphericalDist_le_pi x z⟩ ⟨hR₀_nn, hR₀_pi⟩ hxz_dist
  have hZ_card_low : 1 ≤ (Z.card : ℝ) * (c₂ * (3 * Real.pi) ^ d * r₀ ^ d) := by
    have h1 : (1 : ℝ) = (sphereMeasure d).real Set.univ := by simp [probReal_univ]
    have h2 : (sphereMeasure d).real Set.univ ≤
        ∑ z ∈ Z, (sphereMeasure d).real
          (Metric.closedSphericalCap (z : EuclideanSpace ℝ (Fin (d + 1))) (Real.cos R₀)) :=
      (measureReal_mono huniv_cov (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le Z _)
    have h3 : ∑ z ∈ Z, (sphereMeasure d).real
          (Metric.closedSphericalCap (z : EuclideanSpace ℝ (Fin (d + 1))) (Real.cos R₀)) ≤
        ∑ _z ∈ Z, c₂ * (3 * Real.pi) ^ d * r₀ ^ d := by
      refine Finset.sum_le_sum fun z _ ↦ ?_
      have hzb := (hcap' z hR₀_nn hR₀_pi).2
      have hpow : R₀ ^ d ≤ (3 * Real.pi * r₀) ^ d :=
        pow_le_pow_left₀ hR₀_nn (min_le_right _ _) d
      calc (sphereMeasure d).real
            (Metric.closedSphericalCap (z : EuclideanSpace ℝ (Fin (d + 1))) (Real.cos R₀))
          ≤ c₂ * R₀ ^ d := hzb
        _ ≤ c₂ * (3 * Real.pi * r₀) ^ d := mul_le_mul_of_nonneg_left hpow hc₂.le
        _ = c₂ * (3 * Real.pi) ^ d * r₀ ^ d := by rw [mul_pow]; ring
    rw [Finset.sum_const, nsmul_eq_mul] at h3
    linarith
  have hr₀_pow : r₀ ^ d = c_r ^ d * (N : ℝ)⁻¹ := by
    dsimp only [r₀]
    rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (-(1 / (d : ℝ)))) d,
      ← Real.rpow_mul hN_pos.le, show -(1 / (d : ℝ)) * (d : ℝ) = -1 by field_simp [hd_pos.ne'],
      Real.rpow_neg_one]
  have hc_r_pow_le : 2 * c₂ * (3 * Real.pi) ^ d * c_r ^ d ≤ 1 := by
    have hpow : c_r ^ d ≤ c_r := pow_le_of_le_one hc_r_pos.le hc_r_one (by omega)
    calc 2 * c₂ * (3 * Real.pi) ^ d * c_r ^ d
        ≤ 2 * c₂ * (3 * Real.pi) ^ d * c_r :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ ≤ 2 * c₂ * (3 * Real.pi) ^ d * (1 / (2 * c₂ * (3 * Real.pi) ^ d + 1)) :=
          mul_le_mul_of_nonneg_left hc_r_bd (by positivity)
      _ ≤ 1 := by
          rw [mul_one_div, div_le_one (by positivity)]
          linarith
  have h2N_le_Z : 2 * N ≤ Z.card := by
    have hbdR : (1 : ℝ) ≤ (Z.card : ℝ) * ((1 / 2 : ℝ) * (N : ℝ)⁻¹) := by
      refine hZ_card_low.trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      rw [hr₀_pow]
      calc c₂ * (3 * Real.pi) ^ d * (c_r ^ d * (N : ℝ)⁻¹)
          = (2 * c₂ * (3 * Real.pi) ^ d * c_r ^ d) * ((1 / 2 : ℝ) * (N : ℝ)⁻¹) := by ring
        _ ≤ 1 * ((1 / 2 : ℝ) * (N : ℝ)⁻¹) :=
            mul_le_mul_of_nonneg_right hc_r_pow_le (by positivity)
        _ = (1 / 2 : ℝ) * (N : ℝ)⁻¹ := one_mul _
    have hmul : 2 * (N : ℝ) ≤ (Z.card : ℝ) := by
      have := mul_le_mul_of_nonneg_left hbdR (by positivity : 0 ≤ 2 * (N : ℝ))
      have hsimp : 2 * (N : ℝ) * ((Z.card : ℝ) * ((1 / 2 : ℝ) * (N : ℝ)⁻¹)) = (Z.card : ℝ) := by
        field_simp [hN_pos.ne']
      linarith
    exact_mod_cast hmul
  classical
  let Z_hit : Finset (Sphere d) :=
    Z.filter fun z ↦ ∃ j : Fin N, Metric.sphericalDist (ξ j) z ≤ r₀
  have hZ_hit_sub : Z_hit ⊆
      Finset.univ.biUnion fun j : Fin N ↦ Z.filter fun z ↦ Metric.sphericalDist (ξ j) z ≤ r₀ := by
    intro z hz
    rcases Finset.mem_filter.mp hz with ⟨hzZ, j, hj⟩
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨hzZ, hj⟩⟩
  have hZ_hit_card : Z_hit.card ≤ N := by
    refine (Finset.card_le_card hZ_hit_sub).trans (Finset.card_biUnion_le.trans ?_)
    have hpt (j : Fin N) : (Z.filter fun z ↦ Metric.sphericalDist (ξ j) z ≤ r₀).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun z₁ hz₁ z₂ hz₂ ↦ ?_
      rcases Finset.mem_filter.mp hz₁ with ⟨hz₁Z, h1⟩
      rcases Finset.mem_filter.mp hz₂ with ⟨hz₂Z, h2⟩
      by_contra hne
      have hsep := hZ_geo_sep z₁ hz₁Z z₂ hz₂Z hne
      have htri := Metric.sphericalDist_triangle z₁ (ξ j) z₂
      rw [Metric.sphericalDist_comm z₁ (ξ j)] at htri
      linarith
    calc ∑ j : Fin N, (Z.filter fun z ↦ Metric.sphericalDist (ξ j) z ≤ r₀).card
        ≤ ∑ _j : Fin N, 1 := Finset.sum_le_sum fun j _ ↦ hpt j
      _ = N := by simp
  have hZ_avail_card : N ≤ (Z \ Z_hit).card := by
    rw [Finset.card_sdiff]
    have hinter : (Z_hit ∩ Z).card ≤ Z_hit.card := Finset.card_le_card Finset.inter_subset_left
    omega
  obtain ⟨Z_miss, hZ_miss_sub, hZ_miss_card⟩ := Finset.exists_subset_card_eq hZ_avail_card
  refine ⟨Z_miss, hZ_miss_card, fun z₁ hz₁ z₂ hz₂ hne ↦ ?_, fun z hz j ↦ ?_⟩
  · have h1 := (Finset.mem_sdiff.mp (hZ_miss_sub hz₁)).1
    have h2 := (Finset.mem_sdiff.mp (hZ_miss_sub hz₂)).1
    exact hZ_geo_sep z₁ h1 z₂ h2 hne
  · have hz_avail := Finset.mem_sdiff.mp (hZ_miss_sub hz)
    by_contra hle; push Not at hle
    exact hz_avail.2 (Finset.mem_filter.mpr ⟨hz_avail.1, j, hle⟩)

private lemma one_le_one_sub_inner_div_of_le_sphericalDist {d : ℕ} {r ε : ℝ} (hε : 0 < ε)
    (hε_eq : ε = 1 - Real.cos r) (hr0 : 0 ≤ r) (hrpi : r ≤ Real.pi)
    {z p : Sphere d} (hpz : r ≤ Metric.sphericalDist p z) :
    1 ≤ (1 - ⟪(z : EuclideanSpace ℝ (Fin (d + 1))),
      (p : EuclideanSpace ℝ (Fin (d + 1)))⟫) / ε := by
  have hcos : ⟪(z : EuclideanSpace ℝ (Fin (d + 1))),
      (p : EuclideanSpace ℝ (Fin (d + 1)))⟫ ≤ Real.cos r := by
    rw [real_inner_comm, ← Metric.cos_sphericalDist p z]
    exact Real.strictAntiOn_cos.antitoneOn ⟨hr0, hrpi⟩
      ⟨Metric.sphericalDist_nonneg p z, Metric.sphericalDist_le_pi p z⟩ hpz
  rw [one_le_div hε, hε_eq]
  linarith

private lemma iterate_helmholtzOp_radialBump_eq_zero_of_le {d : ℕ} {r₀ ε : ℝ} (hε : 0 < ε)
    (hε_eq : ε = 1 - Real.cos r₀) (hr₀0 : 0 ≤ r₀) (hr₀pi : r₀ ≤ Real.pi)
    (z p : Sphere d) (hpz : r₀ ≤ Metric.sphericalDist p z) (m : ℕ) :
    (helmholtzOp d)^[m] (radialBump d ε z) p = 0 := by
  rw [iterate_helmholtzOp_radialBump_eq hε.ne' z m p]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hu := one_le_one_sub_inner_div_of_le_sphericalDist hε hε_eq hr₀0 hr₀pi hpz
  rw [iteratedZonalProfile_eq_zero_of_one_le d contDiff_radialProfile
    (fun _ hu' ↦ radialProfile_eq_zero_of_one_le hu') m j _ hu, mul_zero]

private lemma exists_bound_iterate_helmholtzOp_radialBump (d m : ℕ) :
    ∃ C > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∀ z p : Sphere d,
      |(helmholtzOp d)^[m] (radialBump d ε z) p| ≤ C * ε⁻¹ ^ m := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  have hterm_bd (j : ℕ) : ∃ B ≥ (0 : ℝ), ∀ u ≥ (0 : ℝ),
      |iteratedZonalProfile d radialProfile m j u| ≤ B := by
    obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((contDiff_iteratedZonalProfile d contDiff_radialProfile m j).continuous.continuousOn
        (s := Set.Icc (0 : ℝ) 1))
    refine ⟨max B₀ 0, le_max_right _ _, fun u hu ↦ ?_⟩
    rcases le_or_gt u 1 with hu1 | hu1
    · exact (hB₀ u ⟨hu, hu1⟩).trans (le_max_left _ _)
    · rw [iteratedZonalProfile_eq_zero_of_one_le d contDiff_radialProfile
        (fun _ hw ↦ radialProfile_eq_zero_of_one_le hw) m j u hu1.le, abs_zero]
      exact le_max_right _ _
  choose B hB_nn hB_bd using hterm_bd
  refine ⟨∑ j ∈ Finset.range (m + 1), B j + 1, by
    have : 0 ≤ ∑ j ∈ Finset.range (m + 1), B j := Finset.sum_nonneg fun j _ ↦ hB_nn j
    linarith, fun {ε} hε hε1 z p ↦ ?_⟩
  rw [iterate_helmholtzOp_radialBump_eq hε.ne' z m p]
  have hεinv_ge : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε1
  have hinner_le : ⟪(z : E), (p : E)⟫ ≤ 1 := by
    have h := abs_real_inner_le_norm (z : E) (p : E)
    rw [norm_eq_of_mem_sphere z, norm_eq_of_mem_sphere p, mul_one] at h
    exact (abs_le.mp h).2
  have hu_nn : 0 ≤ (1 - ⟪(z : E), (p : E)⟫) / ε := div_nonneg (sub_nonneg.mpr hinner_le) hε.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j ∈ Finset.range (m + 1),
        |ε⁻¹ ^ j * iteratedZonalProfile d radialProfile m j ((1 - ⟪(z : E), (p : E)⟫) / ε)|
      ≤ ∑ j ∈ Finset.range (m + 1), ε⁻¹ ^ m * B j := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [abs_mul, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hε.le) j)]
        have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact mul_le_mul (pow_le_pow_right₀ hεinv_ge hj_le)
          (hB_bd j _ hu_nn) (abs_nonneg _) (pow_nonneg (inv_nonneg.mpr hε.le) m)
    _ = (∑ j ∈ Finset.range (m + 1), B j) * ε⁻¹ ^ m := by rw [← Finset.mul_sum]; ring
    _ ≤ (∑ j ∈ Finset.range (m + 1), B j + 1) * ε⁻¹ ^ m := by
        gcongr; linarith

private lemma integral_le_norm_sphereLp {d : ℕ} (f : Lp ℝ 2 (sphereMeasure d)) :
    ∫ u : Sphere d, f u ∂sphereMeasure d ≤ ‖f‖ := by
  have hin : ∫ u : Sphere d, f u ∂sphereMeasure d =
      ⟪ContinuousMap.toLp 2 (sphereMeasure d) ℝ (1 : C(Sphere d, ℝ)), f⟫ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(1 : C(Sphere d, ℝ)).coeFn_toAEEqFun (sphereMeasure d)] with u hu
    simp [hu]
  have h1_norm : ‖ContinuousMap.toLp 2 (sphereMeasure d) ℝ (1 : C(Sphere d, ℝ))‖ = 1 := by
    have hsq : ‖ContinuousMap.toLp 2 (sphereMeasure d) ℝ (1 : C(Sphere d, ℝ))‖ ^ 2 = 1 := by
      rw [← sphereL2NormSq_cont_eq_norm_sq_toLp, sphereL2NormSq_def]
      simp [probReal_univ]
    have hnn := norm_nonneg (ContinuousMap.toLp 2 (sphereMeasure d) ℝ (1 : C(Sphere d, ℝ)))
    rw [← Real.sqrt_sq hnn, hsq, Real.sqrt_one]
  rw [hin]
  exact (real_inner_le_norm _ _).trans_eq (by rw [h1_norm, one_mul])

/-- Witness constructor for lower bounds on sampling numbers and optimal quadrature errors in
`H^σ(𝕊^d)` (`d ≥ 2`, `σ > d/2`): for any `N ≥ 1` and points `ξ : Fin N → 𝕊^d`, there exists
`G ∈ H^σ(𝕊^d)` with `‖G‖_{H^σ} ≤ 1`, `G(ξ j) = 0` for all `j`, and
`∫ G dσ, ‖G‖₂ ≥ c * N^{-σ/d}` for a constant `c > 0` depending only on `d` and `σ`. -/
theorem exists_missed_sobolev_witness {d : ℕ} (hd : 2 ≤ d) {σ : ℝ} (hσ : (d : ℝ) / 2 < σ) :
    ∃ c > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ (ξ : Fin N → Sphere d),
      ∃ G : Lp ℝ 2 (sphereMeasure d),
        HasSobolev d σ G ∧
        sobolevNorm d σ G ≤ 1 ∧
        (∀ j : Fin N, sobolevToCont d σ G (ξ j) = 0) ∧
        c * (N : ℝ) ^ (-σ / (d : ℝ)) ≤ ∫ u : Sphere d, G u ∂sphereMeasure d ∧
        c * (N : ℝ) ^ (-σ / (d : ℝ)) ≤ ‖G‖ := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hσ_pos : 0 < σ := by linarith
  let m : ℕ := Nat.floor (σ / 2) + 1
  have hm_gt : σ < 2 * (m : ℝ) := by
    have hlt := Nat.lt_floor_add_one (σ / 2)
    dsimp only [m]; push_cast; linarith
  have hm_pos : (0 : ℝ) < m := by positivity
  let θ : ℝ := σ / (2 * (m : ℝ))
  have hθ_pos : 0 < θ := div_pos hσ_pos (by positivity)
  obtain ⟨c₁, hc₁, c₂, hc₂, c_r, hc_r_pos, _, hsep⟩ := exists_separated_points_sphere hd
  obtain ⟨C_m, hCm_pos, hCm⟩ := exists_bound_iterate_helmholtzOp_radialBump d m
  let c_int : ℝ := c₁ * (c_r / Real.pi) ^ d
  have hc_int_pos : 0 < c_int := by positivity
  let K_eps : ℝ := Real.pi ^ 2 / (2 * c_r ^ 2)
  have hKeps_pos : 0 < K_eps := by positivity
  let C_sob : ℝ := max 1 ((C_m * K_eps ^ m) ^ θ)
  have hCsob_pos : 0 < C_sob := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨c_int / C_sob, div_pos hc_int_pos hCsob_pos, fun {N} hN ξ ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  obtain ⟨hr₀_pos, hr₀_le, hcap, Z_miss, hZ_card, hZ_sep, hZ_miss⟩ := hsep hN ξ
  let r₀ : ℝ := c_r * (N : ℝ) ^ (-(1 / (d : ℝ)))
  change 0 < r₀ at hr₀_pos
  change r₀ ≤ Real.pi / 4 at hr₀_le
  have hr₀_pi : r₀ ≤ Real.pi := hr₀_le.trans (by linarith [Real.pi_pos])
  let ε : ℝ := 1 - Real.cos r₀
  have hε_sin : ε = 2 * Real.sin (r₀ / 2) ^ 2 := by
    dsimp only [ε]
    conv_lhs => rw [show r₀ = 2 * (r₀ / 2) by ring, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (r₀ / 2)]
  have hsin_low : (2 / Real.pi) * (r₀ / 2) ≤ Real.sin (r₀ / 2) := by
    have h := Real.mul_le_sin (x := r₀ / 2) (by linarith) (by linarith)
    linarith
  have hε_low : (2 / Real.pi ^ 2) * r₀ ^ 2 ≤ ε := by
    rw [hε_sin]
    have hsq : ((2 / Real.pi) * (r₀ / 2)) ^ 2 ≤ Real.sin (r₀ / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsin_low 2
    calc (2 / Real.pi ^ 2) * r₀ ^ 2
        = 2 * ((2 / Real.pi) * (r₀ / 2)) ^ 2 := by ring
      _ ≤ 2 * Real.sin (r₀ / 2) ^ 2 := mul_le_mul_of_nonneg_left hsq zero_le_two
  have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity) hε_low
  have hε_le : ε ≤ 1 := by
    dsimp only [ε]
    have hcos_nn : 0 ≤ Real.cos r₀ := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
    linarith
  let F : Sphere d → ℝ := fun p ↦ ∑ z ∈ Z_miss, radialBump d ε z p
  have hF_md : ContMDiff (𝓡 d) 𝓘(ℝ) ∞ F :=
    ContMDiff.sum fun z _ ↦ contMDiff_radialBump d ε z
  let FC : C(Sphere d, ℝ) := ⟨F, hF_md.continuous⟩
  let FLp : Lp ℝ 2 (sphereMeasure d) := ContinuousMap.toLp 2 (sphereMeasure d) ℝ FC
  have hF_vanish (j : Fin N) : FC (ξ j) = 0 := by
    change ∑ z ∈ Z_miss, radialBump d ε z (ξ j) = 0
    refine Finset.sum_eq_zero fun z hz ↦ ?_
    have hu := one_le_one_sub_inner_div_of_le_sphericalDist hε_pos rfl hr₀_pos.le hr₀_pi
      (hZ_miss z hz j).le
    rw [radialBump_apply, radialProfile_eq_zero_of_one_le hu]
  have hdisj_pt (g : Sphere d → Sphere d → ℝ)
      (hg0 : ∀ z ∈ Z_miss, ∀ p : Sphere d, r₀ ≤ Metric.sphericalDist p z → g z p = 0)
      (p : Sphere d) :
      (∀ z ∈ Z_miss, g z p = 0) ∨ ∃ z₀ ∈ Z_miss, ∑ z ∈ Z_miss, g z p = g z₀ p := by
    by_cases hex : ∃ z₀ ∈ Z_miss, Metric.sphericalDist p z₀ < r₀
    · rcases hex with ⟨z₀, hz₀, hpz₀⟩
      refine Or.inr ⟨z₀, hz₀, Finset.sum_eq_single z₀ (fun z hz hne ↦ ?_) (fun h ↦ (h hz₀).elim)⟩
      refine hg0 z hz p ?_
      have hsep_z := hZ_sep z₀ hz₀ z hz hne.symm
      have htri := Metric.sphericalDist_triangle z₀ p z
      rw [Metric.sphericalDist_comm z₀ p] at htri
      linarith
    · push Not at hex
      exact Or.inl fun z hz ↦ hg0 z hz p (hex z hz)
  have hF_nonneg (p : Sphere d) : 0 ≤ FC p :=
    Finset.sum_nonneg fun z _ ↦ Real.smoothTransition.nonneg _
  have hF_le_one (p : Sphere d) : FC p ≤ 1 := by
    have hfg0 (z : Sphere d) (_ : z ∈ Z_miss) (q : Sphere d) (hqz : r₀ ≤ Metric.sphericalDist q z) :
        radialBump d ε z q = 0 := by
      have hu := one_le_one_sub_inner_div_of_le_sphericalDist hε_pos rfl hr₀_pos.le hr₀_pi hqz
      rw [radialBump_apply, radialProfile_eq_zero_of_one_le hu]
    rcases hdisj_pt (fun z q ↦ radialBump d ε z q) hfg0 p with h0 | ⟨z₀, _, hsum⟩
    · change ∑ z ∈ Z_miss, radialBump d ε z p ≤ 1
      rw [Finset.sum_eq_zero h0]; norm_num
    · change ∑ z ∈ Z_miss, radialBump d ε z p ≤ 1
      rw [hsum]; exact Real.smoothTransition.le_one _
  have hFLp_norm : ‖FLp‖ ≤ 1 := by
    have hsq : ‖FLp‖ ^ 2 ≤ 1 ^ 2 := by
      rw [← sphereL2NormSq_cont_eq_norm_sq_toLp d FC, sphereL2NormSq_def]
      have hint_sq : Integrable (fun p : Sphere d ↦ (FC p) ^ 2) (sphereMeasure d) :=
        (FC.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      refine (integral_mono hint_sq (integrable_const (1 : ℝ)) fun p ↦ ?_).trans ?_
      · have h0 := hF_nonneg p
        have h1 := hF_le_one p
        nlinarith
      · simp [probReal_univ]
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq (Real.sqrt_sq zero_le_one)
  have hF_int_lo : c_int ≤ ∫ p : Sphere d, FC p ∂sphereMeasure d := by
    let r₁ : ℝ := r₀ / Real.pi
    have hr₁_pos : 0 < r₁ := div_pos hr₀_pos Real.pi_pos
    have hr₁_pi : r₁ ≤ Real.pi :=
      (div_le_self hr₀_pos.le (by linarith [Real.two_le_pi])).trans hr₀_pi
    have hcos_r₁ : 1 - Real.cos r₁ ≤ ε / 2 := by
      have h1 : 1 - Real.cos r₁ = 2 * Real.sin (r₁ / 2) ^ 2 := by
        conv_lhs => rw [show r₁ = 2 * (r₁ / 2) by ring, Real.cos_two_mul]
        linarith [Real.sin_sq_add_cos_sq (r₁ / 2)]
      have hsin_le : Real.sin (r₁ / 2) ≤ r₁ / 2 := Real.sin_le (by positivity)
      have hsin_nn : 0 ≤ Real.sin (r₁ / 2) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
      have hsq : Real.sin (r₁ / 2) ^ 2 ≤ (r₁ / 2) ^ 2 := pow_le_pow_left₀ hsin_nn hsin_le 2
      have h2 : 1 - Real.cos r₁ ≤ r₀ ^ 2 / (2 * Real.pi ^ 2) := by
        rw [h1]
        refine (mul_le_mul_of_nonneg_left hsq zero_le_two).trans_eq ?_
        dsimp only [r₁]; ring
      have hpos : 0 ≤ r₀ ^ 2 / Real.pi ^ 2 := by positivity
      have h3 : r₀ ^ 2 / (2 * Real.pi ^ 2) ≤ ((2 / Real.pi ^ 2) * r₀ ^ 2) / 2 := by
        calc r₀ ^ 2 / (2 * Real.pi ^ 2)
            = (1 / 2 : ℝ) * (r₀ ^ 2 / Real.pi ^ 2) := by ring
          _ ≤ 1 * (r₀ ^ 2 / Real.pi ^ 2) := mul_le_mul_of_nonneg_right (by norm_num) hpos
          _ = ((2 / Real.pi ^ 2) * r₀ ^ 2) / 2 := by ring
      linarith [h2, h3, hε_low]
    have hterm_int (z : Sphere d) :
        c₁ * (r₀ / Real.pi) ^ d ≤ ∫ p : Sphere d, radialBump d ε z p ∂sphereMeasure d := by
      let S_z : Set (Sphere d) := Metric.closedSphericalCap (z : E) (Real.cos r₁)
      have hS_meas : MeasurableSet S_z := (Metric.isClosed_closedSphericalCap _ _).measurableSet
      have hint_z : Integrable (fun p : Sphere d ↦ radialBump d ε z p) (sphereMeasure d) :=
        (contMDiff_radialBump d ε z).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hcap_le : c₁ * r₁ ^ d ≤ (sphereMeasure d).real S_z := (hcap z hr₁_pos.le hr₁_pi).1
      have hsub_int : (sphereMeasure d).real S_z ≤
          ∫ p in S_z, radialBump d ε z p ∂sphereMeasure d := by
        have hmeas_eq : (sphereMeasure d).real S_z =
            ∫ _p in S_z, (1 : ℝ) ∂sphereMeasure d := by simp
        rw [hmeas_eq]
        refine setIntegral_mono_on integrableOn_const hint_z.integrableOn hS_meas fun p hp ↦ ?_
        rw [Metric.mem_closedSphericalCap, real_inner_comm] at hp
        have hu : (1 - ⟪(z : E), (p : E)⟫) / ε ≤ 1 / 2 := by
          rw [div_le_iff₀ hε_pos]
          linarith [hp, hcos_r₁]
        rw [radialBump_apply, radialProfile_eq_one_of_le_half hu]
      exact hcap_le.trans (hsub_int.trans (setIntegral_le_integral hint_z
        (Filter.Eventually.of_forall fun _ ↦ Real.smoothTransition.nonneg _)))
    have hint_sum : ∫ p : Sphere d, FC p ∂sphereMeasure d =
        ∑ z ∈ Z_miss, ∫ p : Sphere d, radialBump d ε z p ∂sphereMeasure d :=
      integral_finsetSum Z_miss fun z _ ↦
        (contMDiff_radialBump d ε z).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hr₀_div_pow : (r₀ / Real.pi) ^ d = (c_r / Real.pi) ^ d * (N : ℝ)⁻¹ := by
      dsimp only [r₀]
      rw [mul_div_right_comm, mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (-(1 / (d : ℝ)))) d,
        ← Real.rpow_mul hN_pos.le, show -(1 / (d : ℝ)) * (d : ℝ) = -1 by field_simp [hd_pos.ne'],
        Real.rpow_neg_one]
    rw [hint_sum]
    calc c_int = (N : ℝ) * (c₁ * (r₀ / Real.pi) ^ d) := by
          rw [hr₀_div_pow]
          dsimp only [c_int]
          field_simp [hN_pos.ne']
      _ = ∑ _z ∈ Z_miss, c₁ * (r₀ / Real.pi) ^ d := by
          rw [Finset.sum_const, hZ_card, nsmul_eq_mul]
      _ ≤ ∑ z ∈ Z_miss, ∫ p : Sphere d, radialBump d ε z p ∂sphereMeasure d :=
          Finset.sum_le_sum fun z _ ↦ hterm_int z
  have hFLp_sob_2m : HasSobolev d (2 * (m : ℝ)) FLp :=
    hasSobolev_two_mul_of_contMDiff hd1 m hF_md
  have hFLp_sob : HasSobolev d σ FLp := hasSobolev_of_le hd1 hm_gt.le hFLp_sob_2m
  have hiter_sum : ∀ k : ℕ,
      (helmholtzOp d)^[k] F = fun p ↦ ∑ z ∈ Z_miss, (helmholtzOp d)^[k] (radialBump d ε z) p := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      have hterm_md (z : Sphere d) :
          ContMDiff (𝓡 d) 𝓘(ℝ) 2 ((helmholtzOp d)^[k] (radialBump d ε z)) :=
        (contMDiff_iterate_helmholtzOp k (contMDiff_radialBump d ε z)).of_le (by simp)
      rw [helmholtzOp_finsetSum Z_miss _ fun z _ ↦ hterm_md z]
      ext p
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [Function.iterate_succ_apply']
  let hmC : C(Sphere d, ℝ) := ⟨(helmholtzOp d)^[m] F,
    (contMDiff_iterate_helmholtzOp m hF_md).continuous⟩
  have hhm_pt (p : Sphere d) : |hmC p| ≤ C_m * ε⁻¹ ^ m := by
    dsimp only [hmC]
    change |(helmholtzOp d)^[m] F p| ≤ C_m * ε⁻¹ ^ m
    rw [hiter_sum m]
    dsimp only
    rcases hdisj_pt (fun z q ↦ (helmholtzOp d)^[m] (radialBump d ε z) q)
        (fun z _ q hqz ↦ iterate_helmholtzOp_radialBump_eq_zero_of_le hε_pos rfl
          hr₀_pos.le hr₀_pi z q hqz m) p with h0 | ⟨z₀, _, hsum⟩
    · rw [Finset.sum_eq_zero h0, abs_zero]
      exact mul_nonneg hCm_pos.le (pow_nonneg (inv_nonneg.mpr hε_pos.le) m)
    · rw [hsum]
      exact hCm hε_pos hε_le z₀ p
  have hhm_L2 : ‖ContinuousMap.toLp 2 (sphereMeasure d) ℝ hmC‖ ≤ C_m * ε⁻¹ ^ m := by
    have hsq : ‖ContinuousMap.toLp 2 (sphereMeasure d) ℝ hmC‖ ^ 2 ≤ (C_m * ε⁻¹ ^ m) ^ 2 := by
      rw [← sphereL2NormSq_cont_eq_norm_sq_toLp d hmC, sphereL2NormSq_def]
      have hint_hm : Integrable (fun p : Sphere d ↦ (hmC p) ^ 2) (sphereMeasure d) :=
        (hmC.continuous.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      refine (integral_mono hint_hm (integrable_const ((C_m * ε⁻¹ ^ m) ^ 2)) fun p ↦ ?_).trans ?_
      · rw [← sq_abs (hmC p)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hhm_pt p) 2
      · simp [probReal_univ]
    exact (Real.le_sqrt_of_sq_le hsq).trans_eq
      (Real.sqrt_sq (mul_nonneg hCm_pos.le (pow_nonneg (inv_nonneg.mpr hε_pos.le) m)))
  have hεinv_le : ε⁻¹ ≤ K_eps * (N : ℝ) ^ (2 / (d : ℝ)) := by
    have hr₀_sq : r₀ ^ 2 = c_r ^ 2 * (N : ℝ) ^ (-(2 / (d : ℝ))) := by
      dsimp only [r₀]
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (-(1 / (d : ℝ)))) 2,
        ← Real.rpow_mul hN_pos.le]
      congr 2
      ring
    have hdiv : ε⁻¹ ≤ ((2 / Real.pi ^ 2) * r₀ ^ 2)⁻¹ := inv_anti₀ (by positivity) hε_low
    refine hdiv.trans_eq ?_
    rw [hr₀_sq, mul_inv, mul_inv, Real.rpow_neg hN_pos.le, inv_inv]
    dsimp only [K_eps]
    field_simp [Real.pi_pos.ne', hc_r_pos.ne']
  have h2m_norm_le :
      sobolevNorm d (2 * (m : ℝ)) FLp ≤
        (C_m * K_eps ^ m) * (N : ℝ) ^ (2 * (m : ℝ) / (d : ℝ)) := by
    rw [sobolevNorm_def, sobolevNormSq_two_mul_of_contMDiff hd1 m (f := FC) (g := hmC) hF_md rfl,
      Real.sqrt_sq (norm_nonneg _)]
    refine hhm_L2.trans ?_
    have hpow : ε⁻¹ ^ m ≤ K_eps ^ m * (N : ℝ) ^ (2 * (m : ℝ) / (d : ℝ)) := by
      calc ε⁻¹ ^ m ≤ (K_eps * (N : ℝ) ^ (2 / (d : ℝ))) ^ m :=
            pow_le_pow_left₀ (inv_nonneg.mpr hε_pos.le) hεinv_le m
        _ = K_eps ^ m * ((N : ℝ) ^ (2 / (d : ℝ))) ^ m := mul_pow _ _ _
        _ = K_eps ^ m * (N : ℝ) ^ (2 * (m : ℝ) / (d : ℝ)) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ (2 / (d : ℝ))) m, ← Real.rpow_mul hN_pos.le]
            congr 2; ring
    calc C_m * ε⁻¹ ^ m ≤ C_m * (K_eps ^ m * (N : ℝ) ^ (2 * (m : ℝ) / (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow hCm_pos.le
      _ = (C_m * K_eps ^ m) * (N : ℝ) ^ (2 * (m : ℝ) / (d : ℝ)) := by ring
  have hσ_norm_le : sobolevNorm d σ FLp ≤ C_sob * (N : ℝ) ^ (σ / (d : ℝ)) := by
    have hinterp := sobolevNorm_le_rpow_mul_rpow hd1 hσ_pos hm_gt hFLp_sob_2m
    have h1θ : ‖FLp‖ ^ (1 - σ / (2 * (m : ℝ))) ≤ 1 :=
      Real.rpow_le_one (norm_nonneg _) hFLp_norm (sub_nonneg.mpr ((div_le_one (by positivity)).mpr
        hm_gt.le))
    have hA_rpow : sobolevNorm d (2 * (m : ℝ)) FLp ^ θ ≤
        (C_m * K_eps ^ m) ^ θ * (N : ℝ) ^ (σ / (d : ℝ)) := by
      have hp := Real.rpow_le_rpow (sobolevNorm_nonneg _ _ _) h2m_norm_le hθ_pos.le
      refine hp.trans_eq ?_
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hN_pos.le _),
        ← Real.rpow_mul hN_pos.le]
      congr 2
      dsimp only [θ]
      field_simp [hm_pos.ne']
    calc sobolevNorm d σ FLp
        ≤ sobolevNorm d (2 * (m : ℝ)) FLp ^ θ * ‖FLp‖ ^ (1 - θ) := hinterp
      _ ≤ sobolevNorm d (2 * (m : ℝ)) FLp ^ θ * 1 :=
          mul_le_mul_of_nonneg_left h1θ (Real.rpow_nonneg (sobolevNorm_nonneg _ _ _) _)
      _ ≤ ((C_m * K_eps ^ m) ^ θ * (N : ℝ) ^ (σ / (d : ℝ))) := by simpa using hA_rpow
      _ ≤ C_sob * (N : ℝ) ^ (σ / (d : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hN_pos.le _)
  have hFLp_eq_FC : ∫ p : Sphere d, FLp p ∂sphereMeasure d =
      ∫ p : Sphere d, FC p ∂sphereMeasure d :=
    integral_congr_ae (FC.coeFn_toAEEqFun (sphereMeasure d))
  have hs_pos : 0 < sobolevNorm d σ FLp :=
    lt_of_lt_of_le hc_int_pos
      (hF_int_lo.trans (hFLp_eq_FC.symm.trans_le
        ((integral_le_norm_sphereLp FLp).trans (norm_le_sobolevNorm hd1 hσ_pos.le hFLp_sob))))
  let s : ℝ := sobolevNorm d σ FLp
  let G : Lp ℝ 2 (sphereMeasure d) := s⁻¹ • FLp
  have hG_sob : HasSobolev d σ G := hFLp_sob.smul s⁻¹
  have hG_norm_eq : sobolevNorm d σ G = 1 := by
    dsimp only [G]
    rw [sobolevNorm_smul, abs_of_pos (inv_pos.mpr hs_pos), inv_mul_cancel₀ hs_pos.ne']
  have hG_cont (j : Fin N) : sobolevToCont d σ G (ξ j) = 0 := by
    have hFC_cont : sobolevToCont d σ FLp = FC :=
      ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (sphereMeasure d)
        (toLp_sobolevToCont_eq hd (d := d) hσ hFLp_sob)
    dsimp only [G]
    rw [sobolevToCont_smul hd hσ s⁻¹ hFLp_sob, ContinuousMap.smul_apply, smul_eq_mul,
      hFC_cont, hF_vanish j, mul_zero]
  have hG_int_eq : ∫ u : Sphere d, G u ∂sphereMeasure d =
      s⁻¹ * ∫ p : Sphere d, FC p ∂sphereMeasure d := by
    have hae : (G : Sphere d → ℝ) =ᵐ[sphereMeasure d] fun p ↦ s⁻¹ * FC p := by
      filter_upwards [Lp.coeFn_smul s⁻¹ FLp, FC.coeFn_toAEEqFun (sphereMeasure d)] with p hp1 hp2
      dsimp only [G]
      rw [hp1, Pi.smul_apply, smul_eq_mul]
      dsimp only [FLp]
      exact congrArg (s⁻¹ * ·) hp2
    rw [integral_congr_ae hae, integral_const_mul]
  have hG_int_lo : (c_int / C_sob) * (N : ℝ) ^ (-σ / (d : ℝ)) ≤
      ∫ u : Sphere d, G u ∂sphereMeasure d := by
    rw [hG_int_eq]
    have hs_inv_lo : (C_sob * (N : ℝ) ^ (σ / (d : ℝ)))⁻¹ ≤ s⁻¹ :=
      inv_anti₀ hs_pos hσ_norm_le
    calc (c_int / C_sob) * (N : ℝ) ^ (-σ / (d : ℝ))
        = (C_sob * (N : ℝ) ^ (σ / (d : ℝ)))⁻¹ * c_int := by
          rw [neg_div, Real.rpow_neg hN_pos.le, mul_inv, div_eq_mul_inv]
          ring
      _ ≤ s⁻¹ * c_int := mul_le_mul_of_nonneg_right hs_inv_lo hc_int_pos.le
      _ ≤ s⁻¹ * ∫ p : Sphere d, FC p ∂sphereMeasure d :=
          mul_le_mul_of_nonneg_left hF_int_lo (inv_nonneg.mpr hs_pos.le)
  exact ⟨G, hG_sob, hG_norm_eq.le, hG_cont, hG_int_lo,
    hG_int_lo.trans (integral_le_norm_sphereLp G)⟩

/-- Non-vacuity witness on `𝕊²` for `σ = 2` and `N = 1`: exhibits a constant `c > 0` and an
explicit unit-ball `H²(𝕊²)` function vanishing at a prescribed point with positive mean and `L²`
norm at least `c`. -/
theorem exists_missed_sobolev_witness_fin_two :
    ∃ c > 0, ∀ ξ : Fin 1 → Sphere 2,
      ∃ G : Lp ℝ 2 (sphereMeasure 2),
        HasSobolev 2 2 G ∧
        sobolevNorm 2 2 G ≤ 1 ∧
        sobolevToCont 2 2 G (ξ 0) = 0 ∧
        c ≤ ∫ u : Sphere 2, G u ∂sphereMeasure 2 ∧
        c ≤ ‖G‖ := by
  obtain ⟨c, hc, h⟩ := exists_missed_sobolev_witness (d := 2) le_rfl (σ := 2) (by norm_num)
  refine ⟨c, hc, fun ξ ↦ ?_⟩
  obtain ⟨G, hsob, hnorm, hvan, hint, hL2⟩ := h (N := 1) le_rfl ξ
  refine ⟨G, hsob, hnorm, hvan 0, ?_, ?_⟩
  · simpa using hint
  · simpa using hL2

end SobolevLowerBound

end Papers.arxiv_2101_03658

end
