module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kanti V. Mardia, Stuart Barber, Philippa M.
   Burdett, John T. Kent, Thomas Hamelryck, "Mixture models for spherical data with applications
   to protein bioinformatics", arXiv:2104.13140, https://arxiv.org/abs/2104.13140. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.Frame

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.MeasureTheory.Function.AreaFormula.Basic

/-!
# Spherical Kinematics, Hydrogen Bond Geometry, and Schmidt-Net Projection

Formalization of the geometric and kinematic foundations from Kanti V. Mardia, Stuart Barber,
Philippa M. Burdett, John T. Kent, and Thomas Hamelryck, *Mixture models for spherical data with
applications to protein bioinformatics* (`arXiv:2104.13140`, staged source `d23-for-arxiv.tex`).

## Main declarations

* `Papers.arxiv_2104_13140.sphericalBondVec`, `Papers.arxiv_2104_13140.sphericalBondPoint`:
  spherical colatitude-longitude parameterization `x(ψ, χ) = (sin ψ sin χ, sin ψ cos χ, cos ψ)`
  on `S²`, with `injOn_sphericalBondPoint`, `surjOn_sphericalBondPoint`, and Jacobian
  `normDet_fderiv_sphericalBondMap`.
* `Papers.arxiv_2104_13140.HydrogenBondAtoms`: 4-atom Euclidean configuration
  `(C, O, H, N) ∈ (ℝ³)⁴` (`finrank_eq_twelve`), internal bond lengths and angles, non-degeneracy
  predicate `IsNonDegenerate` (equivalent to non-collinearity of `(C, O, N)`), canonical
  right-handed C–O–N frame `conFrame`, signed dihedral `dihedralNCOH`, coordinate representation
  `unitOH_eq_sphericalBond`, `SE(3)` covariance and invariance, orbit uniqueness
  `existsUnique_se3_of_eq_internal`, and concrete non-planar witness `hbondWitness`.
* `Papers.arxiv_2104_13140.angularSeparation`: spherical angular separation `arccos ⟪x, y⟫` on
  unit spheres, with `angularSeparation_eq_angle`, symmetry, isometry invariance, and
  chordal-distance identity `norm_sub_eq_two_mul_sin_half_angularSeparation`.
* `Papers.arxiv_2104_13140.schmidtNetProj`, `Papers.arxiv_2104_13140.schmidtNetMap`:
  Schmidt-net equal-area projection `2 sin(ψ / 2) (cos χ, sin χ)` onto the disc of radius `2`, with
  `normDet_fderiv_schmidtNetMap`, `injOn_schmidtNetProj`, `surjOn_schmidtNetProj`, and area
  preservation `volume_schmidtNetProj_image_eq_hausdorff_sphericalBondVec_image`.

## Source correspondence

* `§1.1` (Eq. (1), L229–248): `sphericalBondVec`, `sphericalBondPoint`,
  `injOn_sphericalBondPoint`, `surjOn_sphericalBondPoint`, `normDet_fderiv_sphericalBondMap`,
  `HydrogenBondAtoms`, `conFrame`, `dihedralNCOH`, `unitOH_eq_sphericalBond`,
  `existsUnique_se3_of_eq_internal`, `hbondWitness`.
* `§4.1` (L579–582): `angularSeparation` and its metric/isometry properties.
* `§4.4` (L693–700): `schmidtNetProj`, `norm_schmidtNetProj`, `norm_sq_schmidtNetProj`,
  `injOn_schmidtNetProj`, `surjOn_schmidtNetProj`, `normDet_fderiv_schmidtNetMap`, and
  `volume_schmidtNetProj_image_eq_hausdorff_sphericalBondVec_image`.
-/

@[expose] public section

open Metric Real Matrix
open scoped InnerProductSpace RealInnerProductSpace MeasureTheory

namespace Papers.arxiv_2104_13140

/-! ### 1. Spherical Parameterization (Eq. (1)) -/

/-- Spherical unit-vector parameterization `(sin ψ sin χ, sin ψ cos χ, cos ψ)` on `ℝ³`. -/
noncomputable def sphericalBondVec (ψ χ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin ψ * Real.sin χ, Real.sin ψ * Real.cos χ, Real.cos ψ]

/-- Definitional unfolding of `sphericalBondVec`. -/
theorem sphericalBondVec_def (ψ χ : ℝ) : sphericalBondVec ψ χ =
    WithLp.toLp 2 ![Real.sin ψ * Real.sin χ, Real.sin ψ * Real.cos χ, Real.cos ψ] := rfl

/-- Coordinate evaluation of `sphericalBondVec`. -/
@[simp, grind =]
theorem sphericalBondVec_apply (ψ χ : ℝ) (i : Fin 3) : sphericalBondVec ψ χ i =
    ![Real.sin ψ * Real.sin χ, Real.sin ψ * Real.cos χ, Real.cos ψ] i := rfl

/-- Squared Euclidean norm of `sphericalBondVec ψ χ` equals `1`. -/
theorem sphericalBondVec_norm_sq (ψ χ : ℝ) : ‖sphericalBondVec ψ χ‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [sphericalBondVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (Real.sin ψ) ^ 2 * Real.sin_sq_add_cos_sq χ + Real.sin_sq_add_cos_sq ψ

/-- Euclidean norm of `sphericalBondVec ψ χ` equals `1`. -/
@[simp, grind =]
theorem norm_sphericalBondVec (ψ χ : ℝ) : ‖sphericalBondVec ψ χ‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [sphericalBondVec_norm_sq, one_pow])

/-- Every `sphericalBondVec ψ χ` lies on the unit sphere in `EuclideanSpace ℝ (Fin 3)`. -/
theorem sphericalBondVec_mem_sphere (ψ χ : ℝ) :
    sphericalBondVec ψ χ ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, norm_sphericalBondVec]

/-- Spherical unit-vector parameterization landing directly in `Metric.sphere 0 1`. -/
noncomputable def sphericalBondPoint (ψ χ : ℝ) : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨sphericalBondVec ψ χ, sphericalBondVec_mem_sphere ψ χ⟩

/-- Definitional unfolding of `sphericalBondPoint`. -/
theorem sphericalBondPoint_def (ψ χ : ℝ) :
    sphericalBondPoint ψ χ = ⟨sphericalBondVec ψ χ, sphericalBondVec_mem_sphere ψ χ⟩ := rfl

/-- Ambient Euclidean vector underlying `sphericalBondPoint ψ χ`. -/
@[simp, grind =]
theorem coe_sphericalBondPoint (ψ χ : ℝ) :
    (sphericalBondPoint ψ χ : EuclideanSpace ℝ (Fin 3)) = sphericalBondVec ψ χ := rfl

private lemma eq_of_sin_cos_Ico {χ₁ χ₂ : ℝ} (hχ₁ : χ₁ ∈ Set.Ico 0 (2 * Real.pi))
    (hχ₂ : χ₂ ∈ Set.Ico 0 (2 * Real.pi)) (hs : Real.sin χ₁ = Real.sin χ₂)
    (hc : Real.cos χ₁ = Real.cos χ₂) : χ₁ = χ₂ := by
  have hexp : Complex.exp ((χ₁ : ℂ) * Complex.I) = Complex.exp ((χ₂ : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    exact congrArg₂ (· + · * Complex.I) (by exact_mod_cast hc) (by exact_mod_cast hs)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have hre : χ₁ = χ₂ + (k : ℝ) * (2 * Real.pi) := by
    simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im hk
  have hk0 : k = 0 := by
    by_contra hkne
    rcases Int.lt_or_gt_of_ne hkne with hkneg | hkpos
    · have hk1 : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hkneg
      have : (k : ℝ) * (2 * Real.pi) ≤ -(2 * Real.pi) := by nlinarith [Real.pi_pos]
      linarith [hχ₁.1, hχ₂.2]
    · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hkpos
      have : 2 * Real.pi ≤ (k : ℝ) * (2 * Real.pi) := by nlinarith [Real.pi_pos]
      linarith [hχ₁.2, hχ₂.1]
  rw [hk0] at hre; simpa using hre

private lemma eq_of_sphericalBondPoint_eq {ψ₁ ψ₂ χ₁ χ₂ : ℝ}
    (hψ₁ : ψ₁ ∈ Set.Ioo 0 Real.pi) (hψ₂ : ψ₂ ∈ Set.Ioo 0 Real.pi)
    (heq : sphericalBondPoint ψ₁ χ₁ = sphericalBondPoint ψ₂ χ₂) :
    ψ₁ = ψ₂ ∧ Real.sin χ₁ = Real.sin χ₂ ∧ Real.cos χ₁ = Real.cos χ₂ := by
  have hvec : sphericalBondVec ψ₁ χ₁ = sphericalBondVec ψ₂ χ₂ := congrArg Subtype.val heq
  have hψ : ψ₁ = ψ₂ := Real.injOn_cos ⟨hψ₁.1.le, hψ₁.2.le⟩ ⟨hψ₂.1.le, hψ₂.2.le⟩
    (by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) hvec)
  subst hψ
  have hs_pos : 0 < Real.sin ψ₁ := Real.sin_pos_of_pos_of_lt_pi hψ₁.1 hψ₁.2
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hvec
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hvec
  simp only [sphericalBondVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact ⟨rfl, mul_left_cancel₀ hs_pos.ne' h0, mul_left_cancel₀ hs_pos.ne' h1⟩

/-- Injectivity of `sphericalBondPoint` on `Ioo 0 π ×ˢ Ico 0 (2 * π)`. -/
theorem injOn_sphericalBondPoint : Set.InjOn (fun p : ℝ × ℝ ↦ sphericalBondPoint p.1 p.2)
    (Set.Ioo 0 Real.pi ×ˢ Set.Ico 0 (2 * Real.pi)) := by
  rintro ⟨ψ₁, χ₁⟩ ⟨hψ₁, hχ₁⟩ ⟨ψ₂, χ₂⟩ ⟨hψ₂, hχ₂⟩ heq
  obtain ⟨hψ, hs, hc⟩ := eq_of_sphericalBondPoint_eq hψ₁ hψ₂ heq
  exact Prod.ext hψ (eq_of_sin_cos_Ico hχ₁ hχ₂ hs hc)

/-- Injectivity of `sphericalBondPoint` on `Ioo 0 π ×ˢ Ioc (-π) π`. -/
theorem injOn_sphericalBondPoint_Ioc : Set.InjOn (fun p : ℝ × ℝ ↦ sphericalBondPoint p.1 p.2)
    (Set.Ioo 0 Real.pi ×ˢ Set.Ioc (-Real.pi) Real.pi) := by
  rintro ⟨ψ₁, χ₁⟩ ⟨hψ₁, hχ₁⟩ ⟨ψ₂, χ₂⟩ ⟨hψ₂, hχ₂⟩ heq
  obtain ⟨hψ, hs, hc⟩ := eq_of_sphericalBondPoint_eq hψ₁ hψ₂ heq
  have h1 : Complex.arg ((Real.cos χ₁ : ℂ) + (Real.sin χ₁ : ℂ) * Complex.I) = χ₁ := by
    simpa using Complex.arg_cos_add_sin_mul_I hχ₁
  have h2 : Complex.arg ((Real.cos χ₂ : ℂ) + (Real.sin χ₂ : ℂ) * Complex.I) = χ₂ := by
    simpa using Complex.arg_cos_add_sin_mul_I hχ₂
  exact Prod.ext hψ (by rw [← h1, ← h2, hc, hs])

private lemma trig_pair_of_norm_sq_eq {a b r : ℝ} (hr : 0 ≤ r) (hab : r ^ 2 = a ^ 2 + b ^ 2) :
    ∃ χ ∈ Set.Ioc (-Real.pi) Real.pi, r * Real.cos χ = a ∧ r * Real.sin χ = b := by
  let z : ℂ := (a : ℂ) + (b : ℂ) * Complex.I
  have hzn : ‖z‖ = r := by
    have h : ‖z‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]; simp [z]
    exact (sq_eq_sq₀ (norm_nonneg z) hr).mp (h.trans hab.symm)
  refine ⟨Complex.arg z, Complex.arg_mem_Ioc z, ?_, ?_⟩
  · simpa [z, hzn] using Complex.norm_mul_cos_arg z
  · simpa [z, hzn] using Complex.norm_mul_sin_arg z

private lemma wrap_Ioc_to_Ico {χ₀ : ℝ} (hχ₀ : χ₀ ∈ Set.Ioc (-Real.pi) Real.pi) :
    ∃ χ ∈ Set.Ico 0 (2 * Real.pi), Real.sin χ = Real.sin χ₀ ∧ Real.cos χ = Real.cos χ₀ := by
  by_cases hnonneg : 0 ≤ χ₀
  · exact ⟨χ₀, ⟨hnonneg, lt_of_le_of_lt hχ₀.2 (by linarith [Real.pi_pos])⟩, rfl, rfl⟩
  · exact ⟨χ₀ + 2 * Real.pi, ⟨by linarith [hχ₀.1], by linarith⟩,
      Real.sin_add_two_pi _, Real.cos_add_two_pi _⟩

/-- Surjectivity of `sphericalBondPoint` from `Icc 0 π ×ˢ Ico 0 (2 * π)` onto the unit sphere. -/
theorem surjOn_sphericalBondPoint : Set.SurjOn (fun p : ℝ × ℝ ↦ sphericalBondPoint p.1 p.2)
    (Set.Icc 0 Real.pi ×ˢ Set.Ico 0 (2 * Real.pi)) Set.univ := by
  intro x _
  let ψ : ℝ := Real.arccos ((x : EuclideanSpace ℝ (Fin 3)) 2)
  have hnx : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hsq_sum : (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 + (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 +
      (x : EuclideanSpace ℝ (Fin 3)) 2 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq (x : EuclideanSpace ℝ (Fin 3))
    rw [hnx, one_pow, Fin.sum_univ_three] at h; exact h.symm
  have hx2_abs : |(x : EuclideanSpace ℝ (Fin 3)) 2| ≤ 1 := by
    rw [← Real.norm_eq_abs]; exact (PiLp.norm_apply_le _ 2).trans_eq hnx
  have hψ_mem : ψ ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hcosψ : Real.cos ψ = (x : EuclideanSpace ℝ (Fin 3)) 2 :=
    Real.cos_arccos (abs_le.mp hx2_abs).1 (abs_le.mp hx2_abs).2
  have hsinψ_sq : Real.sin ψ ^ 2 =
      (x : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 + (x : EuclideanSpace ℝ (Fin 3)) 0 ^ 2 := by
    have htrig := Real.sin_sq_add_cos_sq ψ; rw [hcosψ] at htrig; linarith [htrig, hsq_sum]
  obtain ⟨χ₀, hχ₀, h1, h0⟩ :=
    trig_pair_of_norm_sq_eq (Real.sin_nonneg_of_mem_Icc hψ_mem) hsinψ_sq
  obtain ⟨χ, hχ, hsχ, hcχ⟩ := wrap_Ioc_to_Ico hχ₀
  refine ⟨(ψ, χ), ⟨hψ_mem, hχ⟩, Subtype.ext ?_⟩
  ext i; fin_cases i <;> simp [sphericalBondVec_apply, hsχ, hcχ, h0, h1, hcosψ]

/-- Colatitude partial derivative `∂_ψ sphericalBondVec ψ χ`. -/
noncomputable def sphericalBondVecDPsi (ψ χ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos ψ * Real.sin χ, Real.cos ψ * Real.cos χ, -Real.sin ψ]

/-- Longitude partial derivative `∂_χ sphericalBondVec ψ χ`. -/
noncomputable def sphericalBondVecDChi (ψ χ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sin ψ * Real.cos χ, -(Real.sin ψ * Real.sin χ), 0]

/-- Uncurried spherical parameterization on `WithLp 2 (ℝ × ℝ)`. -/
noncomputable def sphericalBondMap (p : WithLp 2 (ℝ × ℝ)) : EuclideanSpace ℝ (Fin 3) :=
  sphericalBondVec (WithLp.ofLp p).1 (WithLp.ofLp p).2
/-- Definitional unfolding of `sphericalBondMap`. -/
theorem sphericalBondMap_def (p : WithLp 2 (ℝ × ℝ)) :
    sphericalBondMap p = sphericalBondVec (WithLp.ofLp p).1 (WithLp.ofLp p).2 := rfl
/-- Evaluation of `sphericalBondMap`. -/
@[simp, grind =]
theorem sphericalBondMap_apply (p : WithLp 2 (ℝ × ℝ)) :
    sphericalBondMap p = sphericalBondVec (WithLp.ofLp p).1 (WithLp.ofLp p).2 := rfl

private noncomputable def prodTwoBasis : OrthonormalBasis (Fin 2) ℝ (WithLp 2 (ℝ × ℝ)) := by
  have hfin : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]
  let v : Fin 2 → WithLp 2 (ℝ × ℝ) := ![WithLp.toLp 2 (1, 0), WithLp.toLp 2 (0, 1)]
  have hv : Orthonormal ℝ v := by
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j <;> simp [v, WithLp.prod_inner_apply]
  exact (basisOfOrthonormalOfCardEqFinrank hv (by simp [hfin])).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact hv)

private lemma normDet_withLp_prod_eq_of_ortho {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (A : WithLp 2 (ℝ × ℝ) →L[ℝ] V)
    (horth : ⟪A (WithLp.toLp 2 (1, 0)), A (WithLp.toLp 2 (0, 1))⟫_ℝ = 0) :
    (A : WithLp 2 (ℝ × ℝ) →ₗ[ℝ] V).normDet =
      ‖A (WithLp.toLp 2 (1, 0))‖ * ‖A (WithLp.toLp 2 (0, 1))‖ := by
  have hgram := (A : WithLp 2 (ℝ × ℝ) →ₗ[ℝ] V).normDet_sq_eq_det_gram prodTwoBasis
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hgram
  rw [Matrix.det_fin_two] at hgram
  have hb0 : prodTwoBasis 0 = WithLp.toLp 2 (1, 0) := by simp [prodTwoBasis]
  have hb1 : prodTwoBasis 1 = WithLp.toLp 2 (0, 1) := by simp [prodTwoBasis]
  have horth' : ⟪A (WithLp.toLp 2 (0, 1)), A (WithLp.toLp 2 (1, 0))⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact horth
  simp only [Matrix.gram_apply, ContinuousLinearMap.coe_coe, hb0, hb1,
    real_inner_self_eq_norm_sq, horth, horth'] at hgram
  have hsq : (A : WithLp 2 (ℝ × ℝ) →ₗ[ℝ] V).normDet ^ 2 =
      (‖A (WithLp.toLp 2 (1, 0))‖ * ‖A (WithLp.toLp 2 (0, 1))‖) ^ 2 := by linear_combination hgram
  exact (sq_eq_sq₀ (LinearMap.normDet_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-- Fréchet derivative of `sphericalBondMap` at `p : WithLp 2 (ℝ × ℝ)`. -/
theorem hasFDerivAt_sphericalBondMap (p : WithLp 2 (ℝ × ℝ)) : HasFDerivAt sphericalBondMap
    ((WithLp.fstL 2 ℝ ℝ ℝ).smulRight (sphericalBondVecDPsi (WithLp.ofLp p).1 (WithLp.ofLp p).2) +
      (WithLp.sndL 2 ℝ ℝ ℝ).smulRight
        (sphericalBondVecDChi (WithLp.ofLp p).1 (WithLp.ofLp p).2)) p := by
  set ψ := (WithLp.ofLp p).1; set χ := (WithLp.ofLp p).2
  have h1 : HasFDerivAt (fun q : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp q).1)
      (WithLp.fstL 2 ℝ ℝ ℝ) p := (WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun q : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp q).2)
      (WithLp.sndL 2 ℝ ℝ ℝ) p := (WithLp.sndL 2 ℝ ℝ ℝ).hasFDerivAt
  have hs1 := (Real.hasDerivAt_sin ψ).comp_hasFDerivAt p h1
  have hc1 := (Real.hasDerivAt_cos ψ).comp_hasFDerivAt p h1
  have hs2 := (Real.hasDerivAt_sin χ).comp_hasFDerivAt p h2
  have hc2 := (Real.hasDerivAt_cos χ).comp_hasFDerivAt p h2
  have hsum := ((hs1.mul hs2).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
    ((hs1.mul hc2).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))) |>.add
    (hc1.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  have hfn : (fun q : WithLp 2 (ℝ × ℝ) ↦
        (Real.sin (WithLp.ofLp q).1 * Real.sin (WithLp.ofLp q).2) •
          EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (Real.sin (WithLp.ofLp q).1 * Real.cos (WithLp.ofLp q).2) •
          EuclideanSpace.single (1 : Fin 3) (1 : ℝ) +
        Real.cos (WithLp.ofLp q).1 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) =
      sphericalBondMap := by
    ext q i; fin_cases i <;> simp [sphericalBondMap, sphericalBondVec, EuclideanSpace.single]
  have hd :
      ((Real.sin ψ • (Real.cos χ • WithLp.sndL 2 ℝ ℝ ℝ) +
          Real.sin χ • (Real.cos ψ • WithLp.fstL 2 ℝ ℝ ℝ)).smulRight
          (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
        (Real.sin ψ • (-Real.sin χ • WithLp.sndL 2 ℝ ℝ ℝ) +
          Real.cos χ • (Real.cos ψ • WithLp.fstL 2 ℝ ℝ ℝ)).smulRight
          (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) +
        (-Real.sin ψ • WithLp.fstL 2 ℝ ℝ ℝ).smulRight
          (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) =
      (WithLp.fstL 2 ℝ ℝ ℝ).smulRight (sphericalBondVecDPsi ψ χ) +
        (WithLp.sndL 2 ℝ ℝ ℝ).smulRight (sphericalBondVecDChi ψ χ) := by
    ext q i; fin_cases i <;>
      simp [sphericalBondVecDPsi, sphericalBondVecDChi, EuclideanSpace.single, ψ, χ] <;> ring
  rw [← hfn, ← hd]; exact hsum

/-- Differentiability of `sphericalBondMap` everywhere on `WithLp 2 (ℝ × ℝ)`. -/
theorem differentiableAt_sphericalBondMap (p : WithLp 2 (ℝ × ℝ)) :
    DifferentiableAt ℝ sphericalBondMap p := (hasFDerivAt_sphericalBondMap p).differentiableAt

/-- Geometric Jacobian `normDet` of `sphericalBondMap` equals `|sin ψ|`. -/
theorem normDet_fderiv_sphericalBondMap (p : WithLp 2 (ℝ × ℝ)) :
    (fderiv ℝ sphericalBondMap p : WithLp 2 (ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).normDet =
      |Real.sin (WithLp.ofLp p).1| := by
  rw [(hasFDerivAt_sphericalBondMap p).fderiv]
  set ψ := (WithLp.ofLp p).1; set χ := (WithLp.ofLp p).2
  set D : WithLp 2 (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.fstL 2 ℝ ℝ ℝ).smulRight (sphericalBondVecDPsi ψ χ) +
      (WithLp.sndL 2 ℝ ℝ ℝ).smulRight (sphericalBondVecDChi ψ χ)
  have h0 : D (WithLp.toLp 2 (1, 0)) = sphericalBondVecDPsi ψ χ := by
    ext i; fin_cases i <;> simp [D]
  have h1 : D (WithLp.toLp 2 (0, 1)) = sphericalBondVecDChi ψ χ := by
    ext i; fin_cases i <;> simp [D]
  have horth : ⟪D (WithLp.toLp 2 (1, 0)), D (WithLp.toLp 2 (0, 1))⟫_ℝ = 0 := by
    rw [h0, h1, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three]
    simp [sphericalBondVecDPsi, sphericalBondVecDChi]; ring
  rw [normDet_withLp_prod_eq_of_ortho D horth, h0, h1]
  have hn0 : ‖sphericalBondVecDPsi ψ χ‖ = 1 :=
    (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp only [sphericalBondVecDPsi, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (Real.cos ψ) ^ 2 * Real.sin_sq_add_cos_sq χ + Real.sin_sq_add_cos_sq ψ
  have hn1 : ‖sphericalBondVecDChi ψ χ‖ = |Real.sin ψ| :=
    (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp <| by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, sq_abs]
      simp only [sphericalBondVecDChi, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (Real.sin ψ) ^ 2 * Real.sin_sq_add_cos_sq χ
  rw [hn0, one_mul, hn1]

/-- On `ψ ∈ (0, π)`, the geometric Jacobian `normDet` of `sphericalBondMap` equals `sin ψ`. -/
theorem normDet_fderiv_sphericalBondMap_of_mem_Ioo {p : WithLp 2 (ℝ × ℝ)}
    (hp : (WithLp.ofLp p).1 ∈ Set.Ioo 0 Real.pi) :
    (fderiv ℝ sphericalBondMap p : WithLp 2 (ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)).normDet =
      Real.sin (WithLp.ofLp p).1 := by
  rw [normDet_fderiv_sphericalBondMap, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hp.1 hp.2)]

/-- On `ψ ∈ (0, π)`, the derivative of `sphericalBondMap` is injective. -/
theorem injective_fderiv_sphericalBondMap {p : WithLp 2 (ℝ × ℝ)}
    (hp : (WithLp.ofLp p).1 ∈ Set.Ioo 0 Real.pi) :
    Function.Injective (fderiv ℝ sphericalBondMap p) := by
  rw [← ContinuousLinearMap.coe_coe, ← LinearMap.ker_eq_bot, ← not_ne_iff,
    ← LinearMap.normDet_eq_zero_iff_ker_ne_bot, normDet_fderiv_sphericalBondMap_of_mem_Ioo hp]
  exact (Real.sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne'

/-! ### 2. Hydrogen-Bond 4-Atom Geometry and `SE(3)` Kinematics (`§1.1`) -/

/-- Cartesian coordinates `(C, O, H, N) ∈ (ℝ³)⁴` of the four atoms of a hydrogen bond (`§1.1`). -/
@[ext]
structure HydrogenBondAtoms where
  /-- Carbon atom coordinate `C ∈ ℝ³`. -/
  cAtom : EuclideanSpace ℝ (Fin 3)
  /-- Oxygen atom coordinate `O ∈ ℝ³`. -/
  oAtom : EuclideanSpace ℝ (Fin 3)
  /-- Hydrogen atom coordinate `H ∈ ℝ³`. -/
  hAtom : EuclideanSpace ℝ (Fin 3)
  /-- Nitrogen atom coordinate `N ∈ ℝ³`. -/
  nAtom : EuclideanSpace ℝ (Fin 3)

namespace HydrogenBondAtoms

instance : Zero HydrogenBondAtoms := ⟨⟨0, 0, 0, 0⟩⟩
instance : Add HydrogenBondAtoms :=
  ⟨fun a b ↦ ⟨a.cAtom + b.cAtom, a.oAtom + b.oAtom, a.hAtom + b.hAtom, a.nAtom + b.nAtom⟩⟩
instance : Neg HydrogenBondAtoms := ⟨fun a ↦ ⟨-a.cAtom, -a.oAtom, -a.hAtom, -a.nAtom⟩⟩
instance : Sub HydrogenBondAtoms :=
  ⟨fun a b ↦ ⟨a.cAtom - b.cAtom, a.oAtom - b.oAtom, a.hAtom - b.hAtom, a.nAtom - b.nAtom⟩⟩
instance : SMul ℝ HydrogenBondAtoms :=
  ⟨fun r a ↦ ⟨r • a.cAtom, r • a.oAtom, r • a.hAtom, r • a.nAtom⟩⟩

instance : AddCommGroup HydrogenBondAtoms where
  add_assoc _ _ _ := HydrogenBondAtoms.ext (add_assoc _ _ _) (add_assoc _ _ _)
    (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := HydrogenBondAtoms.ext (zero_add _) (zero_add _) (zero_add _) (zero_add _)
  add_zero _ := HydrogenBondAtoms.ext (add_zero _) (add_zero _) (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := HydrogenBondAtoms.ext (neg_add_cancel _) (neg_add_cancel _)
    (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := HydrogenBondAtoms.ext (add_comm _ _) (add_comm _ _)
    (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := HydrogenBondAtoms.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
    (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance : Module ℝ HydrogenBondAtoms where
  one_smul _ := HydrogenBondAtoms.ext (one_smul ℝ _) (one_smul ℝ _) (one_smul ℝ _) (one_smul ℝ _)
  mul_smul _ _ _ := HydrogenBondAtoms.ext (mul_smul _ _ _) (mul_smul _ _ _)
    (mul_smul _ _ _) (mul_smul _ _ _)
  smul_zero r := HydrogenBondAtoms.ext (smul_zero r) (smul_zero r) (smul_zero r) (smul_zero r)
  smul_add r _ _ := HydrogenBondAtoms.ext (smul_add r _ _) (smul_add r _ _)
    (smul_add r _ _) (smul_add r _ _)
  add_smul _ _ _ := HydrogenBondAtoms.ext (add_smul _ _ _) (add_smul _ _ _)
    (add_smul _ _ _) (add_smul _ _ _)
  zero_smul _ := HydrogenBondAtoms.ext (zero_smul ℝ _) (zero_smul ℝ _)
    (zero_smul ℝ _) (zero_smul ℝ _)

/-- Linear isomorphism identifying `HydrogenBondAtoms` with `Fin 4 → EuclideanSpace ℝ (Fin 3)`. -/
def toFin4Equiv : HydrogenBondAtoms ≃ₗ[ℝ] (Fin 4 → EuclideanSpace ℝ (Fin 3)) where
  toFun b := ![b.cAtom, b.oAtom, b.hAtom, b.nAtom]
  invFun f := ⟨f 0, f 1, f 2, f 3⟩
  left_inv _ := rfl
  right_inv f := funext fun i ↦ by fin_cases i <;> rfl
  map_add' _ _ := funext fun i ↦ by fin_cases i <;> rfl
  map_smul' _ _ := funext fun i ↦ by fin_cases i <;> rfl

/-- Linear isomorphism identifying `HydrogenBondAtoms` with `EuclideanSpace ℝ (Fin 12)`. -/
noncomputable def toFin12Equiv : HydrogenBondAtoms ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 12) where
  toFun b := WithLp.toLp 2 fun k : Fin 12 ↦
    toFin4Equiv b ((finProdFinEquiv (m := 4) (n := 3)).symm k).1
      ((finProdFinEquiv (m := 4) (n := 3)).symm k).2
  invFun v := toFin4Equiv.symm fun i ↦
    WithLp.toLp 2 fun j ↦ v (finProdFinEquiv (m := 4) (n := 3) (i, j))
  left_inv b := by apply toFin4Equiv.injective; funext i; ext j; simp [toFin4Equiv]
  right_inv v := by
    apply (WithLp.equiv 2 (Fin 12 → ℝ)).injective; funext k
    change toFin4Equiv (toFin4Equiv.symm fun i ↦
        WithLp.toLp 2 fun j ↦ v (finProdFinEquiv (m := 4) (n := 3) (i, j)))
      ((finProdFinEquiv (m := 4) (n := 3)).symm k).1
      ((finProdFinEquiv (m := 4) (n := 3)).symm k).2 = v k
    rw [toFin4Equiv.apply_symm_apply]; dsimp only [PiLp.toLp_apply]
    rw [(finProdFinEquiv (m := 4) (n := 3)).apply_symm_apply]
  map_add' _ _ := by ext k; simp
  map_smul' _ _ := by ext k; simp

/-- `HydrogenBondAtoms` has real dimension `12` (`4` atoms × `3` Cartesian coordinates). -/
theorem finrank_eq_twelve : Module.finrank ℝ HydrogenBondAtoms = 12 := by
  rw [toFin12Equiv.finrank_eq, finrank_euclideanSpace_fin]

/-- C–O bond length `‖C - O‖`. -/
noncomputable def bondLengthCO (b : HydrogenBondAtoms) : ℝ := ‖b.cAtom - b.oAtom‖
/-- Definitional unfolding of `bondLengthCO`. -/
theorem bondLengthCO_def (b : HydrogenBondAtoms) : b.bondLengthCO = ‖b.cAtom - b.oAtom‖ := rfl

/-- O–H hydrogen bond length `δ = ‖H - O‖`. -/
noncomputable def bondLengthOH (b : HydrogenBondAtoms) : ℝ := ‖b.hAtom - b.oAtom‖
/-- Definitional unfolding of `bondLengthOH`. -/
theorem bondLengthOH_def (b : HydrogenBondAtoms) : b.bondLengthOH = ‖b.hAtom - b.oAtom‖ := rfl

/-- H–N bond length `‖N - H‖`. -/
noncomputable def bondLengthHN (b : HydrogenBondAtoms) : ℝ := ‖b.nAtom - b.hAtom‖
/-- Definitional unfolding of `bondLengthHN`. -/
theorem bondLengthHN_def (b : HydrogenBondAtoms) : b.bondLengthHN = ‖b.nAtom - b.hAtom‖ := rfl

/-- C–O–H bond angle `ψ = ∠(C - O, H - O)`. -/
noncomputable def angleCOH (b : HydrogenBondAtoms) : ℝ :=
  InnerProductGeometry.angle (b.cAtom - b.oAtom) (b.hAtom - b.oAtom)
/-- Definitional unfolding of `angleCOH`. -/
theorem angleCOH_def (b : HydrogenBondAtoms) :
    b.angleCOH = InnerProductGeometry.angle (b.cAtom - b.oAtom) (b.hAtom - b.oAtom) := rfl

/-- N–H–O bond angle `θ = ∠(N - H, O - H)`. -/
noncomputable def angleNHO (b : HydrogenBondAtoms) : ℝ :=
  InnerProductGeometry.angle (b.nAtom - b.hAtom) (b.oAtom - b.hAtom)
/-- Definitional unfolding of `angleNHO`. -/
theorem angleNHO_def (b : HydrogenBondAtoms) :
    b.angleNHO = InnerProductGeometry.angle (b.nAtom - b.hAtom) (b.oAtom - b.hAtom) := rfl

/-- Non-degeneracy of a 4-atom hydrogen bond `(C, O, H, N)`: nonzero `C - O`, `H - O`, and `N - H`
bond vectors, together with non-collinearity of `(C, O, N)`. -/
def IsNonDegenerate (b : HydrogenBondAtoms) : Prop :=
  b.cAtom ≠ b.oAtom ∧ b.hAtom ≠ b.oAtom ∧ b.nAtom ≠ b.hAtom ∧
    (b.cAtom - b.oAtom).ofLp ⨯₃ (b.nAtom - b.oAtom).ofLp ≠ 0

/-- Definitional unfolding of `HydrogenBondAtoms.IsNonDegenerate`. -/
theorem isNonDegenerate_def (b : HydrogenBondAtoms) : b.IsNonDegenerate ↔
    b.cAtom ≠ b.oAtom ∧ b.hAtom ≠ b.oAtom ∧ b.nAtom ≠ b.hAtom ∧
      (b.cAtom - b.oAtom).ofLp ⨯₃ (b.nAtom - b.oAtom).ofLp ≠ 0 := Iff.rfl

/-- Nonzero `(C - O) × (N - O)` is equivalent to linear independence of `C - O` and `N - O`. -/
theorem cross_co_no_ne_zero_iff_linearIndependent (b : HydrogenBondAtoms) :
    (b.cAtom - b.oAtom).ofLp ⨯₃ (b.nAtom - b.oAtom).ofLp ≠ 0 ↔
      LinearIndependent ℝ ![b.cAtom - b.oAtom, b.nAtom - b.oAtom] := by
  rw [_root_.crossProduct_ne_zero_iff_linearIndependent]
  let e := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  have hcomp : ![(b.cAtom - b.oAtom).ofLp, (b.nAtom - b.oAtom).ofLp] =
      e ∘ ![b.cAtom - b.oAtom, b.nAtom - b.oAtom] := by ext i j; fin_cases i <;> rfl
  rw [hcomp]; exact e.toLinearMap.linearIndependent_iff (LinearEquiv.ker e)

/-- Nonzero `(C - O) × (N - O)` is equivalent to non-collinearity of `{C, O, N}`. -/
theorem cross_co_no_ne_zero_iff_not_collinear (b : HydrogenBondAtoms) :
    (b.cAtom - b.oAtom).ofLp ⨯₃ (b.nAtom - b.oAtom).ofLp ≠ 0 ↔
      ¬Collinear ℝ ({b.cAtom, b.oAtom, b.nAtom} : Set (EuclideanSpace ℝ (Fin 3))) := by
  rw [cross_co_no_ne_zero_iff_linearIndependent]
  have hset : ({b.cAtom, b.oAtom, b.nAtom} : Set (EuclideanSpace ℝ (Fin 3))) =
      {b.oAtom, b.cAtom, b.nAtom} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  rw [hset, ← affineIndependent_iff_not_collinear_set,
    affineIndependent_iff_linearIndependent_vsub ℝ ![b.oAtom, b.cAtom, b.nAtom] 0]
  let σ : Fin 2 ≃ { x : Fin 3 // x ≠ 0 } :=
    ⟨fun i ↦ if i = 0 then ⟨1, by decide⟩ else ⟨2, by decide⟩, fun x ↦ if x.1 = 1 then 0 else 1,
     fun i ↦ by fin_cases i <;> rfl,
     fun x ↦ by rcases x with ⟨i, hi⟩; fin_cases i <;> simp at hi ⊢⟩
  have hsub : ((fun x : { x : Fin 3 // x ≠ 0 } ↦
      ![b.oAtom, b.cAtom, b.nAtom] x.1 -ᵥ ![b.oAtom, b.cAtom, b.nAtom] 0) ∘ σ) =
      ![b.cAtom - b.oAtom, b.nAtom - b.oAtom] := by ext i j; fin_cases i <;> rfl
  exact linearIndependent_equiv' (R := ℝ) σ hsub

/-- Non-degeneracy implies positive C–O, O–H, and H–N bond lengths. -/
theorem IsNonDegenerate.bondLengths_pos {b : HydrogenBondAtoms} (hb : b.IsNonDegenerate) :
    0 < b.bondLengthCO ∧ 0 < b.bondLengthOH ∧ 0 < b.bondLengthHN :=
  ⟨norm_pos_iff.mpr (sub_ne_zero.mpr hb.1), norm_pos_iff.mpr (sub_ne_zero.mpr hb.2.1),
    norm_pos_iff.mpr (sub_ne_zero.mpr hb.2.2.1)⟩

/-- Unit vector `e₂ = ‖C - O‖⁻¹ • (C - O)` along the C–O bond. -/
noncomputable def conAxisTwo (b : HydrogenBondAtoms) : EuclideanSpace ℝ (Fin 3) :=
  ‖b.cAtom - b.oAtom‖⁻¹ • (b.cAtom - b.oAtom)

/-- Orthogonal projection of `N - O` onto the plane perpendicular to `e₂`. -/
noncomputable def nPerp (b : HydrogenBondAtoms) : EuclideanSpace ℝ (Fin 3) :=
  (b.nAtom - b.oAtom) - ⟪b.nAtom - b.oAtom, b.conAxisTwo⟫_ℝ • b.conAxisTwo

/-- Unit vector `e₁ = ‖nPerp‖⁻¹ • nPerp` in the C–O–N half-plane. -/
noncomputable def conAxisOne (b : HydrogenBondAtoms) : EuclideanSpace ℝ (Fin 3) :=
  ‖b.nPerp‖⁻¹ • b.nPerp

/-- Unit normal `e₀ = e₁ × e₂` completing `(e₀, e₁, e₂)` to a right-handed frame. -/
noncomputable def conAxisZero (b : HydrogenBondAtoms) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (b.conAxisOne.ofLp ⨯₃ b.conAxisTwo.ofLp)

/-- Canonical right-handed orthonormal C–O–N frame `(e₀, e₁, e₂)`. -/
noncomputable def conFrame (b : HydrogenBondAtoms) : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
  ![b.conAxisZero, b.conAxisOne, b.conAxisTwo]

/-- Definitional unfolding of `conFrame`. -/
theorem conFrame_def (b : HydrogenBondAtoms) :
    b.conFrame = ![b.conAxisZero, b.conAxisOne, b.conAxisTwo] := rfl
@[simp, grind =] theorem conFrame_zero (b : HydrogenBondAtoms) : b.conFrame 0 = b.conAxisZero := rfl
@[simp, grind =] theorem conFrame_one (b : HydrogenBondAtoms) : b.conFrame 1 = b.conAxisOne := rfl
@[simp, grind =] theorem conFrame_two (b : HydrogenBondAtoms) : b.conFrame 2 = b.conAxisTwo := rfl

private lemma nPerp_ne_zero {b : HydrogenBondAtoms} (hb : b.IsNonDegenerate) : b.nPerp ≠ 0 := by
  intro hz
  have hn : b.nAtom - b.oAtom =
      (⟪b.nAtom - b.oAtom, b.conAxisTwo⟫_ℝ * ‖b.cAtom - b.oAtom‖⁻¹) • (b.cAtom - b.oAtom) := by
    have h := sub_eq_zero.mp hz; nth_rw 2 [conAxisTwo] at h; rwa [smul_smul] at h
  apply hb.2.2.2
  have hof : (b.nAtom - b.oAtom).ofLp = (⟪b.nAtom - b.oAtom, b.conAxisTwo⟫_ℝ *
      ‖b.cAtom - b.oAtom‖⁻¹) • (b.cAtom - b.oAtom).ofLp := congrArg WithLp.ofLp hn
  rw [hof, map_smul, cross_self, smul_zero]

private lemma norm_conAxisTwo {b : HydrogenBondAtoms} (hb : b.IsNonDegenerate) :
    ‖b.conAxisTwo‖ = 1 := norm_smul_inv_norm (sub_ne_zero.mpr hb.1)

private lemma norm_conAxisOne {b : HydrogenBondAtoms} (hb : b.IsNonDegenerate) :
    ‖b.conAxisOne‖ = 1 := norm_smul_inv_norm (nPerp_ne_zero hb)

private lemma inner_conAxisOne_conAxisTwo {b : HydrogenBondAtoms} (hb : b.IsNonDegenerate) :
    ⟪b.conAxisOne, b.conAxisTwo⟫_ℝ = 0 := by
  have he2 : ⟪b.conAxisTwo, b.conAxisTwo⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_conAxisTwo hb, one_pow]
  have hp : ⟪b.nPerp, b.conAxisTwo⟫_ℝ = 0 := by
    rw [nPerp, inner_sub_left, real_inner_smul_left, he2, mul_one, sub_self]
  rw [conAxisOne, real_inner_smul_left, hp, mul_zero]

private lemma dot_self_ofLp_eq_one {v : EuclideanSpace ℝ (Fin 3)} (hv : ‖v‖ = 1) :
    v.ofLp ⬝ᵥ v.ofLp = 1 := by
  have h : ⟪v, v⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hv, one_pow]
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h; exact h

/-- The canonical C–O–N frame `(e₀, e₁, e₂)` is orthonormal for every non-degenerate bond. -/
theorem orthonormal_conFrame {b : HydrogenBondAtoms} (hb : b.IsNonDegenerate) :
    Orthonormal ℝ b.conFrame := by
  have hn1 := norm_conAxisOne hb; have hn2 := norm_conAxisTwo hb
  have h12 := inner_conAxisOne_conAxisTwo hb
  have he0_norm : ‖b.conAxisZero‖ = 1 := by
    have hsq : ‖b.conAxisZero‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
      change (b.conAxisOne.ofLp ⨯₃ b.conAxisTwo.ofLp) ⬝ᵥ
        (b.conAxisOne.ofLp ⨯₃ b.conAxisTwo.ofLp) = 1
      have hd12 : b.conAxisOne.ofLp ⬝ᵥ b.conAxisTwo.ofLp = 0 := by
        simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using h12
      rw [cross_dot_cross, dot_self_ofLp_eq_one hn1, dot_self_ofLp_eq_one hn2,
        dotProduct_comm b.conAxisTwo.ofLp, hd12]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa using hsq)
  have h01 : ⟪b.conAxisZero, b.conAxisOne⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; exact dot_self_cross _ _
  have h02 : ⟪b.conAxisZero, b.conAxisTwo⟫_ℝ = 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]; exact dot_cross_self _ _
  have h10 : ⟪b.conAxisOne, b.conAxisZero⟫_ℝ = 0 := by rw [real_inner_comm]; exact h01
  have h20 : ⟪b.conAxisTwo, b.conAxisZero⟫_ℝ = 0 := by rw [real_inner_comm]; exact h02
  have h21 : ⟪b.conAxisTwo, b.conAxisOne⟫_ℝ = 0 := by rw [real_inner_comm]; exact h12
  rw [orthonormal_iff_ite]; intro i j
  fin_cases i <;> fin_cases j <;> simp [conFrame_zero, conFrame_one, conFrame_two,
    he0_norm, hn1, hn2, h01, h02, h12, h10, h20, h21]

/-- Orthonormal basis bundled from `b.conFrame` for a non-degenerate bond. -/
noncomputable def conFrameBasis {b : HydrogenBondAtoms} (hb : b.IsNonDegenerate) :
    OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) :=
  (basisOfOrthonormalOfCardEqFinrank (orthonormal_conFrame hb) (by simp)).toOrthonormalBasis
    (by rw [coe_basisOfOrthonormalOfCardEqFinrank]; exact orthonormal_conFrame hb)

@[simp]
private lemma conFrameBasis_apply {b : HydrogenBondAtoms} (hb : b.IsNonDegenerate) (i : Fin 3) :
    conFrameBasis hb i = b.conFrame i := by simp [conFrameBasis]

/-- The frame matrix `ofFrame (b.conFrame 0).ofLp (b.conFrame 1).ofLp` lies in `SO(3)`. -/
theorem ofFrame_conFrame_mem_specialOrthogonalGroup {b : HydrogenBondAtoms}
    (hb : b.IsNonDegenerate) :
    TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame (b.conFrame 0).ofLp (b.conFrame 1).ofLp ∈
      Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mem_iff]
  have hon := orthonormal_conFrame hb
  have h01 : (b.conFrame 0).ofLp ⬝ᵥ (b.conFrame 1).ofLp = 0 := by
    simpa [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] using
      orthonormal_iff_ite.mp hon 0 1
  exact ⟨dot_self_ofLp_eq_one (hon.1 0), dot_self_ofLp_eq_one (hon.1 1), h01⟩

/-- Every column `j` of `ofFrame (b.conFrame 0).ofLp (b.conFrame 1).ofLp` equals
`(b.conFrame j).ofLp`. -/
theorem ofFrame_conFrame_col {b : HydrogenBondAtoms} (hb : b.IsNonDegenerate) (j : Fin 3) :
    (TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame
        (b.conFrame 0).ofLp (b.conFrame 1).ofLp).col j = (b.conFrame j).ofLp := by
  fin_cases j
  · exact TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_zero _ _
  · exact TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_one _ _
  · change (TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame
      (b.conFrame 0).ofLp (b.conFrame 1).ofLp).col 2 = (b.conFrame 2).ofLp
    rw [TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_two, conFrame_zero, conFrame_one,
      conFrame_two, conAxisZero]
    change (b.conAxisOne.ofLp ⨯₃ b.conAxisTwo.ofLp) ⨯₃ b.conAxisOne.ofLp = b.conAxisTwo.ofLp
    have h21 : b.conAxisTwo.ofLp ⬝ᵥ b.conAxisOne.ofLp = 0 := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct] using inner_conAxisOne_conAxisTwo hb
    rw [cross_cross_eq_smul_sub_smul, dot_self_ofLp_eq_one (norm_conAxisOne hb), h21,
      one_smul, zero_smul, sub_zero]

/-- Unit O–H direction vector `‖H - O‖⁻¹ • (H - O)`. -/
noncomputable def unitOH (b : HydrogenBondAtoms) : EuclideanSpace ℝ (Fin 3) :=
  ‖b.hAtom - b.oAtom‖⁻¹ • (b.hAtom - b.oAtom)
/-- Definitional unfolding of `unitOH`. -/
theorem unitOH_def (b : HydrogenBondAtoms) :
    b.unitOH = ‖b.hAtom - b.oAtom‖⁻¹ • (b.hAtom - b.oAtom) := rfl

/-- `b.unitOH` has unit norm when `b` is non-degenerate. -/
theorem norm_unitOH {b : HydrogenBondAtoms} (hb : b.IsNonDegenerate) : ‖b.unitOH‖ = 1 :=
  norm_smul_inv_norm (sub_ne_zero.mpr hb.2.1)

/-- Signed N–C–O–H dihedral angle `χ = arg(⟪uHO, e₁⟫ + ⟪uHO, e₀⟫ i)`. -/
noncomputable def dihedralNCOH (b : HydrogenBondAtoms) : ℝ :=
  Complex.arg ((⟪b.unitOH, b.conFrame 1⟫_ℝ : ℂ) + (⟪b.unitOH, b.conFrame 0⟫_ℝ : ℂ) * Complex.I)
/-- Definitional unfolding of `dihedralNCOH`. -/
theorem dihedralNCOH_def (b : HydrogenBondAtoms) : b.dihedralNCOH =
    Complex.arg ((⟪b.unitOH, b.conFrame 1⟫_ℝ : ℂ) +
      (⟪b.unitOH, b.conFrame 0⟫_ℝ : ℂ) * Complex.I) := rfl

/-- Third frame coordinate `⟪uHO, e₂⟫` equals `cos ψ`. -/
theorem inner_unitOH_conFrame_two {b : HydrogenBondAtoms} (hb : b.IsNonDegenerate) :
    ⟪b.unitOH, b.conFrame 2⟫_ℝ = Real.cos b.angleCOH := by
  have hc : ‖b.cAtom - b.oAtom‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hb.1)
  have hh : ‖b.hAtom - b.oAtom‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hb.2.1)
  rw [angleCOH_def, InnerProductGeometry.cos_angle, unitOH_def, conFrame_two, conAxisTwo,
    inner_smul_left, inner_smul_right, real_inner_comm]
  simp only [starRingEnd_apply, star_trivial]; field_simp

private lemma inner_unitOH_frame_coords {b : HydrogenBondAtoms} (hb : b.IsNonDegenerate) :
    ⟪b.unitOH, b.conFrame 0⟫_ℝ = Real.sin b.angleCOH * Real.sin b.dihedralNCOH ∧
      ⟪b.unitOH, b.conFrame 1⟫_ℝ = Real.sin b.angleCOH * Real.cos b.dihedralNCOH := by
  have hu : ‖b.unitOH‖ ^ 2 = 1 := by rw [norm_unitOH hb, one_pow]
  have hsum_sq : ⟪b.unitOH, b.conFrame 0⟫_ℝ ^ 2 + ⟪b.unitOH, b.conFrame 1⟫_ℝ ^ 2 +
      ⟪b.unitOH, b.conFrame 2⟫_ℝ ^ 2 = 1 := by
    have hnorm := (conFrameBasis hb).sum_sq_norm_inner_right b.unitOH
    rw [hu, Fin.sum_univ_three] at hnorm
    simpa [conFrameBasis_apply, real_inner_comm, Real.norm_eq_abs, sq_abs] using hnorm
  rw [inner_unitOH_conFrame_two hb] at hsum_sq
  let z : ℂ := (⟪b.unitOH, b.conFrame 1⟫_ℝ : ℂ) + (⟪b.unitOH, b.conFrame 0⟫_ℝ : ℂ) * Complex.I
  have hzn : ‖z‖ = Real.sin b.angleCOH := by
    have hz_sq : ‖z‖ ^ 2 = ⟪b.unitOH, b.conFrame 1⟫_ℝ ^ 2 + ⟪b.unitOH, b.conFrame 0⟫_ℝ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]; simp [z]
    have htrig : Real.sin b.angleCOH ^ 2 =
        ⟪b.unitOH, b.conFrame 1⟫_ℝ ^ 2 + ⟪b.unitOH, b.conFrame 0⟫_ℝ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq b.angleCOH, hsum_sq]
    exact (sq_eq_sq₀ (norm_nonneg z) (InnerProductGeometry.sin_angle_nonneg _ _)).mp
      (hz_sq.trans htrig.symm)
  have hcos : Real.sin b.angleCOH * Real.cos b.dihedralNCOH = ⟪b.unitOH, b.conFrame 1⟫_ℝ := by
    rw [← hzn, dihedralNCOH_def]; simp [z]
  have hsin : Real.sin b.angleCOH * Real.sin b.dihedralNCOH = ⟪b.unitOH, b.conFrame 0⟫_ℝ := by
    rw [← hzn, dihedralNCOH_def]; simp [z]
  exact ⟨hsin.symm, hcos.symm⟩

/-- **Coordinate Representation Theorem (`§1.1`, Eq. (1))**: in the canonical C–O–N frame
`(e₀, e₁, e₂)`, the unit O–H vector has spherical coordinates `(angleCOH, dihedralNCOH)`. -/
theorem unitOH_eq_sphericalBond {b : HydrogenBondAtoms} (hb : b.IsNonDegenerate) :
    b.unitOH = (Real.sin b.angleCOH * Real.sin b.dihedralNCOH) • b.conFrame 0 +
      (Real.sin b.angleCOH * Real.cos b.dihedralNCOH) • b.conFrame 1 +
      Real.cos b.angleCOH • b.conFrame 2 := by
  obtain ⟨hc0, hc1⟩ := inner_unitOH_frame_coords hb
  have hrepr := (conFrameBasis hb).sum_repr' b.unitOH
  rw [Fin.sum_univ_three] at hrepr; simp only [conFrameBasis_apply] at hrepr
  rw [real_inner_comm b.unitOH (b.conFrame 0), real_inner_comm b.unitOH (b.conFrame 1),
    real_inner_comm b.unitOH (b.conFrame 2), hc0, hc1, inner_unitOH_conFrame_two hb] at hrepr
  exact hrepr.symm

/-- Matrix form of the Coordinate Representation Theorem. -/
theorem conFrame_mulVec_sphericalBondVec {b : HydrogenBondAtoms} (hb : b.IsNonDegenerate) :
    TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame (b.conFrame 0).ofLp (b.conFrame 1).ofLp *ᵥ
        (sphericalBondVec b.angleCOH b.dihedralNCOH).ofLp = b.unitOH.ofLp := by
  let F := TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame (b.conFrame 0).ofLp (b.conFrame 1).ofLp
  have hmul : F *ᵥ (sphericalBondVec b.angleCOH b.dihedralNCOH).ofLp =
      ∑ j : Fin 3, (sphericalBondVec b.angleCOH b.dihedralNCOH j) • F.col j := by
    ext i; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  rw [hmul, Fin.sum_univ_three, ofFrame_conFrame_col hb 0, ofFrame_conFrame_col hb 1,
    ofFrame_conFrame_col hb 2]
  simpa [sphericalBondVec_apply, add_assoc] using
    (congrArg WithLp.ofLp (unitOH_eq_sphericalBond hb)).symm

/-- Linear-isometry-equivalence form of the Coordinate Representation Theorem. -/
theorem toLinearIsometryEquiv_ofFrame_sphericalBondVec {b : HydrogenBondAtoms}
    (hb : b.IsNonDegenerate) : Matrix.UnitaryGroup.toLinearIsometryEquiv
      ⟨TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame (b.conFrame 0).ofLp (b.conFrame 1).ofLp,
        (ofFrame_conFrame_mem_specialOrthogonalGroup hb).1⟩
      (sphericalBondVec b.angleCOH b.dihedralNCOH) = b.unitOH := by
  rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, conFrame_mulVec_sphericalBondVec hb]

/-- In the C–O–N frame, `N - O` lies in the `(e₁, e₂)`-plane (`⟪N - O, e₀⟫ = 0`). -/
theorem inner_nAtom_sub_oAtom_conFrame_zero {b : HydrogenBondAtoms} (hb : b.IsNonDegenerate) :
    ⟪b.nAtom - b.oAtom, b.conFrame 0⟫_ℝ = 0 := by
  have hn : b.nAtom - b.oAtom =
      ‖b.nPerp‖ • b.conFrame 1 + ⟪b.nAtom - b.oAtom, b.conFrame 2⟫_ℝ • b.conFrame 2 := by
    rw [conFrame_one, conAxisOne, smul_smul,
      mul_inv_cancel₀ (norm_ne_zero_iff.mpr (nPerp_ne_zero hb)), one_smul, conFrame_two, nPerp]
    abel
  have h10 : ⟪b.conFrame 1, b.conFrame 0⟫_ℝ = 0 :=
    orthonormal_iff_ite.mp (orthonormal_conFrame hb) 1 0 |>.trans (by norm_num)
  have h20 : ⟪b.conFrame 2, b.conFrame 0⟫_ℝ = 0 :=
    orthonormal_iff_ite.mp (orthonormal_conFrame hb) 2 0 |>.trans (by norm_num)
  rw [hn, inner_add_left, real_inner_smul_left, real_inner_smul_left, h10, h20]; ring

/-- Expansion of `N - O` in the `(e₁, e₂)`-plane. -/
theorem nAtom_sub_oAtom_eq_conFrame {b : HydrogenBondAtoms} (hb : b.IsNonDegenerate) :
    b.nAtom - b.oAtom = ⟪b.nAtom - b.oAtom, b.conFrame 1⟫_ℝ • b.conFrame 1 +
      ⟪b.nAtom - b.oAtom, b.conFrame 2⟫_ℝ • b.conFrame 2 := by
  have hrepr := (conFrameBasis hb).sum_repr' (b.nAtom - b.oAtom)
  rw [Fin.sum_univ_three] at hrepr; simp only [conFrameBasis_apply] at hrepr
  rw [real_inner_comm (b.nAtom - b.oAtom) (b.conFrame 0),
    inner_nAtom_sub_oAtom_conFrame_zero hb, zero_smul, zero_add,
    real_inner_comm (b.nAtom - b.oAtom) (b.conFrame 1),
    real_inner_comm (b.nAtom - b.oAtom) (b.conFrame 2)] at hrepr
  exact hrepr.symm

/-- `SE(3)` rigid-motion action `(g, t) • b` on 4-atom hydrogen bond configurations. -/
noncomputable instance :
    SMul (Matrix.specialOrthogonalGroup (Fin 3) ℝ × EuclideanSpace ℝ (Fin 3))
      HydrogenBondAtoms where
  smul gt b :=
    let R := Matrix.UnitaryGroup.toLinearIsometryEquiv
      ⟨gt.1.1, Matrix.specialUnitaryGroup_le_unitaryGroup gt.1.2⟩
    { cAtom := R b.cAtom + gt.2, oAtom := R b.oAtom + gt.2,
      hAtom := R b.hAtom + gt.2, nAtom := R b.nAtom + gt.2 }

/-- Definitional unfolding of the `SE(3)` action on `HydrogenBondAtoms`. -/
theorem se3_smul_def (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (t : EuclideanSpace ℝ (Fin 3)) (b : HydrogenBondAtoms) :
    (g, t) • b =
      { cAtom := Matrix.UnitaryGroup.toLinearIsometryEquiv
          ⟨g.1, Matrix.specialUnitaryGroup_le_unitaryGroup g.2⟩ b.cAtom + t
        oAtom := Matrix.UnitaryGroup.toLinearIsometryEquiv
          ⟨g.1, Matrix.specialUnitaryGroup_le_unitaryGroup g.2⟩ b.oAtom + t
        hAtom := Matrix.UnitaryGroup.toLinearIsometryEquiv
          ⟨g.1, Matrix.specialUnitaryGroup_le_unitaryGroup g.2⟩ b.hAtom + t
        nAtom := Matrix.UnitaryGroup.toLinearIsometryEquiv
          ⟨g.1, Matrix.specialUnitaryGroup_le_unitaryGroup g.2⟩ b.nAtom + t } := rfl

/-- Identity element `(1, 0) ∈ SO(3) × ℝ³` acts trivially on `HydrogenBondAtoms`. -/
@[simp]
theorem se3_one_zero_smul (b : HydrogenBondAtoms) :
    ((1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ), (0 : EuclideanSpace ℝ (Fin 3))) • b = b := by
  have h1 : (⟨(1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ).1,
      Matrix.specialUnitaryGroup_le_unitaryGroup
        (1 : Matrix.specialOrthogonalGroup (Fin 3) ℝ).2⟩ : Matrix.unitaryGroup (Fin 3) ℝ) = 1 :=
    by ext i j; rfl
  rw [se3_smul_def, h1, map_one]; ext <;> simp

/-- Semidirect product composition law for the `SE(3)` action on `HydrogenBondAtoms`. -/
theorem se3_smul_smul (g₁ g₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (t₁ t₂ : EuclideanSpace ℝ (Fin 3)) (b : HydrogenBondAtoms) :
    (g₁, t₁) • ((g₂, t₂) • b) = (g₁ * g₂,
      Matrix.UnitaryGroup.toLinearIsometryEquiv
        ⟨g₁.1, Matrix.specialUnitaryGroup_le_unitaryGroup g₁.2⟩ t₂ + t₁) • b := by
  have hmul_app : ∀ x : EuclideanSpace ℝ (Fin 3),
      Matrix.UnitaryGroup.toLinearIsometryEquiv
          ⟨(g₁ * g₂).1, Matrix.specialUnitaryGroup_le_unitaryGroup (g₁ * g₂).2⟩ x =
        Matrix.UnitaryGroup.toLinearIsometryEquiv
          ⟨g₁.1, Matrix.specialUnitaryGroup_le_unitaryGroup g₁.2⟩
          (Matrix.UnitaryGroup.toLinearIsometryEquiv
            ⟨g₂.1, Matrix.specialUnitaryGroup_le_unitaryGroup g₂.2⟩ x) := by
    intro x
    simp only [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.mulVec_mulVec]
    rfl
  simp only [se3_smul_def, map_add, hmul_app]
  ext1 <;> dsimp only <;> abel

private lemma se3_sub_oAtom_cAtom (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (t : EuclideanSpace ℝ (Fin 3)) (b : HydrogenBondAtoms) :
    ((g, t) • b).cAtom - ((g, t) • b).oAtom = Matrix.UnitaryGroup.toLinearIsometryEquiv
      ⟨g.1, Matrix.specialUnitaryGroup_le_unitaryGroup g.2⟩ (b.cAtom - b.oAtom) := by
  rw [se3_smul_def, map_sub]; dsimp only; abel

private lemma se3_sub_oAtom_hAtom (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (t : EuclideanSpace ℝ (Fin 3)) (b : HydrogenBondAtoms) :
    ((g, t) • b).hAtom - ((g, t) • b).oAtom = Matrix.UnitaryGroup.toLinearIsometryEquiv
      ⟨g.1, Matrix.specialUnitaryGroup_le_unitaryGroup g.2⟩ (b.hAtom - b.oAtom) := by
  rw [se3_smul_def, map_sub]; dsimp only; abel

private lemma se3_sub_oAtom_nAtom (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (t : EuclideanSpace ℝ (Fin 3)) (b : HydrogenBondAtoms) :
    ((g, t) • b).nAtom - ((g, t) • b).oAtom = Matrix.UnitaryGroup.toLinearIsometryEquiv
      ⟨g.1, Matrix.specialUnitaryGroup_le_unitaryGroup g.2⟩ (b.nAtom - b.oAtom) := by
  rw [se3_smul_def, map_sub]; dsimp only; abel

private lemma se3_sub_hAtom_nAtom (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (t : EuclideanSpace ℝ (Fin 3)) (b : HydrogenBondAtoms) :
    ((g, t) • b).nAtom - ((g, t) • b).hAtom = Matrix.UnitaryGroup.toLinearIsometryEquiv
      ⟨g.1, Matrix.specialUnitaryGroup_le_unitaryGroup g.2⟩ (b.nAtom - b.hAtom) := by
  rw [se3_smul_def, map_sub]; dsimp only; abel

/-- `SE(3)` preserves `IsNonDegenerate`. -/
theorem isNonDegenerate_se3_iff (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (t : EuclideanSpace ℝ (Fin 3)) (b : HydrogenBondAtoms) :
    ((g, t) • b).IsNonDegenerate ↔ b.IsNonDegenerate := by
  let R := Matrix.UnitaryGroup.toLinearIsometryEquiv
    ⟨g.1, Matrix.specialUnitaryGroup_le_unitaryGroup g.2⟩
  have hcross : (((g, t) • b).cAtom - ((g, t) • b).oAtom).ofLp ⨯₃
      (((g, t) • b).nAtom - ((g, t) • b).oAtom).ofLp =
      g.1 *ᵥ ((b.cAtom - b.oAtom).ofLp ⨯₃ (b.nAtom - b.oAtom).ofLp) := by
    rw [se3_sub_oAtom_cAtom, se3_sub_oAtom_nAtom,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    exact Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup g.2 _ _
  have hmul_ne : g.1 *ᵥ ((b.cAtom - b.oAtom).ofLp ⨯₃ (b.nAtom - b.oAtom).ofLp) ≠ 0 ↔
      (b.cAtom - b.oAtom).ofLp ⨯₃ (b.nAtom - b.oAtom).ofLp ≠ 0 := by
    let v : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ((b.cAtom - b.oAtom).ofLp ⨯₃ (b.nAtom - b.oAtom).ofLp)
    have hv : R v = WithLp.toLp 2 (g.1 *ᵥ v.ofLp) :=
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply
        ⟨g.1, Matrix.specialUnitaryGroup_le_unitaryGroup g.2⟩ v
    exact ⟨fun h h0 ↦ h (by change g.1 *ᵥ v.ofLp = 0; rw [show v.ofLp = 0 from h0, mulVec_zero]),
      fun h h0 ↦ h (congrArg WithLp.ofLp (R.map_eq_zero_iff.mp (by rw [hv, h0]; rfl)))⟩
  rw [isNonDegenerate_def, isNonDegenerate_def, hcross, hmul_ne, se3_smul_def]; dsimp only
  simp only [ne_eq, add_left_inj, EmbeddingLike.apply_eq_iff_eq]

private lemma angle_map_lie (f : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (u v : EuclideanSpace ℝ (Fin 3)) :
    InnerProductGeometry.angle (f u) (f v) = InnerProductGeometry.angle u v :=
  f.toLinearIsometry.angle_map u v

/-- **Covariance of the C–O–N frame under `SE(3)`**. -/
theorem conFrame_se3_smul (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (t : EuclideanSpace ℝ (Fin 3)) (b : HydrogenBondAtoms) (i : Fin 3) :
    ((g, t) • b).conFrame i =
      Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨g.1, g.2.1⟩ (b.conFrame i) := by
  let R := Matrix.UnitaryGroup.toLinearIsometryEquiv
    ⟨g.1, Matrix.specialUnitaryGroup_le_unitaryGroup g.2⟩
  have h2 : ((g, t) • b).conAxisTwo = R b.conAxisTwo := by
    rw [conAxisTwo, se3_sub_oAtom_cAtom, R.norm_map, ← map_smul]; rfl
  have hp : ((g, t) • b).nPerp = R b.nPerp := by
    rw [nPerp, se3_sub_oAtom_nAtom, h2, R.inner_map_map, ← map_smul, ← map_sub]; rfl
  have h1 : ((g, t) • b).conAxisOne = R b.conAxisOne := by
    rw [conAxisOne, hp, R.norm_map, ← map_smul]; rfl
  have h0 : ((g, t) • b).conAxisZero = R b.conAxisZero := by
    rw [conAxisZero, h1, h2, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    change WithLp.toLp 2 ((g.1 *ᵥ b.conAxisOne.ofLp) ⨯₃ (g.1 *ᵥ b.conAxisTwo.ofLp)) =
      WithLp.toLp 2 (g.1 *ᵥ (b.conAxisOne.ofLp ⨯₃ b.conAxisTwo.ofLp))
    rw [Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup g.2]
  fin_cases i <;> first | exact h0 | exact h1 | exact h2

/-- Covariance of `unitOH` under `SE(3)`. -/
theorem unitOH_se3_smul (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (t : EuclideanSpace ℝ (Fin 3)) (b : HydrogenBondAtoms) :
    ((g, t) • b).unitOH = Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨g.1, g.2.1⟩ b.unitOH := by
  let R := Matrix.UnitaryGroup.toLinearIsometryEquiv
    ⟨g.1, Matrix.specialUnitaryGroup_le_unitaryGroup g.2⟩
  rw [unitOH_def, se3_sub_oAtom_hAtom, R.norm_map, ← map_smul]; rfl

/-- `SE(3)` invariance of C–O bond length. -/
theorem bondLengthCO_se3_smul (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (t : EuclideanSpace ℝ (Fin 3)) (b : HydrogenBondAtoms) :
    ((g, t) • b).bondLengthCO = b.bondLengthCO := by
  rw [bondLengthCO_def, se3_sub_oAtom_cAtom, LinearIsometryEquiv.norm_map]; rfl

/-- `SE(3)` invariance of O–H bond length `δ`. -/
theorem bondLengthOH_se3_smul (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (t : EuclideanSpace ℝ (Fin 3)) (b : HydrogenBondAtoms) :
    ((g, t) • b).bondLengthOH = b.bondLengthOH := by
  rw [bondLengthOH_def, se3_sub_oAtom_hAtom, LinearIsometryEquiv.norm_map]; rfl

/-- `SE(3)` invariance of H–N bond length. -/
theorem bondLengthHN_se3_smul (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (t : EuclideanSpace ℝ (Fin 3)) (b : HydrogenBondAtoms) :
    ((g, t) • b).bondLengthHN = b.bondLengthHN := by
  rw [bondLengthHN_def, se3_sub_hAtom_nAtom, LinearIsometryEquiv.norm_map]; rfl

/-- `SE(3)` invariance of C–O–H angle `ψ`. -/
theorem angleCOH_se3_smul (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (t : EuclideanSpace ℝ (Fin 3)) (b : HydrogenBondAtoms) :
    ((g, t) • b).angleCOH = b.angleCOH := by
  rw [angleCOH_def, se3_sub_oAtom_cAtom, se3_sub_oAtom_hAtom, angle_map_lie]; rfl

/-- `SE(3)` invariance of N–H–O angle `θ`. -/
theorem angleNHO_se3_smul (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (t : EuclideanSpace ℝ (Fin 3)) (b : HydrogenBondAtoms) :
    ((g, t) • b).angleNHO = b.angleNHO := by
  let R := Matrix.UnitaryGroup.toLinearIsometryEquiv
    ⟨g.1, Matrix.specialUnitaryGroup_le_unitaryGroup g.2⟩
  have ho : ((g, t) • b).oAtom - ((g, t) • b).hAtom = R (b.oAtom - b.hAtom) := by
    rw [se3_smul_def, map_sub]; dsimp only; abel
  rw [angleNHO_def, se3_sub_hAtom_nAtom, ho, angle_map_lie]; rfl

/-- `SE(3)` invariance of signed dihedral angle `χ`. -/
theorem dihedralNCOH_se3_smul (g : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (t : EuclideanSpace ℝ (Fin 3)) (b : HydrogenBondAtoms) :
    ((g, t) • b).dihedralNCOH = b.dihedralNCOH := by
  let R := Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨g.1, g.2.1⟩
  rw [dihedralNCOH_def, unitOH_se3_smul, conFrame_se3_smul, conFrame_se3_smul,
    LinearIsometryEquiv.inner_map_map R b.unitOH (b.conFrame 1),
    LinearIsometryEquiv.inner_map_map R b.unitOH (b.conFrame 0)]; rfl

private lemma rigid_diff_add {R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    {x₁ o₁ x₂ o₂ : EuclideanSpace ℝ (Fin 3)} (h : R (x₁ - o₁) = x₂ - o₂) :
    R x₁ + (o₂ - R o₁) = x₂ := by
  calc R x₁ + (o₂ - R o₁) = R (x₁ - o₁) + o₂ := by rw [map_sub]; abel
    _ = (x₂ - o₂) + o₂ := by rw [h]
    _ = x₂ := by abel

/-- **Orbit uniqueness under `SE(3)`**: two non-degenerate configurations with identical
`bondLengthCO`, `bondLengthOH`, `angleCOH`, `dihedralNCOH`, and local `(e₁, e₂)` coordinates of
`N - O` are related by a unique rigid motion `(g, t) ∈ SO(3) × ℝ³`. -/
theorem existsUnique_se3_of_eq_internal {b₁ b₂ : HydrogenBondAtoms}
    (hb₁ : b₁.IsNonDegenerate) (hb₂ : b₂.IsNonDegenerate)
    (hdCO : b₁.bondLengthCO = b₂.bondLengthCO) (hδ : b₁.bondLengthOH = b₂.bondLengthOH)
    (hψ : b₁.angleCOH = b₂.angleCOH) (hχ : b₁.dihedralNCOH = b₂.dihedralNCOH)
    (hn₁ : ⟪b₁.nAtom - b₁.oAtom, b₁.conFrame 1⟫_ℝ = ⟪b₂.nAtom - b₂.oAtom, b₂.conFrame 1⟫_ℝ)
    (hn₂ : ⟪b₁.nAtom - b₁.oAtom, b₁.conFrame 2⟫_ℝ = ⟪b₂.nAtom - b₂.oAtom, b₂.conFrame 2⟫_ℝ) :
    ∃! gt : Matrix.specialOrthogonalGroup (Fin 3) ℝ × EuclideanSpace ℝ (Fin 3),
      gt • b₁ = b₂ := by
  let F₁ := TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame
    (b₁.conFrame 0).ofLp (b₁.conFrame 1).ofLp
  let F₂ := TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame
    (b₂.conFrame 0).ofLp (b₂.conFrame 1).ofLp
  let g₁ : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    ⟨F₁, ofFrame_conFrame_mem_specialOrthogonalGroup hb₁⟩
  let g₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    ⟨F₂, ofFrame_conFrame_mem_specialOrthogonalGroup hb₂⟩
  let g := g₂ * g₁⁻¹
  let R := Matrix.UnitaryGroup.toLinearIsometryEquiv
    ⟨g.1, Matrix.specialUnitaryGroup_le_unitaryGroup g.2⟩
  let t : EuclideanSpace ℝ (Fin 3) := b₂.oAtom - R b₁.oAtom
  have hF_mul : g.1 * F₁ = F₂ := by
    change (g * g₁).1 = g₂.1; rw [show g * g₁ = g₂ from inv_mul_cancel_right g₂ g₁]
  have hR_frame : ∀ j : Fin 3, R (b₁.conFrame j) = b₂.conFrame j := fun j ↦ by
    rw [show R = Matrix.UnitaryGroup.toLinearIsometryEquiv
      ⟨g.1, Matrix.specialUnitaryGroup_le_unitaryGroup g.2⟩ from rfl,
      Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    apply (WithLp.equiv 2 (Fin 3 → ℝ)).injective
    change g.1 *ᵥ (b₁.conFrame j).ofLp = (b₂.conFrame j).ofLp
    rw [← ofFrame_conFrame_col hb₁ j, ← ofFrame_conFrame_col hb₂ j,
      ← Matrix.col_mul_eq_mulVec_col, hF_mul]
  refine ⟨(g, t), ?_, ?_⟩
  · have hc₁ : b₁.cAtom - b₁.oAtom = b₁.bondLengthCO • b₁.conFrame 2 := by
      rw [bondLengthCO_def, conFrame_two, conAxisTwo, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hb₁.1)), one_smul]
    have hc₂ : b₂.cAtom - b₂.oAtom = b₂.bondLengthCO • b₂.conFrame 2 := by
      rw [bondLengthCO_def, conFrame_two, conAxisTwo, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hb₂.1)), one_smul]
    have hh₁ : b₁.hAtom - b₁.oAtom = b₁.bondLengthOH • b₁.unitOH := by
      rw [bondLengthOH_def, unitOH_def, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hb₁.2.1)), one_smul]
    have hh₂ : b₂.hAtom - b₂.oAtom = b₂.bondLengthOH • b₂.unitOH := by
      rw [bondLengthOH_def, unitOH_def, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hb₂.2.1)), one_smul]
    have hRu : R b₁.unitOH = b₂.unitOH := by
      rw [unitOH_eq_sphericalBond hb₁, unitOH_eq_sphericalBond hb₂, map_add, map_add,
        map_smul, map_smul, map_smul, hR_frame 0, hR_frame 1, hR_frame 2, hψ, hχ]
    ext1
    · exact rigid_diff_add (by rw [hc₁, hc₂, map_smul, hR_frame 2, hdCO])
    · change R b₁.oAtom + (b₂.oAtom - R b₁.oAtom) = b₂.oAtom; abel
    · exact rigid_diff_add (by rw [hh₁, hh₂, map_smul, hRu, hδ])
    · exact rigid_diff_add (by
        rw [nAtom_sub_oAtom_eq_conFrame hb₁, nAtom_sub_oAtom_eq_conFrame hb₂, map_add,
          map_smul, map_smul, hR_frame 1, hR_frame 2, hn₁, hn₂])
  · rintro ⟨g', t'⟩ hgt'
    have ho' : Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨g'.1, g'.2.1⟩ b₁.oAtom + t' =
        b₂.oAtom := congrArg oAtom hgt'
    have hg'_mul : g'.1 * F₁ = F₂ := by
      refine Matrix.ext_col fun j ↦ ?_
      rw [Matrix.col_mul_eq_mulVec_col, ofFrame_conFrame_col hb₁ j, ofFrame_conFrame_col hb₂ j]
      have hframe : Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨g'.1, g'.2.1⟩ (b₁.conFrame j) =
          b₂.conFrame j := by rw [← conFrame_se3_smul g' t' b₁ j, hgt']
      simpa [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply] using congrArg WithLp.ofLp hframe
    have hg'_eq : g' = g := eq_mul_inv_of_mul_eq (Subtype.ext hg'_mul)
    subst hg'_eq
    ext1
    · rfl
    · change t' = b₂.oAtom - R b₁.oAtom; rw [← ho']; abel

end HydrogenBondAtoms

/-- Concrete non-collinear, non-planar 4-atom hydrogen bond witness `(C, O, H, N)`:
`C = (0, 0, 1)`, `O = (0, 0, 0)`, `H = (1, 0, 0)`, `N = (0, 1, 0)`. -/
noncomputable def hbondWitness : HydrogenBondAtoms where
  cAtom := WithLp.toLp 2 ![0, 0, 1]
  oAtom := 0
  hAtom := WithLp.toLp 2 ![1, 0, 0]
  nAtom := WithLp.toLp 2 ![0, 1, 0]

/-- `hbondWitness` is non-degenerate. -/
theorem hbondWitness_isNonDegenerate : hbondWitness.IsNonDegenerate := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h
    simp [hbondWitness] at h2
  · intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simp [hbondWitness] at h0
  · intro h; have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simp [hbondWitness] at h0
  · intro h; have h0 := congrFun h 0; simp [hbondWitness, cross_apply] at h0

/-- C–O and O–H bond lengths of `hbondWitness` equal `1`, and H–N bond length equals `√2`. -/
theorem hbondWitness_bondLengths :
    hbondWitness.bondLengthCO = 1 ∧ hbondWitness.bondLengthOH = 1 ∧
      hbondWitness.bondLengthHN = Real.sqrt 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have hsq : hbondWitness.bondLengthCO ^ 2 = 1 ^ 2 := by
      rw [HydrogenBondAtoms.bondLengthCO_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [hbondWitness]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  · have hsq : hbondWitness.bondLengthOH ^ 2 = 1 ^ 2 := by
      rw [HydrogenBondAtoms.bondLengthOH_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [hbondWitness]
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  · have hsq : hbondWitness.bondLengthHN ^ 2 = Real.sqrt 2 ^ 2 := by
      rw [HydrogenBondAtoms.bondLengthHN_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
        Real.sq_sqrt zero_le_two]
      simp [hbondWitness]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp hsq

/-- C–O–H angle `ψ` of `hbondWitness` equals `π / 2`. -/
theorem hbondWitness_angleCOH : hbondWitness.angleCOH = Real.pi / 2 := by
  rw [HydrogenBondAtoms.angleCOH_def,
    ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two,
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
  simp [hbondWitness]

/-- Dihedral angle `χ` of `hbondWitness` equals `π / 2`. -/
theorem hbondWitness_dihedralNCOH : hbondWitness.dihedralNCOH = Real.pi / 2 := by
  obtain ⟨hco, hoh, _⟩ := hbondWitness_bondLengths
  have he2 : hbondWitness.conFrame 2 = WithLp.toLp 2 ![0, 0, 1] := by
    rw [HydrogenBondAtoms.conFrame_two, HydrogenBondAtoms.conAxisTwo,
      show ‖hbondWitness.cAtom - hbondWitness.oAtom‖ = 1 from hco, inv_one, one_smul]
    simp [hbondWitness]
  have hnperp : hbondWitness.nPerp = WithLp.toLp 2 ![0, 1, 0] := by
    have hdot : ⟪hbondWitness.nAtom - hbondWitness.oAtom, hbondWitness.conAxisTwo⟫_ℝ = 0 := by
      rw [show hbondWitness.conAxisTwo = WithLp.toLp 2 ![0, 0, 1] from he2,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
      simp [hbondWitness]
    rw [HydrogenBondAtoms.nPerp, hdot, zero_smul, sub_zero]; simp [hbondWitness]
  have he1 : hbondWitness.conFrame 1 = WithLp.toLp 2 ![0, 1, 0] := by
    have hnorm : ‖hbondWitness.nPerp‖ = 1 := by
      have hsq : ‖hbondWitness.nPerp‖ ^ 2 = 1 ^ 2 := by
        rw [hnperp, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; simp
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    rw [HydrogenBondAtoms.conFrame_one, HydrogenBondAtoms.conAxisOne, hnorm, inv_one, one_smul,
      hnperp]
  have he0 : hbondWitness.conFrame 0 = WithLp.toLp 2 ![1, 0, 0] := by
    rw [HydrogenBondAtoms.conFrame_zero, HydrogenBondAtoms.conAxisZero]
    change WithLp.toLp 2 ((hbondWitness.conFrame 1).ofLp ⨯₃ (hbondWitness.conFrame 2).ofLp) =
      WithLp.toLp 2 ![1, 0, 0]
    rw [he1, he2]; ext i; fin_cases i <;> simp [cross_apply]
  have hu : hbondWitness.unitOH = WithLp.toLp 2 ![1, 0, 0] := by
    rw [HydrogenBondAtoms.unitOH_def,
      show ‖hbondWitness.hAtom - hbondWitness.oAtom‖ = 1 from hoh, inv_one, one_smul]
    simp [hbondWitness]
  have hi1 : ⟪hbondWitness.unitOH, hbondWitness.conFrame 1⟫_ℝ = 0 := by
    rw [hu, he1, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three]
    simp
  have hi0 : ⟪hbondWitness.unitOH, hbondWitness.conFrame 0⟫_ℝ = 1 := by
    rw [hu, he0, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_three]
    simp
  rw [HydrogenBondAtoms.dihedralNCOH_def, hi1, hi0]; simp

/-- N–H–O angle `θ` of `hbondWitness` equals `π / 4`. -/
theorem hbondWitness_angleNHO : hbondWitness.angleNHO = Real.pi / 4 := by
  obtain ⟨_, hoh, hnh⟩ := hbondWitness_bondLengths
  rw [HydrogenBondAtoms.angleNHO_def, InnerProductGeometry.angle]
  have hinner : ⟪hbondWitness.nAtom - hbondWitness.hAtom,
      hbondWitness.oAtom - hbondWitness.hAtom⟫_ℝ = 1 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_three]
    simp [hbondWitness]
  have hnh' : ‖hbondWitness.nAtom - hbondWitness.hAtom‖ = Real.sqrt 2 := hnh
  have hoh' : ‖hbondWitness.oAtom - hbondWitness.hAtom‖ = 1 := by rw [norm_sub_rev]; exact hoh
  rw [hinner, hnh', hoh', mul_one, show (1 : ℝ) / Real.sqrt 2 = Real.cos (Real.pi / 4) by
    rw [Real.cos_pi_div_four, div_eq_div_iff (Real.sqrt_ne_zero'.mpr zero_lt_two) two_ne_zero]
    nlinarith [Real.sq_sqrt zero_le_two]]
  exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])

/-- `hbondWitness` is non-planar: `(C - O, N - O, H - O)` has nonzero determinant. -/
theorem hbondWitness_nonCoplanar :
    (Matrix.of ![(hbondWitness.cAtom - hbondWitness.oAtom).ofLp,
      (hbondWitness.nAtom - hbondWitness.oAtom).ofLp,
      (hbondWitness.hAtom - hbondWitness.oAtom).ofLp]).det ≠ 0 := by
  rw [Matrix.det_fin_three]; simp [hbondWitness]

/-! ### 3. Spherical Angular Separation (`§4.1`) -/

section AngularSeparation

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Spherical angular separation `arccos ⟪x, y⟫` between unit vectors `x, y ∈ S(0, 1)`. -/
noncomputable def angularSeparation (x y : sphere (0 : E) 1) : ℝ := Real.arccos ⟪(x : E), (y : E)⟫_ℝ
/-- Definitional unfolding of `angularSeparation`. -/
theorem angularSeparation_def (x y : sphere (0 : E) 1) :
    angularSeparation x y = Real.arccos ⟪(x : E), (y : E)⟫_ℝ := rfl

/-- `angularSeparation x y` coincides with `InnerProductGeometry.angle` of the ambient vectors. -/
theorem angularSeparation_eq_angle (x y : sphere (0 : E) 1) :
    angularSeparation x y = InnerProductGeometry.angle (x : E) (y : E) := by
  rw [angularSeparation_def, InnerProductGeometry.angle, mem_sphere_zero_iff_norm.mp x.2,
    mem_sphere_zero_iff_norm.mp y.2, one_mul, div_one]

/-- Cosine of the angular separation equals the inner product `⟪x, y⟫`. -/
theorem cos_angularSeparation (x y : sphere (0 : E) 1) :
    Real.cos (angularSeparation x y) = ⟪(x : E), (y : E)⟫_ℝ := by
  have habs : |⟪(x : E), (y : E)⟫_ℝ| ≤ 1 := by
    simpa [mem_sphere_zero_iff_norm.mp x.2, mem_sphere_zero_iff_norm.mp y.2] using
      abs_real_inner_le_norm (x : E) (y : E)
  rw [angularSeparation_def, Real.cos_arccos (abs_le.mp habs).1 (abs_le.mp habs).2]

/-- Angular separation is nonnegative. -/
theorem angularSeparation_nonneg (x y : sphere (0 : E) 1) : 0 ≤ angularSeparation x y :=
  Real.arccos_nonneg _
/-- Angular separation is at most `π`. -/
theorem angularSeparation_le_pi (x y : sphere (0 : E) 1) : angularSeparation x y ≤ Real.pi :=
  Real.arccos_le_pi _
/-- Symmetry of angular separation. -/
theorem angularSeparation_symm (x y : sphere (0 : E) 1) :
    angularSeparation x y = angularSeparation y x := by
  simp only [angularSeparation_def, real_inner_comm]

/-- Angular separation vanishes if and only if the two sphere points are equal. -/
theorem angularSeparation_eq_zero_iff (x y : sphere (0 : E) 1) :
    angularSeparation x y = 0 ↔ x = y := by
  rw [angularSeparation_eq_angle, InnerProductGeometry.angle_eq_zero_iff]
  have hx : (x : E) ≠ 0 := ne_zero_of_mem_sphere one_ne_zero x
  refine ⟨fun ⟨_, r, hr, hry⟩ ↦ Subtype.ext ?_, fun h ↦ ⟨hx, 1, one_pos, by simp [h]⟩⟩
  have hnorm := congrArg norm hry
  rw [mem_sphere_zero_iff_norm.mp y.2, norm_smul, Real.norm_of_nonneg hr.le,
    mem_sphere_zero_iff_norm.mp x.2, mul_one] at hnorm
  rw [hry, ← hnorm, one_smul]

/-- Angular separation of a sphere point from itself is `0`. -/
@[simp, grind =]
theorem angularSeparation_self (x : sphere (0 : E) 1) : angularSeparation x x = 0 :=
  (angularSeparation_eq_zero_iff x x).mpr rfl

/-- Angular separation between antipodal points on the unit sphere is `π`. -/
@[simp, grind =]
theorem angularSeparation_neg_self (x : sphere (0 : E) 1) :
    angularSeparation x (-x) = Real.pi := by
  rw [angularSeparation_eq_angle]
  exact InnerProductGeometry.angle_self_neg_of_ne_zero (ne_zero_of_mem_sphere one_ne_zero x)

/-- Linear isometric equivalences preserve `angularSeparation`. -/
theorem angularSeparation_linearIsometryEquiv (f : E ≃ₗᵢ[ℝ] F) (x y : sphere (0 : E) 1) :
    angularSeparation ⟨f x, by simp⟩ ⟨f y, by simp⟩ = angularSeparation x y := by
  simp only [angularSeparation_def, f.inner_map_map]

/-- Chordal distance formula `‖x - y‖ = 2 * sin (angularSeparation x y / 2)`. -/
theorem norm_sub_eq_two_mul_sin_half_angularSeparation (x y : sphere (0 : E) 1) :
    ‖(x : E) - (y : E)‖ = 2 * Real.sin (angularSeparation x y / 2) := by
  have hsin_nonneg : 0 ≤ Real.sin (angularSeparation x y / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (div_nonneg (angularSeparation_nonneg x y) zero_le_two)
      (by linarith [angularSeparation_le_pi x y, Real.pi_pos])
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg two_pos.le hsin_nonneg), norm_sub_sq_real,
    mem_sphere_zero_iff_norm.mp x.2, mem_sphere_zero_iff_norm.mp y.2, ← cos_angularSeparation x y]
  have hcos : Real.cos (angularSeparation x y) =
      1 - 2 * Real.sin (angularSeparation x y / 2) ^ 2 := by
    conv_lhs => rw [show angularSeparation x y = 2 * (angularSeparation x y / 2) by ring,
      Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (angularSeparation x y / 2)]
  rw [hcos]; ring

end AngularSeparation

/-! ### 4. Schmidt-Net Equal-Area Projection (`§4.4`) -/

/-- Schmidt-net equal-area projection `2 sin(ψ / 2) (cos χ, sin χ)` onto the disc of radius `2`. -/
noncomputable def schmidtNetProj (ψ χ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2 * Real.sin (ψ / 2) * Real.cos χ, 2 * Real.sin (ψ / 2) * Real.sin χ]
/-- Definitional unfolding of `schmidtNetProj`. -/
theorem schmidtNetProj_def (ψ χ : ℝ) : schmidtNetProj ψ χ =
    WithLp.toLp 2 ![2 * Real.sin (ψ / 2) * Real.cos χ, 2 * Real.sin (ψ / 2) * Real.sin χ] := rfl
/-- Coordinate evaluation of `schmidtNetProj`. -/
@[simp, grind =]
theorem schmidtNetProj_apply (ψ χ : ℝ) (i : Fin 2) : schmidtNetProj ψ χ i =
    ![2 * Real.sin (ψ / 2) * Real.cos χ, 2 * Real.sin (ψ / 2) * Real.sin χ] i := rfl

/-- Squared Euclidean norm of `schmidtNetProj ψ χ` equals `2 * (1 - cos ψ)`. -/
theorem norm_sq_schmidtNetProj (ψ χ : ℝ) : ‖schmidtNetProj ψ χ‖ ^ 2 = 2 * (1 - Real.cos ψ) := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [schmidtNetProj_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hcos : Real.cos ψ = 1 - 2 * Real.sin (ψ / 2) ^ 2 := by
    conv_lhs => rw [show ψ = 2 * (ψ / 2) by ring, Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq (ψ / 2)]
  rw [hcos]; linear_combination 4 * (Real.sin (ψ / 2)) ^ 2 * Real.sin_sq_add_cos_sq χ

/-- Euclidean norm of `schmidtNetProj ψ χ` equals `2 * |sin (ψ / 2)|`. -/
theorem norm_schmidtNetProj (ψ χ : ℝ) : ‖schmidtNetProj ψ χ‖ = 2 * |Real.sin (ψ / 2)| :=
  (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two (abs_nonneg _))).mp <| by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [schmidtNetProj_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [show (2 * |Real.sin (ψ / 2)|) ^ 2 = 4 * Real.sin (ψ / 2) ^ 2 by rw [mul_pow, sq_abs]; ring]
    linear_combination 4 * (Real.sin (ψ / 2)) ^ 2 * Real.sin_sq_add_cos_sq χ

/-- Euclidean norm of `schmidtNetProj ψ χ` is at most `2`. -/
theorem norm_schmidtNetProj_le_two (ψ χ : ℝ) : ‖schmidtNetProj ψ χ‖ ≤ 2 := by
  rw [norm_schmidtNetProj]; linarith [Real.abs_sin_le_one (ψ / 2)]

/-- Every point in the image of `schmidtNetProj` lies in the closed disc of radius `2` in `ℝ²`. -/
theorem schmidtNetProj_mem_closedBall (ψ χ : ℝ) :
    schmidtNetProj ψ χ ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 :=
  mem_closedBall_zero_iff.mpr (norm_schmidtNetProj_le_two ψ χ)

/-- Injectivity of `schmidtNetProj` on `Ioo 0 π ×ˢ Ico 0 (2 * π)`. -/
theorem injOn_schmidtNetProj : Set.InjOn (fun p : ℝ × ℝ ↦ schmidtNetProj p.1 p.2)
    (Set.Ioo 0 Real.pi ×ˢ Set.Ico 0 (2 * Real.pi)) := by
  rintro ⟨ψ₁, χ₁⟩ ⟨hψ₁, hχ₁⟩ ⟨ψ₂, χ₂⟩ ⟨hψ₂, hχ₂⟩ heq
  dsimp only at heq hψ₁ hχ₁ hψ₂ hχ₂
  have hnorm_sq : ‖schmidtNetProj ψ₁ χ₁‖ ^ 2 = ‖schmidtNetProj ψ₂ χ₂‖ ^ 2 := by rw [heq]
  rw [norm_sq_schmidtNetProj, norm_sq_schmidtNetProj] at hnorm_sq
  have hψ : ψ₁ = ψ₂ :=
    Real.injOn_cos ⟨hψ₁.1.le, hψ₁.2.le⟩ ⟨hψ₂.1.le, hψ₂.2.le⟩ (by linarith)
  subst hψ
  have hs := Real.sin_pos_of_pos_of_lt_pi (div_pos hψ₁.1 two_pos)
    (by linarith [hψ₁.2, Real.pi_pos])
  have hsin_pos : 0 < 2 * Real.sin (ψ₁ / 2) := by positivity
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
  simp only [schmidtNetProj_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact Prod.ext rfl (eq_of_sin_cos_Ico hχ₁ hχ₂
    (mul_left_cancel₀ hsin_pos.ne' h1) (mul_left_cancel₀ hsin_pos.ne' h0))

/-- Surjectivity of `schmidtNetProj` from `Icc 0 π ×ˢ Ico 0 (2 * π)` onto the disc of radius `2`. -/
theorem surjOn_schmidtNetProj : Set.SurjOn (fun p : ℝ × ℝ ↦ schmidtNetProj p.1 p.2)
    (Set.Icc 0 Real.pi ×ˢ Set.Ico 0 (2 * Real.pi))
    (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) := by
  intro y hy; rw [mem_closedBall_zero_iff] at hy
  let r := ‖y‖
  have hr_div_mem : r / 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [norm_nonneg y], by linarith⟩
  let ψ : ℝ := 2 * Real.arcsin (r / 2)
  have hψ_mem : ψ ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [Real.arcsin_nonneg.mpr (by linarith [norm_nonneg y] : 0 ≤ r / 2)],
     by linarith [Real.arcsin_le_pi_div_two (r / 2)]⟩
  have hsin_half : 2 * Real.sin (ψ / 2) = r := by
    rw [show ψ / 2 = Real.arcsin (r / 2) by simp [ψ], Real.sin_arcsin hr_div_mem.1 hr_div_mem.2]
    ring
  have hab : (2 * Real.sin (ψ / 2)) ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
    rw [hsin_half]; simpa [r, Fin.sum_univ_two] using EuclideanSpace.real_norm_sq_eq y
  obtain ⟨χ₀, hχ₀, h0, h1⟩ := trig_pair_of_norm_sq_eq (hsin_half.symm ▸ norm_nonneg y) hab
  obtain ⟨χ, hχ, hsχ, hcχ⟩ := wrap_Ioc_to_Ico hχ₀
  refine ⟨(ψ, χ), ⟨hψ_mem, hχ⟩, ?_⟩
  ext i; fin_cases i <;> simp [schmidtNetProj_apply, hsχ, hcχ, h0, h1]

/-- Colatitude partial derivative `∂_ψ schmidtNetProj ψ χ`. -/
noncomputable def schmidtNetProjDPsi (ψ χ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (ψ / 2) * Real.cos χ, Real.cos (ψ / 2) * Real.sin χ]
/-- Longitude partial derivative `∂_χ schmidtNetProj ψ χ`. -/
noncomputable def schmidtNetProjDChi (ψ χ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-(2 * Real.sin (ψ / 2) * Real.sin χ), 2 * Real.sin (ψ / 2) * Real.cos χ]

/-- Uncurried Schmidt-net map on `WithLp 2 (ℝ × ℝ)`. -/
noncomputable def schmidtNetMap (p : WithLp 2 (ℝ × ℝ)) : EuclideanSpace ℝ (Fin 2) :=
  schmidtNetProj (WithLp.ofLp p).1 (WithLp.ofLp p).2
/-- Definitional unfolding of `schmidtNetMap`. -/
theorem schmidtNetMap_def (p : WithLp 2 (ℝ × ℝ)) :
    schmidtNetMap p = schmidtNetProj (WithLp.ofLp p).1 (WithLp.ofLp p).2 := rfl
/-- Evaluation of `schmidtNetMap`. -/
@[simp, grind =]
theorem schmidtNetMap_apply (p : WithLp 2 (ℝ × ℝ)) :
    schmidtNetMap p = schmidtNetProj (WithLp.ofLp p).1 (WithLp.ofLp p).2 := rfl

/-- Fréchet derivative of `schmidtNetMap` at `p : WithLp 2 (ℝ × ℝ)`. -/
theorem hasFDerivAt_schmidtNetMap (p : WithLp 2 (ℝ × ℝ)) : HasFDerivAt schmidtNetMap
    ((WithLp.fstL 2 ℝ ℝ ℝ).smulRight (schmidtNetProjDPsi (WithLp.ofLp p).1 (WithLp.ofLp p).2) +
      (WithLp.sndL 2 ℝ ℝ ℝ).smulRight
        (schmidtNetProjDChi (WithLp.ofLp p).1 (WithLp.ofLp p).2)) p := by
  set ψ := (WithLp.ofLp p).1; set χ := (WithLp.ofLp p).2
  have h1 : HasFDerivAt (fun q : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp q).1)
      (WithLp.fstL 2 ℝ ℝ ℝ) p := (WithLp.fstL 2 ℝ ℝ ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun q : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp q).2)
      (WithLp.sndL 2 ℝ ℝ ℝ) p := (WithLp.sndL 2 ℝ ℝ ℝ).hasFDerivAt
  have hhalf : HasFDerivAt (fun q : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp q).1 * (2 : ℝ)⁻¹)
      ((2 : ℝ)⁻¹ • WithLp.fstL 2 ℝ ℝ ℝ) p := by
    simpa [smul_eq_mul, mul_comm] using h1.mul_const (2 : ℝ)⁻¹
  have hsin_half := ((Real.hasDerivAt_sin (ψ * (2 : ℝ)⁻¹)).comp_hasFDerivAt p hhalf).const_mul 2
  have hc2 := (Real.hasDerivAt_cos χ).comp_hasFDerivAt p h2
  have hs2 := (Real.hasDerivAt_sin χ).comp_hasFDerivAt p h2
  have hsum := ((hsin_half.mul hc2).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
    ((hsin_half.mul hs2).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  have hfn : (fun q : WithLp 2 (ℝ × ℝ) ↦
      (2 * Real.sin ((WithLp.ofLp q).1 * (2 : ℝ)⁻¹) * Real.cos (WithLp.ofLp q).2) •
          EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (2 * Real.sin ((WithLp.ofLp q).1 * (2 : ℝ)⁻¹) * Real.sin (WithLp.ofLp q).2) •
          EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = schmidtNetMap := by
    ext q i; fin_cases i <;>
      simp [schmidtNetMap, schmidtNetProj, EuclideanSpace.single, div_eq_mul_inv]
  have hd :
      (((2 * Real.sin (ψ * (2 : ℝ)⁻¹)) • (-Real.sin χ • WithLp.sndL 2 ℝ ℝ ℝ) +
          Real.cos χ • ((2 : ℝ) • (Real.cos (ψ * (2 : ℝ)⁻¹) •
            ((2 : ℝ)⁻¹ • WithLp.fstL 2 ℝ ℝ ℝ)))).smulRight
          (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
        ((2 * Real.sin (ψ * (2 : ℝ)⁻¹)) • (Real.cos χ • WithLp.sndL 2 ℝ ℝ ℝ) +
          Real.sin χ • ((2 : ℝ) • (Real.cos (ψ * (2 : ℝ)⁻¹) •
            ((2 : ℝ)⁻¹ • WithLp.fstL 2 ℝ ℝ ℝ)))).smulRight
          (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))) =
      (WithLp.fstL 2 ℝ ℝ ℝ).smulRight (schmidtNetProjDPsi ψ χ) +
        (WithLp.sndL 2 ℝ ℝ ℝ).smulRight (schmidtNetProjDChi ψ χ) := by
    ext q i; fin_cases i <;>
      simp [schmidtNetProjDPsi, schmidtNetProjDChi, EuclideanSpace.single, ψ, χ,
        div_eq_mul_inv] <;> ring
  rw [← hfn, ← hd]; exact hsum

/-- Differentiability of `schmidtNetMap` everywhere on `WithLp 2 (ℝ × ℝ)`. -/
theorem differentiableAt_schmidtNetMap (p : WithLp 2 (ℝ × ℝ)) :
    DifferentiableAt ℝ schmidtNetMap p := (hasFDerivAt_schmidtNetMap p).differentiableAt

/-- Geometric Jacobian `normDet` of `schmidtNetMap` equals `|sin ψ|`. -/
theorem normDet_fderiv_schmidtNetMap (p : WithLp 2 (ℝ × ℝ)) :
    (fderiv ℝ schmidtNetMap p : WithLp 2 (ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).normDet =
      |Real.sin (WithLp.ofLp p).1| := by
  rw [(hasFDerivAt_schmidtNetMap p).fderiv]
  set ψ := (WithLp.ofLp p).1; set χ := (WithLp.ofLp p).2
  set D : WithLp 2 (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (WithLp.fstL 2 ℝ ℝ ℝ).smulRight (schmidtNetProjDPsi ψ χ) +
      (WithLp.sndL 2 ℝ ℝ ℝ).smulRight (schmidtNetProjDChi ψ χ)
  have h0 : D (WithLp.toLp 2 (1, 0)) = schmidtNetProjDPsi ψ χ := by
    ext i; fin_cases i <;> simp [D]
  have h1 : D (WithLp.toLp 2 (0, 1)) = schmidtNetProjDChi ψ χ := by
    ext i; fin_cases i <;> simp [D]
  have horth : ⟪D (WithLp.toLp 2 (1, 0)), D (WithLp.toLp 2 (0, 1))⟫_ℝ = 0 := by
    rw [h0, h1, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
    simp [schmidtNetProjDPsi, schmidtNetProjDChi]; ring
  rw [normDet_withLp_prod_eq_of_ortho D horth, h0, h1]
  have hn0 : ‖schmidtNetProjDPsi ψ χ‖ = |Real.cos (ψ / 2)| :=
    (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp <| by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, sq_abs]
      simp only [schmidtNetProjDPsi, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (Real.cos (ψ / 2)) ^ 2 * Real.sin_sq_add_cos_sq χ
  have hn1 : ‖schmidtNetProjDChi ψ χ‖ = 2 * |Real.sin (ψ / 2)| :=
    (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg zero_le_two (abs_nonneg _))).mp <| by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp only [schmidtNetProjDChi, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [show (2 * |Real.sin (ψ / 2)|) ^ 2 = 4 * Real.sin (ψ / 2) ^ 2 by
        rw [mul_pow, sq_abs]; ring]
      linear_combination 4 * (Real.sin (ψ / 2)) ^ 2 * Real.sin_sq_add_cos_sq χ
  rw [hn0, hn1, show |Real.cos (ψ / 2)| * (2 * |Real.sin (ψ / 2)|) =
      |2 * Real.sin (ψ / 2) * Real.cos (ψ / 2)| by rw [abs_mul, abs_mul, abs_two]; ring,
    ← Real.sin_two_mul, show 2 * (ψ / 2) = ψ by ring]

/-- On `ψ ∈ (0, π)`, the derivative of `schmidtNetMap` is injective. -/
theorem injective_fderiv_schmidtNetMap {p : WithLp 2 (ℝ × ℝ)}
    (hp : (WithLp.ofLp p).1 ∈ Set.Ioo 0 Real.pi) :
    Function.Injective (fderiv ℝ schmidtNetMap p) := by
  rw [← ContinuousLinearMap.coe_coe, ← LinearMap.ker_eq_bot, ← not_ne_iff,
    ← LinearMap.normDet_eq_zero_iff_ker_ne_bot, normDet_fderiv_schmidtNetMap,
    abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hp.1 hp.2)]
  exact (Real.sin_pos_of_pos_of_lt_pi hp.1 hp.2).ne'

/-- **Area-preservation of the Schmidt-net projection**: for measurable `U ⊆ WithLp 2 (ℝ × ℝ)`
inside `(0, π) × [0, 2π)`, planar Lebesgue measure equals 2-dimensional Hausdorff measure. -/
theorem volume_schmidtNetMap_image_eq_hausdorff_sphericalBondMap_image
    {U : Set (WithLp 2 (ℝ × ℝ))} (hUm : MeasurableSet U)
    (hU : WithLp.ofLp '' U ⊆ Set.Ioo 0 Real.pi ×ˢ Set.Ico 0 (2 * Real.pi)) :
    MeasureTheory.volume (schmidtNetMap '' U) = μHE[2] (sphericalBondMap '' U) := by
  have hfin : Module.finrank ℝ (WithLp 2 (ℝ × ℝ)) = 2 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self]
  have hmem : ∀ p ∈ U, WithLp.ofLp p ∈ Set.Ioo 0 Real.pi ×ˢ Set.Ico 0 (2 * Real.pi) :=
    fun p hp ↦ hU ⟨p, hp, rfl⟩
  have h1 := MeasureTheory.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image
    (f := schmidtNetMap) hUm (fun p _ ↦ differentiableAt_schmidtNetMap p)
    (fun p hp ↦ injective_fderiv_schmidtNetMap (hmem p hp).1) fun p hp q hq hpq ↦
      (WithLp.equiv 2 (ℝ × ℝ)).injective (injOn_schmidtNetProj (hmem p hp) (hmem q hq) hpq)
  have h2 := MeasureTheory.lintegral_normDet_fderiv_eq_euclideanHausdorffMeasure_image
    (f := sphericalBondMap) hUm (fun p _ ↦ differentiableAt_sphericalBondMap p)
    (fun p hp ↦ injective_fderiv_sphericalBondMap (hmem p hp).1) fun p hp q hq hpq ↦
      (WithLp.equiv 2 (ℝ × ℝ)).injective
        (injOn_sphericalBondPoint (hmem p hp) (hmem q hq) (Subtype.ext hpq))
  rw [hfin] at h1 h2; rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 2, ← h1, ← h2]
  refine MeasureTheory.setLIntegral_congr_fun hUm fun p _ ↦ ?_
  rw [normDet_fderiv_schmidtNetMap, normDet_fderiv_sphericalBondMap]

/-- **Area-preservation of the Schmidt-net projection on parameter subsets `U ⊆ (0, π) × (0, 2π)`**:
planar Lebesgue measure of the Schmidt-net image equals 2-dimensional Hausdorff area on `S²`. -/
theorem volume_schmidtNetProj_image_eq_hausdorff_sphericalBondVec_image
    {U : Set (ℝ × ℝ)} (hUm : MeasurableSet U)
    (hU : U ⊆ Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi)) :
    MeasureTheory.volume ((fun p : ℝ × ℝ ↦ schmidtNetProj p.1 p.2) '' U) =
      μHE[2] ((fun p : ℝ × ℝ ↦ sphericalBondVec p.1 p.2) '' U) := by
  let U₂ : Set (WithLp 2 (ℝ × ℝ)) := WithLp.ofLp ⁻¹' U
  have hUm₂ : MeasurableSet U₂ := (WithLp.prod_continuous_ofLp 2 ℝ ℝ).measurable hUm
  have hU₂ : WithLp.ofLp '' U₂ ⊆ Set.Ioo 0 Real.pi ×ˢ Set.Ico 0 (2 * Real.pi) := by
    rintro p ⟨q, hq, rfl⟩; have hp := hU hq; exact ⟨hp.1, hp.2.1.le, hp.2.2⟩
  have himg_sch : (fun p : ℝ × ℝ ↦ schmidtNetProj p.1 p.2) '' U = schmidtNetMap '' U₂ := by
    ext y; simp only [U₂, Set.mem_image, Set.mem_preimage, schmidtNetMap_apply]
    exact ⟨fun ⟨ab, hab, hy⟩ ↦ ⟨WithLp.toLp 2 ab, hab, hy⟩,
      fun ⟨q, hq, hy⟩ ↦ ⟨WithLp.ofLp q, hq, hy⟩⟩
  have himg_sph : (fun p : ℝ × ℝ ↦ sphericalBondVec p.1 p.2) '' U = sphericalBondMap '' U₂ := by
    ext y; simp only [U₂, Set.mem_image, Set.mem_preimage, sphericalBondMap_apply]
    exact ⟨fun ⟨ab, hab, hy⟩ ↦ ⟨WithLp.toLp 2 ab, hab, hy⟩,
      fun ⟨q, hq, hy⟩ ↦ ⟨WithLp.ofLp q, hq, hy⟩⟩
  rw [himg_sch, himg_sph]
  exact volume_schmidtNetMap_image_eq_hausdorff_sphericalBondMap_image hUm₂ hU₂

end Papers.arxiv_2104_13140
