module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Toader, Jerome Boulanger, Yury
   Korolev, Martin O. Lenz, James Manton, Carola-Bibiane Schonlieb, Leila Muresan, "Image
   reconstruction in light-sheet microscopy: spatially varying deconvolution and mixed noise",
   arXiv:2108.03642 (v1), https://arxiv.org/abs/2108.03642. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ConvexPolyhedronSobolev.ConvexLipschitzDomain
public import PaperLib.Analysis.OrthogonalPolynomials.Zernike
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.BoundedVariation.Space
public import TauCeti.Analysis.Convex.Subdifferential
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic
public import TauCeti.MeasureTheory.Function.Holder

/-!
# Forward Model and Variational Inverse Problem Definitions for Light-Sheet Microscopy

This module defines the canonical spatial carriers, rectangular microscope domain, optical point
spread functions (pupil functions, defocused PSF, excitation light-sheet beam PSF, 15-mode fringe
Zernike aberration basis, blurred Zernike PSF, bead calibration functional, continuous and
discrete spatially varying forward operators), and the mixed Poisson-Gaussian variational
regularisation functionals (positive cones, probability simplices, finite-entropy `L log L`
membership, density measures, Kullback-Leibler divergence, infimal-convolution data fidelity,
extended total variation, primal and joint variational objectives, generalised and symmetric
Bregman distances, `L^1` and `L^∞` adjoint pairing, source condition, and Morozov discrepancy
principle) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2108_03642.Space2`, `Papers.arxiv_2108_03642.Space3`,
  `Papers.arxiv_2108_03642.rectDomain`: Euclidean spatial carriers and open rectangular domain
  `(-Ωx/2, Ωx/2) × (-Ωy/2, Ωy/2) × (-Ωz/2, Ωz/2)`, proved bounded, convex, preconnected,
  Lipschitz, and of volume `Ωx * Ωy * Ωz`.
* `Papers.arxiv_2108_03642.pupilFun`, `Papers.arxiv_2108_03642.defocusedPSF`,
  `Papers.arxiv_2108_03642.beamPSF`, `Papers.arxiv_2108_03642.zernikeTablePolar`,
  `Papers.arxiv_2108_03642.zernikeTableDisk`, `Papers.arxiv_2108_03642.zernikePupil`,
  `Papers.arxiv_2108_03642.zernikePSF`, `Papers.arxiv_2108_03642.blurredZernikePSF`,
  `Papers.arxiv_2108_03642.detectionPSF`, `Papers.arxiv_2108_03642.psfCalibrationObjective`:
  physical optics PSF and Zernike aberration model.
* `Papers.arxiv_2108_03642.lightSheetIntegral`,
  `Papers.arxiv_2108_03642.lightSheetDomainIntegral`,
  `Papers.arxiv_2108_03642.discreteLightSheetOp`: continuous and discrete spatially varying
  light-sheet forward operators.
* `Papers.arxiv_2108_03642.klDivergence`, `Papers.arxiv_2108_03642.infConvFidelity`,
  `Papers.arxiv_2108_03642.tvExtended`, `Papers.arxiv_2108_03642.varRegObjective`,
  `Papers.arxiv_2108_03642.jointVarRegObjective`, `Papers.arxiv_2108_03642.genBregmanDist`,
  `Papers.arxiv_2108_03642.symmBregmanDist`, `Papers.arxiv_2108_03642.adjointL1Linfty`,
  `Papers.arxiv_2108_03642.SatisfiesSourceCondition`,
  `Papers.arxiv_2108_03642.discrepancyParam`: variational regularisation functionals, Bregman
  distances, source condition, and discrepancy parameter choice rule.

## Source correspondence

* `arXiv:2108.03642v1`, Section 2 (``, ``, ``):
  ``, ``, ``,
  ``, ``, ``,
  ``, ``, ``,
  ``.
* `arXiv:2108.03642v1`, Section 3 (``): ``, ``,
  ``, ``, ``, ``,
  ``, Bregman distance definition, ``, ``.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2108_03642

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Spatial Carriers and Rectangular Microscope Domain -/

/-- Two-dimensional Euclidean frequency or transverse coordinate plane `ℝ²`. -/
abbrev Space2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Three-dimensional Euclidean microscope specimen and image space `ℝ³`. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Constructs a point in `Space2` from its two real Cartesian coordinates. -/
noncomputable def mkSpace2 (x y : ℝ) : Space2 := WithLp.toLp 2 ![x, y]

theorem mkSpace2_def (x y : ℝ) : mkSpace2 x y = WithLp.toLp 2 ![x, y] := by rfl
@[simp] theorem mkSpace2_zero (x y : ℝ) : mkSpace2 x y 0 = x := by rfl
@[simp] theorem mkSpace2_one (x y : ℝ) : mkSpace2 x y 1 = y := by rfl

theorem mkSpace2_eta (κ : Space2) : mkSpace2 (κ 0) (κ 1) = κ := by
  ext i; fin_cases i <;> rfl

/-- Squared Euclidean norm in `Space2` as the sum of squared coordinates. -/
theorem norm_space2_sq (κ : Space2) : ‖κ‖ ^ 2 = κ 0 ^ 2 + κ 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

@[simp] theorem norm_mkSpace2_sq (x y : ℝ) : ‖mkSpace2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [norm_space2_sq, mkSpace2_zero, mkSpace2_one]

/-- Constructs a point in `Space3` from its three real Cartesian coordinates `(x, y, z)`. -/
noncomputable def mkSpace3 (x y z : ℝ) : Space3 := WithLp.toLp 2 ![x, y, z]

theorem mkSpace3_def (x y z : ℝ) : mkSpace3 x y z = WithLp.toLp 2 ![x, y, z] := by rfl
@[simp] theorem mkSpace3_zero (x y z : ℝ) : mkSpace3 x y z 0 = x := by rfl
@[simp] theorem mkSpace3_one (x y z : ℝ) : mkSpace3 x y z 1 = y := by rfl
@[simp] theorem mkSpace3_two (x y z : ℝ) : mkSpace3 x y z 2 = z := by rfl

theorem mkSpace3_eta (p : Space3) : mkSpace3 (p 0) (p 1) (p 2) = p := by
  ext i; fin_cases i <;> rfl

/-- Squared Euclidean norm in `Space3` as the sum of squared coordinates. -/
theorem norm_space3_sq (p : Space3) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, add_assoc]

@[simp] theorem norm_mkSpace3_sq (x y z : ℝ) : ‖mkSpace3 x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [norm_space3_sq, mkSpace3_zero, mkSpace3_one, mkSpace3_two]

/-- Linear isometry splitting `Space3 = ℝ³` into `ℝ ×ₗ₂ Space2` along the first coordinate. -/
noncomputable def space3EquivSplit : Space3 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × Space2) where
  toFun p := WithLp.toLp 2 (p 0, mkSpace2 (p 1) (p 2))
  map_add' _ _ := (WithLp.equiv 2 _).injective (Prod.ext rfl (by ext i; fin_cases i <;> rfl))
  map_smul' _ _ := (WithLp.equiv 2 _).injective (Prod.ext rfl (by ext i; fin_cases i <;> rfl))
  invFun q := mkSpace3 q.ofLp.1 (q.ofLp.2 0) (q.ofLp.2 1)
  left_inv p := mkSpace3_eta p
  right_inv q := (WithLp.equiv 2 _).injective (Prod.ext rfl (mkSpace2_eta q.ofLp.2))
  norm_map' p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs, norm_mkSpace2_sq, norm_space3_sq, add_assoc]

@[simp] theorem space3EquivSplit_apply (p : Space3) :
    space3EquivSplit p = WithLp.toLp 2 (p 0, mkSpace2 (p 1) (p 2)) := by rfl

@[simp] theorem space3EquivSplit_symm_apply (q : WithLp 2 (ℝ × Space2)) :
    space3EquivSplit.symm q = mkSpace3 q.ofLp.1 (q.ofLp.2 0) (q.ofLp.2 1) := by rfl

/-- Open rectangular microscope specimen domain
`(-Ωx / 2, Ωx / 2) × (-Ωy / 2, Ωy / 2) × (-Ωz / 2, Ωz / 2)` in `Space3`. -/
def rectDomain (Ωx Ωy Ωz : ℝ) : Opens Space3 :=
  ⟨{p : Space3 | p 0 ∈ Set.Ioo (-Ωx / 2) (Ωx / 2) ∧ p 1 ∈ Set.Ioo (-Ωy / 2) (Ωy / 2) ∧
      p 2 ∈ Set.Ioo (-Ωz / 2) (Ωz / 2)},
    (isOpen_Ioo.preimage (EuclideanSpace.proj 0).continuous).inter
      ((isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous).inter
        (isOpen_Ioo.preimage (EuclideanSpace.proj 2).continuous))⟩

theorem rectDomain_coe (Ωx Ωy Ωz : ℝ) :
    (rectDomain Ωx Ωy Ωz : Set Space3) =
      {p : Space3 | p 0 ∈ Set.Ioo (-Ωx / 2) (Ωx / 2) ∧ p 1 ∈ Set.Ioo (-Ωy / 2) (Ωy / 2) ∧
        p 2 ∈ Set.Ioo (-Ωz / 2) (Ωz / 2)} := by rfl

@[simp] theorem mem_rectDomain_iff {Ωx Ωy Ωz : ℝ} {p : Space3} :
    p ∈ rectDomain Ωx Ωy Ωz ↔
      p 0 ∈ Set.Ioo (-Ωx / 2) (Ωx / 2) ∧ p 1 ∈ Set.Ioo (-Ωy / 2) (Ωy / 2) ∧
        p 2 ∈ Set.Ioo (-Ωz / 2) (Ωz / 2) := by rfl

/-- The origin belongs to the rectangular microscope domain for positive side lengths. -/
theorem zero_mem_rectDomain {Ωx Ωy Ωz : ℝ} (hΩx : 0 < Ωx) (hΩy : 0 < Ωy) (hΩz : 0 < Ωz) :
    (0 : Space3) ∈ rectDomain Ωx Ωy Ωz := by
  simp only [mem_rectDomain_iff, PiLp.zero_apply, Set.mem_Ioo]
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- The rectangular microscope domain is nonempty when all three dimensions are positive. -/
theorem rectDomain_nonempty {Ωx Ωy Ωz : ℝ} (hΩx : 0 < Ωx) (hΩy : 0 < Ωy) (hΩz : 0 < Ωz) :
    (rectDomain Ωx Ωy Ωz : Set Space3).Nonempty :=
  ⟨0, zero_mem_rectDomain hΩx hΩy hΩz⟩

/-- Every rectangular microscope domain is metrically bounded in `Space3`. -/
theorem isBounded_rectDomain (Ωx Ωy Ωz : ℝ) :
    Bornology.IsBounded (rectDomain Ωx Ωy Ωz : Set Space3) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨|Ωx| + |Ωy| + |Ωz|, fun p hp ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases mem_rectDomain_iff.mp hp with ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, ⟨hz1, hz2⟩⟩
  have hxp : |p 0| ≤ |Ωx| :=
    abs_le.mpr ⟨by linarith [le_abs_self Ωx], by linarith [le_abs_self Ωx]⟩
  have hyp : |p 1| ≤ |Ωy| :=
    abs_le.mpr ⟨by linarith [le_abs_self Ωy], by linarith [le_abs_self Ωy]⟩
  have hzp : |p 2| ≤ |Ωz| :=
    abs_le.mpr ⟨by linarith [le_abs_self Ωz], by linarith [le_abs_self Ωz]⟩
  have h0 : p 0 ^ 2 ≤ |Ωx| ^ 2 := sq_le_sq.mpr (by simpa using hxp)
  have h1 : p 1 ^ 2 ≤ |Ωy| ^ 2 := sq_le_sq.mpr (by simpa using hyp)
  have h2 : p 2 ^ 2 ≤ |Ωz| ^ 2 := sq_le_sq.mpr (by simpa using hzp)
  have hmul : ‖p‖ * ‖p‖ ≤ (|Ωx| + |Ωy| + |Ωz|) * (|Ωx| + |Ωy| + |Ωz|) := by
    have hnsq := norm_space3_sq p
    nlinarith [abs_nonneg Ωx, abs_nonneg Ωy, abs_nonneg Ωz]
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) hmul

/-- The open rectangular microscope domain is convex. -/
theorem convex_rectDomain (Ωx Ωy Ωz : ℝ) : Convex ℝ (rectDomain Ωx Ωy Ωz : Set Space3) :=
  ((convex_Ioo (-Ωx / 2) (Ωx / 2)).linear_preimage (EuclideanSpace.projₗ (𝕜 := ℝ) 0)).inter
    (((convex_Ioo (-Ωy / 2) (Ωy / 2)).linear_preimage (EuclideanSpace.projₗ (𝕜 := ℝ) 1)).inter
      ((convex_Ioo (-Ωz / 2) (Ωz / 2)).linear_preimage (EuclideanSpace.projₗ (𝕜 := ℝ) 2)))

/-- The open rectangular microscope domain is preconnected. -/
theorem isPreconnected_rectDomain (Ωx Ωy Ωz : ℝ) :
    IsPreconnected (rectDomain Ωx Ωy Ωz : Set Space3) :=
  (convex_rectDomain Ωx Ωy Ωz).isPreconnected

/-- The open rectangular microscope domain is a Lipschitz domain in `Space3`. -/
theorem isLipschitzDomain_rectDomain (Ωx Ωy Ωz : ℝ) :
    (rectDomain Ωx Ωy Ωz : Set Space3).IsLipschitzDomain Space2 :=
  Convex.isLipschitzDomain_of_affineIsometryEquiv (convex_rectDomain Ωx Ωy Ωz)
    (rectDomain Ωx Ωy Ωz).isOpen space3EquivSplit.toAffineIsometryEquiv

/-- Lebesgue volume of `rectDomain Ωx Ωy Ωz` equals `ENNReal.ofReal (Ωx * Ωy * Ωz)` when
`0 ≤ Ωx` and `0 ≤ Ωy`. -/
theorem volume_rectDomain {Ωx Ωy Ωz : ℝ} (hΩx : 0 ≤ Ωx) (hΩy : 0 ≤ Ωy) :
    volume (rectDomain Ωx Ωy Ωz : Set Space3) = ENNReal.ofReal (Ωx * Ωy * Ωz) := by
  let b : Fin 3 → Set ℝ
    | 0 => Set.Ioo (-Ωx / 2) (Ωx / 2)
    | 1 => Set.Ioo (-Ωy / 2) (Ωy / 2)
    | 2 => Set.Ioo (-Ωz / 2) (Ωz / 2)
  have hpre : (rectDomain Ωx Ωy Ωz : Set Space3) =
      (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' Set.pi Set.univ b := by
    ext p
    simp only [rectDomain_coe, mem_ofPred_eq, mem_preimage, mem_univ_pi]
    exact ⟨fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption, fun h ↦ ⟨h 0, h 1, h 2⟩⟩
  rw [hpre, (PiLp.volume_preserving_ofLp (ι := Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Ioo).nullMeasurableSet,
    MeasureTheory.volume_pi_pi]
  simp only [Fin.prod_univ_three, b, Real.volume_Ioo]
  rw [show Ωx / 2 - -Ωx / 2 = Ωx by ring, show Ωy / 2 - -Ωy / 2 = Ωy by ring,
    show Ωz / 2 - -Ωz / 2 = Ωz by ring, ← ENNReal.ofReal_mul hΩx,
    ← ENNReal.ofReal_mul (mul_nonneg hΩx hΩy)]

/-- The rectangular microscope domain has strictly positive volume for positive dimensions. -/
theorem volume_rectDomain_pos {Ωx Ωy Ωz : ℝ} (hΩx : 0 < Ωx) (hΩy : 0 < Ωy) (hΩz : 0 < Ωz) :
    0 < volume (rectDomain Ωx Ωy Ωz : Set Space3) := by
  rw [volume_rectDomain hΩx.le hΩy.le]
  exact ENNReal.ofReal_pos.mpr (mul_pos (mul_pos hΩx hΩy) hΩz)

/-- The rectangular microscope domain has finite Lebesgue volume. -/
theorem volume_rectDomain_lt_top (Ωx Ωy Ωz : ℝ) :
    volume (rectDomain Ωx Ωy Ωz : Set Space3) < ∞ :=
  (isBounded_rectDomain Ωx Ωy Ωz).measure_lt_top

/-! ### Forward Model, Optical Point Spread Functions, and Zernike Basis -/

/-- Circular aperture pupil function `p_φ(κ)` supported on the diffraction disk `‖κ‖ ≤ NA / λ`. -/
noncomputable def pupilFun (φ : Space2 → ℝ) (NA lam : ℝ) (κ : Space2) : ℂ :=
  if ‖κ‖ ≤ NA / lam then Complex.exp (2 * ↑Real.pi * Complex.I * ↑(φ κ)) else 0

theorem pupilFun_def (φ : Space2 → ℝ) (NA lam : ℝ) :
    pupilFun φ NA lam = fun κ ↦
      if ‖κ‖ ≤ NA / lam then Complex.exp (2 * ↑Real.pi * Complex.I * ↑(φ κ)) else 0 := by rfl

@[simp] theorem pupilFun_apply (φ : Space2 → ℝ) (NA lam : ℝ) (κ : Space2) :
    pupilFun φ NA lam κ =
      if ‖κ‖ ≤ NA / lam then Complex.exp (2 * ↑Real.pi * Complex.I * ↑(φ κ)) else 0 := by rfl

/-- The complex modulus of any phase pupil function is bounded by `1`. -/
theorem norm_pupilFun_le_one (φ : Space2 → ℝ) (NA lam : ℝ) (κ : Space2) :
    ‖pupilFun φ NA lam κ‖ ≤ 1 := by
  rw [pupilFun_apply]
  split_ifs
  · rw [Complex.norm_exp, show (2 * ↑Real.pi * Complex.I * ↑(φ κ)).re = 0 by simp, Real.exp_zero]
  · simp

/-- Three-dimensional defocused incoherent point spread function generated by pupil `p`. -/
noncomputable def defocusedPSF (p : Space2 → ℂ) (n lam : ℝ) (q : Space3) : ℝ :=
  ‖∫ κ : Space2,
    p κ *
      Complex.exp (2 * ↑Real.pi * Complex.I * ↑(q 2) * ↑(Real.sqrt ((n / lam) ^ 2 - ‖κ‖ ^ 2))) *
      Complex.exp (2 * ↑Real.pi * Complex.I * ↑(κ 0 * q 0 + κ 1 * q 1))‖ ^ 2

theorem defocusedPSF_def (p : Space2 → ℂ) (n lam : ℝ) :
    defocusedPSF p n lam = fun q ↦
      ‖∫ κ : Space2,
        p κ *
          Complex.exp
            (2 * ↑Real.pi * Complex.I * ↑(q 2) * ↑(Real.sqrt ((n / lam) ^ 2 - ‖κ‖ ^ 2))) *
          Complex.exp (2 * ↑Real.pi * Complex.I * ↑(κ 0 * q 0 + κ 1 * q 1))‖ ^ 2 := by rfl

@[simp] theorem defocusedPSF_apply (p : Space2 → ℂ) (n lam : ℝ) (q : Space3) :
    defocusedPSF p n lam q =
      ‖∫ κ : Space2,
        p κ *
          Complex.exp
            (2 * ↑Real.pi * Complex.I * ↑(q 2) * ↑(Real.sqrt ((n / lam) ^ 2 - ‖κ‖ ^ 2))) *
          Complex.exp (2 * ↑Real.pi * Complex.I * ↑(κ 0 * q 0 + κ 1 * q 1))‖ ^ 2 := by rfl

theorem defocusedPSF_nonneg (p : Space2 → ℂ) (n lam : ℝ) (q : Space3) :
    0 ≤ defocusedPSF p n lam q := sq_nonneg _

/-- Excitation light-sheet beam PSF propagating along `x = q 0` with zero-phase pupil `p_0`. -/
noncomputable def beamPSF (NA_l n lam_l : ℝ) (q : Space3) : ℝ :=
  defocusedPSF (pupilFun 0 NA_l lam_l) n lam_l (mkSpace3 (q 2) (q 1) (q 0))

theorem beamPSF_def (NA_l n lam_l : ℝ) :
    beamPSF NA_l n lam_l = fun q ↦
      defocusedPSF (pupilFun 0 NA_l lam_l) n lam_l (mkSpace3 (q 2) (q 1) (q 0)) := by rfl

@[simp] theorem beamPSF_apply (NA_l n lam_l : ℝ) (q : Space3) :
    beamPSF NA_l n lam_l q =
      defocusedPSF (pupilFun 0 NA_l lam_l) n lam_l (mkSpace3 (q 2) (q 1) (q 0)) := by rfl

/-- Explicit Fourier-optics integral representation of the excitation light-sheet beam PSF. -/
theorem beamPSF_eq_integral (NA_l n lam_l : ℝ) (q : Space3) :
    beamPSF NA_l n lam_l q =
      ‖∫ κ : Space2,
        pupilFun 0 NA_l lam_l κ *
          Complex.exp
            (2 * ↑Real.pi * Complex.I * ↑(q 0) * ↑(Real.sqrt ((n / lam_l) ^ 2 - ‖κ‖ ^ 2))) *
          Complex.exp (2 * ↑Real.pi * Complex.I * ↑(κ 0 * q 2 + κ 1 * q 1))‖ ^ 2 := by
  simp [beamPSF_apply, defocusedPSF_apply]

theorem beamPSF_nonneg (NA_l n lam_l : ℝ) (q : Space3) : 0 ≤ beamPSF NA_l n lam_l q :=
  defocusedPSF_nonneg _ _ _ _

/-- Complex-valued isotropic two-dimensional Gaussian kernel of standard deviation `σ`. -/
noncomputable def gaussian2D (σ : ℝ) (κ : Space2) : ℂ :=
  (((2 * Real.pi * σ ^ 2) ^ (-1 : ℝ) * Real.exp (-‖κ‖ ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ)

theorem gaussian2D_def (σ : ℝ) :
    gaussian2D σ = fun κ ↦
      (((2 * Real.pi * σ ^ 2) ^ (-1 : ℝ) * Real.exp (-‖κ‖ ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) := by rfl

@[simp] theorem gaussian2D_apply (σ : ℝ) (κ : Space2) :
    gaussian2D σ κ =
      (((2 * Real.pi * σ ^ 2) ^ (-1 : ℝ) * Real.exp (-‖κ‖ ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) := by rfl

/-- Normalized isotropic three-dimensional Gaussian blur kernel of width `σ`. -/
noncomputable def gaussian3D (σ : ℝ) (q : Space3) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖q‖ ^ 2 / (2 * σ ^ 2))

theorem gaussian3D_def (σ : ℝ) :
    gaussian3D σ = fun q ↦
      (2 * Real.pi * σ ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖q‖ ^ 2 / (2 * σ ^ 2)) := by rfl

@[simp] theorem gaussian3D_apply (σ : ℝ) (q : Space3) :
    gaussian3D σ q =
      (2 * Real.pi * σ ^ 2) ^ (-(3 : ℝ) / 2) * Real.exp (-‖q‖ ^ 2 / (2 * σ ^ 2)) := by rfl

/-- The three-dimensional Gaussian kernel is strictly positive for `0 < σ`. -/
theorem gaussian3D_pos {σ : ℝ} (hσ : 0 < σ) (q : Space3) : 0 < gaussian3D σ q := by
  rw [gaussian3D_apply]
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

theorem gaussian3D_nonneg {σ : ℝ} (hσ : 0 < σ) (q : Space3) : 0 ≤ gaussian3D σ q :=
  (gaussian3D_pos hσ q).le

/-- Radial-azimuthal index pairs `(n, m)` for the first 15 fringe Zernike modes. -/
def zernikeModeIndex : Fin 15 → ℕ × ℤ :=
  ![(1, 1), (1, -1), (2, 0), (2, 2), (2, -2),
    (3, 1), (3, -1), (4, 0), (3, 3), (3, -3),
    (4, 2), (4, -2), (5, 1), (5, -1), (6, 0)]

theorem zernikeModeIndex_def :
    zernikeModeIndex =
      ![(1, 1), (1, -1), (2, 0), (2, 2), (2, -2),
        (3, 1), (3, -1), (4, 0), (3, 3), (3, -3),
        (4, 2), (4, -2), (5, 1), (5, -1), (6, 0)] := by rfl

/-- Every mode in `zernikeModeIndex` satisfies the Zernike parity and degree bounds. -/
theorem zernikeModeIndex_valid (j : Fin 15) :
    (zernikeModeIndex j).2.natAbs ≤ (zernikeModeIndex j).1 ∧
      ((zernikeModeIndex j).1 - (zernikeModeIndex j).2.natAbs) % 2 = 0 := by
  fin_cases j <;> decide

/-- Unnormalized polar Zernike basis mode `Z_{j+1}(ρ, θ)` for `j : Fin 15`. -/
noncomputable def zernikeTablePolar (j : Fin 15) (ρ θ : ℝ) : ℝ :=
  (Polynomial.zernikeRadial (zernikeModeIndex j).1 (zernikeModeIndex j).2.natAbs).eval ρ *
    Polynomial.zernikeAngular (zernikeModeIndex j).2 θ

theorem zernikeTablePolar_def (j : Fin 15) :
    zernikeTablePolar j = fun ρ θ ↦
      (Polynomial.zernikeRadial (zernikeModeIndex j).1 (zernikeModeIndex j).2.natAbs).eval ρ *
        Polynomial.zernikeAngular (zernikeModeIndex j).2 θ := by rfl

@[simp] theorem zernikeTablePolar_apply (j : Fin 15) (ρ θ : ℝ) :
    zernikeTablePolar j ρ θ =
      (Polynomial.zernikeRadial (zernikeModeIndex j).1 (zernikeModeIndex j).2.natAbs).eval ρ *
        Polynomial.zernikeAngular (zernikeModeIndex j).2 θ := by rfl

/-- Relation between `Polynomial.zernikePolar` and unnormalized `zernikeTablePolar`. -/
theorem zernikePolar_eq_normConst_mul_zernikeTablePolar (j : Fin 15) (ρ θ : ℝ) :
    Polynomial.zernikePolar (zernikeModeIndex j).1 (zernikeModeIndex j).2 ρ θ =
      Polynomial.zernikeNormConst (zernikeModeIndex j).1 (zernikeModeIndex j).2 *
        zernikeTablePolar j ρ θ := by
  rcases zernikeModeIndex_valid j with ⟨hm, hev⟩
  rw [Polynomial.zernikePolar_eq hm hev, zernikeTablePolar_apply, mul_assoc]

/-- First Zernike mode `Z₁(ρ, θ) = ρ cos θ` (horizontal tilt). -/
theorem zernikeTablePolar_zero (ρ θ : ℝ) : zernikeTablePolar 0 ρ θ = ρ * Real.cos θ := by
  simp [zernikeTablePolar_apply, zernikeModeIndex_def, Polynomial.zernikeRadial_one_one,
    Polynomial.zernikeAngular_of_nonneg]

/-- Third Zernike mode `Z₃(ρ, θ) = 2 ρ² - 1` (defocus). -/
theorem zernikeTablePolar_two (ρ θ : ℝ) : zernikeTablePolar 2 ρ θ = 2 * ρ ^ 2 - 1 := by
  simp [zernikeTablePolar_apply, zernikeModeIndex_def, Polynomial.zernikeRadial_two_zero,
    Polynomial.zernikeAngular_zero]

/-- Eighth Zernike mode `Z₈(ρ, θ) = 6 ρ⁴ - 6 ρ² + 1` (primary spherical aberration). -/
theorem zernikeTablePolar_seven (ρ θ : ℝ) :
    zernikeTablePolar 7 ρ θ = 6 * ρ ^ 4 - 6 * ρ ^ 2 + 1 := by
  simp [zernikeTablePolar_apply, zernikeModeIndex_def, Polynomial.zernikeRadial_four_zero,
    Polynomial.zernikeAngular_zero]

/-- Unnormalized Cartesian Zernike mode `Z_{j+1}(κ)` evaluated via polar coordinates of `κ`. -/
noncomputable def zernikeTableDisk (j : Fin 15) (κ : Space2) : ℝ :=
  zernikeTablePolar j ‖κ‖ (Complex.arg ⟨κ 0, κ 1⟩)

theorem zernikeTableDisk_def (j : Fin 15) :
    zernikeTableDisk j = fun κ ↦ zernikeTablePolar j ‖κ‖ (Complex.arg ⟨κ 0, κ 1⟩) := by rfl

@[simp] theorem zernikeTableDisk_apply (j : Fin 15) (κ : Space2) :
    zernikeTableDisk j κ = zernikeTablePolar j ‖κ‖ (Complex.arg ⟨κ 0, κ 1⟩) := by rfl

/-- Relation between `Polynomial.zernikeDisk` and unnormalized `zernikeTableDisk`. -/
theorem zernikeDisk_eq_normConst_mul_zernikeTableDisk (j : Fin 15) (κ : Space2) :
    Polynomial.zernikeDisk (zernikeModeIndex j).1 (zernikeModeIndex j).2 κ =
      Polynomial.zernikeNormConst (zernikeModeIndex j).1 (zernikeModeIndex j).2 *
        zernikeTableDisk j κ := by
  rw [Polynomial.zernikeDisk_def, zernikeTableDisk_apply,
    zernikePolar_eq_normConst_mul_zernikeTablePolar]

/-- Calibrated Zernike aberration coefficients for the 15-mode detection objective model. -/
def zernikeTableCoeff : Fin 15 → ℝ :=
  ![-0.7763, -0.0460, -2.3608, -1.3001, 0.2024,
    -0.3999, 0.0348, -1.2112, -0.1521, -0.0466,
    -0.0930, 0.0427, -0.0117, -0.0581, -0.0633]

/-- Detection pupil function `p_Z(κ; c)` with phase expanded in the 15 Zernike modes. -/
noncomputable def zernikePupil (NA lam_h : ℝ) (c : Fin 15 → ℝ) (κ : Space2) : ℂ :=
  pupilFun (fun κ' ↦ ∑ j : Fin 15, c j * zernikeTableDisk j κ') NA lam_h κ

theorem zernikePupil_def (NA lam_h : ℝ) (c : Fin 15 → ℝ) :
    zernikePupil NA lam_h c =
      pupilFun (fun κ' ↦ ∑ j : Fin 15, c j * zernikeTableDisk j κ') NA lam_h := by rfl

@[simp] theorem zernikePupil_apply (NA lam_h : ℝ) (c : Fin 15 → ℝ) (κ : Space2) :
    zernikePupil NA lam_h c κ =
      pupilFun (fun κ' ↦ ∑ j : Fin 15, c j * zernikeTableDisk j κ') NA lam_h κ := by rfl

/-- Detection objective PSF `h_z(q; c)` generated by the Zernike pupil `zernikePupil`. -/
noncomputable def zernikePSF (NA n lam_h : ℝ) (c : Fin 15 → ℝ) (q : Space3) : ℝ :=
  defocusedPSF (zernikePupil NA lam_h c) n lam_h q

theorem zernikePSF_def (NA n lam_h : ℝ) (c : Fin 15 → ℝ) :
    zernikePSF NA n lam_h c = defocusedPSF (zernikePupil NA lam_h c) n lam_h := by rfl

@[simp] theorem zernikePSF_apply (NA n lam_h : ℝ) (c : Fin 15 → ℝ) (q : Space3) :
    zernikePSF NA n lam_h c q = defocusedPSF (zernikePupil NA lam_h c) n lam_h q := by rfl

theorem zernikePSF_nonneg (NA n lam_h : ℝ) (c : Fin 15 → ℝ) (q : Space3) :
    0 ≤ zernikePSF NA n lam_h c q := defocusedPSF_nonneg _ _ _ _

/-- Blurred Zernike PSF `h_{zb}(q; c, σ) = (h_z(·; c) * g_σ)(q)` obtained by 3D Gaussian blur. -/
noncomputable def blurredZernikePSF (NA n lam_h : ℝ) (c : Fin 15 → ℝ) (σ : ℝ) (q : Space3) : ℝ :=
  ∫ s : Space3, zernikePSF NA n lam_h c s * gaussian3D σ (q - s)

theorem blurredZernikePSF_def (NA n lam_h : ℝ) (c : Fin 15 → ℝ) (σ : ℝ) :
    blurredZernikePSF NA n lam_h c σ = fun q ↦
      ∫ s : Space3, zernikePSF NA n lam_h c s * gaussian3D σ (q - s) := by rfl

@[simp] theorem blurredZernikePSF_apply (NA n lam_h : ℝ) (c : Fin 15 → ℝ) (σ : ℝ) (q : Space3) :
    blurredZernikePSF NA n lam_h c σ q =
      ∫ s : Space3, zernikePSF NA n lam_h c s * gaussian3D σ (q - s) := by rfl

/-- Detection PSF `h(q)` with pupil-plane 2D Gaussian blur `g_σ * p_Z`. -/
noncomputable def detectionPSF (NA n lam_h : ℝ) (c : Fin 15 → ℝ) (σ : ℝ) (q : Space3) : ℝ :=
  defocusedPSF (fun κ ↦ ∫ ν : Space2, gaussian2D σ ν * zernikePupil NA lam_h c (κ - ν)) n lam_h q

theorem detectionPSF_def (NA n lam_h : ℝ) (c : Fin 15 → ℝ) (σ : ℝ) :
    detectionPSF NA n lam_h c σ =
      defocusedPSF (fun κ ↦ ∫ ν : Space2, gaussian2D σ ν * zernikePupil NA lam_h c (κ - ν))
        n lam_h := by rfl

@[simp] theorem detectionPSF_apply (NA n lam_h : ℝ) (c : Fin 15 → ℝ) (σ : ℝ) (q : Space3) :
    detectionPSF NA n lam_h c σ q =
      defocusedPSF (fun κ ↦ ∫ ν : Space2, gaussian2D σ ν * zernikePupil NA lam_h c (κ - ν))
        n lam_h q := by rfl

theorem detectionPSF_nonneg (NA n lam_h : ℝ) (c : Fin 15 → ℝ) (σ : ℝ) (q : Space3) :
    0 ≤ detectionPSF NA n lam_h c σ q := defocusedPSF_nonneg _ _ _ _

/-- Characteristic indicator `b(q)` of the calibration bead ball `{q : Space3 | ‖q‖ ≤ r}`. -/
noncomputable def beadIndicator (r : ℝ) (q : Space3) : ℝ := if ‖q‖ ≤ r then 1 else 0

theorem beadIndicator_def (r : ℝ) : beadIndicator r = fun q ↦ if ‖q‖ ≤ r then 1 else 0 := by rfl
@[simp] theorem beadIndicator_apply (r : ℝ) (q : Space3) :
    beadIndicator r q = if ‖q‖ ≤ r then 1 else 0 := by rfl

theorem beadIndicator_nonneg (r : ℝ) (q : Space3) : 0 ≤ beadIndicator r q := by
  rw [beadIndicator_apply]; split_ifs <;> norm_num

/-- Box and positivity admissibility constraints `c ∈ [-3, 3]¹⁵` and `0 < σ` for PSF fitting. -/
def IsAdmissiblePSFParams (c : Fin 15 → ℝ) (σ : ℝ) : Prop :=
  (∀ j : Fin 15, c j ∈ Set.Icc (-3 : ℝ) 3) ∧ 0 < σ

@[simp] theorem isAdmissiblePSFParams_iff {c : Fin 15 → ℝ} {σ : ℝ} :
    IsAdmissiblePSFParams c σ ↔ (∀ j : Fin 15, c j ∈ Set.Icc (-3 : ℝ) 3) ∧ 0 < σ := by rfl

/-- Least-squares bead calibration objective `‖h_{zb}(c, σ) * b - h_{bead}‖_{L²(ℝ³)}²`. -/
noncomputable def psfCalibrationObjective (NA n lam_h r : ℝ) (h_bead : Space3 → ℝ)
    (c : Fin 15 → ℝ) (σ : ℝ) : ℝ :=
  ∫ q : Space3,
    ((∫ s : Space3, blurredZernikePSF NA n lam_h c σ s * beadIndicator r (q - s)) - h_bead q) ^ 2

theorem psfCalibrationObjective_def (NA n lam_h r : ℝ) (h_bead : Space3 → ℝ) :
    psfCalibrationObjective NA n lam_h r h_bead = fun c σ ↦
      ∫ q : Space3,
        ((∫ s : Space3, blurredZernikePSF NA n lam_h c σ s * beadIndicator r (q - s)) -
          h_bead q) ^ 2 := by rfl

@[simp] theorem psfCalibrationObjective_apply (NA n lam_h r : ℝ) (h_bead : Space3 → ℝ)
    (c : Fin 15 → ℝ) (σ : ℝ) :
    psfCalibrationObjective NA n lam_h r h_bead c σ =
      ∫ q : Space3,
        ((∫ s : Space3, blurredZernikePSF NA n lam_h c σ s * beadIndicator r (q - s)) -
          h_bead q) ^ 2 := by rfl

/-- Continuous spatially varying light-sheet forward integral on `Space3`. -/
noncomputable def lightSheetIntegral (l u h : Space3 → ℝ) (q : Space3) : ℝ :=
  ∫ s : Space3,
    l s * u (mkSpace3 (s 0) (s 1) (s 2 - q 2)) *
      h (mkSpace3 (q 0 - s 0) (q 1 - s 1) (s 2))

theorem lightSheetIntegral_def (l u h : Space3 → ℝ) :
    lightSheetIntegral l u h = fun q ↦
      ∫ s : Space3,
        l s * u (mkSpace3 (s 0) (s 1) (s 2 - q 2)) *
          h (mkSpace3 (q 0 - s 0) (q 1 - s 1) (s 2)) := by rfl

@[simp] theorem lightSheetIntegral_apply (l u h : Space3 → ℝ) (q : Space3) :
    lightSheetIntegral l u h q =
      ∫ s : Space3,
        l s * u (mkSpace3 (s 0) (s 1) (s 2 - q 2)) *
          h (mkSpace3 (q 0 - s 0) (q 1 - s 1) (s 2)) := by rfl

/-- When the detection PSF `h` is axially symmetric (`h(x, y, -w) = h(x, y, w)`), slicing the 3D
convolution `(l · u(· - z₀)) * h` at the focal plane `z = 0` yields `lightSheetIntegral`. -/
theorem slice_conv_eq_lightSheetIntegral (l u h : Space3 → ℝ)
    (hsym : ∀ x y w : ℝ, h (mkSpace3 x y (-w)) = h (mkSpace3 x y w)) (q : Space3) :
    (∫ s : Space3,
      l s * u (mkSpace3 (s 0) (s 1) (s 2 - q 2)) *
        h (mkSpace3 (q 0 - s 0) (q 1 - s 1) (0 - s 2))) =
      lightSheetIntegral l u h q := by
  rw [lightSheetIntegral_apply]; congr 1; ext s; rw [zero_sub, hsym]

/-- Domain-restricted light-sheet forward operator acting on `u` supported in `Ω`. -/
noncomputable def lightSheetDomainIntegral (Ω : Opens Space3) (l h u : Space3 → ℝ)
    (q : Space3) : ℝ :=
  lightSheetIntegral l ((Ω : Set Space3).indicator u) h q

theorem lightSheetDomainIntegral_def (Ω : Opens Space3) (l h u : Space3 → ℝ) :
    lightSheetDomainIntegral Ω l h u =
      lightSheetIntegral l ((Ω : Set Space3).indicator u) h := by rfl

@[simp] theorem lightSheetDomainIntegral_apply (Ω : Opens Space3) (l h u : Space3 → ℝ)
    (q : Space3) :
    lightSheetDomainIntegral Ω l h u q =
      lightSheetIntegral l ((Ω : Set Space3).indicator u) h q := by rfl

/-- Axial translation `w' = w - z` rewrites `lightSheetDomainIntegral` as an integral on `Ω`. -/
theorem lightSheetDomainIntegral_eq_setIntegral (Ω : Opens Space3) (l h u : Space3 → ℝ)
    (q : Space3) :
    lightSheetDomainIntegral Ω l h u q =
      ∫ s in (Ω : Set Space3),
        l (mkSpace3 (s 0) (s 1) (s 2 + q 2)) *
          h (mkSpace3 (q 0 - s 0) (q 1 - s 1) (s 2 + q 2)) * u s := by
  rw [lightSheetDomainIntegral_apply, lightSheetIntegral_apply]
  let g : Space3 → ℝ := fun s ↦
    l s * (Ω : Set Space3).indicator u (mkSpace3 (s 0) (s 1) (s 2 - q 2)) *
      h (mkSpace3 (q 0 - s 0) (q 1 - s 1) (s 2))
  let shift : Space3 := mkSpace3 0 0 (q 2)
  change (∫ s : Space3, g s) = _
  rw [← MeasureTheory.integral_add_right_eq_self g shift,
    ← MeasureTheory.integral_indicator Ω.isOpen.measurableSet]
  congr 1; ext s
  have hshift : s + shift = mkSpace3 (s 0) (s 1) (s 2 + q 2) := by
    ext i; fin_cases i <;> simp [shift]
  have hback : mkSpace3 ((s + shift) 0) ((s + shift) 1) ((s + shift) 2 - q 2) = s := by
    ext i; fin_cases i <;> simp [shift]
  have hxy0 : (s + shift) 0 = s 0 := by simp [shift]
  have hxy1 : (s + shift) 1 = s 1 := by simp [shift]
  have hxy2 : (s + shift) 2 = s 2 + q 2 := by simp [shift]
  dsimp only [g]
  rw [hback, hxy0, hxy1, hxy2, hshift]
  by_cases hs : s ∈ (Ω : Set Space3)
  · simp [Set.indicator_of_mem hs, mul_right_comm]
  · simp [Set.indicator_of_notMem hs]

/-- Discretized spatially varying light-sheet forward operator on an `Nx × Ny × Nz` voxel grid. -/
noncomputable def discreteLightSheetOp (Nx Ny Nz : ℕ) (C_tilde : ℝ)
    (l u h : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) : ℝ :=
  (1 / C_tilde) *
    ∑ i' ∈ Finset.Icc (1 : ℤ) Nx, ∑ j' ∈ Finset.Icc (1 : ℤ) Ny, ∑ k' ∈ Finset.Icc (1 : ℤ) Nz,
      l i' j' k' * u i' j' (k' - k) * h (i - i') (j - j') k'

theorem discreteLightSheetOp_def (Nx Ny Nz : ℕ) (C_tilde : ℝ) (l u h : ℤ → ℤ → ℤ → ℝ) :
    discreteLightSheetOp Nx Ny Nz C_tilde l u h = fun i j k ↦
      (1 / C_tilde) *
        ∑ i' ∈ Finset.Icc (1 : ℤ) Nx, ∑ j' ∈ Finset.Icc (1 : ℤ) Ny,
          ∑ k' ∈ Finset.Icc (1 : ℤ) Nz,
            l i' j' k' * u i' j' (k' - k) * h (i - i') (j - j') k' := by rfl

@[simp] theorem discreteLightSheetOp_apply (Nx Ny Nz : ℕ) (C_tilde : ℝ)
    (l u h : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    discreteLightSheetOp Nx Ny Nz C_tilde l u h i j k =
      (1 / C_tilde) *
        ∑ i' ∈ Finset.Icc (1 : ℤ) Nx, ∑ j' ∈ Finset.Icc (1 : ℤ) Ny,
          ∑ k' ∈ Finset.Icc (1 : ℤ) Nz,
            l i' j' k' * u i' j' (k' - k) * h (i - i') (j - j') k' := by rfl

/-- Additivity of the discrete light-sheet forward operator with respect to the sample `u`. -/
theorem discreteLightSheetOp_add (Nx Ny Nz : ℕ) (C_tilde : ℝ)
    (l u₁ u₂ h : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    discreteLightSheetOp Nx Ny Nz C_tilde l (u₁ + u₂) h i j k =
      discreteLightSheetOp Nx Ny Nz C_tilde l u₁ h i j k +
        discreteLightSheetOp Nx Ny Nz C_tilde l u₂ h i j k := by
  simp only [discreteLightSheetOp_apply, Pi.add_apply, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦
    Finset.sum_congr rfl fun k' _ ↦ by ring

/-- Homogeneity of the discrete light-sheet forward operator with respect to the sample `u`. -/
theorem discreteLightSheetOp_smul (Nx Ny Nz : ℕ) (C_tilde c : ℝ)
    (l u h : ℤ → ℤ → ℤ → ℝ) (i j k : ℤ) :
    discreteLightSheetOp Nx Ny Nz C_tilde l (c • u) h i j k =
      c * discreteLightSheetOp Nx Ny Nz C_tilde l u h i j k := by
  simp only [discreteLightSheetOp_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦
    Finset.sum_congr rfl fun k' _ ↦ by ring

/-! ### Inverse Problem Function Spaces, Divergences, Regulariser, and Bregman Geometry -/

/-- Lebesgue space `L^p(Ω)` with respect to restricted 3D Lebesgue volume on `Ω`. -/
abbrev LpSpace (Ω : Opens Space3) (p : ℝ≥0∞) : Type :=
  Lp ℝ p (volume.restrict (Ω : Set Space3))

/-- Almost-everywhere nonnegative cone `L^p_+(Ω)` inside `LpSpace Ω p`. -/
def lpNonnegCone (Ω : Opens Space3) (p : ℝ≥0∞) : Set (LpSpace Ω p) :=
  {u : LpSpace Ω p | 0 ≤ᵐ[volume.restrict (Ω : Set Space3)] u}

theorem lpNonnegCone_def (Ω : Opens Space3) (p : ℝ≥0∞) :
    lpNonnegCone Ω p = {u : LpSpace Ω p | 0 ≤ᵐ[volume.restrict (Ω : Set Space3)] u} := by rfl

@[simp] theorem mem_lpNonnegCone_iff {Ω : Opens Space3} {p : ℝ≥0∞} {u : LpSpace Ω p} :
    u ∈ lpNonnegCone Ω p ↔ 0 ≤ᵐ[volume.restrict (Ω : Set Space3)] u := by rfl

theorem lpNonnegCone_eq_Ici (Ω : Opens Space3) (p : ℝ≥0∞) :
    lpNonnegCone Ω p = Set.Ici (0 : LpSpace Ω p) := by
  ext u; exact Lp.coeFn_nonneg u

theorem zero_mem_lpNonnegCone (Ω : Opens Space3) (p : ℝ≥0∞) :
    (0 : LpSpace Ω p) ∈ lpNonnegCone Ω p := by
  rw [lpNonnegCone_eq_Ici, Set.mem_Ici]

/-- The nonnegative cone `L^p_+(Ω)` is convex. -/
theorem convex_lpNonnegCone (Ω : Opens Space3) (p : ℝ≥0∞) : Convex ℝ (lpNonnegCone Ω p) := by
  intro u hu v hv a b ha hb _
  rw [mem_lpNonnegCone_iff] at hu hv ⊢
  filter_upwards [Lp.coeFn_add (a • u) (b • v), Lp.coeFn_smul a u, Lp.coeFn_smul b v, hu, hv]
    with x hadd hau hbv hux hvx
  simp only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hau hbv hux hvx ⊢
  rw [hadd, hau, hbv]; positivity

/-- The nonnegative cone `L^p_+(Ω)` is norm-closed for `1 ≤ p`. -/
theorem isClosed_lpNonnegCone (Ω : Opens Space3) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    IsClosed (lpNonnegCone Ω p) := by
  rw [lpNonnegCone_eq_Ici]; exact isClosed_Ici

/-- Unit-mass probability density simplex in `L¹_+(Ω)`. -/
def l1ProbSimplex (Ω : Opens Space3) : Set (LpSpace Ω 1) :=
  {g | g ∈ lpNonnegCone Ω 1 ∧ ∫ x in (Ω : Set Space3), g x = 1}

theorem l1ProbSimplex_def (Ω : Opens Space3) :
    l1ProbSimplex Ω = {g | g ∈ lpNonnegCone Ω 1 ∧ ∫ x in (Ω : Set Space3), g x = 1} := by rfl

@[simp] theorem mem_l1ProbSimplex_iff {Ω : Opens Space3} {g : LpSpace Ω 1} :
    g ∈ l1ProbSimplex Ω ↔ g ∈ lpNonnegCone Ω 1 ∧ ∫ x in (Ω : Set Space3), g x = 1 := by rfl

/-- The `L¹` probability simplex is convex. -/
theorem convex_l1ProbSimplex (Ω : Opens Space3) : Convex ℝ (l1ProbSimplex Ω) := by
  intro g₁ hg₁ g₂ hg₂ a b ha hb hab
  rw [mem_l1ProbSimplex_iff] at hg₁ hg₂ ⊢
  refine ⟨convex_lpNonnegCone Ω 1 hg₁.1 hg₂.1 ha hb hab, ?_⟩
  have h1 : Integrable (g₁ : Space3 → ℝ) (volume.restrict (Ω : Set Space3)) :=
    L1.integrable_coeFn g₁
  have h2 : Integrable (g₂ : Space3 → ℝ) (volume.restrict (Ω : Set Space3)) :=
    L1.integrable_coeFn g₂
  have hae : ((a • g₁ + b • g₂ : LpSpace Ω 1) : Space3 → ℝ) =ᵐ[volume.restrict (Ω : Set Space3)]
      fun x ↦ a * g₁ x + b * g₂ x := by
    filter_upwards [Lp.coeFn_add (a • g₁) (b • g₂), Lp.coeFn_smul a g₁, Lp.coeFn_smul b g₂]
      with x hadd ha' hb'
    rw [hadd, Pi.add_apply, ha', hb', Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [integral_congr_ae hae, integral_add (h1.const_mul a) (h2.const_mul b),
    integral_const_mul, integral_const_mul, hg₁.2, hg₂.2]
  linarith

/-- The `L¹` probability simplex is closed in `LpSpace Ω 1`. -/
theorem isClosed_l1ProbSimplex (Ω : Opens Space3) : IsClosed (l1ProbSimplex Ω) := by
  rw [l1ProbSimplex_def]
  exact (isClosed_lpNonnegCone Ω 1).inter
    (isClosed_singleton.preimage MeasureTheory.continuous_integral)

/-- Unit-mass probability density simplex in `L²_+(Ω)`. -/
def l2ProbSimplex (Ω : Opens Space3) : Set (LpSpace Ω 2) :=
  {v | v ∈ lpNonnegCone Ω 2 ∧ ∫ x in (Ω : Set Space3), v x = 1}

theorem l2ProbSimplex_def (Ω : Opens Space3) :
    l2ProbSimplex Ω = {v | v ∈ lpNonnegCone Ω 2 ∧ ∫ x in (Ω : Set Space3), v x = 1} := by rfl

@[simp] theorem mem_l2ProbSimplex_iff {Ω : Opens Space3} {v : LpSpace Ω 2} :
    v ∈ l2ProbSimplex Ω ↔ v ∈ lpNonnegCone Ω 2 ∧ ∫ x in (Ω : Set Space3), v x = 1 := by rfl

/-- Every element of `l2ProbSimplex Ω` is integrable on `Ω`. -/
theorem integrableOn_of_mem_l2ProbSimplex {Ω : Opens Space3} {v : LpSpace Ω 2}
    (hv : v ∈ l2ProbSimplex Ω) : IntegrableOn (v : Space3 → ℝ) (Ω : Set Space3) volume := by
  rw [mem_l2ProbSimplex_iff] at hv
  rw [IntegrableOn]
  by_contra hnot
  have hzero : ∫ x in (Ω : Set Space3), (v : Space3 → ℝ) x = 0 := integral_undef hnot
  linarith [hv.2]

/-- The `L²` probability simplex is convex. -/
theorem convex_l2ProbSimplex (Ω : Opens Space3) : Convex ℝ (l2ProbSimplex Ω) := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab
  have h1 := integrableOn_of_mem_l2ProbSimplex hv₁
  have h2 := integrableOn_of_mem_l2ProbSimplex hv₂
  rw [mem_l2ProbSimplex_iff] at hv₁ hv₂ ⊢
  refine ⟨convex_lpNonnegCone Ω 2 hv₁.1 hv₂.1 ha hb hab, ?_⟩
  have hae : ((a • v₁ + b • v₂ : LpSpace Ω 2) : Space3 → ℝ) =ᵐ[volume.restrict (Ω : Set Space3)]
      fun x ↦ a * v₁ x + b * v₂ x := by
    filter_upwards [Lp.coeFn_add (a • v₁) (b • v₂), Lp.coeFn_smul a v₁, Lp.coeFn_smul b v₂]
      with x hadd ha' hb'
    rw [hadd, Pi.add_apply, ha', hb', Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  rw [integral_congr_ae hae, integral_add (h1.const_mul a) (h2.const_mul b),
    integral_const_mul, integral_const_mul, hv₁.2, hv₂.2]
  linarith

/-- Membership in the Zygmund-Orlicz finite-entropy class `L log L(Ω)`. -/
def MemLLogL (Ω : Opens Space3) (f : Space3 → ℝ) : Prop :=
  IntegrableOn f (Ω : Set Space3) volume ∧
    IntegrableOn (fun x ↦ |f x| * max (Real.log |f x|) 0) (Ω : Set Space3) volume

@[simp] theorem memLLogL_iff {Ω : Opens Space3} {f : Space3 → ℝ} :
    MemLLogL Ω f ↔
      IntegrableOn f (Ω : Set Space3) volume ∧
        IntegrableOn (fun x ↦ |f x| * max (Real.log |f x|) 0) (Ω : Set Space3) volume := by rfl

theorem memLLogL_congr_ae {Ω : Opens Space3} {f g : Space3 → ℝ}
    (h : f =ᵐ[volume.restrict (Ω : Set Space3)] g) : MemLLogL Ω f ↔ MemLLogL Ω g := by
  rw [memLLogL_iff, memLLogL_iff]
  refine and_congr (integrable_congr h) (integrable_congr ?_)
  filter_upwards [h] with x hx; rw [hx]

/-- On any finite-volume open domain `Ω`, every `L²(Ω)` function belongs to `L log L(Ω)`. -/
theorem memLLogL_of_memLp_two {Ω : Opens Space3} (hfin : volume (Ω : Set Space3) < ∞)
    {f : Space3 → ℝ} (hf : MemLp f 2 (volume.restrict (Ω : Set Space3))) :
    MemLLogL Ω f := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set Space3)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
  have hsq : Integrable (fun x ↦ f x ^ 2) (volume.restrict (Ω : Set Space3)) :=
    MemLp.integrable_sq hf
  rw [memLLogL_iff]
  refine ⟨hf.integrable one_le_two, ?_⟩
  have hfm : AEMeasurable (fun x ↦ |f x|) (volume.restrict (Ω : Set Space3)) :=
    hf.aestronglyMeasurable.norm.aemeasurable
  have hmeas : AEStronglyMeasurable (fun x ↦ |f x| * max (Real.log |f x|) 0)
      (volume.restrict (Ω : Set Space3)) :=
    (hfm.mul ((Real.measurable_log.comp_aemeasurable hfm).max
      measurable_const.aemeasurable)).aestronglyMeasurable
  refine hsq.mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) (le_max_right _ _))]
  have hlog : max (Real.log |f x|) 0 ≤ |f x| := by
    refine max_le ?_ (abs_nonneg _)
    by_cases hx : |f x| = 0
    · simp [hx]
    · linarith [Real.log_le_sub_one_of_pos (lt_of_le_of_ne (abs_nonneg _) (Ne.symm hx))]
  calc |f x| * max (Real.log |f x|) 0 ≤ |f x| * |f x| :=
        mul_le_mul_of_nonneg_left hlog (abs_nonneg _)
    _ = f x ^ 2 := by rw [← sq, sq_abs]

/-- Measure on `Space3` with density `ENNReal.ofReal (f x)` relative to `volume.restrict Ω`. -/
noncomputable def densityMeasure (Ω : Opens Space3) (f : Space3 → ℝ) : Measure Space3 :=
  (volume.restrict (Ω : Set Space3)).withDensity (fun x ↦ ENNReal.ofReal (f x))

theorem densityMeasure_def (Ω : Opens Space3) (f : Space3 → ℝ) :
    densityMeasure Ω f =
      (volume.restrict (Ω : Set Space3)).withDensity (fun x ↦ ENNReal.ofReal (f x)) := by rfl

/-- `densityMeasure` depends only on the `volume.restrict Ω`-a.e. equivalence class of `f`. -/
theorem densityMeasure_congr_ae {Ω : Opens Space3} {f g : Space3 → ℝ}
    (h : f =ᵐ[volume.restrict (Ω : Set Space3)] g) :
    densityMeasure Ω f = densityMeasure Ω g := by
  rw [densityMeasure_def, densityMeasure_def]
  refine withDensity_congr_ae ?_
  filter_upwards [h] with x hx; rw [hx]

/-- If `g ∈ l1ProbSimplex Ω`, then `densityMeasure Ω g` is a probability measure. -/
theorem isProbabilityMeasure_densityMeasure_of_mem_l1ProbSimplex {Ω : Opens Space3}
    {g : LpSpace Ω 1} (hg : g ∈ l1ProbSimplex Ω) :
    IsProbabilityMeasure (densityMeasure Ω g) := by
  rw [mem_l1ProbSimplex_iff, mem_lpNonnegCone_iff] at hg
  refine ⟨?_⟩
  rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (L1.integrable_coeFn g) hg.1, hg.2, ENNReal.ofReal_one]

/-- If `v ∈ l2ProbSimplex Ω`, then `densityMeasure Ω v` is a probability measure. -/
theorem isProbabilityMeasure_densityMeasure_of_mem_l2ProbSimplex {Ω : Opens Space3}
    {v : LpSpace Ω 2} (hv : v ∈ l2ProbSimplex Ω) :
    IsProbabilityMeasure (densityMeasure Ω v) := by
  have hint := integrableOn_of_mem_l2ProbSimplex hv
  rw [mem_l2ProbSimplex_iff, mem_lpNonnegCone_iff] at hv
  refine ⟨?_⟩
  rw [densityMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint hv.1, hv.2, ENNReal.ofReal_one]

/-- Extended-real Kullback-Leibler divergence `D_{KL}(v, g)` restricted to the unit-mass simplices
in `L²_+(Ω) × L¹_+(Ω)`. -/
noncomputable def klDivergence (Ω : Opens Space3) (v : LpSpace Ω 2)
    (g : LpSpace Ω 1) : EReal := by
  classical
  exact if v ∈ l2ProbSimplex Ω ∧ g ∈ l1ProbSimplex Ω then
    (InformationTheory.klDiv (densityMeasure Ω v) (densityMeasure Ω g)).toEReal
  else ⊤

theorem klDivergence_def (Ω : Opens Space3) (v : LpSpace Ω 2) (g : LpSpace Ω 1) :
    klDivergence Ω v g = by
      classical
      exact if v ∈ l2ProbSimplex Ω ∧ g ∈ l1ProbSimplex Ω then
        (InformationTheory.klDiv (densityMeasure Ω v) (densityMeasure Ω g)).toEReal
      else ⊤ := by rfl

theorem klDivergence_of_mem {Ω : Opens Space3} {v : LpSpace Ω 2} {g : LpSpace Ω 1}
    (hv : v ∈ l2ProbSimplex Ω) (hg : g ∈ l1ProbSimplex Ω) :
    klDivergence Ω v g =
      (InformationTheory.klDiv (densityMeasure Ω v) (densityMeasure Ω g)).toEReal := by
  classical
  rw [klDivergence_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨hv, hg⟩).elim

theorem klDivergence_eq_top_of_not_mem {Ω : Opens Space3} {v : LpSpace Ω 2} {g : LpSpace Ω 1}
    (h : ¬(v ∈ l2ProbSimplex Ω ∧ g ∈ l1ProbSimplex Ω)) :
    klDivergence Ω v g = ⊤ := by
  classical
  rw [klDivergence_def]
  exact ite_eq_right_iff.mpr fun hmem ↦ (h hmem).elim

theorem klDivergence_nonneg (Ω : Opens Space3) (v : LpSpace Ω 2) (g : LpSpace Ω 1) :
    0 ≤ klDivergence Ω v g := by
  classical
  rw [klDivergence_def]; split_ifs
  · exact EReal.coe_ennreal_nonneg _
  · exact le_top

theorem klDivergence_ne_bot (Ω : Opens Space3) (v : LpSpace Ω 2) (g : LpSpace Ω 1) :
    klDivergence Ω v g ≠ ⊥ :=
  ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (klDivergence_nonneg Ω v g))

/-- Integral representation of `klDivergence Ω v g` when `v ∈ l2ProbSimplex Ω`,
`g ∈ l1ProbSimplex Ω`, `densityMeasure Ω v ≪ densityMeasure Ω g`, and the log-likelihood ratio
is integrable. -/
theorem klDivergence_eq_setIntegral {Ω : Opens Space3} {v : LpSpace Ω 2} {g : LpSpace Ω 1}
    (hv : v ∈ l2ProbSimplex Ω) (hg : g ∈ l1ProbSimplex Ω)
    (hac : densityMeasure Ω v ≪ densityMeasure Ω g)
    (hint : Integrable (MeasureTheory.llr (densityMeasure Ω v) (densityMeasure Ω g))
      (densityMeasure Ω v)) :
    klDivergence Ω v g =
      ((∫ x in (Ω : Set Space3),
        ((g : Space3 → ℝ) x - (v : Space3 → ℝ) x +
          (v : Space3 → ℝ) x * Real.log ((v : Space3 → ℝ) x / (g : Space3 → ℝ) x)) : ℝ) :
        EReal) := by
  let μ := volume.restrict (Ω : Set Space3)
  let vm : Space3 → ℝ := (Lp.aestronglyMeasurable v).mk v
  let gm : Space3 → ℝ := (Lp.aestronglyMeasurable g).mk g
  have hvm_meas : Measurable vm := (Lp.aestronglyMeasurable v).measurable_mk
  have hgm_meas : Measurable gm := (Lp.aestronglyMeasurable g).measurable_mk
  have hvm_ae : (v : Space3 → ℝ) =ᵐ[μ] vm := (Lp.aestronglyMeasurable v).ae_eq_mk
  have hgm_ae : (g : Space3 → ℝ) =ᵐ[μ] gm := (Lp.aestronglyMeasurable g).ae_eq_mk
  have hμv_eq : densityMeasure Ω v = densityMeasure Ω vm := densityMeasure_congr_ae hvm_ae
  have hμg_eq : densityMeasure Ω g = densityMeasure Ω gm := densityMeasure_congr_ae hgm_ae
  have : IsProbabilityMeasure (densityMeasure Ω v) :=
    isProbabilityMeasure_densityMeasure_of_mem_l2ProbSimplex hv
  have hg_prob : IsProbabilityMeasure (densityMeasure Ω g) :=
    isProbabilityMeasure_densityMeasure_of_mem_l1ProbSimplex hg
  have : IsProbabilityMeasure (densityMeasure Ω gm) := hμg_eq ▸ hg_prob
  have hv_nn : ∀ᵐ x ∂μ, 0 ≤ vm x := by
    filter_upwards [(mem_lpNonnegCone_iff.mp (mem_l2ProbSimplex_iff.mp hv).1), hvm_ae]
      with x h0 hx
    simpa [hx] using h0
  have hg_nn : ∀ᵐ x ∂μ, 0 ≤ gm x := by
    filter_upwards [(mem_lpNonnegCone_iff.mp (mem_l1ProbSimplex_iff.mp hg).1), hgm_ae]
      with x h0 hx
    simpa [hx] using h0
  have hS : MeasurableSet {x : Space3 | gm x ≤ 0} := measurableSet_Iic.preimage hgm_meas
  have hμg_S : densityMeasure Ω gm {x | gm x ≤ 0} = 0 := by
    rw [densityMeasure_def, withDensity_apply _ hS,
      setLIntegral_congr_fun hS fun x hx ↦ ENNReal.ofReal_eq_zero.mpr hx]
    simp
  have hac' : densityMeasure Ω vm ≪ densityMeasure Ω gm := by rwa [← hμv_eq, ← hμg_eq]
  have hμv_S : densityMeasure Ω vm {x | gm x ≤ 0} = 0 := hac' hμg_S
  have hvm_ofReal : Measurable fun x ↦ ENNReal.ofReal (vm x) :=
    ENNReal.measurable_ofReal.comp hvm_meas
  rw [densityMeasure_def, withDensity_apply _ hS, lintegral_eq_zero_iff hvm_ofReal] at hμv_S
  have hzero_imp : ∀ᵐ x ∂μ, gm x ≤ 0 → vm x ≤ 0 := by
    filter_upwards [(ae_restrict_iff' hS).mp hμv_S] with x hx hgx
    exact ENNReal.ofReal_eq_zero.mp (hx hgx)
  let fg : Space3 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (gm x)
  let r : Space3 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (vm x / gm x)
  have hfg_meas : Measurable fg := ENNReal.measurable_ofReal.comp hgm_meas
  have hr_meas : Measurable r := ENNReal.measurable_ofReal.comp (hvm_meas.div hgm_meas)
  have hmul_ae : fg * r =ᵐ[μ] fun x ↦ ENNReal.ofReal (vm x) := by
    filter_upwards [hv_nn, hg_nn, hzero_imp] with x hv0 hg0 himp
    simp only [Pi.mul_apply, fg, r]
    rcases lt_or_eq_of_le hg0 with hg_pos | hg_zero
    · rw [← ENNReal.ofReal_mul hg0, mul_div_cancel₀ _ hg_pos.ne']
    · have hv_zero : vm x = 0 := le_antisymm (himp hg_zero.symm.le) hv0
      simp [← hg_zero, hv_zero]
  have hmul_meas : densityMeasure Ω vm = (densityMeasure Ω gm).withDensity r := by
    rw [densityMeasure_def, densityMeasure_def, ← withDensity_mul μ hfg_meas hr_meas]
    exact withDensity_congr_ae hmul_ae.symm
  have hrn : (densityMeasure Ω v).rnDeriv (densityMeasure Ω gm) =ᵐ[densityMeasure Ω gm] r := by
    rw [hμv_eq, hmul_meas]
    exact Measure.rnDeriv_withDensity (densityMeasure Ω gm) hr_meas
  have hr_toReal : ∀ᵐ x ∂densityMeasure Ω gm, (r x).toReal = vm x / gm x := by
    refine (withDensity_absolutelyContinuous μ fg).ae_le ?_
    filter_upwards [hv_nn, hg_nn] with x hv0 hg0
    exact ENNReal.toReal_ofReal (div_nonneg hv0 hg0)
  have hne_top : InformationTheory.klDiv (densityMeasure Ω v) (densityMeasure Ω g) ≠ ∞ :=
    InformationTheory.klDiv_ne_top hac hint
  rw [klDivergence_of_mem hv hg, ← ENNReal.ofReal_toReal hne_top, EReal.coe_ennreal_ofReal,
    max_eq_left ENNReal.toReal_nonneg]
  congr 1
  rw [InformationTheory.toReal_klDiv_eq_integral_klFun hac, hμg_eq]
  have hint_eq : ∫ x, InformationTheory.klFun
        ((densityMeasure Ω v).rnDeriv (densityMeasure Ω gm) x).toReal ∂densityMeasure Ω gm =
      ∫ x, InformationTheory.klFun (vm x / gm x) ∂densityMeasure Ω gm := by
    refine integral_congr_ae ?_
    filter_upwards [hrn, hr_toReal] with x hx htr
    rw [hx, htr]
  rw [hint_eq, densityMeasure_def, integral_withDensity_eq_integral_toReal_smul hfg_meas
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [hvm_ae, hgm_ae, hv_nn, hg_nn, hzero_imp] with x hvx hgx hv0 hg0 himp
  simp only [fg, smul_eq_mul, InformationTheory.klFun_apply]
  rw [← hvx] at hv0 himp ⊢
  rw [← hgx] at hg0 himp ⊢
  rcases lt_or_eq_of_le hg0 with hg_pos | hg_zero
  · rw [ENNReal.toReal_ofReal hg0]
    have hg_ne : (g : Space3 → ℝ) x ≠ 0 := hg_pos.ne'
    field_simp [hg_ne]
    ring
  · have hv_zero : (v : Space3 → ℝ) x = 0 := le_antisymm (himp hg_zero.symm.le) hv0
    simp [← hg_zero, hv_zero]

/-- Mixed Poisson-Gaussian infimal-convolution data fidelity `Φ(g, f)`. -/
noncomputable def infConvFidelity (Ω : Opens Space3) (g : LpSpace Ω 1)
    (f : LpSpace Ω 2) : EReal :=
  ⨅ v ∈ lpNonnegCone Ω 2, (((‖f - v‖ ^ 2 / 2 : ℝ) : EReal) + klDivergence Ω v g)

theorem infConvFidelity_def (Ω : Opens Space3) (g : LpSpace Ω 1) :
    infConvFidelity Ω g = fun f ↦
      ⨅ v ∈ lpNonnegCone Ω 2, (((‖f - v‖ ^ 2 / 2 : ℝ) : EReal) + klDivergence Ω v g) := by rfl

@[simp] theorem infConvFidelity_apply (Ω : Opens Space3) (g : LpSpace Ω 1) (f : LpSpace Ω 2) :
    infConvFidelity Ω g f =
      ⨅ v ∈ lpNonnegCone Ω 2, (((‖f - v‖ ^ 2 / 2 : ℝ) : EReal) + klDivergence Ω v g) := by rfl

theorem infConvFidelity_nonneg (Ω : Opens Space3) (g : LpSpace Ω 1) (f : LpSpace Ω 2) :
    0 ≤ infConvFidelity Ω g f := by
  rw [infConvFidelity_apply]
  exact le_iInf₂ fun v _ ↦ add_nonneg (EReal.coe_nonneg.mpr (by positivity))
    (klDivergence_nonneg Ω v g)

theorem infConvFidelity_ne_bot (Ω : Opens Space3) (g : LpSpace Ω 1) (f : LpSpace Ω 2) :
    infConvFidelity Ω g f ≠ ⊥ :=
  ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (infConvFidelity_nonneg Ω g f))

/-- The infimal-convolution fidelity `infConvFidelity Ω g` coincides with the Moreau-Yosida
regularisation of `v ↦ klDivergence Ω v g` at parameter `τ = 1`. -/
theorem infConvFidelity_eq_moreauYosida (Ω : Opens Space3) (g : LpSpace Ω 1)
    (f : LpSpace Ω 2) :
    infConvFidelity Ω g f = TauCeti.moreauYosida (fun v ↦ klDivergence Ω v g) 1 f := by
  rw [infConvFidelity_apply, TauCeti.moreauYosida_eq_iInf]
  refine iInf_congr fun v ↦ ?_
  have hdist : ((edist f v ^ 2 / (2 * (1 : ℝ≥0)) : ℝ≥0∞) : EReal) =
      ((‖f - v‖ ^ 2 / 2 : ℝ) : EReal) := by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one f v, dist_eq_norm]; simp
  rw [hdist]
  by_cases hv : v ∈ lpNonnegCone Ω 2
  · rw [iInf_pos hv, add_comm]
  · rw [iInf_neg hv,
      klDivergence_eq_top_of_not_mem fun hmem ↦ hv (mem_l2ProbSimplex_iff.mp hmem.1).1,
      EReal.top_add_coe]

/-- Extended-real total variation functional on `LpSpace Ω p`. -/
noncomputable def tvExtended (Ω : Opens Space3) (p : ℝ≥0∞) (u : LpSpace Ω p) : EReal := by
  classical
  exact if TauCeti.MemBV volume Ω u then (TauCeti.totalVariationOn volume Ω u).toEReal else ⊤

theorem tvExtended_def (Ω : Opens Space3) (p : ℝ≥0∞) (u : LpSpace Ω p) :
    tvExtended Ω p u = by
      classical
      exact if TauCeti.MemBV volume Ω u then
        (TauCeti.totalVariationOn volume Ω u).toEReal
      else ⊤ := by rfl

theorem tvExtended_of_memBV {Ω : Opens Space3} {p : ℝ≥0∞} {u : LpSpace Ω p}
    (hu : TauCeti.MemBV volume Ω u) :
    tvExtended Ω p u = (TauCeti.totalVariationOn volume Ω u).toEReal := by
  classical
  rw [tvExtended_def]; exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hu).elim

theorem tvExtended_of_not_memBV {Ω : Opens Space3} {p : ℝ≥0∞} {u : LpSpace Ω p}
    (hu : ¬TauCeti.MemBV volume Ω u) : tvExtended Ω p u = ⊤ := by
  classical
  rw [tvExtended_def]; exact ite_eq_right_iff.mpr fun hmem ↦ (hu hmem).elim

theorem tvExtended_nonneg (Ω : Opens Space3) (p : ℝ≥0∞) (u : LpSpace Ω p) :
    0 ≤ tvExtended Ω p u := by
  classical
  rw [tvExtended_def]; split_ifs
  · exact EReal.coe_ennreal_nonneg _
  · exact le_top

theorem tvExtended_ne_bot (Ω : Opens Space3) (p : ℝ≥0∞) (u : LpSpace Ω p) :
    tvExtended Ω p u ≠ ⊥ :=
  ne_of_gt (lt_of_lt_of_le EReal.bot_lt_zero (tvExtended_nonneg Ω p u))

/-- On a bounded open set `Ω` with `1 ≤ p`, `tvExtended Ω p u` unconditionally coincides with
`(TauCeti.totalVariationOn volume Ω u).toEReal`. -/
theorem tvExtended_eq_totalVariationOn_of_isBounded {Ω : Opens Space3} {p : ℝ≥0∞}
    (hbdd : Bornology.IsBounded (Ω : Set Space3)) (hp : 1 ≤ p) (u : LpSpace Ω p) :
    tvExtended Ω p u = (TauCeti.totalVariationOn volume Ω u).toEReal := by
  by_cases hbv : TauCeti.MemBV volume Ω u
  · exact tvExtended_of_memBV hbv
  · rw [tvExtended_of_not_memBV hbv]
    have : IsFiniteMeasure (volume.restrict (Ω : Set Space3)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hbdd.measure_lt_top⟩
    have hint : IntegrableOn (u : Space3 → ℝ) (Ω : Set Space3) volume :=
      (Lp.memLp u).integrable hp
    have htop : TauCeti.totalVariationOn volume Ω u = ∞ := by
      rw [← not_lt_top_iff]
      exact fun hlt ↦ hbv (TauCeti.memBV_iff.mpr ⟨hint, hlt⟩)
    rw [htop, EReal.coe_ennreal_top]

/-- Reduced primal variational regularisation objective `Φ(L u, f) + α TV(u)` on `L^p_+(Ω)`. -/
noncomputable def varRegObjective (Ω : Opens Space3) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1) (f : LpSpace Ω 2) (α : ℝ) (u : LpSpace Ω p) : EReal := by
  classical
  exact if u ∈ lpNonnegCone Ω p ∧ TauCeti.MemBV volume Ω u then
    infConvFidelity Ω (L u) f + ((α * (TauCeti.totalVariationOn volume Ω u).toReal : ℝ) : EReal)
  else ⊤

theorem varRegObjective_def (Ω : Opens Space3) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1) (f : LpSpace Ω 2) (α : ℝ) (u : LpSpace Ω p) :
    varRegObjective Ω p L f α u = by
      classical
      exact if u ∈ lpNonnegCone Ω p ∧ TauCeti.MemBV volume Ω u then
        infConvFidelity Ω (L u) f +
          ((α * (TauCeti.totalVariationOn volume Ω u).toReal : ℝ) : EReal)
      else ⊤ := by rfl

theorem varRegObjective_of_mem {Ω : Opens Space3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f : LpSpace Ω 2} {α : ℝ} {u : LpSpace Ω p}
    (hu : u ∈ lpNonnegCone Ω p) (hbv : TauCeti.MemBV volume Ω u) :
    varRegObjective Ω p L f α u =
      infConvFidelity Ω (L u) f +
        ((α * (TauCeti.totalVariationOn volume Ω u).toReal : ℝ) : EReal) := by
  classical
  rw [varRegObjective_def]; exact ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨hu, hbv⟩).elim

theorem varRegObjective_of_not_mem {Ω : Opens Space3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f : LpSpace Ω 2} {α : ℝ} {u : LpSpace Ω p}
    (h : ¬(u ∈ lpNonnegCone Ω p ∧ TauCeti.MemBV volume Ω u)) :
    varRegObjective Ω p L f α u = ⊤ := by
  classical
  rw [varRegObjective_def]; exact ite_eq_right_iff.mpr fun hmem ↦ (h hmem).elim

/-- Proper minimiser of the primal variational regularisation problem over `L^p_+(Ω)`. -/
def IsVarRegMinimizer (Ω : Opens Space3) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1) (f : LpSpace Ω 2) (α : ℝ) (u : LpSpace Ω p) : Prop :=
  u ∈ lpNonnegCone Ω p ∧ varRegObjective Ω p L f α u ≠ ⊤ ∧
    ∀ u' ∈ lpNonnegCone Ω p, varRegObjective Ω p L f α u ≤ varRegObjective Ω p L f α u'

@[simp] theorem isVarRegMinimizer_iff {Ω : Opens Space3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f : LpSpace Ω 2} {α : ℝ} {u : LpSpace Ω p} :
    IsVarRegMinimizer Ω p L f α u ↔
      u ∈ lpNonnegCone Ω p ∧ varRegObjective Ω p L f α u ≠ ⊤ ∧
        ∀ u' ∈ lpNonnegCone Ω p,
          varRegObjective Ω p L f α u ≤ varRegObjective Ω p L f α u' := by rfl

/-- Joint variational regularisation objective `1/2 ‖f - v‖_{L²}² + D_{KL}(v, L u) + α TV(u)`. -/
noncomputable def jointVarRegObjective (Ω : Opens Space3) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1) (f : LpSpace Ω 2) (α : ℝ)
    (u : LpSpace Ω p) (v : LpSpace Ω 2) : EReal := by
  classical
  exact if u ∈ lpNonnegCone Ω p ∧ v ∈ lpNonnegCone Ω 2 ∧ TauCeti.MemBV volume Ω u then
    ((‖f - v‖ ^ 2 / 2 : ℝ) : EReal) + klDivergence Ω v (L u) +
      ((α * (TauCeti.totalVariationOn volume Ω u).toReal : ℝ) : EReal)
  else ⊤

theorem jointVarRegObjective_def (Ω : Opens Space3) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1) (f : LpSpace Ω 2) (α : ℝ)
    (u : LpSpace Ω p) (v : LpSpace Ω 2) :
    jointVarRegObjective Ω p L f α u v = by
      classical
      exact if u ∈ lpNonnegCone Ω p ∧ v ∈ lpNonnegCone Ω 2 ∧ TauCeti.MemBV volume Ω u then
        ((‖f - v‖ ^ 2 / 2 : ℝ) : EReal) + klDivergence Ω v (L u) +
          ((α * (TauCeti.totalVariationOn volume Ω u).toReal : ℝ) : EReal)
      else ⊤ := by rfl

theorem jointVarRegObjective_of_mem {Ω : Opens Space3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f : LpSpace Ω 2} {α : ℝ}
    {u : LpSpace Ω p} {v : LpSpace Ω 2}
    (hu : u ∈ lpNonnegCone Ω p) (hv : v ∈ lpNonnegCone Ω 2) (hbv : TauCeti.MemBV volume Ω u) :
    jointVarRegObjective Ω p L f α u v =
      ((‖f - v‖ ^ 2 / 2 : ℝ) : EReal) + klDivergence Ω v (L u) +
        ((α * (TauCeti.totalVariationOn volume Ω u).toReal : ℝ) : EReal) := by
  classical
  rw [jointVarRegObjective_def]; exact ite_eq_left_iff.mpr fun hnot ↦ (hnot ⟨hu, hv, hbv⟩).elim

theorem jointVarRegObjective_of_not_mem {Ω : Opens Space3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f : LpSpace Ω 2} {α : ℝ}
    {u : LpSpace Ω p} {v : LpSpace Ω 2}
    (h : ¬(u ∈ lpNonnegCone Ω p ∧ v ∈ lpNonnegCone Ω 2 ∧ TauCeti.MemBV volume Ω u)) :
    jointVarRegObjective Ω p L f α u v = ⊤ := by
  classical
  rw [jointVarRegObjective_def]; exact ite_eq_right_iff.mpr fun hmem ↦ (h hmem).elim

/-- Proper joint minimiser `(u, v)` of the expanded regularisation objective on
`L^p_+(Ω) × L²_+(Ω)`. -/
def IsJointVarRegMinimizer (Ω : Opens Space3) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1) (f : LpSpace Ω 2) (α : ℝ)
    (u : LpSpace Ω p) (v : LpSpace Ω 2) : Prop :=
  u ∈ lpNonnegCone Ω p ∧ v ∈ lpNonnegCone Ω 2 ∧ jointVarRegObjective Ω p L f α u v ≠ ⊤ ∧
    ∀ u' ∈ lpNonnegCone Ω p, ∀ v' ∈ lpNonnegCone Ω 2,
      jointVarRegObjective Ω p L f α u v ≤ jointVarRegObjective Ω p L f α u' v'

@[simp] theorem isJointVarRegMinimizer_iff {Ω : Opens Space3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f : LpSpace Ω 2} {α : ℝ}
    {u : LpSpace Ω p} {v : LpSpace Ω 2} :
    IsJointVarRegMinimizer Ω p L f α u v ↔
      u ∈ lpNonnegCone Ω p ∧ v ∈ lpNonnegCone Ω 2 ∧ jointVarRegObjective Ω p L f α u v ≠ ⊤ ∧
        ∀ u' ∈ lpNonnegCone Ω p, ∀ v' ∈ lpNonnegCone Ω 2,
          jointVarRegObjective Ω p L f α u v ≤ jointVarRegObjective Ω p L f α u' v' := by rfl

/-- Nonnegative total-variation-minimising exact solution `u†` of `L u = f_bar`. -/
def IsTVMinimizingSolution (Ω : Opens Space3) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1) (f_bar : LpSpace Ω 1) (u_dag : LpSpace Ω p) : Prop :=
  u_dag ∈ lpNonnegCone Ω p ∧ tvExtended Ω p u_dag ≠ ⊤ ∧ L u_dag = f_bar ∧
    ∀ u ∈ lpNonnegCone Ω p, L u = f_bar → tvExtended Ω p u_dag ≤ tvExtended Ω p u

@[simp] theorem isTVMinimizingSolution_iff {Ω : Opens Space3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f_bar : LpSpace Ω 1} {u_dag : LpSpace Ω p} :
    IsTVMinimizingSolution Ω p L f_bar u_dag ↔
      u_dag ∈ lpNonnegCone Ω p ∧ tvExtended Ω p u_dag ≠ ⊤ ∧ L u_dag = f_bar ∧
        ∀ u ∈ lpNonnegCone Ω p, L u = f_bar → tvExtended Ω p u_dag ≤ tvExtended Ω p u := by rfl

/-- Canonical bilinear evaluation pairing `(x, q) ↦ q x` between a real normed space `X` and its
continuous dual `StrongDual ℝ X`. -/
def dualPairing (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] :
    X →ₗ[ℝ] StrongDual ℝ X →ₗ[ℝ] ℝ :=
  LinearMap.flip (ContinuousLinearMap.coeLM ℝ)

@[simp] theorem dualPairing_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : X) (q : StrongDual ℝ X) : dualPairing X x q = q x := by rfl

/-- Generalised Bregman distance `D_J^q(x, y) = J(x) - J(y) - ⟨q, x - y⟩` associated with an
extended-real functional `J : X → EReal` and dual element `q : StrongDual ℝ X`. -/
noncomputable def genBregmanDist {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J : X → EReal) (q : StrongDual ℝ X) (x y : X) : EReal :=
  J x - J y - ((q (x - y) : ℝ) : EReal)

theorem genBregmanDist_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J : X → EReal) (q : StrongDual ℝ X) :
    genBregmanDist J q = fun x y ↦ J x - J y - ((q (x - y) : ℝ) : EReal) := by rfl

@[simp] theorem genBregmanDist_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J : X → EReal) (q : StrongDual ℝ X) (x y : X) :
    genBregmanDist J q x y = J x - J y - ((q (x - y) : ℝ) : EReal) := by rfl

/-- Generalised Bregman distance is nonnegative whenever `q ∈ ∂J(y)`. -/
theorem genBregmanDist_nonneg_of_mem_subdifferential {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {J : X → EReal} {q : StrongDual ℝ X} {x y : X}
    (hq : q ∈ TauCeti.subdifferential (dualPairing X) J y) :
    0 ≤ genBregmanDist J q x y := by
  have hy_bot := TauCeti.ne_bot_of_mem_subdifferential (dualPairing X) hq
  have hy_top := TauCeti.ne_top_of_mem_subdifferential (dualPairing X) hq
  have hle := TauCeti.add_le_of_mem_subdifferential (dualPairing X) hq x
  have hx_bot := TauCeti.apply_ne_bot_of_mem_subdifferential (dualPairing X) hq x
  rw [dualPairing_apply] at hle
  lift J y to ℝ using ⟨hy_top, hy_bot⟩ with ry hry
  rw [genBregmanDist_apply, ← hry]
  induction hJx : J x using EReal.rec with
  | bot => exact (hx_bot hJx).elim
  | coe rx =>
    rw [hJx] at hle
    norm_cast at hle ⊢
    linarith
  | top =>
    rw [EReal.top_sub_coe, EReal.top_sub_coe]
    exact le_top

/-- Symmetric Bregman distance `D_J^{p, q}(x, y) = ⟨p - q, x - y⟩`. -/
def symmBregmanDist {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p q : StrongDual ℝ X) (x y : X) : ℝ :=
  (p - q) (x - y)

theorem symmBregmanDist_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p q : StrongDual ℝ X) : symmBregmanDist p q = fun x y ↦ (p - q) (x - y) := by rfl

@[simp] theorem symmBregmanDist_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p q : StrongDual ℝ X) (x y : X) : symmBregmanDist p q x y = (p - q) (x - y) := by rfl

/-- When `J x` and `J y` are finite, the sum `D_J^q(x, y) + D_J^p(y, x)` equals the symmetric
Bregman distance `D_J^{p, q}(x, y)`. -/
theorem genBregmanDist_add_genBregmanDist_eq_symmBregmanDist {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {J : X → EReal} (p q : StrongDual ℝ X) {x y : X}
    (hx_bot : J x ≠ ⊥) (hx_top : J x ≠ ⊤) (hy_bot : J y ≠ ⊥) (hy_top : J y ≠ ⊤) :
    genBregmanDist J q x y + genBregmanDist J p y x =
      ((symmBregmanDist p q x y : ℝ) : EReal) := by
  lift J x to ℝ using ⟨hx_top, hx_bot⟩ with rx hrx
  lift J y to ℝ using ⟨hy_top, hy_bot⟩ with ry hry
  rw [genBregmanDist_apply, genBregmanDist_apply, symmBregmanDist_apply, ← hrx, ← hry]
  have hmap : (p - q) (x - y) = -q (x - y) - p (y - x) := by
    rw [sub_apply, map_sub, map_sub, map_sub]; ring
  rw [hmap]
  norm_cast; ring

/-- Adjoint action `L* μ ∈ (L^p(Ω))*` of a bounded multiplier `μ ∈ L^∞(Ω)` composed with
`L : L^p(Ω) →L[ℝ] L¹(Ω)`, mapping `u ↦ ∫_Ω μ(x) (L u)(x) dx`. -/
noncomputable def adjointL1Linfty (Ω : Opens Space3) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1) (μ : LpSpace Ω ∞) : StrongDual ℝ (LpSpace Ω p) :=
  ((ContinuousLinearMap.mul ℝ ℝ).lpPairing (volume.restrict (Ω : Set Space3)) ∞ 1 μ).comp L

theorem adjointL1Linfty_def (Ω : Opens Space3) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1) (μ : LpSpace Ω ∞) :
    adjointL1Linfty Ω p L μ =
      ((ContinuousLinearMap.mul ℝ ℝ).lpPairing
        (volume.restrict (Ω : Set Space3)) ∞ 1 μ).comp L := by rfl

@[simp] theorem adjointL1Linfty_apply (Ω : Opens Space3) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1) (μ : LpSpace Ω ∞) (u : LpSpace Ω p) :
    adjointL1Linfty Ω p L μ u =
      ∫ x in (Ω : Set Space3), (μ : Space3 → ℝ) x * (L u : Space3 → ℝ) x := by
  rw [adjointL1Linfty_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.lpPairing_mul_eq_integral]

/-- Hölder boundedness of `adjointL1Linfty`: `|⟨L* μ, u⟩| ≤ ‖μ‖_{L^∞} ‖L u‖_{L¹}`. -/
theorem abs_adjointL1Linfty_apply_le_mul_norm_apply (Ω : Opens Space3) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1) (μ : LpSpace Ω ∞) (u : LpSpace Ω p) :
    |adjointL1Linfty Ω p L μ u| ≤ ‖μ‖ * ‖L u‖ := by
  rw [adjointL1Linfty_apply]
  have henorm := TauCeti.enorm_integral_smul_le (μ := volume.restrict (Ω : Set Space3))
    (p := ∞) (q := 1) (a := (μ : Space3 → ℝ)) (f := (L u : Space3 → ℝ))
  simp only [smul_eq_mul] at henorm
  have h1 : (‖∫ x in (Ω : Set Space3), (μ : Space3 → ℝ) x * (L u : Space3 → ℝ) x‖ₑ).toReal ≤
      (eLpNorm (μ : Space3 → ℝ) ∞ (volume.restrict (Ω : Set Space3)) *
        eLpNorm (L u : Space3 → ℝ) 1 (volume.restrict (Ω : Set Space3))).toReal :=
    ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_lt_top μ).ne (Lp.eLpNorm_lt_top (L u)).ne)
      henorm
  simpa [ENNReal.toReal_mul, ← Lp.norm_def, Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg _)] using h1

/-- Operator-norm bound `|⟨L* μ, u⟩| ≤ ‖μ‖_{L^∞} ‖L‖ ‖u‖_{L^p}`. -/
theorem abs_adjointL1Linfty_apply_le (Ω : Opens Space3) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1) (μ : LpSpace Ω ∞) (u : LpSpace Ω p) :
    |adjointL1Linfty Ω p L μ u| ≤ ‖μ‖ * ‖L‖ * ‖u‖ :=
  (abs_adjointL1Linfty_apply_le_mul_norm_apply Ω p L μ u).trans
    ((mul_le_mul_of_nonneg_left (L.le_opNorm u) (norm_nonneg μ)).trans_eq (mul_assoc _ _ _).symm)

/-- Dual norm estimate `‖L* μ‖ ≤ ‖μ‖_{L^∞} ‖L‖`. -/
theorem norm_adjointL1Linfty_le (Ω : Opens Space3) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1) (μ : LpSpace Ω ∞) :
    ‖adjointL1Linfty Ω p L μ‖ ≤ ‖μ‖ * ‖L‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg μ) (norm_nonneg L)) fun u ↦ by
    rw [Real.norm_eq_abs]; exact abs_adjointL1Linfty_apply_le Ω p L μ u

/-- Source condition `L* μ† ∈ ∂TV(u†)` for convergence rates of total-variation regularisation. -/
def SatisfiesSourceCondition (Ω : Opens Space3) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1) (u_dag : LpSpace Ω p) (μ_dag : LpSpace Ω ∞) : Prop :=
  adjointL1Linfty Ω p L μ_dag ∈ TauCeti.subdifferential (dualPairing (LpSpace Ω p))
    (tvExtended Ω p) u_dag

@[simp] theorem satisfiesSourceCondition_iff {Ω : Opens Space3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {u_dag : LpSpace Ω p} {μ_dag : LpSpace Ω ∞} :
    SatisfiesSourceCondition Ω p L u_dag μ_dag ↔
      adjointL1Linfty Ω p L μ_dag ∈
        TauCeti.subdifferential (dualPairing (LpSpace Ω p)) (tvExtended Ω p) u_dag := by rfl

/-- Morozov discrepancy admissible parameter set `{α > 0 | ∃ u^α, Φ(L u^α, f) ≤ τ δ}`. -/
def discrepancySet (Ω : Opens Space3) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1) (f : LpSpace Ω 2) (τ δ : ℝ) : Set ℝ :=
  {α : ℝ | 0 < α ∧ ∃ u, IsVarRegMinimizer Ω p L f α u ∧
    infConvFidelity Ω (L u) f ≤ ((τ * δ : ℝ) : EReal)}

theorem discrepancySet_def (Ω : Opens Space3) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1) (f : LpSpace Ω 2) (τ δ : ℝ) :
    discrepancySet Ω p L f τ δ =
      {α : ℝ | 0 < α ∧ ∃ u, IsVarRegMinimizer Ω p L f α u ∧
        infConvFidelity Ω (L u) f ≤ ((τ * δ : ℝ) : EReal)} := by rfl

@[simp] theorem mem_discrepancySet_iff {Ω : Opens Space3} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {L : LpSpace Ω p →L[ℝ] LpSpace Ω 1} {f : LpSpace Ω 2} {τ δ α : ℝ} :
    α ∈ discrepancySet Ω p L f τ δ ↔
      0 < α ∧ ∃ u, IsVarRegMinimizer Ω p L f α u ∧
        infConvFidelity Ω (L u) f ≤ ((τ * δ : ℝ) : EReal) := by rfl

/-- Morozov discrepancy regularisation parameter `α(f, δ) = sup (discrepancySet Ω p L f τ δ)`. -/
noncomputable def discrepancyParam (Ω : Opens Space3) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1) (f : LpSpace Ω 2) (τ δ : ℝ) : ℝ :=
  sSup (discrepancySet Ω p L f τ δ)

theorem discrepancyParam_def (Ω : Opens Space3) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (L : LpSpace Ω p →L[ℝ] LpSpace Ω 1) (f : LpSpace Ω 2) (τ δ : ℝ) :
    discrepancyParam Ω p L f τ δ = sSup (discrepancySet Ω p L f τ δ) := by rfl

end Papers.arxiv_2108_03642
