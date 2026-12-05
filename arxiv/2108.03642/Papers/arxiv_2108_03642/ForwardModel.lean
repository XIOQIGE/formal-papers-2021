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

public import Papers.arxiv_2108_03642.Defs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Light-Sheet Microscope Forward Model, Zernike Basis, and Operator Boundedness

This module establishes the analytical properties of the spatially varying light-sheet microscopy
forward model and its optical point spread functions under standard Lean axioms:

1. **Physical microscope derivation and transverse-convolution rewrite**: the three-step physical
   imaging sequence (`illuminateSlice`, `convolve3DPSF`, `sliceAtZero`), its equivalence to
   `lightSheetIntegral` under axial PSF symmetry, the Fubini decomposition into two-dimensional
   transverse convolutions integrated over the axial coordinate (`conv2DSlice`,
   `lightSheetIntegral_eq_integral_conv2DSlice`), and an explicit smooth compactly supported
   witness proving that `lightSheetIntegral` is not translation invariant
   (`exists_not_translation_invariant_lightSheetIntegral`).
2. **Fringe Zernike aberration basis and PSF regularity**: closed-form polar identities for all
   15 fringe Zernike modes `zernikeTablePolar j` (`j : Fin 15`), global continuity of
   `zernikeTableDisk`, and continuity, nonnegativity, and uniform `L^∞` bounds for
   `defocusedPSF`, `beamPSF`, `zernikePSF`, and `blurredZernikePSF`.
3. **Bounded `L^p(Ω) → L¹(Ω)` and `L^p(Ω) → L²(Ω)` forward operators and kernel analysis**:
   the constant-one element `constOneLp`, the bundled continuous linear operators `lightSheetCLM`
   and `lightSheetCLM_L2` with explicit Hölder norm bounds and cone-positivity preservation, the
   sharp positive-overlap criterion `constOneLp_notMem_ker_lightSheetCLM` (with centered corollary
   `constOneLp_notMem_ker_of_pos_at_zero`), and the smooth compactly supported counterexample
   `exists_overlapping_support_constOneLp_mem_ker` on `rectDomain 2 2 2`.

## Main declarations

* `Papers.arxiv_2108_03642.illuminateSlice`, `Papers.arxiv_2108_03642.convolve3DPSF`,
  `Papers.arxiv_2108_03642.sliceAtZero`,
  `Papers.arxiv_2108_03642.sliceAtZero_convolve3DPSF_illuminateSlice`: three-step physical
  microscope derivation of `lightSheetIntegral`.
* `Papers.arxiv_2108_03642.conv2DSlice`,
  `Papers.arxiv_2108_03642.lightSheetIntegral_eq_integral_conv2DSlice`,
  `Papers.arxiv_2108_03642.exists_not_translation_invariant_lightSheetIntegral`: transverse 2D
  convolution decomposition and spatial-variance witness.
* `Papers.arxiv_2108_03642.zernikeTablePolar_one` ..
  `Papers.arxiv_2108_03642.zernikeTablePolar_fourteen`,
  `Papers.arxiv_2108_03642.zernikeTablePolar_table`: closed-form polar formulas for all 15
  fringe Zernike polynomials.
* `Papers.arxiv_2108_03642.defocusedPSF_pupilFun_le`, `Papers.arxiv_2108_03642.beamPSF_le`,
  `Papers.arxiv_2108_03642.zernikePSF_le`, `Papers.arxiv_2108_03642.blurredZernikePSF_le`,
  `Papers.arxiv_2108_03642.continuous_beamPSF`,
  `Papers.arxiv_2108_03642.continuous_zernikePSF`: uniform boundedness and continuity of the
  physical PSFs.
* `Papers.arxiv_2108_03642.constOneLp`, `Papers.arxiv_2108_03642.lightSheetCLM`,
  `Papers.arxiv_2108_03642.lightSheetCLM_L2`,
  `Papers.arxiv_2108_03642.norm_lightSheetCLM_apply_le`,
  `Papers.arxiv_2108_03642.lightSheetCLM_mem_lpNonnegCone`: continuous linear forward operators
  on `LpSpace Ω p`, explicit Hölder norm estimates, and positivity preservation.
* `Papers.arxiv_2108_03642.constOneLp_notMem_ker_lightSheetCLM`,
  `Papers.arxiv_2108_03642.constOneLp_notMem_ker_of_pos_at_zero`,
  `Papers.arxiv_2108_03642.exists_overlapping_support_constOneLp_mem_ker`: sharp kernel
  exclusion criterion for `constOneLp` and smooth compactly supported counterexample to
  unshifted support-overlap sufficiency.

## Source correspondence

* `arXiv:2108.03642v1`, Section 2.1–2.2 (``, ``):
  ``, three-step derivation, ``, and
  non-translation invariance remark.
* `arXiv:2108.03642v1`, Section 2.3 (``): ``,
  ``, ``, ``, and
  ``.
* `arXiv:2108.03642v1`, Section 3.1 (``): ``.

## Formalization Notes

* In `arXiv:2108.03642v1`, Section 3.1, `` states that nonnegativity of `l`
  and `h` together with `supp(l) ∩ supp(h) ≠ ∅` suffices for `𝟏 ∉ ker L`; in its proof, the axial
  shift `w' = w - z` is omitted in `L 𝟏` and the double integral over `Ω × Ω` is bounded below as
  if `(x - s, y - t)` coincided with `(x, y)`. On `Ω = rectDomain 2 2 2 = (-1, 1)³`,
  `exists_overlapping_support_constOneLp_mem_ker` constructs identical smooth nonnegative bump
  kernels `l = h` supported inside `Ω` around `(4/5, 0, 0)` with nonempty overlapping support for
  which `lightSheetCLM = 0` (and the unshifted integral also vanishes on `Ω`), so `𝟏 ∈ ker L`.
  The sharp condition requiring a pair `(q, s) ∈ Ω × Ω` at which the shifted kernel product
  `l(s₀, s₁, s₂ + q₂) h(q₀ - s₀, q₁ - s₁, s₂ + q₂)` is strictly positive (satisfied whenever
  `0 ∈ Ω`, `0 < l 0`, and `0 < h 0`) is proved in `constOneLp_notMem_ker_lightSheetCLM` and
  `constOneLp_notMem_ker_of_pos_at_zero`.
-/

public section

namespace Papers.arxiv_2108_03642

open MeasureTheory Set Filter TopologicalSpace Polynomial
open scoped ENNReal NNReal Topology

private lemma continuous_mkSpace3 {X : Type*} [TopologicalSpace X] {f g k : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hk : Continuous k) :
    Continuous fun x ↦ mkSpace3 (f x) (g x) (k x) := by
  simp_rw [mkSpace3_def]
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i <;> [exact hf; exact hg; exact hk])

private lemma abs_apply_le_norm (p : Space3) (i : Fin 3) : |p i| ≤ ‖p‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le p i

/-! ### 1. Microscope Derivation, 2D-Convolution Rewrite, and Spatial Variance -/

/-- First step of the physical light-sheet microscope image formation process: centring the
fluorophore density `u` at axial focus `z₀` and multiplying by the excitation light-sheet `l`,
yielding `F(x, y, z; z₀) = l(x, y, z) · u(x, y, z - z₀)`. -/
noncomputable def illuminateSlice (l u : Space3 → ℝ) (z₀ : ℝ) (p : Space3) : ℝ :=
  l p * u (mkSpace3 (p 0) (p 1) (p 2 - z₀))

theorem illuminateSlice_def (l u : Space3 → ℝ) (z₀ : ℝ) :
    illuminateSlice l u z₀ = fun p ↦ l p * u (mkSpace3 (p 0) (p 1) (p 2 - z₀)) := by rfl

@[simp] theorem illuminateSlice_apply (l u : Space3 → ℝ) (z₀ : ℝ) (p : Space3) :
    illuminateSlice l u z₀ p = l p * u (mkSpace3 (p 0) (p 1) (p 2 - z₀)) := by rfl

/-- Second step of the physical light-sheet microscope image formation process: three-dimensional
spatial convolution `(F * h)(p) = ∫ s, F(s) · h(p - s)` with the detection PSF `h`. -/
noncomputable def convolve3DPSF (F h : Space3 → ℝ) (p : Space3) : ℝ :=
  ∫ s : Space3, F s * h (p - s)

theorem convolve3DPSF_def (F h : Space3 → ℝ) :
    convolve3DPSF F h = fun p ↦ ∫ s : Space3, F s * h (p - s) := by rfl

@[simp] theorem convolve3DPSF_apply (F h : Space3 → ℝ) (p : Space3) :
    convolve3DPSF F h p = ∫ s : Space3, F s * h (p - s) := by rfl

/-- Third step of the physical light-sheet microscope image formation process: slicing a
three-dimensional field `C` at the focal sensor plane `z = 0`, yielding `C(x, y, 0)`. -/
noncomputable def sliceAtZero (C : Space3 → ℝ) (x y : ℝ) : ℝ :=
  C (mkSpace3 x y 0)

theorem sliceAtZero_def (C : Space3 → ℝ) :
    sliceAtZero C = fun x y ↦ C (mkSpace3 x y 0) := by rfl

@[simp] theorem sliceAtZero_apply (C : Space3 → ℝ) (x y : ℝ) :
    sliceAtZero C x y = C (mkSpace3 x y 0) := by rfl

/-- Integral representation obtained directly from composing illumination at `z₀`, 3D PSF
convolution with `h`, and sensor-plane slicing at `z = 0`. -/
theorem sliceAtZero_convolve3DPSF_illuminateSlice_raw (l u h : Space3 → ℝ) (x y z₀ : ℝ) :
    sliceAtZero (convolve3DPSF (illuminateSlice l u z₀) h) x y =
      ∫ s : Space3,
        l s * u (mkSpace3 (s 0) (s 1) (s 2 - z₀)) *
          h (mkSpace3 (x - s 0) (y - s 1) (-s 2)) := by
  rw [sliceAtZero_apply, convolve3DPSF_apply]
  congr 1; ext s
  rw [illuminateSlice_apply]
  have hsub : mkSpace3 x y 0 - s = mkSpace3 (x - s 0) (y - s 1) (-s 2) := by
    ext i; fin_cases i <;> simp
  rw [hsub]

/-- When the detection PSF `h` is symmetric in its axial coordinate (`h(x, y, -w) = h(x, y, w)`),
the three-step physical microscope process reproduces `lightSheetIntegral l u h (x, y, z₀)`. -/
theorem sliceAtZero_convolve3DPSF_illuminateSlice (l u h : Space3 → ℝ)
    (hsym : ∀ x y w : ℝ, h (mkSpace3 x y (-w)) = h (mkSpace3 x y w)) (x y z₀ : ℝ) :
    sliceAtZero (convolve3DPSF (illuminateSlice l u z₀) h) x y =
      lightSheetIntegral l u h (mkSpace3 x y z₀) := by
  rw [sliceAtZero_convolve3DPSF_illuminateSlice_raw,
    ← slice_conv_eq_lightSheetIntegral l u h hsym (mkSpace3 x y z₀)]
  congr 1; ext s; simp

/-- Two-dimensional transverse convolution `(K(·, ·, w) *_{xy} h(·, ·, w))(x, y)` on a fixed axial
plane `w`. -/
noncomputable def conv2DSlice (K h : Space3 → ℝ) (x y w : ℝ) : ℝ :=
  ∫ st : Space2, K (mkSpace3 (st 0) (st 1) w) * h (mkSpace3 (x - st 0) (y - st 1) w)

theorem conv2DSlice_def (K h : Space3 → ℝ) :
    conv2DSlice K h = fun x y w ↦
      ∫ st : Space2, K (mkSpace3 (st 0) (st 1) w) * h (mkSpace3 (x - st 0) (y - st 1) w) := by
  rfl

@[simp] theorem conv2DSlice_apply (K h : Space3 → ℝ) (x y w : ℝ) :
    conv2DSlice K h x y w =
      ∫ st : Space2, K (mkSpace3 (st 0) (st 1) w) * h (mkSpace3 (x - st 0) (y - st 1) w) := by
  rfl

private noncomputable def space3AxialTransverseEquiv : WithLp 2 (ℝ × Space2) ≃ₗᵢ[ℝ] Space3 where
  toFun q := mkSpace3 (q.ofLp.2 0) (q.ofLp.2 1) q.ofLp.1
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp
  invFun p := WithLp.toLp 2 (p 2, mkSpace2 (p 0) (p 1))
  left_inv q := by
    apply (WithLp.equiv 2 _).injective
    ext <;> simp [mkSpace2_eta]
  right_inv p := by simp [mkSpace3_eta]
  norm_map' q := by
    change ‖mkSpace3 (q.ofLp.2 0) (q.ofLp.2 1) q.ofLp.1‖ = ‖q‖
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_mkSpace3_sq, WithLp.prod_norm_sq_eq_of_L2]
    simp [Real.norm_eq_abs, sq_abs, norm_space2_sq]
    ring

@[simp] private lemma space3AxialTransverseEquiv_apply (q : WithLp 2 (ℝ × Space2)) :
    space3AxialTransverseEquiv q = mkSpace3 (q.ofLp.2 0) (q.ofLp.2 1) q.ofLp.1 := rfl

/-- Fubini decomposition rewriting `lightSheetIntegral` as a 1D axial integral of 2D transverse
convolutions `conv2DSlice (illuminateSlice l u z₀) h x y w`. -/
theorem lightSheetIntegral_eq_integral_conv2DSlice (l u h : Space3 → ℝ) (x y z₀ : ℝ)
    (hint : Integrable
      (fun s : Space3 ↦
        l s * u (mkSpace3 (s 0) (s 1) (s 2 - z₀)) * h (mkSpace3 (x - s 0) (y - s 1) (s 2)))
      volume) :
    lightSheetIntegral l u h (mkSpace3 x y z₀) =
      ∫ w : ℝ, conv2DSlice (illuminateSlice l u z₀) h x y w := by
  let e : (ℝ × Space2) ≃ᵐ Space3 :=
    (MeasurableEquiv.toLp 2 (ℝ × Space2)).trans space3AxialTransverseEquiv.toMeasurableEquiv
  have he_mp : MeasurePreserving e volume volume :=
    space3AxialTransverseEquiv.measurePreserving.comp
      (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ Space2).symm
  have he_apply (p : ℝ × Space2) : e p = mkSpace3 (p.2 0) (p.2 1) p.1 := by simp [e]
  let g : Space3 → ℝ := fun s ↦
    l s * u (mkSpace3 (s 0) (s 1) (s 2 - z₀)) * h (mkSpace3 (x - s 0) (y - s 1) (s 2))
  have hint_prod : Integrable (fun p ↦ g (e p)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hint
  rw [lightSheetIntegral_apply]
  simp only [mkSpace3_zero, mkSpace3_one, mkSpace3_two]
  change (∫ s : Space3, g s) = _
  rw [← he_mp.integral_comp', Measure.volume_eq_prod,
    MeasureTheory.integral_prod (fun p ↦ g (e p)) hint_prod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  rw [conv2DSlice_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun st ↦ ?_)
  simp [g, he_apply, illuminateSlice_apply]

/-- Explicit smooth, nonnegative, compactly supported witness showing that the light-sheet forward
operator `lightSheetIntegral` is spatially varying (not translation invariant). -/
theorem exists_not_translation_invariant_lightSheetIntegral :
    ∃ (l h u : Space3 → ℝ) (a : Space3),
      ContDiff ℝ (⊤ : ℕ∞) l ∧ ContDiff ℝ (⊤ : ℕ∞) h ∧ ContDiff ℝ (⊤ : ℕ∞) u ∧
      HasCompactSupport l ∧ HasCompactSupport h ∧ HasCompactSupport u ∧
      (∀ x, 0 ≤ l x) ∧ (∀ x, 0 ≤ h x) ∧ (∀ x, 0 ≤ u x) ∧
      (∀ x, |l x| ≤ 1) ∧ (∀ x, |h x| ≤ 1) ∧
      lightSheetIntegral l (fun p ↦ u (p - a)) h ≠
        fun q ↦ lightSheetIntegral l u h (q - a) := by
  let b : ContDiffBump (0 : Space3) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let a : Space3 := mkSpace3 2 0 0
  refine ⟨b, b, b, a, b.contDiff, b.contDiff, b.contDiff, b.hasCompactSupport,
    b.hasCompactSupport, b.hasCompactSupport, b.nonneg', b.nonneg', b.nonneg',
    fun x ↦ by rw [abs_of_nonneg (b.nonneg' x)]; exact b.le_one,
    fun x ↦ by rw [abs_of_nonneg (b.nonneg' x)]; exact b.le_one, ?_⟩
  intro heq
  have hval := congrFun heq a
  simp only [sub_self] at hval
  have hlhs : lightSheetIntegral b (fun p ↦ b (p - a)) b a = 0 := by
    rw [lightSheetIntegral_apply]
    have hzero : ∀ s : Space3,
        b s * b (mkSpace3 (s 0) (s 1) (s 2 - a 2) - a) *
          b (mkSpace3 (a 0 - s 0) (a 1 - s 1) (s 2)) = 0 := by
      intro s
      by_cases hbs : b s = 0
      · simp [hbs]
      · have hs_mem : s ∈ Metric.ball (0 : Space3) (1 / 2) := by
          rw [← b.support_eq]; exact Function.mem_support.mpr hbs
        rw [Metric.mem_ball, dist_zero_right] at hs_mem
        have hs0 : s 0 ≤ 1 / 2 :=
          (le_abs_self (s 0)).trans ((abs_apply_le_norm s 0).trans hs_mem.le)
        have hdist : (1 / 2 : ℝ) ≤ dist (mkSpace3 (s 0) (s 1) (s 2 - a 2) - a) 0 := by
          rw [dist_zero_right]
          have hc : |(mkSpace3 (s 0) (s 1) (s 2 - a 2) - a) 0| ≤
              ‖mkSpace3 (s 0) (s 1) (s 2 - a 2) - a‖ := abs_apply_le_norm _ 0
          have hcoord : (mkSpace3 (s 0) (s 1) (s 2 - a 2) - a) 0 = s 0 - 2 := by simp [a]
          rw [hcoord] at hc
          linarith [neg_le_abs (s 0 - 2)]
        rw [b.zero_of_le_dist hdist, mul_zero, zero_mul]
    simp [hzero]
  have hrhs : 0 < lightSheetIntegral b b b 0 := by
    rw [lightSheetIntegral_apply]
    let g : Space3 → ℝ := fun s ↦
      b s * b (mkSpace3 (s 0) (s 1) (s 2 - (0 : Space3) 2)) *
        b (mkSpace3 ((0 : Space3) 0 - s 0) ((0 : Space3) 1 - s 1) (s 2))
    change 0 < ∫ s : Space3, g s
    have hg_cont : Continuous g :=
      (b.continuous.mul (b.continuous.comp
        (continuous_mkSpace3 (PiLp.continuous_apply 2 _ 0) (PiLp.continuous_apply 2 _ 1)
          ((PiLp.continuous_apply 2 _ 2).sub continuous_const)))).mul
        (b.continuous.comp (continuous_mkSpace3
          (continuous_const.sub (PiLp.continuous_apply 2 _ 0))
          (continuous_const.sub (PiLp.continuous_apply 2 _ 1))
          (PiLp.continuous_apply 2 _ 2)))
    have hg_supp : HasCompactSupport g := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Space3) (1 / 2)) fun s hs ↦ ?_
      rw [Metric.mem_closedBall, not_le] at hs
      simp [g, b.zero_of_le_dist hs.le]
    have hg_nn : ∀ s, 0 ≤ g s := fun s ↦ mul_nonneg (mul_nonneg b.nonneg b.nonneg) b.nonneg
    have hball_one : ∀ s ∈ Metric.ball (0 : Space3) (1 / 4), g s = 1 := by
      intro s hs
      rw [Metric.mem_ball, dist_zero_right] at hs
      have h1 : s ∈ Metric.closedBall (0 : Space3) (1 / 4) := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hs.le
      have h2 : mkSpace3 (s 0) (s 1) (s 2 - (0 : Space3) 2) = s := by simp [mkSpace3_eta]
      have h3 : mkSpace3 ((0 : Space3) 0 - s 0) ((0 : Space3) 1 - s 1) (s 2) ∈
          Metric.closedBall (0 : Space3) (1 / 4) := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have heq_norm : ‖mkSpace3 ((0 : Space3) 0 - s 0) ((0 : Space3) 1 - s 1) (s 2)‖ = ‖s‖ := by
          refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
          rw [norm_mkSpace3_sq, norm_space3_sq]; simp
        rw [heq_norm]; exact hs.le
      simp only [g, h2, b.one_of_mem_closedBall h1, b.one_of_mem_closedBall h3, mul_one]
    have hint : Integrable g volume := hg_cont.integrable_of_hasCompactSupport hg_supp
    have hpos_ball : 0 < volume.real (Metric.ball (0 : Space3) (1 / 4)) :=
      ENNReal.toReal_pos (Metric.measure_ball_pos volume (0 : Space3) (by norm_num)).ne'
        Metric.isBounded_ball.measure_lt_top.ne
    calc (0 : ℝ) < volume.real (Metric.ball (0 : Space3) (1 / 4)) := hpos_ball
      _ = ∫ s in Metric.ball (0 : Space3) (1 / 4), (1 : ℝ) := by simp
      _ = ∫ s in Metric.ball (0 : Space3) (1 / 4), g s :=
          setIntegral_congr_fun measurableSet_ball fun s hs ↦ (hball_one s hs).symm
      _ ≤ ∫ s in Set.univ, g s :=
          setIntegral_mono_set hint.integrableOn (Filter.Eventually.of_forall hg_nn)
            (Filter.Eventually.of_forall fun _ _ ↦ Set.mem_univ _)
      _ = ∫ s : Space3, g s := setIntegral_univ
  linarith

/-! ### 2. Fringe Zernike Table Identities and Optical PSF Regularity & Boundedness -/

private lemma eval_zernikeRadial_four_two (ρ : ℝ) :
    (zernikeRadial 4 2).eval ρ = (4 * ρ ^ 2 - 3) * ρ ^ 2 := by
  rw [zernikeRadial_eq_jacobiPoly (by decide) (by decide), show (4 - 2) / 2 = 1 by decide,
    jacobiPoly_one]
  simp only [Nat.cast_ofNat, eval_mul, eval_pow, eval_X, eval_comp, eval_add, eval_sub,
    eval_C, eval_ofNat, eval_one]
  ring

private lemma eval_zernikeRadial_five_one (ρ : ℝ) :
    (zernikeRadial 5 1).eval ρ = (10 * ρ ^ 4 - 12 * ρ ^ 2 + 3) * ρ := by
  rw [zernikeRadial_eq_jacobiPoly (by decide) (by decide), show (5 - 1) / 2 = 2 by decide,
    jacobiPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_one,
    Finset.sum_singleton]
  have hc22 : Ring.choose (2 : ℝ) 2 = 1 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Ring.choose_natCast]; norm_num
  have hc32 : Ring.choose (3 : ℝ) 2 = 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Ring.choose_natCast]; norm_num
  simp only [Nat.cast_one, Nat.cast_ofNat, zero_add, pow_one, eval_mul, eval_X, eval_comp,
    eval_add, eval_sub, eval_pow, eval_C, eval_ofNat, eval_one]
  norm_num [Ring.choose_zero_right, Ring.choose_one_right, hc22, hc32]
  ring

private lemma eval_zernikeRadial_six_zero (ρ : ℝ) :
    (zernikeRadial 6 0).eval ρ = 20 * ρ ^ 6 - 30 * ρ ^ 4 + 12 * ρ ^ 2 - 1 := by
  rw [zernikeRadial_eq_jacobiPoly (by decide) (by decide), show (6 - 0) / 2 = 3 by decide,
    jacobiPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.range_one, Finset.sum_singleton]
  have hc32 : Ring.choose (3 : ℝ) 2 = 3 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Ring.choose_natCast]; norm_num
  have hc33 : Ring.choose (3 : ℝ) 3 = 1 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Ring.choose_natCast]; norm_num
  simp only [Nat.cast_zero, Nat.cast_ofNat, zero_add, pow_zero, one_mul, eval_comp,
    eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat, eval_one]
  norm_num [Ring.choose_zero_right, Ring.choose_one_right, hc32, hc33]
  ring

/-- Second fringe Zernike mode `Z₂(ρ, θ) = ρ sin θ` (vertical tilt). -/
theorem zernikeTablePolar_one (ρ θ : ℝ) :
    zernikeTablePolar 1 ρ θ = ρ * Real.sin θ := by
  rw [zernikeTablePolar_apply, zernikeModeIndex_def]
  simp [zernikeRadial_one_one, zernikeAngular_of_neg (by decide : (-1 : ℤ) < 0)]

/-- Fourth fringe Zernike mode `Z₄(ρ, θ) = ρ² cos(2θ)` (oblique/horizontal primary
astigmatism). -/
theorem zernikeTablePolar_three (ρ θ : ℝ) :
    zernikeTablePolar 3 ρ θ = ρ ^ 2 * Real.cos (2 * θ) := by
  rw [zernikeTablePolar_apply, zernikeModeIndex_def]
  simp [zernikeRadial_two_two, zernikeAngular_of_nonneg (by decide : (0 : ℤ) ≤ 2)]

/-- Fifth fringe Zernike mode `Z₅(ρ, θ) = ρ² sin(2θ)` (vertical primary astigmatism). -/
theorem zernikeTablePolar_four (ρ θ : ℝ) :
    zernikeTablePolar 4 ρ θ = ρ ^ 2 * Real.sin (2 * θ) := by
  rw [zernikeTablePolar_apply, zernikeModeIndex_def]
  simp [zernikeRadial_two_two, zernikeAngular_of_neg (by decide : (-2 : ℤ) < 0)]

/-- Sixth fringe Zernike mode `Z₆(ρ, θ) = (3 ρ² - 2) ρ cos θ` (horizontal primary coma). -/
theorem zernikeTablePolar_five (ρ θ : ℝ) :
    zernikeTablePolar 5 ρ θ = (3 * ρ ^ 2 - 2) * ρ * Real.cos θ := by
  rw [zernikeTablePolar_apply, zernikeModeIndex_def]
  simp only [Matrix.cons_val, Int.natAbs_one, zernikeRadial_three_one, eval_sub, eval_mul,
    eval_ofNat, eval_pow, eval_X, zernikeAngular_of_nonneg (by decide : (0 : ℤ) ≤ 1),
    Nat.cast_one, one_mul]
  ring

/-- Seventh fringe Zernike mode `Z₇(ρ, θ) = (3 ρ² - 2) ρ sin θ` (vertical primary coma). -/
theorem zernikeTablePolar_six (ρ θ : ℝ) :
    zernikeTablePolar 6 ρ θ = (3 * ρ ^ 2 - 2) * ρ * Real.sin θ := by
  rw [zernikeTablePolar_apply, zernikeModeIndex_def]
  simp only [Matrix.cons_val, Int.natAbs_neg, Int.natAbs_one, zernikeRadial_three_one,
    eval_sub, eval_mul, eval_ofNat, eval_pow, eval_X,
    zernikeAngular_of_neg (by decide : (-1 : ℤ) < 0), Nat.cast_one, one_mul]
  ring

/-- Ninth fringe Zernike mode `Z₉(ρ, θ) = ρ³ cos(3θ)` (horizontal trefoil). -/
theorem zernikeTablePolar_eight (ρ θ : ℝ) :
    zernikeTablePolar 8 ρ θ = ρ ^ 3 * Real.cos (3 * θ) := by
  rw [zernikeTablePolar_apply, zernikeModeIndex_def]
  simp [zernikeRadial_three_three, zernikeAngular_of_nonneg (by decide : (0 : ℤ) ≤ 3)]

/-- Tenth fringe Zernike mode `Z₁₀(ρ, θ) = ρ³ sin(3θ)` (vertical trefoil). -/
theorem zernikeTablePolar_nine (ρ θ : ℝ) :
    zernikeTablePolar 9 ρ θ = ρ ^ 3 * Real.sin (3 * θ) := by
  rw [zernikeTablePolar_apply, zernikeModeIndex_def]
  simp [zernikeRadial_three_three, zernikeAngular_of_neg (by decide : (-3 : ℤ) < 0)]

/-- Eleventh fringe Zernike mode `Z₁₁(ρ, θ) = (4 ρ² - 3) ρ² cos(2θ)` (secondary astigmatism). -/
theorem zernikeTablePolar_ten (ρ θ : ℝ) :
    zernikeTablePolar 10 ρ θ = (4 * ρ ^ 2 - 3) * ρ ^ 2 * Real.cos (2 * θ) := by
  rw [zernikeTablePolar_apply, zernikeModeIndex_def]
  change (zernikeRadial 4 2).eval ρ * zernikeAngular 2 θ = _
  rw [eval_zernikeRadial_four_two, zernikeAngular_of_nonneg (by decide : (0 : ℤ) ≤ 2)]; simp

/-- Twelfth fringe Zernike mode `Z₁₂(ρ, θ) = (4 ρ² - 3) ρ² sin(2θ)` (secondary astigmatism). -/
theorem zernikeTablePolar_eleven (ρ θ : ℝ) :
    zernikeTablePolar 11 ρ θ = (4 * ρ ^ 2 - 3) * ρ ^ 2 * Real.sin (2 * θ) := by
  rw [zernikeTablePolar_apply, zernikeModeIndex_def]
  change (zernikeRadial 4 2).eval ρ * zernikeAngular (-2) θ = _
  rw [eval_zernikeRadial_four_two, zernikeAngular_of_neg (by decide : (-2 : ℤ) < 0)]; simp

/-- Thirteenth fringe Zernike mode `Z₁₃(ρ, θ) = (10 ρ⁴ - 12 ρ² + 3) ρ cos θ` (secondary coma). -/
theorem zernikeTablePolar_twelve (ρ θ : ℝ) :
    zernikeTablePolar 12 ρ θ = (10 * ρ ^ 4 - 12 * ρ ^ 2 + 3) * ρ * Real.cos θ := by
  rw [zernikeTablePolar_apply, zernikeModeIndex_def]
  change (zernikeRadial 5 1).eval ρ * zernikeAngular 1 θ = _
  rw [eval_zernikeRadial_five_one, zernikeAngular_of_nonneg (by decide : (0 : ℤ) ≤ 1)]; simp

/-- Fourteenth fringe Zernike mode `Z₁₄(ρ, θ) = (10 ρ⁴ - 12 ρ² + 3) ρ sin θ` (secondary coma). -/
theorem zernikeTablePolar_thirteen (ρ θ : ℝ) :
    zernikeTablePolar 13 ρ θ = (10 * ρ ^ 4 - 12 * ρ ^ 2 + 3) * ρ * Real.sin θ := by
  rw [zernikeTablePolar_apply, zernikeModeIndex_def]
  change (zernikeRadial 5 1).eval ρ * zernikeAngular (-1) θ = _
  rw [eval_zernikeRadial_five_one, zernikeAngular_of_neg (by decide : (-1 : ℤ) < 0)]; simp

/-- Fifteenth fringe Zernike mode `Z₁₅(ρ, θ) = 20 ρ⁶ - 30 ρ⁴ + 12 ρ² - 1` (secondary spherical
aberration). -/
theorem zernikeTablePolar_fourteen (ρ θ : ℝ) :
    zernikeTablePolar 14 ρ θ = 20 * ρ ^ 6 - 30 * ρ ^ 4 + 12 * ρ ^ 2 - 1 := by
  rw [zernikeTablePolar_apply, zernikeModeIndex_def]
  change (zernikeRadial 6 0).eval ρ * zernikeAngular 0 θ = _
  rw [eval_zernikeRadial_six_zero, zernikeAngular_zero, mul_one]

/-- Complete polar table of all 15 unnormalized fringe Zernike basis modes `Z₁, …, Z₁₅`. -/
theorem zernikeTablePolar_table (ρ θ : ℝ) :
    zernikeTablePolar 0 ρ θ = ρ * Real.cos θ ∧
    zernikeTablePolar 1 ρ θ = ρ * Real.sin θ ∧
    zernikeTablePolar 2 ρ θ = 2 * ρ ^ 2 - 1 ∧
    zernikeTablePolar 3 ρ θ = ρ ^ 2 * Real.cos (2 * θ) ∧
    zernikeTablePolar 4 ρ θ = ρ ^ 2 * Real.sin (2 * θ) ∧
    zernikeTablePolar 5 ρ θ = (3 * ρ ^ 2 - 2) * ρ * Real.cos θ ∧
    zernikeTablePolar 6 ρ θ = (3 * ρ ^ 2 - 2) * ρ * Real.sin θ ∧
    zernikeTablePolar 7 ρ θ = 6 * ρ ^ 4 - 6 * ρ ^ 2 + 1 ∧
    zernikeTablePolar 8 ρ θ = ρ ^ 3 * Real.cos (3 * θ) ∧
    zernikeTablePolar 9 ρ θ = ρ ^ 3 * Real.sin (3 * θ) ∧
    zernikeTablePolar 10 ρ θ = (4 * ρ ^ 2 - 3) * ρ ^ 2 * Real.cos (2 * θ) ∧
    zernikeTablePolar 11 ρ θ = (4 * ρ ^ 2 - 3) * ρ ^ 2 * Real.sin (2 * θ) ∧
    zernikeTablePolar 12 ρ θ = (10 * ρ ^ 4 - 12 * ρ ^ 2 + 3) * ρ * Real.cos θ ∧
    zernikeTablePolar 13 ρ θ = (10 * ρ ^ 4 - 12 * ρ ^ 2 + 3) * ρ * Real.sin θ ∧
    zernikeTablePolar 14 ρ θ = 20 * ρ ^ 6 - 30 * ρ ^ 4 + 12 * ρ ^ 2 - 1 :=
  ⟨zernikeTablePolar_zero ρ θ, zernikeTablePolar_one ρ θ, zernikeTablePolar_two ρ θ,
   zernikeTablePolar_three ρ θ, zernikeTablePolar_four ρ θ, zernikeTablePolar_five ρ θ,
   zernikeTablePolar_six ρ θ, zernikeTablePolar_seven ρ θ, zernikeTablePolar_eight ρ θ,
   zernikeTablePolar_nine ρ θ, zernikeTablePolar_ten ρ θ, zernikeTablePolar_eleven ρ θ,
   zernikeTablePolar_twelve ρ θ, zernikeTablePolar_thirteen ρ θ, zernikeTablePolar_fourteen ρ θ⟩

/-- Global continuity of each Cartesian fringe Zernike mode `zernikeTableDisk j` on `Space2`. -/
theorem continuous_zernikeTableDisk (j : Fin 15) : Continuous (zernikeTableDisk j) := by
  have hc : zernikeTableDisk j = fun κ ↦
      (zernikeNormConst (zernikeModeIndex j).1 (zernikeModeIndex j).2)⁻¹ *
        zernikeDisk (zernikeModeIndex j).1 (zernikeModeIndex j).2 κ := by
    ext κ
    rw [zernikeDisk_eq_normConst_mul_zernikeTableDisk,
      inv_mul_cancel_left₀ (zernikeNormConst_pos _ _).ne']
  rw [hc]
  exact continuous_const.mul (continuous_zernikeDisk _ _)

private lemma norm_exp_two_pi_I_mul_real (t : ℝ) :
    ‖Complex.exp (2 * ↑Real.pi * Complex.I * ↑t)‖ = 1 := by
  rw [show (2 * ↑Real.pi * Complex.I * ↑t : ℂ) = ↑(2 * Real.pi * t) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Uniform diffraction-disk bound on `defocusedPSF (pupilFun φ NA lam) n lam q`: since
`‖pupilFun φ NA lam κ‖ ≤ 1` and `pupilFun` vanishes outside `closedBall 0 (NA / lam)`, the PSF is
globally bounded by `(volume.real (closedBall 0 (NA / lam)))²`. -/
theorem defocusedPSF_pupilFun_le (φ : Space2 → ℝ) (NA n lam : ℝ) (q : Space3) :
    defocusedPSF (pupilFun φ NA lam) n lam q ≤
      (volume.real (Metric.closedBall (0 : Space2) (NA / lam))) ^ 2 := by
  rw [defocusedPSF_apply]
  let B : Set Space2 := Metric.closedBall (0 : Space2) (NA / lam)
  let g : Space2 → ℂ := fun κ ↦
    pupilFun φ NA lam κ *
      Complex.exp (2 * ↑Real.pi * Complex.I * ↑(q 2) * ↑(Real.sqrt ((n / lam) ^ 2 - ‖κ‖ ^ 2))) *
      Complex.exp (2 * ↑Real.pi * Complex.I * ↑(κ 0 * q 0 + κ 1 * q 1))
  change ‖∫ κ : Space2, g κ‖ ^ 2 ≤ (volume.real B) ^ 2
  have hg_le : ∀ κ : Space2, ‖g κ‖ₑ ≤ B.indicator 1 κ := by
    intro κ
    by_cases hκ : κ ∈ B
    · rw [Set.indicator_of_mem hκ, Pi.one_apply]
      have hn : ‖g κ‖ ≤ ‖(1 : ℂ)‖ := by
        simp only [g, norm_mul, norm_one]
        rw [show (2 * ↑Real.pi * Complex.I * ↑(q 2) *
            ↑(Real.sqrt ((n / lam) ^ 2 - ‖κ‖ ^ 2)) : ℂ) =
          2 * ↑Real.pi * Complex.I * ↑(q 2 * Real.sqrt ((n / lam) ^ 2 - ‖κ‖ ^ 2)) by
          push_cast; ring,
          norm_exp_two_pi_I_mul_real, norm_exp_two_pi_I_mul_real, mul_one, mul_one]
        exact norm_pupilFun_le_one φ NA lam κ
      simpa using eNorm_le_iff_norm_le.mpr hn
    · have hnot : ¬ ‖κ‖ ≤ NA / lam := by
        simpa [B, Metric.mem_closedBall, dist_zero_right] using hκ
      simp [g, pupilFun_apply, hnot, Set.indicator_of_notMem hκ]
  have henorm : ‖∫ κ : Space2, g κ‖ₑ ≤ volume B :=
    (eNorm_integral_le_lintegral_eNorm g).trans
      ((lintegral_mono hg_le).trans_eq (lintegral_indicator_one measurableSet_closedBall))
  have hB_fin : volume B ≠ ∞ := (isCompact_closedBall (0 : Space2) (NA / lam)).measure_lt_top.ne
  have hnorm_le : ‖∫ κ : Space2, g κ‖ ≤ volume.real B := by
    simpa [Measure.real, toReal_eNorm] using ENNReal.toReal_mono hB_fin henorm
  exact sq_le_sq' (by linarith [norm_nonneg (∫ κ : Space2, g κ)]) hnorm_le

/-- Uniform `L^∞` bound on the excitation light-sheet PSF `beamPSF`. -/
theorem beamPSF_le (NA_l n lam_l : ℝ) (q : Space3) :
    beamPSF NA_l n lam_l q ≤
      (volume.real (Metric.closedBall (0 : Space2) (NA_l / lam_l))) ^ 2 := by
  rw [beamPSF_apply]; exact defocusedPSF_pupilFun_le 0 NA_l n lam_l _

/-- Uniform `L^∞` bound on the 15-mode Zernike detection PSF `zernikePSF`. -/
theorem zernikePSF_le (NA n lam_h : ℝ) (c : Fin 15 → ℝ) (q : Space3) :
    zernikePSF NA n lam_h c q ≤
      (volume.real (Metric.closedBall (0 : Space2) (NA / lam_h))) ^ 2 := by
  rw [zernikePSF_apply, zernikePupil_def]; exact defocusedPSF_pupilFun_le _ NA n lam_h q

/-- Continuity of `defocusedPSF (pupilFun φ NA lam) n lam` on `Space3` for measurable phase
`φ`. -/
theorem continuous_defocusedPSF_pupilFun {φ : Space2 → ℝ} (hφ : Measurable φ) (NA n lam : ℝ) :
    Continuous (defocusedPSF (pupilFun φ NA lam) n lam) := by
  rw [defocusedPSF_def]
  let B : Set Space2 := Metric.closedBall (0 : Space2) (NA / lam)
  let F : Space3 → Space2 → ℂ := fun q κ ↦
    pupilFun φ NA lam κ *
      Complex.exp (2 * ↑Real.pi * Complex.I * ↑(q 2) * ↑(Real.sqrt ((n / lam) ^ 2 - ‖κ‖ ^ 2))) *
      Complex.exp (2 * ↑Real.pi * Complex.I * ↑(κ 0 * q 0 + κ 1 * q 1))
  have hp_meas : Measurable (pupilFun φ NA lam) := by
    rw [pupilFun_def]
    exact Measurable.ite (measurableSet_Iic.preimage continuous_norm.measurable)
      (Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp hφ)))
      measurable_const
  have hF_meas : ∀ q : Space3, AEStronglyMeasurable (F q) volume := fun q ↦ by
    have hm1 : Measurable fun κ : Space2 ↦
        Complex.exp (2 * ↑Real.pi * Complex.I * ↑(q 2) *
          ↑(Real.sqrt ((n / lam) ^ 2 - ‖κ‖ ^ 2))) :=
      Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          (Real.continuous_sqrt.measurable.comp
            (measurable_const.sub (continuous_norm.pow 2).measurable))))
    have hm2 : Measurable fun κ : Space2 ↦
        Complex.exp (2 * ↑Real.pi * Complex.I * ↑(κ 0 * q 0 + κ 1 * q 1)) :=
      Complex.continuous_exp.measurable.comp
        (measurable_const.mul (Complex.continuous_ofReal.measurable.comp
          (((PiLp.continuous_apply 2 _ 0).mul continuous_const).add
            ((PiLp.continuous_apply 2 _ 1).mul continuous_const)).measurable))
    exact ((hp_meas.mul hm1).mul hm2).aestronglyMeasurable
  have hB_lt : volume B ≠ ∞ :=
    (isCompact_closedBall (0 : Space2) (NA / lam)).measure_lt_top.ne
  have hbound_int : Integrable (B.indicator (fun _ : Space2 ↦ (1 : ℝ))) volume :=
    (integrableOn_const (hs := hB_lt)).integrable_indicator measurableSet_closedBall
  have hF_bound : ∀ q : Space3, ∀ᵐ κ : Space2 ∂volume, ‖F q κ‖ ≤ B.indicator (fun _ ↦ 1) κ := by
    intro q
    refine Filter.Eventually.of_forall fun κ ↦ ?_
    by_cases hκ : κ ∈ B
    · rw [Set.indicator_of_mem hκ]
      simp only [F, norm_mul]
      rw [show (2 * ↑Real.pi * Complex.I * ↑(q 2) *
          ↑(Real.sqrt ((n / lam) ^ 2 - ‖κ‖ ^ 2)) : ℂ) =
        2 * ↑Real.pi * Complex.I * ↑(q 2 * Real.sqrt ((n / lam) ^ 2 - ‖κ‖ ^ 2)) by
        push_cast; ring,
        norm_exp_two_pi_I_mul_real, norm_exp_two_pi_I_mul_real, mul_one, mul_one]
      exact norm_pupilFun_le_one φ NA lam κ
    · have hnot : ¬ ‖κ‖ ≤ NA / lam := by
        simpa [B, Metric.mem_closedBall, dist_zero_right] using hκ
      simp [F, pupilFun_apply, hnot, Set.indicator_of_notMem hκ]
  have hF_cont : ∀ᵐ κ : Space2 ∂volume, Continuous fun q : Space3 ↦ F q κ := by
    refine Filter.Eventually.of_forall fun κ ↦ ?_
    refine (continuous_const.mul ?_).mul ?_
    · exact Complex.continuous_exp.comp
        ((continuous_const.mul
          (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 2))).mul continuous_const)
    · exact Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          ((continuous_const.mul (PiLp.continuous_apply 2 _ 0)).add
            (continuous_const.mul (PiLp.continuous_apply 2 _ 1)))))
  exact ((MeasureTheory.continuous_of_dominated hF_meas hF_bound hbound_int hF_cont).norm).pow 2

/-- Global continuity of the excitation light-sheet beam PSF `beamPSF`. -/
theorem continuous_beamPSF (NA_l n lam_l : ℝ) : Continuous (beamPSF NA_l n lam_l) := by
  rw [beamPSF_def]
  exact (continuous_defocusedPSF_pupilFun measurable_const NA_l n lam_l).comp
    (continuous_mkSpace3 (PiLp.continuous_apply 2 _ 2) (PiLp.continuous_apply 2 _ 1)
      (PiLp.continuous_apply 2 _ 0))

/-- Global continuity of the 15-mode Zernike detection PSF `zernikePSF`. -/
theorem continuous_zernikePSF (NA n lam_h : ℝ) (c : Fin 15 → ℝ) :
    Continuous (zernikePSF NA n lam_h c) := by
  rw [zernikePSF_def, zernikePupil_def]
  have hz := continuous_zernikeTableDisk
  have hφ : Continuous fun κ' : Space2 ↦ ∑ j : Fin 15, c j * zernikeTableDisk j κ' := by fun_prop
  exact continuous_defocusedPSF_pupilFun hφ.measurable NA n lam_h

/-- Value of the zero-phase `beamPSF` at the origin, strictly positive for `0 < NA_l` and
`0 < lam_l`. -/
theorem beamPSF_zero_pos {NA_l lam_l : ℝ} (hNA : 0 < NA_l) (hlam : 0 < lam_l) (n : ℝ) :
    0 < beamPSF NA_l n lam_l 0 := by
  rw [beamPSF_eq_integral]
  let B : Set Space2 := Metric.closedBall (0 : Space2) (NA_l / lam_l)
  have hrad : 0 < NA_l / lam_l := div_pos hNA hlam
  have heq : (fun κ : Space2 ↦
      pupilFun 0 NA_l lam_l κ *
        Complex.exp
          (2 * ↑Real.pi * Complex.I * ↑((0 : Space3) 0) *
            ↑(Real.sqrt ((n / lam_l) ^ 2 - ‖κ‖ ^ 2))) *
        Complex.exp (2 * ↑Real.pi * Complex.I * ↑(κ 0 * (0 : Space3) 2 + κ 1 * (0 : Space3) 1))) =
      B.indicator (fun _ ↦ (1 : ℂ)) := by
    ext κ
    by_cases hκ : κ ∈ B
    · have hle : ‖κ‖ ≤ NA_l / lam_l := by
        simpa [B, Metric.mem_closedBall, dist_zero_right] using hκ
      simp [pupilFun_apply, hle, Set.indicator_of_mem hκ]
    · have hnot : ¬ ‖κ‖ ≤ NA_l / lam_l := by
        simpa [B, Metric.mem_closedBall, dist_zero_right] using hκ
      simp [pupilFun_apply, hnot, Set.indicator_of_notMem hκ]
  rw [heq, integral_indicator measurableSet_closedBall, setIntegral_const, norm_smul, norm_one,
    mul_one, Real.norm_of_nonneg measureReal_nonneg]
  have hpos : 0 < volume.real B :=
    ENNReal.toReal_pos
      ((Metric.measure_ball_pos volume (0 : Space2) hrad).trans_le
        (measure_mono Metric.ball_subset_closedBall)).ne'
      (isCompact_closedBall (0 : Space2) (NA_l / lam_l)).measure_lt_top.ne
  exact sq_pos_of_pos hpos

private lemma integral_gaussian3D_eq_one {σ : ℝ} (hσ : 0 < σ) :
    ∫ s : Space3, gaussian3D σ s = 1 := by
  let a : ℝ := 1 / (2 * σ ^ 2)
  have ha : 0 < a := by positivity
  let g₁ : ℝ → ℝ := fun t ↦ Real.exp (-a * t ^ 2)
  have hg₁_val : ∫ t : ℝ, g₁ t = (2 * Real.pi * σ ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [integral_gaussian a, show Real.pi / a = 2 * Real.pi * σ ^ 2 by
      dsimp [a]; field_simp, Real.sqrt_eq_rpow]
  let e : (ℝ × Space2) ≃ᵐ Space3 :=
    (MeasurableEquiv.toLp 2 (ℝ × Space2)).trans space3AxialTransverseEquiv.toMeasurableEquiv
  have he_mp : MeasurePreserving e volume volume :=
    space3AxialTransverseEquiv.measurePreserving.comp
      (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ Space2).symm
  have he_apply (p : ℝ × Space2) : e p = mkSpace3 (p.2 0) (p.2 1) p.1 := by simp [e]
  let e₂ : (ℝ × ℝ) ≃ᵐ Space2 :=
    MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have he₂_mp : MeasurePreserving e₂ volume volume :=
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm.comp
      (volume_preserving_finTwoArrow ℝ).symm
  have h_prod2 : ∫ st : Space2, Real.exp (-a * (st 0 ^ 2 + st 1 ^ 2)) =
      (∫ t : ℝ, g₁ t) * (∫ t : ℝ, g₁ t) := by
    rw [← he₂_mp.integral_comp']
    have hfun : (fun xy : ℝ × ℝ ↦ Real.exp (-a * ((e₂ xy) 0 ^ 2 + (e₂ xy) 1 ^ 2))) =
        fun xy ↦ g₁ xy.1 * g₁ xy.2 := by
      ext xy
      change Real.exp (-a * (xy.1 ^ 2 + xy.2 ^ 2)) = _
      rw [show -a * (xy.1 ^ 2 + xy.2 ^ 2) = -a * xy.1 ^ 2 + -a * xy.2 ^ 2 by ring, Real.exp_add]
    rw [hfun, Measure.volume_eq_prod, integral_prod_mul]
  rw [← he_mp.integral_comp']
  have hfun3 : (fun p : ℝ × Space2 ↦ gaussian3D σ (e p)) = fun p ↦
      ((2 * Real.pi * σ ^ 2) ^ (-(3 : ℝ) / 2) * g₁ p.1) *
        Real.exp (-a * (p.2 0 ^ 2 + p.2 1 ^ 2)) := by
    ext p
    rw [he_apply, gaussian3D_apply, norm_mkSpace3_sq]
    have hexp : -(p.2 0 ^ 2 + p.2 1 ^ 2 + p.1 ^ 2) / (2 * σ ^ 2) =
        -a * p.1 ^ 2 + -a * (p.2 0 ^ 2 + p.2 1 ^ 2) := by dsimp [a]; ring
    rw [hexp, Real.exp_add]; dsimp [g₁]; ring
  rw [hfun3, Measure.volume_eq_prod,
    integral_prod_mul (fun t ↦ (2 * Real.pi * σ ^ 2) ^ (-(3 : ℝ) / 2) * g₁ t)
      (fun st : Space2 ↦ Real.exp (-a * (st 0 ^ 2 + st 1 ^ 2))),
    integral_const_mul, h_prod2, hg₁_val]
  have hbase : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  rw [← Real.rpow_add hbase, ← Real.rpow_add hbase, ← Real.rpow_add hbase]
  norm_num

/-- Nonnegativity and uniform `L^∞` bound on the 3D Gaussian-blurred Zernike PSF
`blurredZernikePSF` for `0 < σ`. -/
theorem blurredZernikePSF_bounds (NA n lam_h : ℝ) (c : Fin 15 → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (q : Space3) :
    0 ≤ blurredZernikePSF NA n lam_h c σ q ∧
      blurredZernikePSF NA n lam_h c σ q ≤
        (volume.real (Metric.closedBall (0 : Space2) (NA / lam_h))) ^ 2 := by
  rw [blurredZernikePSF_apply]
  let M : ℝ := (volume.real (Metric.closedBall (0 : Space2) (NA / lam_h))) ^ 2
  have hg_int : Integrable (fun s : Space3 ↦ gaussian3D σ (q - s)) volume :=
    (integrable_of_integral_eq_one (integral_gaussian3D_eq_one hσ)).comp_sub_left q
  have hprod_int : Integrable
      (fun s : Space3 ↦ zernikePSF NA n lam_h c s * gaussian3D σ (q - s)) volume := by
    refine (hg_int.const_mul M).mono'
      (((continuous_zernikePSF NA n lam_h c).mul
        (by rw [gaussian3D_def]; fun_prop)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (zernikePSF_nonneg NA n lam_h c s)
      (gaussian3D_nonneg hσ (q - s)))]
    exact mul_le_mul_of_nonneg_right (zernikePSF_le NA n lam_h c s)
      (gaussian3D_nonneg hσ (q - s))
  refine ⟨integral_nonneg fun s ↦ mul_nonneg (zernikePSF_nonneg NA n lam_h c s)
    (gaussian3D_nonneg hσ (q - s)), ?_⟩
  calc ∫ s : Space3, zernikePSF NA n lam_h c s * gaussian3D σ (q - s)
      ≤ ∫ s : Space3, M * gaussian3D σ (q - s) :=
        integral_mono hprod_int (hg_int.const_mul M) fun s ↦
          mul_le_mul_of_nonneg_right (zernikePSF_le NA n lam_h c s)
            (gaussian3D_nonneg hσ (q - s))
    _ = M * ∫ s : Space3, gaussian3D σ (q - s) := integral_const_mul M _
    _ = M * ∫ s : Space3, gaussian3D σ s := by rw [integral_sub_left_eq_self]
    _ = M := by rw [integral_gaussian3D_eq_one hσ, mul_one]

/-- Uniform `L^∞` bound on `blurredZernikePSF` for `0 < σ`. -/
theorem blurredZernikePSF_le (NA n lam_h : ℝ) (c : Fin 15 → ℝ) {σ : ℝ} (hσ : 0 < σ)
    (q : Space3) :
    blurredZernikePSF NA n lam_h c σ q ≤
      (volume.real (Metric.closedBall (0 : Space2) (NA / lam_h))) ^ 2 :=
  (blurredZernikePSF_bounds NA n lam_h c hσ q).2

/-! ### 3. Continuous Linear Forward Operators, Kernel Exclusion, and Counterexample -/

/-- Restricted 3D Lebesgue measure on a bounded open set `Ω` is a finite measure. -/
theorem isFiniteMeasure_restrict_of_isBounded {Ω : Opens Space3}
    (hbdd : Bornology.IsBounded (Ω : Set Space3)) :
    IsFiniteMeasure (volume.restrict (Ω : Set Space3)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hbdd.measure_lt_top⟩

/-- Constant-one function `𝟏 ∈ L^p(Ω)` on a bounded open microscope domain `Ω ⊂ ℝ³`. -/
noncomputable def constOneLp (Ω : Opens Space3) (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (p : ℝ≥0∞) : LpSpace Ω p :=
  have := isFiniteMeasure_restrict_of_isBounded hbdd
  Lp.const p (volume.restrict (Ω : Set Space3)) (1 : ℝ)

theorem constOneLp_def (Ω : Opens Space3) (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (p : ℝ≥0∞) :
    constOneLp Ω hbdd p =
      (have := isFiniteMeasure_restrict_of_isBounded hbdd
       Lp.const p (volume.restrict (Ω : Set Space3)) (1 : ℝ)) := by rfl

/-- `constOneLp Ω hbdd p` equals `1` almost everywhere on `Ω`. -/
theorem coeFn_constOneLp (Ω : Opens Space3) (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (p : ℝ≥0∞) :
    (constOneLp Ω hbdd p : Space3 → ℝ) =ᵐ[volume.restrict (Ω : Set Space3)]
      fun _ ↦ (1 : ℝ) := by
  have := isFiniteMeasure_restrict_of_isBounded hbdd
  exact Lp.coeFn_const p (volume.restrict (Ω : Set Space3)) (1 : ℝ)

/-- `constOneLp Ω hbdd p` belongs to the nonnegative cone `lpNonnegCone Ω p`. -/
theorem constOneLp_mem_lpNonnegCone (Ω : Opens Space3)
    (hbdd : Bornology.IsBounded (Ω : Set Space3)) (p : ℝ≥0∞) :
    constOneLp Ω hbdd p ∈ lpNonnegCone Ω p := by
  rw [mem_lpNonnegCone_iff]
  filter_upwards [coeFn_constOneLp Ω hbdd p] with x hx
  simp [hx]

/-- `L^p(Ω)` norm upper bound on `constOneLp`. -/
theorem norm_constOneLp_le (Ω : Opens Space3) (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (p : ℝ≥0∞) :
    ‖constOneLp Ω hbdd p‖ ≤ volume.real (Ω : Set Space3) ^ (1 / p.toReal) := by
  have := isFiniteMeasure_restrict_of_isBounded hbdd
  rw [constOneLp_def]
  simpa [Measure.real] using Lp.norm_const_le p (volume.restrict (Ω : Set Space3)) (1 : ℝ)

/-- Exact `L^p(Ω)` norm of `constOneLp` when `0 < volume Ω` and `p ≠ 0`. -/
theorem norm_constOneLp {Ω : Opens Space3} (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (hvol : 0 < volume (Ω : Set Space3)) {p : ℝ≥0∞} (hp : p ≠ 0) :
    ‖constOneLp Ω hbdd p‖ = volume.real (Ω : Set Space3) ^ (1 / p.toReal) := by
  have := isFiniteMeasure_restrict_of_isBounded hbdd
  have : NeZero (volume.restrict (Ω : Set Space3)) :=
    ⟨fun h0 ↦ hvol.ne' (by simpa using congrArg (fun μ : Measure Space3 ↦ μ Set.univ) h0)⟩
  rw [constOneLp_def]
  simpa [Measure.real] using Lp.norm_const p (volume.restrict (Ω : Set Space3)) (1 : ℝ) hp

/-- `constOneLp Ω hbdd p` is nonzero whenever `0 < volume Ω` and `p ≠ 0`. -/
theorem constOneLp_ne_zero {Ω : Opens Space3} (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (hvol : 0 < volume (Ω : Set Space3)) {p : ℝ≥0∞} (hp : p ≠ 0) :
    constOneLp Ω hbdd p ≠ 0 := by
  intro h0
  have hn := norm_constOneLp hbdd hvol hp
  rw [h0, Lp.norm_zero] at hn
  have hpos : 0 < volume.real (Ω : Set Space3) ^ (1 / p.toReal) :=
    Real.rpow_pos_of_pos (ENNReal.toReal_pos hvol.ne' hbdd.measure_lt_top.ne) _
  linarith

/-- Integral of `constOneLp` over `Ω` equals `volume.real Ω`. -/
theorem integral_constOneLp (Ω : Opens Space3) (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (p : ℝ≥0∞) :
    ∫ x in (Ω : Set Space3), (constOneLp Ω hbdd p : Space3 → ℝ) x =
      volume.real (Ω : Set Space3) := by
  rw [integral_congr_ae (coeFn_constOneLp Ω hbdd p), setIntegral_const, smul_eq_mul, mul_one]

private noncomputable def shiftedKernel (l h : Space3 → ℝ) (q s : Space3) : ℝ :=
  l (mkSpace3 (s 0) (s 1) (s 2 + q 2)) * h (mkSpace3 (q 0 - s 0) (q 1 - s 1) (s 2 + q 2))

private lemma continuous_shiftedArg₁ :
    Continuous fun qs : Space3 × Space3 ↦ mkSpace3 (qs.2 0) (qs.2 1) (qs.2 2 + qs.1 2) :=
  continuous_mkSpace3 ((PiLp.continuous_apply 2 _ 0).comp continuous_snd)
    ((PiLp.continuous_apply 2 _ 1).comp continuous_snd)
    (((PiLp.continuous_apply 2 _ 2).comp continuous_snd).add
      ((PiLp.continuous_apply 2 _ 2).comp continuous_fst))

private lemma continuous_shiftedArg₂ :
    Continuous fun qs : Space3 × Space3 ↦
      mkSpace3 (qs.1 0 - qs.2 0) (qs.1 1 - qs.2 1) (qs.2 2 + qs.1 2) :=
  continuous_mkSpace3
    (((PiLp.continuous_apply 2 _ 0).comp continuous_fst).sub
      ((PiLp.continuous_apply 2 _ 0).comp continuous_snd))
    (((PiLp.continuous_apply 2 _ 1).comp continuous_fst).sub
      ((PiLp.continuous_apply 2 _ 1).comp continuous_snd))
    (((PiLp.continuous_apply 2 _ 2).comp continuous_snd).add
      ((PiLp.continuous_apply 2 _ 2).comp continuous_fst))

private lemma measurable_uncurry_shiftedKernel {l h : Space3 → ℝ}
    (hl_meas : Measurable l) (hh_meas : Measurable h) :
    Measurable (Function.uncurry (shiftedKernel l h)) :=
  (hl_meas.comp continuous_shiftedArg₁.measurable).mul
    (hh_meas.comp continuous_shiftedArg₂.measurable)

private lemma continuous_uncurry_shiftedKernel {l h : Space3 → ℝ}
    (hl_cont : Continuous l) (hh_cont : Continuous h) :
    Continuous (Function.uncurry (shiftedKernel l h)) :=
  (hl_cont.comp continuous_shiftedArg₁).mul (hh_cont.comp continuous_shiftedArg₂)

private lemma lightSheetDomainIntegral_congr_ae (Ω : Opens Space3) (l h : Space3 → ℝ)
    {u₁ u₂ : Space3 → ℝ} (hu : u₁ =ᵐ[volume.restrict (Ω : Set Space3)] u₂) (q : Space3) :
    lightSheetDomainIntegral Ω l h u₁ q = lightSheetDomainIntegral Ω l h u₂ q := by
  rw [lightSheetDomainIntegral_eq_setIntegral, lightSheetDomainIntegral_eq_setIntegral]
  refine integral_congr_ae ?_
  filter_upwards [hu] with s hs; rw [hs]

private lemma integrableOn_shiftedKernel_mul (Ω : Opens Space3)
    (hbdd : Bornology.IsBounded (Ω : Set Space3)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {l h : Space3 → ℝ} (hl_meas : Measurable l) (hh_meas : Measurable h)
    {C₁ C₂ : ℝ} (hC₁ : ∀ x, |l x| ≤ C₁) (hC₂ : ∀ x, |h x| ≤ C₂)
    (u : LpSpace Ω p) (q : Space3) :
    IntegrableOn (fun s ↦ shiftedKernel l h q s * (u : Space3 → ℝ) s)
      (Ω : Set Space3) volume := by
  have := isFiniteMeasure_restrict_of_isBounded hbdd
  have hu_int : Integrable (u : Space3 → ℝ) (volume.restrict (Ω : Set Space3)) :=
    (Lp.memLp u).integrable (Fact.out : 1 ≤ p)
  have hC₁0 : 0 ≤ C₁ := (abs_nonneg (l 0)).trans (hC₁ 0)
  have hk_meas : Measurable (shiftedKernel l h q) :=
    (measurable_uncurry_shiftedKernel hl_meas hh_meas).comp measurable_prodMk_left
  refine (hu_int.norm.const_mul (C₁ * C₂)).mono'
    (hk_meas.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
    (Filter.Eventually.of_forall fun s ↦ ?_)
  simp only [Real.norm_eq_abs, abs_mul, shiftedKernel]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hC₁ _) (hC₂ _) (abs_nonneg _) hC₁0) (abs_nonneg _)

private lemma aestronglyMeasurable_lightSheetDomainIntegral (Ω : Opens Space3)
    (hbdd : Bornology.IsBounded (Ω : Set Space3)) {l h : Space3 → ℝ}
    (hl_meas : Measurable l) (hh_meas : Measurable h) (u : Space3 → ℝ)
    (hu : AEStronglyMeasurable u (volume.restrict (Ω : Set Space3))) :
    AEStronglyMeasurable (lightSheetDomainIntegral Ω l h u)
      (volume.restrict (Ω : Set Space3)) := by
  let μ := volume.restrict (Ω : Set Space3)
  have := isFiniteMeasure_restrict_of_isBounded hbdd
  have hjoint : AEStronglyMeasurable
      (fun qs : Space3 × Space3 ↦ shiftedKernel l h qs.1 qs.2 * u qs.2) (μ.prod μ) :=
    (measurable_uncurry_shiftedKernel hl_meas hh_meas).aestronglyMeasurable.mul hu.comp_snd
  have heq : lightSheetDomainIntegral Ω l h u =
      fun q ↦ ∫ s, shiftedKernel l h q s * u s ∂μ := by
    ext q; exact lightSheetDomainIntegral_eq_setIntegral Ω l h u q
  rw [heq]; exact hjoint.integral_prod_right'

private lemma abs_lightSheetDomainIntegral_le (Ω : Opens Space3)
    (hbdd : Bornology.IsBounded (Ω : Set Space3)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {l h : Space3 → ℝ} {C₁ C₂ : ℝ} (hC₁ : ∀ x, |l x| ≤ C₁) (hC₂ : ∀ x, |h x| ≤ C₂)
    (u : LpSpace Ω p) (q : Space3) :
    |lightSheetDomainIntegral Ω l h u q| ≤
      C₁ * C₂ * volume.real (Ω : Set Space3) ^ (1 - 1 / p.toReal) * ‖u‖ := by
  let μ := volume.restrict (Ω : Set Space3)
  have hC₁0 : 0 ≤ C₁ := (abs_nonneg (l 0)).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ := (abs_nonneg (h 0)).trans (hC₂ 0)
  have hp1 : 1 ≤ p := Fact.out
  have hexp_nn : 0 ≤ 1 - 1 / p.toReal := by
    rcases eq_or_ne p ∞ with rfl | hp_top
    · simp
    · have hp_one : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp_top hp1
      have hdiv : 1 / p.toReal ≤ 1 := div_le_one_of_le₀ hp_one (by positivity)
      linarith
  have henorm : ‖lightSheetDomainIntegral Ω l h u q‖ₑ ≤
      ENNReal.ofReal (C₁ * C₂) *
        (eLpNorm (u : Space3 → ℝ) p μ * μ Set.univ ^ (1 - 1 / p.toReal)) := by
    rw [lightSheetDomainIntegral_eq_setIntegral]
    calc ‖∫ s, shiftedKernel l h q s * (u : Space3 → ℝ) s ∂μ‖ₑ
        ≤ ∫⁻ s, ‖shiftedKernel l h q s * (u : Space3 → ℝ) s‖ₑ ∂μ :=
          eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ s, ENNReal.ofReal (C₁ * C₂) * ‖(u : Space3 → ℝ) s‖ₑ ∂μ := by
          refine lintegral_mono fun s ↦ ?_
          rw [eNorm_mul]
          gcongr
          rw [Real.eNorm_eq_ofReal_abs]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [shiftedKernel, abs_mul]
          exact mul_le_mul (hC₁ _) (hC₂ _) (abs_nonneg _) hC₁0
      _ = ENNReal.ofReal (C₁ * C₂) * ∫⁻ s, ‖(u : Space3 → ℝ) s‖ₑ ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (C₁ * C₂) * eLpNorm (u : Space3 → ℝ) 1 μ := by
          gcongr; exact lintegral_eNorm_le_eLpNorm_one
      _ ≤ ENNReal.ofReal (C₁ * C₂) *
            (eLpNorm (u : Space3 → ℝ) p μ * μ Set.univ ^ (1 - 1 / p.toReal)) := by
          gcongr
          simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hp1 zero_lt_one
            (f := (u : Space3 → ℝ)) (μ := μ)
  have hμ_univ : μ Set.univ = volume (Ω : Set Space3) := Measure.restrict_apply_univ _
  have hrpow_ne_top : μ Set.univ ^ (1 - 1 / p.toReal) ≠ ∞ := by
    rw [hμ_univ]
    exact (ENNReal.rpow_lt_top_of_nonneg hexp_nn hbdd.measure_lt_top.ne).ne
  have hrhs_ne_top : ENNReal.ofReal (C₁ * C₂) *
      (eLpNorm (u : Space3 → ℝ) p μ * μ Set.univ ^ (1 - 1 / p.toReal)) ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (Lp.eLpNorm_lt_top u).ne hrpow_ne_top)
  have htr := ENNReal.toReal_mono hrhs_ne_top henorm
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg hC₁0 hC₂0), ENNReal.toReal_mul, ← Lp.norm_def,
    ← ENNReal.toReal_rpow, hμ_univ] at htr
  simpa [Measure.real, mul_assoc, mul_left_comm, mul_comm] using htr

private lemma memLp_lightSheetDomainIntegral (Ω : Opens Space3)
    (hbdd : Bornology.IsBounded (Ω : Set Space3)) (p r : ℝ≥0∞) [Fact (1 ≤ p)]
    {l h : Space3 → ℝ} (hl_meas : Measurable l) (hh_meas : Measurable h)
    (hl_bdd : ∃ C₁, ∀ x, |l x| ≤ C₁) (hh_bdd : ∃ C₂, ∀ x, |h x| ≤ C₂)
    (u : LpSpace Ω p) :
    MemLp (lightSheetDomainIntegral Ω l h u) r (volume.restrict (Ω : Set Space3)) := by
  have := isFiniteMeasure_restrict_of_isBounded hbdd
  rcases hl_bdd with ⟨C₁, hC₁⟩
  rcases hh_bdd with ⟨C₂, hC₂⟩
  let B : ℝ := C₁ * C₂ * volume.real (Ω : Set Space3) ^ (1 - 1 / p.toReal) * ‖u‖
  refine (memLp_const B).mono'
    (aestronglyMeasurable_lightSheetDomainIntegral Ω hbdd hl_meas hh_meas u
      (Lp.aestronglyMeasurable u))
    (Filter.Eventually.of_forall fun q ↦ ?_)
  rw [Real.norm_eq_abs]; exact abs_lightSheetDomainIntegral_le Ω hbdd p hC₁ hC₂ u q

private lemma norm_toLp_lightSheetDomainIntegral_le (Ω : Opens Space3)
    (hbdd : Bornology.IsBounded (Ω : Set Space3)) (p r : ℝ≥0∞) [Fact (1 ≤ p)]
    {l h : Space3 → ℝ} (hl_meas : Measurable l) (hh_meas : Measurable h)
    (hl_bdd : ∃ C₁, ∀ x, |l x| ≤ C₁) (hh_bdd : ∃ C₂, ∀ x, |h x| ≤ C₂)
    {C₁ C₂ : ℝ} (hC₁ : ∀ x, |l x| ≤ C₁) (hC₂ : ∀ x, |h x| ≤ C₂) (u : LpSpace Ω p) :
    ‖(memLp_lightSheetDomainIntegral Ω hbdd p r hl_meas hh_meas hl_bdd hh_bdd u).toLp
        (lightSheetDomainIntegral Ω l h u)‖ ≤
      C₁ * C₂ * volume.real (Ω : Set Space3) ^ (1 / r.toReal) *
        volume.real (Ω : Set Space3) ^ (1 - 1 / p.toReal) * ‖u‖ := by
  have := isFiniteMeasure_restrict_of_isBounded hbdd
  have hC₁0 : 0 ≤ C₁ := (abs_nonneg (l 0)).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ := (abs_nonneg (h 0)).trans (hC₂ 0)
  let μ := volume.restrict (Ω : Set Space3)
  let B : ℝ := C₁ * C₂ * volume.real (Ω : Set Space3) ^ (1 - 1 / p.toReal) * ‖u‖
  have hB0 : 0 ≤ B := by positivity
  let v := (memLp_lightSheetDomainIntegral Ω hbdd p r hl_meas hh_meas hl_bdd hh_bdd u).toLp
    (lightSheetDomainIntegral Ω l h u)
  have hae : ∀ᵐ q ∂μ, ‖(v : Space3 → ℝ) q‖ ≤ ‖(Lp.const r μ B : Space3 → ℝ) q‖ := by
    filter_upwards [MemLp.coeFn_toLp
      (memLp_lightSheetDomainIntegral Ω hbdd p r hl_meas hh_meas hl_bdd hh_bdd u),
      Lp.coeFn_const r μ B] with q hq hBq
    rw [hq, hBq, Function.const_apply, Real.norm_eq_abs, Real.norm_of_nonneg hB0]
    exact abs_lightSheetDomainIntegral_le Ω hbdd p hC₁ hC₂ u q
  have hle1 : ‖v‖ ≤ ‖Lp.const r μ B‖ := by
    rw [Lp.norm_def, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.eLpNorm_lt_top _).ne
      (eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hae)
  refine hle1.trans ((Lp.norm_const_le r μ B).trans ?_)
  have hμr : μ.real Set.univ = volume.real (Ω : Set Space3) := by simp [μ, Measure.real]
  rw [Real.norm_of_nonneg hB0, hμr]
  exact le_of_eq (by dsimp [B]; ring)

private noncomputable def lightSheetCLMAux (Ω : Opens Space3)
    (hbdd : Bornology.IsBounded (Ω : Set Space3)) (p r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (l h : Space3 → ℝ) (hl_meas : Measurable l) (hh_meas : Measurable h)
    (hl_bdd : ∃ C₁, ∀ x, |l x| ≤ C₁) (hh_bdd : ∃ C₂, ∀ x, |h x| ≤ C₂) :
    LpSpace Ω p →L[ℝ] LpSpace Ω r := by
  let C₁ := Classical.choose hl_bdd
  have hC₁ : ∀ x, |l x| ≤ C₁ := Classical.choose_spec hl_bdd
  let C₂ := Classical.choose hh_bdd
  have hC₂ : ∀ x, |h x| ≤ C₂ := Classical.choose_spec hh_bdd
  let lm : LpSpace Ω p →ₗ[ℝ] LpSpace Ω r :=
    { toFun := fun u ↦
        (memLp_lightSheetDomainIntegral Ω hbdd p r hl_meas hh_meas hl_bdd hh_bdd u).toLp
          (lightSheetDomainIntegral Ω l h u)
      map_add' := fun u v ↦ by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun q ↦ ?_)
        rw [Pi.add_apply,
          lightSheetDomainIntegral_congr_ae Ω l h (Lp.coeFn_add u v) q,
          lightSheetDomainIntegral_eq_setIntegral, lightSheetDomainIntegral_eq_setIntegral,
          lightSheetDomainIntegral_eq_setIntegral]
        simp_rw [Pi.add_apply, mul_add]
        exact integral_add
          (integrableOn_shiftedKernel_mul Ω hbdd p hl_meas hh_meas hC₁ hC₂ u q)
          (integrableOn_shiftedKernel_mul Ω hbdd p hl_meas hh_meas hC₁ hC₂ v q)
      map_smul' := fun c u ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ (Filter.Eventually.of_forall fun q ↦ ?_)
        rw [Pi.smul_apply, smul_eq_mul,
          lightSheetDomainIntegral_congr_ae Ω l h (Lp.coeFn_smul c u) q,
          lightSheetDomainIntegral_eq_setIntegral, lightSheetDomainIntegral_eq_setIntegral,
          ← integral_const_mul]
        congr 1; ext s; simp [smul_eq_mul, mul_left_comm] }
  exact lm.mkContinuous
    (C₁ * C₂ * volume.real (Ω : Set Space3) ^ (1 / r.toReal) *
      volume.real (Ω : Set Space3) ^ (1 - 1 / p.toReal))
    fun u ↦ norm_toLp_lightSheetDomainIntegral_le Ω hbdd p r hl_meas hh_meas hl_bdd hh_bdd
      hC₁ hC₂ u

private lemma norm_lp_eq_zero_of_volume_zero {Ω : Opens Space3}
    (hvol : volume (Ω : Set Space3) = 0) {q : ℝ≥0∞} (v : LpSpace Ω q) : ‖v‖ = 0 := by
  have hae : (v : Space3 → ℝ) =ᵐ[volume.restrict (Ω : Set Space3)] 0 := by
    rw [Filter.EventuallyEq, ae_iff]
    exact nonpos_iff_eq_zero.mp ((measure_mono (Set.subset_univ _)).trans
      (by rw [Measure.restrict_apply_univ]; exact hvol.le))
  rw [Lp.norm_def, eLpNorm_congr_ae hae, eLpNorm_zero, ENNReal.toReal_zero]

private lemma norm_lightSheetCLMAux_apply_le (Ω : Opens Space3)
    (hbdd : Bornology.IsBounded (Ω : Set Space3)) (p r : ℝ≥0∞) [Fact (1 ≤ p)] [Fact (1 ≤ r)]
    (l h : Space3 → ℝ) (hl_meas : Measurable l) (hh_meas : Measurable h)
    (hl_bdd : ∃ C₁, ∀ x, |l x| ≤ C₁) (hh_bdd : ∃ C₂, ∀ x, |h x| ≤ C₂)
    {C₁ C₂ : ℝ} (hC₁ : ∀ x, |l x| ≤ C₁) (hC₂ : ∀ x, |h x| ≤ C₂) (u : LpSpace Ω p) :
    ‖lightSheetCLMAux Ω hbdd p r l h hl_meas hh_meas hl_bdd hh_bdd u‖ ≤
      C₁ * C₂ * volume.real (Ω : Set Space3) ^ (1 / r.toReal + 1 - 1 / p.toReal) * ‖u‖ := by
  by_cases hvol : volume (Ω : Set Space3) = 0
  · rw [norm_lp_eq_zero_of_volume_zero hvol, norm_lp_eq_zero_of_volume_zero hvol u, mul_zero]
  · have hvr_pos : 0 < volume.real (Ω : Set Space3) :=
      ENNReal.toReal_pos hvol hbdd.measure_lt_top.ne
    refine (norm_toLp_lightSheetDomainIntegral_le Ω hbdd p r hl_meas hh_meas hl_bdd hh_bdd
      hC₁ hC₂ u).trans (le_of_eq ?_)
    rw [mul_assoc (C₁ * C₂), ← Real.rpow_add hvr_pos, add_sub_assoc]

/-- Continuous linear light-sheet forward operator `L : L^p(Ω) →L[ℝ] L¹(Ω)` on a bounded open
domain `Ω ⊂ ℝ³` for `1 ≤ p` and measurable globally bounded kernels `l` and `h`. -/
noncomputable def lightSheetCLM (Ω : Opens Space3) (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (l h : Space3 → ℝ) (hl_meas : Measurable l) (hh_meas : Measurable h)
    (hl_bdd : ∃ C₁, ∀ x, |l x| ≤ C₁) (hh_bdd : ∃ C₂, ∀ x, |h x| ≤ C₂) :
    LpSpace Ω p →L[ℝ] LpSpace Ω 1 :=
  lightSheetCLMAux Ω hbdd p 1 l h hl_meas hh_meas hl_bdd hh_bdd

/-- Continuous linear light-sheet forward operator `L : L^p(Ω) →L[ℝ] L²(Ω)` on a bounded open
domain `Ω ⊂ ℝ³` for `1 ≤ p` and measurable globally bounded kernels `l` and `h`. -/
noncomputable def lightSheetCLM_L2 (Ω : Opens Space3)
    (hbdd : Bornology.IsBounded (Ω : Set Space3)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (l h : Space3 → ℝ)
    (hl_meas : Measurable l) (hh_meas : Measurable h) (hl_bdd : ∃ C₁, ∀ x, |l x| ≤ C₁)
    (hh_bdd : ∃ C₂, ∀ x, |h x| ≤ C₂) :
    LpSpace Ω p →L[ℝ] LpSpace Ω 2 :=
  lightSheetCLMAux Ω hbdd p 2 l h hl_meas hh_meas hl_bdd hh_bdd

/-- Almost-everywhere agreement of `lightSheetCLM ... u` with `lightSheetDomainIntegral Ω l h u`
on `Ω`. -/
theorem coeFn_lightSheetCLM (Ω : Opens Space3) (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (l h : Space3 → ℝ) (hl_meas : Measurable l) (hh_meas : Measurable h)
    (hl_bdd : ∃ C₁, ∀ x, |l x| ≤ C₁) (hh_bdd : ∃ C₂, ∀ x, |h x| ≤ C₂) (u : LpSpace Ω p) :
    (lightSheetCLM Ω hbdd p l h hl_meas hh_meas hl_bdd hh_bdd u : Space3 → ℝ)
      =ᵐ[volume.restrict (Ω : Set Space3)] lightSheetDomainIntegral Ω l h u :=
  MemLp.coeFn_toLp (memLp_lightSheetDomainIntegral Ω hbdd p 1 hl_meas hh_meas hl_bdd hh_bdd u)

/-- Almost-everywhere agreement of `lightSheetCLM_L2 ... u` with
`lightSheetDomainIntegral Ω l h u` on `Ω`. -/
theorem coeFn_lightSheetCLM_L2 (Ω : Opens Space3) (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (l h : Space3 → ℝ) (hl_meas : Measurable l) (hh_meas : Measurable h)
    (hl_bdd : ∃ C₁, ∀ x, |l x| ≤ C₁) (hh_bdd : ∃ C₂, ∀ x, |h x| ≤ C₂) (u : LpSpace Ω p) :
    (lightSheetCLM_L2 Ω hbdd p l h hl_meas hh_meas hl_bdd hh_bdd u : Space3 → ℝ)
      =ᵐ[volume.restrict (Ω : Set Space3)] lightSheetDomainIntegral Ω l h u :=
  MemLp.coeFn_toLp (memLp_lightSheetDomainIntegral Ω hbdd p 2 hl_meas hh_meas hl_bdd hh_bdd u)

/-- Explicit Hölder `L¹(Ω)` norm bound for `lightSheetCLM`:
`‖L u‖_{L¹(Ω)} ≤ C₁ C₂ |Ω|^{2 - 1/p} ‖u‖_{L^p(Ω)}`. -/
theorem norm_lightSheetCLM_apply_le (Ω : Opens Space3)
    (hbdd : Bornology.IsBounded (Ω : Set Space3)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (l h : Space3 → ℝ)
    (hl_meas : Measurable l) (hh_meas : Measurable h) (hl_bdd : ∃ C₁, ∀ x, |l x| ≤ C₁)
    (hh_bdd : ∃ C₂, ∀ x, |h x| ≤ C₂) {C₁ C₂ : ℝ} (hC₁ : ∀ x, |l x| ≤ C₁)
    (hC₂ : ∀ x, |h x| ≤ C₂) (u : LpSpace Ω p) :
    ‖lightSheetCLM Ω hbdd p l h hl_meas hh_meas hl_bdd hh_bdd u‖ ≤
      C₁ * C₂ * volume.real (Ω : Set Space3) ^ (1 + 1 - 1 / p.toReal) * ‖u‖ := by
  have h := norm_lightSheetCLMAux_apply_le Ω hbdd p 1 l h hl_meas hh_meas hl_bdd hh_bdd
    hC₁ hC₂ u
  rw [ENNReal.toReal_one, div_one] at h
  exact h

/-- Operator-norm bound on `lightSheetCLM : L^p(Ω) →L[ℝ] L¹(Ω)`. -/
theorem norm_lightSheetCLM_le (Ω : Opens Space3) (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (l h : Space3 → ℝ) (hl_meas : Measurable l) (hh_meas : Measurable h)
    (hl_bdd : ∃ C₁, ∀ x, |l x| ≤ C₁) (hh_bdd : ∃ C₂, ∀ x, |h x| ≤ C₂)
    {C₁ C₂ : ℝ} (hC₁ : ∀ x, |l x| ≤ C₁) (hC₂ : ∀ x, |h x| ≤ C₂) :
    ‖lightSheetCLM Ω hbdd p l h hl_meas hh_meas hl_bdd hh_bdd‖ ≤
      C₁ * C₂ * volume.real (Ω : Set Space3) ^ (1 + 1 - 1 / p.toReal) := by
  have hC₁0 : 0 ≤ C₁ := (abs_nonneg (l 0)).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ := (abs_nonneg (h 0)).trans (hC₂ 0)
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦
    norm_lightSheetCLM_apply_le Ω hbdd p l h hl_meas hh_meas hl_bdd hh_bdd hC₁ hC₂ u

/-- Explicit Hölder `L²(Ω)` norm bound for `lightSheetCLM_L2`:
`‖L u‖_{L²(Ω)} ≤ C₁ C₂ |Ω|^{3/2 - 1/p} ‖u‖_{L^p(Ω)}`. -/
theorem norm_lightSheetCLM_L2_apply_le (Ω : Opens Space3)
    (hbdd : Bornology.IsBounded (Ω : Set Space3)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (l h : Space3 → ℝ)
    (hl_meas : Measurable l) (hh_meas : Measurable h) (hl_bdd : ∃ C₁, ∀ x, |l x| ≤ C₁)
    (hh_bdd : ∃ C₂, ∀ x, |h x| ≤ C₂) {C₁ C₂ : ℝ} (hC₁ : ∀ x, |l x| ≤ C₁)
    (hC₂ : ∀ x, |h x| ≤ C₂) (u : LpSpace Ω p) :
    ‖lightSheetCLM_L2 Ω hbdd p l h hl_meas hh_meas hl_bdd hh_bdd u‖ ≤
      C₁ * C₂ * volume.real (Ω : Set Space3) ^ ((1 : ℝ) / 2 + 1 - 1 / p.toReal) * ‖u‖ := by
  have h := norm_lightSheetCLMAux_apply_le Ω hbdd p 2 l h hl_meas hh_meas hl_bdd hh_bdd
    hC₁ hC₂ u
  rw [ENNReal.toReal_ofNat] at h
  exact h

/-- Operator-norm bound on `lightSheetCLM_L2 : L^p(Ω) →L[ℝ] L²(Ω)`. -/
theorem norm_lightSheetCLM_L2_le (Ω : Opens Space3) (hbdd : Bornology.IsBounded (Ω : Set Space3))
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (l h : Space3 → ℝ) (hl_meas : Measurable l) (hh_meas : Measurable h)
    (hl_bdd : ∃ C₁, ∀ x, |l x| ≤ C₁) (hh_bdd : ∃ C₂, ∀ x, |h x| ≤ C₂)
    {C₁ C₂ : ℝ} (hC₁ : ∀ x, |l x| ≤ C₁) (hC₂ : ∀ x, |h x| ≤ C₂) :
    ‖lightSheetCLM_L2 Ω hbdd p l h hl_meas hh_meas hl_bdd hh_bdd‖ ≤
      C₁ * C₂ * volume.real (Ω : Set Space3) ^ ((1 : ℝ) / 2 + 1 - 1 / p.toReal) := by
  have hC₁0 : 0 ≤ C₁ := (abs_nonneg (l 0)).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ := (abs_nonneg (h 0)).trans (hC₂ 0)
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦
    norm_lightSheetCLM_L2_apply_le Ω hbdd p l h hl_meas hh_meas hl_bdd hh_bdd hC₁ hC₂ u

/-- Cone-positivity preservation for `lightSheetCLM`: nonnegative kernels `l, h ≥ 0` map
`lpNonnegCone Ω p` into `lpNonnegCone Ω 1`. -/
theorem lightSheetCLM_mem_lpNonnegCone (Ω : Opens Space3)
    (hbdd : Bornology.IsBounded (Ω : Set Space3)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (l h : Space3 → ℝ)
    (hl_meas : Measurable l) (hh_meas : Measurable h) (hl_bdd : ∃ C₁, ∀ x, |l x| ≤ C₁)
    (hh_bdd : ∃ C₂, ∀ x, |h x| ≤ C₂) (hl_nn : ∀ x, 0 ≤ l x) (hh_nn : ∀ x, 0 ≤ h x)
    {u : LpSpace Ω p} (hu : u ∈ lpNonnegCone Ω p) :
    lightSheetCLM Ω hbdd p l h hl_meas hh_meas hl_bdd hh_bdd u ∈ lpNonnegCone Ω 1 := by
  rw [mem_lpNonnegCone_iff] at hu ⊢
  filter_upwards [coeFn_lightSheetCLM Ω hbdd p l h hl_meas hh_meas hl_bdd hh_bdd u] with q hq
  rw [Pi.zero_apply, hq, lightSheetDomainIntegral_eq_setIntegral]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hu] with s hs
  exact mul_nonneg (mul_nonneg (hl_nn _) (hh_nn _)) hs

/-- Cone-positivity preservation for `lightSheetCLM_L2`: nonnegative kernels `l, h ≥ 0` map
`lpNonnegCone Ω p` into `lpNonnegCone Ω 2`. -/
theorem lightSheetCLM_L2_mem_lpNonnegCone (Ω : Opens Space3)
    (hbdd : Bornology.IsBounded (Ω : Set Space3)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (l h : Space3 → ℝ)
    (hl_meas : Measurable l) (hh_meas : Measurable h) (hl_bdd : ∃ C₁, ∀ x, |l x| ≤ C₁)
    (hh_bdd : ∃ C₂, ∀ x, |h x| ≤ C₂) (hl_nn : ∀ x, 0 ≤ l x) (hh_nn : ∀ x, 0 ≤ h x)
    {u : LpSpace Ω p} (hu : u ∈ lpNonnegCone Ω p) :
    lightSheetCLM_L2 Ω hbdd p l h hl_meas hh_meas hl_bdd hh_bdd u ∈ lpNonnegCone Ω 2 := by
  rw [mem_lpNonnegCone_iff] at hu ⊢
  filter_upwards [coeFn_lightSheetCLM_L2 Ω hbdd p l h hl_meas hh_meas hl_bdd hh_bdd u] with q hq
  rw [Pi.zero_apply, hq, lightSheetDomainIntegral_eq_setIntegral]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hu] with s hs
  exact mul_nonneg (mul_nonneg (hl_nn _) (hh_nn _)) hs

/-- Pointwise integral formula for `lightSheetCLM` evaluated on `constOneLp`. -/
theorem coeFn_lightSheetCLM_constOneLp (Ω : Opens Space3)
    (hbdd : Bornology.IsBounded (Ω : Set Space3)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (l h : Space3 → ℝ)
    (hl_meas : Measurable l) (hh_meas : Measurable h) (hl_bdd : ∃ C₁, ∀ x, |l x| ≤ C₁)
    (hh_bdd : ∃ C₂, ∀ x, |h x| ≤ C₂) :
    (lightSheetCLM Ω hbdd p l h hl_meas hh_meas hl_bdd hh_bdd (constOneLp Ω hbdd p) :
      Space3 → ℝ) =ᵐ[volume.restrict (Ω : Set Space3)]
      fun q ↦ ∫ s in (Ω : Set Space3),
        l (mkSpace3 (s 0) (s 1) (s 2 + q 2)) *
          h (mkSpace3 (q 0 - s 0) (q 1 - s 1) (s 2 + q 2)) := by
  filter_upwards [coeFn_lightSheetCLM Ω hbdd p l h hl_meas hh_meas hl_bdd hh_bdd
    (constOneLp Ω hbdd p)] with q hq
  rw [hq, lightSheetDomainIntegral_congr_ae Ω l h (coeFn_constOneLp Ω hbdd p) q,
    lightSheetDomainIntegral_eq_setIntegral]
  simp

/-- Sharp positive-mass and kernel-exclusion theorem for `constOneLp`: if `l, h ≥ 0` are
continuous, globally bounded, and satisfy `0 < l(s₀, s₁, s₂ + q₂)` and
`0 < h(q₀ - s₀, q₁ - s₁, s₂ + q₂)` at some pair `(q, s) ∈ Ω × Ω`, then
`0 < ∫_Ω (L 𝟏)(q) dq` and consequently `𝟏 ∉ ker L`. -/
theorem constOneLp_notMem_ker_lightSheetCLM (Ω : Opens Space3)
    (hbdd : Bornology.IsBounded (Ω : Set Space3)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (l h : Space3 → ℝ)
    (hl_cont : Continuous l) (hh_cont : Continuous h) (hl_bdd : ∃ C₁, ∀ x, |l x| ≤ C₁)
    (hh_bdd : ∃ C₂, ∀ x, |h x| ≤ C₂) (hl_nn : ∀ x, 0 ≤ l x) (hh_nn : ∀ x, 0 ≤ h x)
    (hov : ∃ q₀ ∈ (Ω : Set Space3), ∃ s₀ ∈ (Ω : Set Space3),
      0 < l (mkSpace3 (s₀ 0) (s₀ 1) (s₀ 2 + q₀ 2)) ∧
        0 < h (mkSpace3 (q₀ 0 - s₀ 0) (q₀ 1 - s₀ 1) (s₀ 2 + q₀ 2))) :
    0 < ∫ q in (Ω : Set Space3),
        (lightSheetCLM Ω hbdd p l h hl_cont.measurable hh_cont.measurable hl_bdd hh_bdd
          (constOneLp Ω hbdd p) : Space3 → ℝ) q ∧
      constOneLp Ω hbdd p ∉
        LinearMap.ker
          (lightSheetCLM Ω hbdd p l h hl_cont.measurable hh_cont.measurable
            hl_bdd hh_bdd).toLinearMap := by
  have := isFiniteMeasure_restrict_of_isBounded hbdd
  rcases hl_bdd with ⟨C₁, hC₁⟩
  rcases hh_bdd with ⟨C₂, hC₂⟩
  rcases hov with ⟨q₀, hq₀, s₀, hs₀, hl_pos, hh_pos⟩
  let K := shiftedKernel l h
  have hK0 : 0 < K q₀ s₀ := mul_pos hl_pos hh_pos
  have hK_cont : Continuous (Function.uncurry K) :=
    continuous_uncurry_shiftedKernel hl_cont hh_cont
  rcases Metric.isOpen_iff.mp Ω.isOpen q₀ hq₀ with ⟨r₁, hr₁, hball_q⟩
  rcases Metric.isOpen_iff.mp Ω.isOpen s₀ hs₀ with ⟨r₂, hr₂, hball_s⟩
  rcases Metric.continuousAt_iff.mp (hK_cont.continuousAt (x := (q₀, s₀))) (K q₀ s₀ / 2)
    (half_pos hK0) with ⟨r₃, hr₃, hnear⟩
  let δ : ℝ := min (min r₁ r₂) r₃
  have hδ : 0 < δ := lt_min (lt_min hr₁ hr₂) hr₃
  have hBq_sub : Metric.ball q₀ δ ⊆ (Ω : Set Space3) :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _))).trans hball_q
  have hBs_sub : Metric.ball s₀ δ ⊆ (Ω : Set Space3) :=
    (Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _))).trans hball_s
  have hK_lb : ∀ q ∈ Metric.ball q₀ δ, ∀ s ∈ Metric.ball s₀ δ, K q₀ s₀ / 2 ≤ K q s := by
    intro q hq s hs
    have hd : dist (q, s) (q₀, s₀) < r₃ := by
      rw [Prod.dist_eq]
      exact max_lt (hq.trans_le (min_le_right _ _)) (hs.trans_le (min_le_right _ _))
    have hlt := hnear hd
    dsimp [Function.uncurry] at hlt
    rw [Real.dist_eq, abs_lt] at hlt
    linarith
  have hK_nn : ∀ q s, 0 ≤ K q s := fun q s ↦ mul_nonneg (hl_nn _) (hh_nn _)
  have hK_int : ∀ q : Space3, IntegrableOn (K q) (Ω : Set Space3) volume := by
    intro q
    simpa [K] using integrableOn_shiftedKernel_mul Ω hbdd p hl_cont.measurable
      hh_cont.measurable hC₁ hC₂ (constOneLp Ω hbdd p) q |>.congr_fun_ae (by
        filter_upwards [coeFn_constOneLp Ω hbdd p] with s hs; simp [hs])
  let m₁ : ℝ := (K q₀ s₀ / 2) * volume.real (Metric.ball s₀ δ)
  have hm₁_pos : 0 < m₁ :=
    mul_pos (half_pos hK0)
      (ENNReal.toReal_pos (Metric.measure_ball_pos volume s₀ hδ).ne'
        Metric.isBounded_ball.measure_lt_top.ne)
  have hinner_lb : ∀ q ∈ Metric.ball q₀ δ, m₁ ≤ ∫ s in (Ω : Set Space3), K q s := by
    intro q hq
    calc m₁ = ∫ _ in Metric.ball s₀ δ, K q₀ s₀ / 2 := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ s in Metric.ball s₀ δ, K q s :=
          setIntegral_mono_on (integrableOn_const (hs := Metric.isBounded_ball.measure_lt_top.ne))
            ((hK_int q).mono_set hBs_sub) measurableSet_ball (hK_lb q hq)
      _ ≤ ∫ s in (Ω : Set Space3), K q s :=
          setIntegral_mono_set (hK_int q) (Filter.Eventually.of_forall (hK_nn q))
            (Filter.Eventually.of_forall hBs_sub)
  let L1 := lightSheetCLM Ω hbdd p l h hl_cont.measurable hh_cont.measurable
    ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ (constOneLp Ω hbdd p)
  have hL1_ae : (L1 : Space3 → ℝ) =ᵐ[volume.restrict (Ω : Set Space3)]
      fun q ↦ ∫ s in (Ω : Set Space3), K q s :=
    coeFn_lightSheetCLM_constOneLp Ω hbdd p l h hl_cont.measurable hh_cont.measurable
      ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩
  have houter_int : IntegrableOn (fun q ↦ ∫ s in (Ω : Set Space3), K q s)
      (Ω : Set Space3) volume :=
    (MeasureTheory.L1.integrable_coeFn L1).congr hL1_ae
  have hpos_int : 0 < ∫ q in (Ω : Set Space3), (L1 : Space3 → ℝ) q := by
    rw [integral_congr_ae hL1_ae]
    have hBq_pos : 0 < volume.real (Metric.ball q₀ δ) * m₁ :=
      mul_pos
        (ENNReal.toReal_pos (Metric.measure_ball_pos volume q₀ hδ).ne'
          Metric.isBounded_ball.measure_lt_top.ne)
        hm₁_pos
    calc (0 : ℝ) < volume.real (Metric.ball q₀ δ) * m₁ := hBq_pos
      _ = ∫ _ in Metric.ball q₀ δ, m₁ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ q in Metric.ball q₀ δ, (∫ s in (Ω : Set Space3), K q s) :=
          setIntegral_mono_on
            (integrableOn_const (hs := Metric.isBounded_ball.measure_lt_top.ne))
            (houter_int.mono_set hBq_sub) measurableSet_ball hinner_lb
      _ ≤ ∫ q in (Ω : Set Space3), (∫ s in (Ω : Set Space3), K q s) :=
          setIntegral_mono_set houter_int
            (Filter.Eventually.of_forall fun q ↦ integral_nonneg (hK_nn q))
            (Filter.Eventually.of_forall hBq_sub)
  refine ⟨hpos_int, ?_⟩
  intro hker
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at hker
  have hzero : ∫ q in (Ω : Set Space3), (L1 : Space3 → ℝ) q = 0 := by
    change ∫ q in (Ω : Set Space3), (lightSheetCLM Ω hbdd p l h hl_cont.measurable
      hh_cont.measurable ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ (constOneLp Ω hbdd p) : Space3 → ℝ) q = 0
    rw [hker]
    simpa using integral_congr_ae (Lp.coeFn_zero ℝ 1 (volume.restrict (Ω : Set Space3)))
  linarith

/-- Centered PSF corollary: whenever the microscope domain `Ω` contains the origin and the
continuous nonnegative bounded PSFs `l, h` satisfy `0 < l 0` and `0 < h 0`, we have
`0 < ∫_Ω (L 𝟏)(q) dq` and `𝟏 ∉ ker L`. -/
theorem constOneLp_notMem_ker_of_pos_at_zero (Ω : Opens Space3)
    (hbdd : Bornology.IsBounded (Ω : Set Space3)) (p : ℝ≥0∞) [Fact (1 ≤ p)] (l h : Space3 → ℝ)
    (hl_cont : Continuous l) (hh_cont : Continuous h) (hl_bdd : ∃ C₁, ∀ x, |l x| ≤ C₁)
    (hh_bdd : ∃ C₂, ∀ x, |h x| ≤ C₂) (hl_nn : ∀ x, 0 ≤ l x) (hh_nn : ∀ x, 0 ≤ h x)
    (h0 : (0 : Space3) ∈ (Ω : Set Space3)) (hl0 : 0 < l 0) (hh0 : 0 < h 0) :
    0 < ∫ q in (Ω : Set Space3),
        (lightSheetCLM Ω hbdd p l h hl_cont.measurable hh_cont.measurable hl_bdd hh_bdd
          (constOneLp Ω hbdd p) : Space3 → ℝ) q ∧
      constOneLp Ω hbdd p ∉
        LinearMap.ker
          (lightSheetCLM Ω hbdd p l h hl_cont.measurable hh_cont.measurable
            hl_bdd hh_bdd).toLinearMap := by
  refine constOneLp_notMem_ker_lightSheetCLM Ω hbdd p l h hl_cont hh_cont hl_bdd hh_bdd
    hl_nn hh_nn ⟨0, h0, 0, h0, ?_, ?_⟩
  · have hz : mkSpace3 ((0 : Space3) 0) ((0 : Space3) 1)
        ((0 : Space3) 2 + (0 : Space3) 2) = 0 := by
      ext i; fin_cases i <;> simp
    rwa [hz]
  · have hz : mkSpace3 ((0 : Space3) 0 - (0 : Space3) 0)
        ((0 : Space3) 1 - (0 : Space3) 1) ((0 : Space3) 2 + (0 : Space3) 2) = 0 := by
      ext i; fin_cases i <;> simp
    rwa [hz]

/-- Genuine-carrier counterexample on `rectDomain 2 2 2 = (-1, 1)³` showing that smooth,
compactly supported, nonnegative PSFs `l, h` supported strictly inside `Ω` with nonempty
overlapping support (`(support l ∩ support h).Nonempty` and `(tsupport l ∩ tsupport h).Nonempty`)
can nevertheless satisfy `lightSheetCLM = 0` (and hence `𝟏 ∈ ker L`), as well as vanishing of the
unshifted integral on `Ω`. -/
theorem exists_overlapping_support_constOneLp_mem_ker (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ (l h : Space3 → ℝ) (hl_meas : Measurable l) (hh_meas : Measurable h)
      (hl_bdd : ∃ C₁, ∀ x, |l x| ≤ C₁) (hh_bdd : ∃ C₂, ∀ x, |h x| ≤ C₂),
      ContDiff ℝ (⊤ : ℕ∞) l ∧ ContDiff ℝ (⊤ : ℕ∞) h ∧
      HasCompactSupport l ∧ HasCompactSupport h ∧
      Function.support l ⊆ (rectDomain 2 2 2 : Set Space3) ∧
      Function.support h ⊆ (rectDomain 2 2 2 : Set Space3) ∧
      (∀ x, 0 ≤ l x) ∧ (∀ x, 0 ≤ h x) ∧
      (Function.support l ∩ Function.support h).Nonempty ∧
      (tsupport l ∩ tsupport h).Nonempty ∧
      lightSheetCLM (rectDomain 2 2 2) (isBounded_rectDomain 2 2 2) p l h
        hl_meas hh_meas hl_bdd hh_bdd = 0 ∧
      constOneLp (rectDomain 2 2 2) (isBounded_rectDomain 2 2 2) p ∈
        LinearMap.ker
          (lightSheetCLM (rectDomain 2 2 2) (isBounded_rectDomain 2 2 2) p l h
            hl_meas hh_meas hl_bdd hh_bdd).toLinearMap ∧
      ∀ q ∈ rectDomain 2 2 2,
        ∫ s in (rectDomain 2 2 2 : Set Space3),
          l s * h (mkSpace3 (q 0 - s 0) (q 1 - s 1) (s 2)) = 0 := by
  let c₀ : Space3 := mkSpace3 (4 / 5) 0 0
  let b : ContDiffBump c₀ := ⟨1 / 20, 1 / 10, by norm_num, by norm_num⟩
  have hb_bdd : ∃ C, ∀ x, |(b : Space3 → ℝ) x| ≤ C :=
    ⟨1, fun x ↦ by rw [abs_of_nonneg (b.nonneg' x)]; exact b.le_one⟩
  have hcoord_lt : ∀ x ∈ Metric.ball c₀ (1 / 10),
      |x 0 - 4 / 5| < 1 / 10 ∧ |x 1| < 1 / 10 ∧ |x 2| < 1 / 10 := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have h0 : |x 0 - 4 / 5| < 1 / 10 := by
      simpa [c₀] using (abs_apply_le_norm (x - c₀) 0).trans_lt hx
    have h1 : |x 1| < 1 / 10 := by
      simpa [c₀] using (abs_apply_le_norm (x - c₀) 1).trans_lt hx
    have h2 : |x 2| < 1 / 10 := by
      simpa [c₀] using (abs_apply_le_norm (x - c₀) 2).trans_lt hx
    exact ⟨h0, h1, h2⟩
  have hsupp_sub : Function.support (b : Space3 → ℝ) ⊆ (rectDomain 2 2 2 : Set Space3) := by
    rw [b.support_eq]
    intro x hx
    rcases hcoord_lt x hx with ⟨hx0, hx1, hx2⟩
    rw [abs_lt] at hx0 hx1 hx2
    change x ∈ rectDomain 2 2 2
    rw [mem_rectDomain_iff]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hc0_supp : c₀ ∈ Function.support (b : Space3 → ℝ) := by
    rw [b.support_eq]; exact Metric.mem_ball_self (by norm_num)
  have hvanish : ∀ q ∈ rectDomain 2 2 2, ∀ (s : Space3) (z₁ z₂ : ℝ),
      b (mkSpace3 (s 0) (s 1) z₁) * b (mkSpace3 (q 0 - s 0) (q 1 - s 1) z₂) = 0 := by
    intro q hq s z₁ z₂
    by_contra hne
    rcases mul_ne_zero_iff.mp hne with ⟨h1, h2⟩
    have hp1 : mkSpace3 (s 0) (s 1) z₁ ∈ Metric.ball c₀ (1 / 10) := by
      rw [← b.support_eq]; exact Function.mem_support.mpr h1
    have hp2 : mkSpace3 (q 0 - s 0) (q 1 - s 1) z₂ ∈ Metric.ball c₀ (1 / 10) := by
      rw [← b.support_eq]; exact Function.mem_support.mpr h2
    have hx1 := (hcoord_lt _ hp1).1
    have hx2 := (hcoord_lt _ hp2).1
    simp only [mkSpace3_zero, abs_lt] at hx1 hx2
    have hq0 := (mem_rectDomain_iff.mp hq).1.2
    linarith
  have hCLM_zero : lightSheetCLM (rectDomain 2 2 2) (isBounded_rectDomain 2 2 2) p b b
      b.continuous.measurable b.continuous.measurable hb_bdd hb_bdd = 0 := by
    ext u : 1
    rw [zero_apply]
    apply Lp.ext_iff.mpr
    filter_upwards [coeFn_lightSheetCLM (rectDomain 2 2 2) (isBounded_rectDomain 2 2 2) p b b
      b.continuous.measurable b.continuous.measurable hb_bdd hb_bdd u,
      Lp.coeFn_zero ℝ 1 (volume.restrict (rectDomain 2 2 2 : Set Space3)),
      ae_restrict_mem (rectDomain 2 2 2).isOpen.measurableSet] with q hq hz hq_mem
    rw [hq, hz, Pi.zero_apply, lightSheetDomainIntegral_eq_setIntegral]
    simp [hvanish q hq_mem]
  refine ⟨b, b, b.continuous.measurable, b.continuous.measurable, hb_bdd, hb_bdd,
    b.contDiff, b.contDiff, b.hasCompactSupport, b.hasCompactSupport,
    hsupp_sub, hsupp_sub, b.nonneg', b.nonneg',
    ⟨c₀, hc0_supp, hc0_supp⟩, ⟨c₀, subset_tsupport _ hc0_supp, subset_tsupport _ hc0_supp⟩,
    hCLM_zero, ?_, ?_⟩
  · rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hCLM_zero, zero_apply]
  · intro q hq
    refine setIntegral_eq_zero_of_forall_eq_zero fun s _ ↦ ?_
    simpa [mkSpace3_eta] using hvanish q hq s (s 2) (s 2)

end Papers.arxiv_2108_03642
