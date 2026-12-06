module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Akerson, Blaise Bourdin, Kaushik
   Bhattacharya, "Optimal Design of Responsive Structures", arXiv:2107.08895 (v1),
   https://arxiv.org/abs/2107.08895. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.DirectMethod
public import Papers.arxiv_2107_08895.Defs
public import TauCeti.Analysis.Sobolev.W1p.Basic

import PaperLib.Analysis.Variational.WeakStarCompactness
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Translation
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Regularization Filters, Weak-to-Uniform Continuity, and Admissible Design Sets

Density-filter kernels `F ∈ W^{1,2}(ℝ^d)`, convolution `(F * φ)(x)` on `Ω`, weak-in-`L²(Ω)` to
uniform convergence of `(F * φ_k)` and `(F * φ_k)^p`, continuous and discrete renormalized filters
(Section 5), and closed/convex/weakly sequentially closed admissible design sets (`D`, `D_f`,
`R_f`, and Section 6 void constraints).

## Main declarations

* `Papers.«arxiv-2107.08895».FilterKernel`, `Papers.«arxiv-2107.08895».DensityField`,
  `Papers.«arxiv-2107.08895».filterKernelLp`, `Papers.«arxiv-2107.08895».filterConv`.
* `Papers.«arxiv-2107.08895».tendstoUniformlyOn_filterConv_of_tendsto_toWeakSpace`,
  `Papers.«arxiv-2107.08895».tendstoUniformlyOn_filterConv_rpow_of_tendsto_toWeakSpace`.
* `Papers.«arxiv-2107.08895».renormFilterConv`,
  `Papers.«arxiv-2107.08895».discreteRenormFilter`.
* `Papers.«arxiv-2107.08895».unregDesignSet`,
  `Papers.«arxiv-2107.08895».admissibleDesignSet`,
  `Papers.«arxiv-2107.08895».admissibleDensitySet`,
  `Papers.«arxiv-2107.08895».admissibleVoidPairSet`,
  `Papers.«arxiv-2107.08895».admissibleVoidRelaxedSet`,
  `Papers.«arxiv-2107.08895».admissibleVoidFilteredSet`,
  `Papers.«arxiv-2107.08895».admissibleVoidLinearSet`.

## Source correspondence

* `responsive.tex`, Sections 3.2--3.4 (`eq:conv`, `thm:ext`),
  Section 5 (renormalized discrete filter), and Section 6 (`eq:RfDf`, `thm:ext_void`).
* Section 6 (`eq:RfDf`, `responsive.tex:718-723`): the joint constraint `∫ ρ φ ≤ V̄_r` fails weak
  sequential closedness in `L²(Ω)²`; `admissibleVoidRelaxedSet`, `admissibleVoidFilteredSet`,
  and `admissibleVoidLinearSet` provide weakly sequentially closed formulations.
-/

public section

noncomputable section

namespace Papers.arxiv_2107_08895

open Bornology Filter MeasureTheory Metric Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal

/-! ### 1. Filter Kernels and Shifted `L²` Representation -/

/-- Convolution filter kernel `F ∈ W^{1,2}(ℝ^d)` supported a.e. inside the open ball `B(0, R_f)`,
nonnegative a.e. on `B(0, R_f)`, and integrating to `1` (`responsive.tex:213-219`). -/
structure FilterKernel (d : ℕ) where
  /-- Characteristic filter radius `R_f > 0`. -/
  radius : ℝ
  /-- Positivity `0 < R_f`. -/
  radius_pos : 0 < radius
  /-- Sobolev regularity `F ∈ W^{1,2}(ℝ^d)`. -/
  kernel : TauCeti.W1p volume (⊤ : Opens (EuclideanSpace ℝ (Fin d))) 2
  /-- Compact-support containment `Supp(F) ⊂ B(0, R_f)` in the a.e. sense. -/
  support_ae : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
    y ∉ ball (0 : EuclideanSpace ℝ (Fin d)) radius → TauCeti.W1p.value kernel y = 0
  /-- Nonnegativity `F ≥ 0` a.e. in `B(0, R_f)`. -/
  nonneg_ae : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
    y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) radius → 0 ≤ TauCeti.W1p.value kernel y
  /-- Unit mass normalization `∫_{B(0, R_f)} F dx = 1`. -/
  integral_eq_one :
    ∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) radius, TauCeti.W1p.value kernel y = 1

section FilterKernelAPI

variable {d : ℕ} (F : FilterKernel d)

/-- Cast `TauCeti.W1p.value F.kernel` to `Lp ℝ 2 volume` on all of `ℝ^d`. -/
def FilterKernel.kernelLp : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
  Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top
    (by rw [Opens.coe_top, Measure.restrict_univ, one_smul])
    (TauCeti.W1p.value F.kernel)

/-- Almost everywhere agreement between `F.kernelLp` and `TauCeti.W1p.value F.kernel`. -/
theorem FilterKernel.kernelLp_ae_eq :
    F.kernelLp =ᵐ[volume] TauCeti.W1p.value F.kernel :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top
    (by rw [Opens.coe_top, Measure.restrict_univ, one_smul]) (TauCeti.W1p.value F.kernel)

/-- Global a.e. nonnegativity of `TauCeti.W1p.value F.kernel` on `ℝ^d`. -/
theorem FilterKernel.nonneg_ae_univ :
    ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), 0 ≤ TauCeti.W1p.value F.kernel y := by
  filter_upwards [F.support_ae, F.nonneg_ae] with y hsupp hnonneg
  by_cases hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin d)) F.radius
  · exact hnonneg hy
  · rw [hsupp hy]

/-- Global a.e. nonnegativity of `F.kernelLp` on `ℝ^d`. -/
theorem FilterKernel.kernelLp_nonneg_ae :
    ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))), 0 ≤ F.kernelLp y := by
  filter_upwards [F.kernelLp_ae_eq, F.nonneg_ae_univ] with y hy hpos
  rwa [hy]

/-- Integrability of `TauCeti.W1p.value F.kernel` on `ℝ^d` via its bounded support ball. -/
theorem FilterKernel.integrable_value :
    Integrable (TauCeti.W1p.value F.kernel) (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  have hint_ball : IntegrableOn (TauCeti.W1p.value F.kernel)
      (ball (0 : EuclideanSpace ℝ (Fin d)) F.radius) volume := by
    have hmem : MemLp (TauCeti.W1p.value F.kernel) 2
        (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        Lp.memLp (TauCeti.W1p.value F.kernel)
    have : IsFiniteMeasure (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) F.radius)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
    exact (hmem.restrict _).integrable one_le_two
  rw [← integrableOn_univ]
  have hcompl : (TauCeti.W1p.value F.kernel : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) F.radius)ᶜ] 0 := by
    filter_upwards [ae_restrict_of_ae F.support_ae,
      ae_restrict_mem measurableSet_ball.compl] with y hy hnot
    exact hy hnot
  have hz : IntegrableOn (TauCeti.W1p.value F.kernel)
      (ball (0 : EuclideanSpace ℝ (Fin d)) F.radius)ᶜ volume :=
    MeasureTheory.IntegrableOn.congr_fun_ae (integrableOn_zero (μ := volume)) hcompl.symm
  simpa only [union_compl_self] using hint_ball.union hz

/-- Global integral of `F.kernelLp` equals `1`. -/
theorem FilterKernel.integral_kernelLp_eq_one :
    ∫ y : EuclideanSpace ℝ (Fin d), F.kernelLp y = 1 := by
  have h1 : ∫ y : EuclideanSpace ℝ (Fin d), F.kernelLp y =
      ∫ y : EuclideanSpace ℝ (Fin d), TauCeti.W1p.value F.kernel y :=
    integral_congr_ae F.kernelLp_ae_eq
  rw [h1, ← setIntegral_univ]
  have hsplit : ∫ y in (univ : Set (EuclideanSpace ℝ (Fin d))), TauCeti.W1p.value F.kernel y =
      (∫ y in ball (0 : EuclideanSpace ℝ (Fin d)) F.radius, TauCeti.W1p.value F.kernel y) +
        ∫ y in (ball (0 : EuclideanSpace ℝ (Fin d)) F.radius)ᶜ,
          TauCeti.W1p.value F.kernel y := by
    conv_lhs => rw [← union_compl_self (ball (0 : EuclideanSpace ℝ (Fin d)) F.radius)]
    exact setIntegral_union disjoint_compl_right measurableSet_ball.compl
      F.integrable_value.integrableOn F.integrable_value.integrableOn
  have hzero : ∫ y in (ball (0 : EuclideanSpace ℝ (Fin d)) F.radius)ᶜ,
      TauCeti.W1p.value F.kernel y = 0 := by
    have hcompl : (TauCeti.W1p.value F.kernel : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
        volume.restrict (ball (0 : EuclideanSpace ℝ (Fin d)) F.radius)ᶜ] 0 := by
      filter_upwards [ae_restrict_of_ae F.support_ae,
        ae_restrict_mem measurableSet_ball.compl] with y hy hnot
      exact hy hnot
    rw [integral_congr_ae hcompl]
    simp only [Pi.zero_apply, integral_zero]
  rw [hsplit, hzero, add_zero]
  exact F.integral_eq_one

end FilterKernelAPI

/-! ### 2. Scalar Density Fields, Convolution, and Weak-to-Uniform Continuity -/

/-- Carrier `L²(Ω; ℝ)` for scalar design densities `φ, ρ : Ω → ℝ`. -/
abbrev DensityField {d : ℕ} (D : ElasticDomain d) : Type _ :=
  Lp ℝ 2 (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))))

section DensityAndConvolution

variable {d : ℕ} (D : ElasticDomain d)

/-- Constant `L²(Ω)` scalar field `y ↦ c`. -/
def DensityField.const (c : ℝ) : DensityField D :=
  have _ := D.isFiniteMeasure
  Lp.const 2 (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))) c

theorem DensityField.const_def (c : ℝ) :
    DensityField.const D c =
      have _ := D.isFiniteMeasure
      Lp.const 2 (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))) c := by rfl

/-- Almost everywhere agreement of `DensityField.const D c` with `fun _ ↦ c`. -/
theorem DensityField.coeFn_const (c : ℝ) :
    (DensityField.const D c : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[
      volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))] Function.const _ c :=
  have _ := D.isFiniteMeasure
  Lp.coeFn_const 2 (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))) c

/-- Squared `L²(Ω)` norm of a constant density field `c`. -/
theorem DensityField.norm_sq_const (c : ℝ) :
    ‖DensityField.const D c‖ ^ 2 = c ^ 2 * D.vol := by
  have _ := D.isFiniteMeasure
  have hp0 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have hpt : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  rw [DensityField.const_def, Lp.norm_const' _ _ _ hp0 hpt]
  simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, one_div]
  have hvol : (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))).real Set.univ = D.vol := by
    rw [Measure.real_def, Measure.restrict_apply_univ, D.vol_def]
  rw [hvol, mul_pow, sq_abs, ← Real.rpow_natCast (D.vol ^ 2⁻¹) 2,
    ← Real.rpow_mul D.vol_nonneg]
  norm_num

/-- Shifted filter kernel `y ↦ F(x - y)` realized inside `DensityField D`. -/
def filterKernelLp (F : FilterKernel d) (x : EuclideanSpace ℝ (Fin d)) : DensityField D :=
  Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top
    (by rw [one_smul]; exact Measure.restrict_le_self)
    (Lp.compMeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ -y)
      (LinearIsometryEquiv.neg ℝ :
        EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)).measurePreserving
      (Measure.translateLp volume 2 x F.kernelLp))

/-- Continuity of `x ↦ filterKernelLp D F x` in `L²(Ω)`. -/
theorem continuous_filterKernelLp (F : FilterKernel d) :
    Continuous (filterKernelLp D F) := by
  have htr : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
      Measure.translateLp volume 2 x F.kernelLp :=
    Measure.continuous_translateLp ENNReal.ofNat_ne_top F.kernelLp
  let reflectMp :
      MeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ -y) volume volume :=
    (LinearIsometryEquiv.neg ℝ :
      EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)).measurePreserving
  let reflectL : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    (Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ
      (fun y : EuclideanSpace ℝ (Fin d) ↦ -y) reflectMp).toContinuousLinearMap
  let restL : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℝ] DensityField D :=
    Lp.LpToLpOfMeasureLeSMul ENNReal.one_ne_top
      (by rw [one_smul]; exact Measure.restrict_le_self)
  exact (restL.comp reflectL).continuous.comp htr

/-- Almost everywhere formula `(filterKernelLp D F x) y = F(x - y)` on `Ω`. -/
theorem filterKernelLp_ae_eq (F : FilterKernel d) (x : EuclideanSpace ℝ (Fin d)) :
    filterKernelLp D F x =ᵐ[volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))]
      fun y ↦ TauCeti.W1p.value F.kernel (x - y) := by
  let g1 := Measure.translateLp volume 2 x F.kernelLp
  let hneg : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ -y) volume volume :=
    (LinearIsometryEquiv.neg ℝ :
      EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)).measurePreserving
  let g2 := Lp.compMeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ -y) hneg g1
  have hr : filterKernelLp D F x =ᵐ[volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))]
      g2 :=
    Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top
      (by rw [one_smul]; exact Measure.restrict_le_self) g2
  have hc : g2 =ᵐ[volume] g1 ∘ (fun y ↦ -y) := Lp.coeFn_compMeasurePreserving g1 hneg
  have ht : g1 =ᵐ[volume] F.kernelLp ∘ (· + x) := Measure.coeFn_translateLp x F.kernelLp
  have htn : (g1 ∘ (fun y ↦ -y)) =ᵐ[volume] fun y ↦ F.kernelLp (-y + x) :=
    hneg.quasiMeasurePreserving.ae ht
  have hval : (fun y ↦ F.kernelLp (-y + x)) =ᵐ[volume]
      fun y ↦ TauCeti.W1p.value F.kernel (x - y) := by
    have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin d) ↦ -y + x) volume volume :=
      (measurePreserving_add_right volume x).comp hneg
    filter_upwards [hmp.quasiMeasurePreserving.ae F.kernelLp_ae_eq] with y hy
    simpa only [Function.comp_apply, neg_add_eq_sub] using hy
  have hall : g2 =ᵐ[volume] fun y ↦ TauCeti.W1p.value F.kernel (x - y) :=
    (hc.trans htn).trans hval
  exact hr.trans (ae_restrict_of_ae hall)

/-- Almost everywhere nonnegativity of `filterKernelLp D F x` on `Ω`. -/
theorem filterKernelLp_nonneg_ae (F : FilterKernel d) (x : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
      0 ≤ filterKernelLp D F x y := by
  have hsub : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
      0 ≤ TauCeti.W1p.value F.kernel (x - y) :=
    (volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae F.nonneg_ae_univ
  filter_upwards [filterKernelLp_ae_eq D F x, ae_restrict_of_ae hsub] with y hy hnn
  rwa [hy]

/-- Integral of `filterKernelLp D F x` over `Ω` is at most `1`. -/
theorem integral_filterKernelLp_le_one (F : FilterKernel d) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y in (D.dom : Set (EuclideanSpace ℝ (Fin d))), filterKernelLp D F x y ≤ 1 := by
  have hmp := volume.measurePreserving_sub_left x
  have hint_sub : Integrable (fun y ↦ TauCeti.W1p.value F.kernel (x - y))
      (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    hmp.integrable_comp_emb (Homeomorph.subLeft x).measurableEmbedding |>.mpr F.integrable_value
  have hnn_sub : 0 ≤ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin d)))]
      fun y ↦ TauCeti.W1p.value F.kernel (x - y) :=
    hmp.quasiMeasurePreserving.ae F.nonneg_ae_univ
  calc ∫ y in (D.dom : Set (EuclideanSpace ℝ (Fin d))), filterKernelLp D F x y
      = ∫ y in (D.dom : Set _), TauCeti.W1p.value F.kernel (x - y) :=
          integral_congr_ae (filterKernelLp_ae_eq D F x)
    _ ≤ ∫ y : EuclideanSpace ℝ (Fin d), TauCeti.W1p.value F.kernel (x - y) :=
          setIntegral_le_integral hint_sub hnn_sub
    _ = ∫ y : EuclideanSpace ℝ (Fin d), TauCeti.W1p.value F.kernel y :=
          integral_sub_left_eq_self _ _ x
    _ = ∫ y : EuclideanSpace ℝ (Fin d), F.kernelLp y :=
          integral_congr_ae F.kernelLp_ae_eq.symm
    _ = 1 := F.integral_kernelLp_eq_one

/-- Filtered density convolution `(F * φ)(x) = ∫_Ω F(x - y) φ(y) dy` (`eq:conv`). -/
def filterConv (F : FilterKernel d) (φ : DensityField D)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪filterKernelLp D F x, φ⟫_ℝ

theorem filterConv_def (F : FilterKernel d) (φ : DensityField D)
    (x : EuclideanSpace ℝ (Fin d)) :
    filterConv D F φ x = ⟪filterKernelLp D F x, φ⟫_ℝ := by rfl

/-- Integral representation `(F * φ)(x) = ∫_Ω F(x - y) φ(y) dy`. -/
theorem filterConv_eq_integral (F : FilterKernel d) (φ : DensityField D)
    (x : EuclideanSpace ℝ (Fin d)) :
    filterConv D F φ x =
      ∫ y in (D.dom : Set (EuclideanSpace ℝ (Fin d))),
        TauCeti.W1p.value F.kernel (x - y) * φ y := by
  rw [filterConv_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [filterKernelLp_ae_eq D F x] with y hy
  rw [RCLike.inner_apply', conj_trivial, hy, mul_comm]

/-- Linearity of `filterConv` in the design field `φ`. -/
@[simp]
theorem filterConv_add (F : FilterKernel d) (φ₁ φ₂ : DensityField D)
    (x : EuclideanSpace ℝ (Fin d)) :
    filterConv D F (φ₁ + φ₂) x = filterConv D F φ₁ x + filterConv D F φ₂ x := by
  simp only [filterConv_def D F, inner_add_right]

@[simp]
theorem filterConv_smul (F : FilterKernel d) (r : ℝ) (φ : DensityField D)
    (x : EuclideanSpace ℝ (Fin d)) :
    filterConv D F (r • φ) x = r * filterConv D F φ x := by
  simp only [filterConv_def D F, real_inner_smul_right]

/-- Spatial continuity of `x ↦ (F * φ)(x)` on `ℝ^d`. -/
theorem continuous_filterConv (F : FilterKernel d) (φ : DensityField D) :
    Continuous (filterConv D F φ) :=
  (continuous_filterKernelLp D F).inner continuous_const

/-- Spatial increment bound `|(F * φ)(x) - (F * φ)(y)| ≤ ‖k(x) - k(y)‖ · ‖φ‖`. -/
theorem abs_filterConv_sub_le (F : FilterKernel d) (φ : DensityField D)
    (x y : EuclideanSpace ℝ (Fin d)) :
    |filterConv D F φ x - filterConv D F φ y| ≤
      ‖filterKernelLp D F x - filterKernelLp D F y‖ * ‖φ‖ := by
  rw [filterConv_def D F, filterConv_def D F, ← inner_sub_left]
  exact abs_real_inner_le_norm _ _

/-- Nonnegativity preservation `0 ≤ φ a.e. ⇒ 0 ≤ (F * φ)(x)`. -/
theorem filterConv_nonneg (F : FilterKernel d) {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), 0 ≤ φ y)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ filterConv D F φ x := by
  rw [filterConv_def, MeasureTheory.L2.inner_def]
  refine integral_nonneg_of_ae ?_
  filter_upwards [filterKernelLp_nonneg_ae D F x, hφ] with y hk hpy
  rw [RCLike.inner_apply', conj_trivial]
  exact mul_nonneg hk hpy

/-- Monotonicity of `filterConv` under a.e. ordering of densities. -/
theorem filterConv_mono (F : FilterKernel d) {φ₁ φ₂ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ₁ y ≤ φ₂ y)
    (x : EuclideanSpace ℝ (Fin d)) :
    filterConv D F φ₁ x ≤ filterConv D F φ₂ x := by
  have hdiff : 0 ≤ filterConv D F (φ₂ - φ₁) x := by
    refine filterConv_nonneg D F ?_ x
    filter_upwards [Lp.coeFn_sub φ₂ φ₁, hφ] with y hsub hle
    rw [hsub, Pi.sub_apply]
    linarith
  have hlin : filterConv D F (φ₂ - φ₁) x = filterConv D F φ₂ x - filterConv D F φ₁ x := by
    simp only [filterConv_def, inner_sub_right]
  linarith

/-- Upper bound `φ ≤ 1 a.e. ⇒ (F * φ)(x) ≤ 1`. -/
theorem filterConv_le_one (F : FilterKernel d) {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) : filterConv D F φ x ≤ 1 := by
  have hmono : filterConv D F φ x ≤ filterConv D F (DensityField.const D 1) x := by
    refine filterConv_mono D F ?_ x
    filter_upwards [hφ, DensityField.coeFn_const D 1] with y hy h1
    rwa [h1]
  have hconst : filterConv D F (DensityField.const D 1) x =
      ∫ y in (D.dom : Set (EuclideanSpace ℝ (Fin d))), filterKernelLp D F x y := by
    rw [filterConv_def, MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [DensityField.coeFn_const D 1] with y h1
    rw [RCLike.inner_apply', conj_trivial, h1, Function.const_apply, mul_one]
  exact hmono.trans (hconst.le.trans (integral_filterKernelLp_le_one D F x))

/-- Range preservation `φ ∈ [0, 1] a.e. ⇒ (F * φ)(x) ∈ [0, 1]`. -/
theorem filterConv_mem_Icc (F : FilterKernel d) {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (x : EuclideanSpace ℝ (Fin d)) : filterConv D F φ x ∈ Icc 0 1 :=
  ⟨filterConv_nonneg D F (hφ.mono fun _ h ↦ h.1) x,
   filterConv_le_one D F (hφ.mono fun _ h ↦ h.2) x⟩

/-- Quantitative lower bound `(F * φ)(x) ≥ a · (F * 1)(x)` when `φ ≥ a ≥ 0` a.e. -/
theorem filterConv_ge_mul_one (F : FilterKernel d) {φ : DensityField D} {a : ℝ} (ha : 0 ≤ a)
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), a ≤ φ y)
    (x : EuclideanSpace ℝ (Fin d)) :
    a * filterConv D F (DensityField.const D 1) x ≤ filterConv D F φ x := by
  let _ := ha
  have hmono : filterConv D F (a • DensityField.const D 1) x ≤ filterConv D F φ x := by
    refine filterConv_mono D F ?_ x
    filter_upwards [Lp.coeFn_smul a (DensityField.const D 1), DensityField.coeFn_const D 1, hφ]
      with y hsmul h1 hy
    rw [hsmul, Pi.smul_apply, h1, Function.const_apply, smul_eq_mul, mul_one]
    exact hy
  simpa only [filterConv_smul] using hmono

/-- SIMP power `(F * φ)(x) ^ p` stays in `[0, 1]` whenever `0 ≤ p` and `φ ∈ [0, 1]` a.e. -/
theorem filterConv_rpow_mem_Icc (F : FilterKernel d) {φ : DensityField D} {p : ℝ} (hp : 0 ≤ p)
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (x : EuclideanSpace ℝ (Fin d)) : (filterConv D F φ x) ^ p ∈ Icc 0 1 := by
  have h := filterConv_mem_Icc D F hφ x
  exact ⟨Real.rpow_nonneg h.1 p, Real.rpow_le_one h.1 h.2 hp⟩

/-- Complementary SIMP weight `1 - (F * φ)(x) ^ p ∈ [0, 1]`. -/
theorem one_sub_filterConv_rpow_mem_Icc (F : FilterKernel d) {φ : DensityField D} {p : ℝ}
    (hp : 0 ≤ p)
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    (x : EuclideanSpace ℝ (Fin d)) : 1 - (filterConv D F φ x) ^ p ∈ Icc 0 1 := by
  have h := filterConv_rpow_mem_Icc D F hp hφ x
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Weak convergence `φ_k ⇀ φBar` in `L²(Ω)` implies uniform convergence `F * φ_k → F * φBar` on
`closure Ω` (supplying the equicontinuity step in `thm:ext`, `responsive.tex:437-444`). -/
theorem tendstoUniformlyOn_filterConv_of_tendsto_toWeakSpace (F : FilterKernel d)
    {φ : ℕ → DensityField D} {φBar : DensityField D}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (DensityField D) (φ k)) atTop
      (𝓝 (toWeakSpace ℝ (DensityField D) φBar))) :
    TendstoUniformlyOn (fun k ↦ filterConv D F (φ k)) (filterConv D F φBar) atTop
      (closure (D.dom : Set (EuclideanSpace ℝ (Fin d)))) := by
  obtain ⟨M₀, hM₀⟩ :=
    isBounded_iff_forall_norm_le.mp (Filter.Tendsto.isBounded_range_of_toWeakSpace hweak)
  let M : ℝ := max M₀ ‖φBar‖
  have hM_phi : ∀ k, ‖φ k‖ ≤ M := fun k ↦ (hM₀ (φ k) (mem_range_self k)).trans (le_max_left _ _)
  have hM_bar : ‖φBar‖ ≤ M := le_max_right _ _
  have hM_pos : 0 < M + 1 := by linarith [norm_nonneg φBar]
  let K : Set (EuclideanSpace ℝ (Fin d)) := closure (D.dom : Set (EuclideanSpace ℝ (Fin d)))
  have hK : IsCompact K := isCompact_of_isClosed_isBounded isClosed_closure
    ((isBoundedLipschitzDomain_iff.mp D.hLip).1.closure)
  have huc : UniformContinuousOn (filterKernelLp D F) K :=
    hK.uniformContinuousOn_of_continuous (continuous_filterKernelLp D F).continuousOn
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (3 * (M + 1))) (by positivity)
  have hcov : K ⊆ ⋃ c ∈ K, ball c δ := fun x hx ↦ mem_biUnion hx (mem_ball_self hδ)
  obtain ⟨t, htK, ht_fin, htcov⟩ :=
    hK.elim_finite_subcover_image (fun _ _ ↦ isOpen_ball) hcov
  have heval : ∀ c : EuclideanSpace ℝ (Fin d), ∀ᶠ k in atTop,
      |filterConv D F (φ k) c - filterConv D F φBar c| < ε / 3 := fun c ↦ by
    have htend : Tendsto (fun k ↦ (innerSL ℝ (filterKernelLp D F c)) (φ k)) atTop
        (𝓝 ((innerSL ℝ (filterKernelLp D F c)) φBar)) :=
      TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak
        (innerSL ℝ (filterKernelLp D F c))
    simpa only [innerSL_apply_apply, ← filterConv_def, Real.dist_eq] using
      eventually_atTop.mpr ((Metric.tendsto_atTop.mp htend) (ε / 3) (by positivity))
  filter_upwards [(Filter.eventually_all_finset ht_fin.toFinset).mpr fun c _ ↦ heval c] with
    k hk x hx
  rcases mem_iUnion₂.mp (htcov hx) with ⟨c, hct, hxc⟩
  have hcK : c ∈ K := htK hct
  have hkc : ‖filterKernelLp D F x - filterKernelLp D F c‖ < ε / (3 * (M + 1)) := by
    rw [← dist_eq_norm]
    exact hdist x hx c hcK (mem_ball.mp hxc)
  have h1 : |filterConv D F φBar x - filterConv D F φBar c| < ε / 3 := by
    calc |filterConv D F φBar x - filterConv D F φBar c|
        ≤ ‖filterKernelLp D F x - filterKernelLp D F c‖ * ‖φBar‖ :=
            abs_filterConv_sub_le D F φBar x c
      _ ≤ ‖filterKernelLp D F x - filterKernelLp D F c‖ * (M + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ < (ε / (3 * (M + 1))) * (M + 1) := mul_lt_mul_of_pos_right hkc hM_pos
      _ = ε / 3 := by field_simp [hM_pos.ne']
  have h2 : |filterConv D F (φ k) c - filterConv D F φBar c| < ε / 3 :=
    hk c (ht_fin.mem_toFinset.mpr hct)
  have h3 : |filterConv D F (φ k) c - filterConv D F (φ k) x| < ε / 3 := by
    rw [abs_sub_comm]
    calc |filterConv D F (φ k) x - filterConv D F (φ k) c|
        ≤ ‖filterKernelLp D F x - filterKernelLp D F c‖ * ‖φ k‖ :=
            abs_filterConv_sub_le D F (φ k) x c
      _ ≤ ‖filterKernelLp D F x - filterKernelLp D F c‖ * (M + 1) :=
            mul_le_mul_of_nonneg_left (by linarith [hM_phi k]) (norm_nonneg _)
      _ < (ε / (3 * (M + 1))) * (M + 1) := mul_lt_mul_of_pos_right hkc hM_pos
      _ = ε / 3 := by field_simp [hM_pos.ne']
  rw [Real.dist_eq]
  calc |filterConv D F φBar x - filterConv D F (φ k) x|
      ≤ |filterConv D F φBar x - filterConv D F φBar c| +
          (|filterConv D F φBar c - filterConv D F (φ k) c| +
            |filterConv D F (φ k) c - filterConv D F (φ k) x|) := by
          have htri := abs_add_le (filterConv D F φBar x - filterConv D F φBar c)
            ((filterConv D F φBar c - filterConv D F (φ k) c) +
              (filterConv D F (φ k) c - filterConv D F (φ k) x))
          have htri2 := abs_add_le (filterConv D F φBar c - filterConv D F (φ k) c)
            (filterConv D F (φ k) c - filterConv D F (φ k) x)
          have hid : filterConv D F φBar x - filterConv D F (φ k) x =
              (filterConv D F φBar x - filterConv D F φBar c) +
                ((filterConv D F φBar c - filterConv D F (φ k) c) +
                  (filterConv D F (φ k) c - filterConv D F (φ k) x)) := by ring
          rw [hid]
          linarith
    _ < ε / 3 + (ε / 3 + ε / 3) := by rw [abs_sub_comm (filterConv D F φBar c)]; linarith
    _ = ε := by ring

/-- Weak convergence `φ_k ⇀ φBar` in `L²(Ω)` implies uniform convergence `F * φ_k → F * φBar` on
`Ω`. -/
theorem tendstoUniformlyOn_filterConv_dom_of_tendsto_toWeakSpace (F : FilterKernel d)
    {φ : ℕ → DensityField D} {φBar : DensityField D}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (DensityField D) (φ k)) atTop
      (𝓝 (toWeakSpace ℝ (DensityField D) φBar))) :
    TendstoUniformlyOn (fun k ↦ filterConv D F (φ k)) (filterConv D F φBar) atTop
      (D.dom : Set (EuclideanSpace ℝ (Fin d))) :=
  (tendstoUniformlyOn_filterConv_of_tendsto_toWeakSpace D F hweak).mono subset_closure

/-- Weak convergence `φ_k ⇀ φBar` of `[0, 1]`-valued densities implies uniform convergence
`(F * φ_k)^p → (F * φBar)^p` on `Ω` for any `p ≥ 0` (`responsive.tex:445-447`). -/
theorem tendstoUniformlyOn_filterConv_rpow_of_tendsto_toWeakSpace (F : FilterKernel d)
    {p : ℝ} (hp : 0 ≤ p) {φ : ℕ → DensityField D} {φBar : DensityField D}
    (hφk : ∀ k, ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
      φ k y ∈ Icc 0 1)
    (hφBar : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φBar y ∈ Icc 0 1)
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (DensityField D) (φ k)) atTop
      (𝓝 (toWeakSpace ℝ (DensityField D) φBar))) :
    TendstoUniformlyOn (fun k x ↦ (filterConv D F (φ k) x) ^ p)
      (fun x ↦ (filterConv D F φBar x) ^ p) atTop (D.dom : Set (EuclideanSpace ℝ (Fin d))) := by
  have hcont : Continuous fun r : ℝ ↦ r ^ p :=
    continuous_id.rpow_const fun _ ↦ Or.inr hp
  have huc : UniformContinuousOn (fun r : ℝ ↦ r ^ p) (Icc 0 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont.continuousOn
  have hunif := tendstoUniformlyOn_filterConv_dom_of_tendsto_toWeakSpace D F hweak
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  obtain ⟨δ, hδ, hdist⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  filter_upwards [hunif δ hδ] with k hk x hx
  have hmemk := filterConv_mem_Icc D F (hφk k) x
  have hmem0 := filterConv_mem_Icc D F hφBar x
  exact hdist (filterConv D F φBar x) hmem0 (filterConv D F (φ k) x) hmemk (hk x hx)

/-! ### 3. Continuous and Discrete Renormalized Filters (Section 5) -/

/-- Continuous boundary-renormalized filter `(F *_R φ)(x) = (F * φ)(x) / (F * 1)(x)`
(`responsive.tex:225`, following Bourdin 2001). -/
def renormFilterConv (F : FilterKernel d) (φ : DensityField D)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  filterConv D F φ x / filterConv D F (DensityField.const D 1) x

theorem renormFilterConv_def (F : FilterKernel d) (φ : DensityField D)
    (x : EuclideanSpace ℝ (Fin d)) :
    renormFilterConv D F φ x =
      filterConv D F φ x / filterConv D F (DensityField.const D 1) x := by rfl

/-- The renormalized filter reproduces constant unit density `1` at every point with
`(F * 1)(x) > 0`. -/
theorem renormFilterConv_one (F : FilterKernel d) {x : EuclideanSpace ℝ (Fin d)}
    (hx : 0 < filterConv D F (DensityField.const D 1) x) :
    renormFilterConv D F (DensityField.const D 1) x = 1 := by
  rw [renormFilterConv_def D F, div_self hx.ne']

/-- The renormalized filter maps `[0, 1]`-valued densities into `[0, 1]` wherever
`(F * 1)(x) > 0`. -/
theorem renormFilterConv_mem_Icc (F : FilterKernel d) {φ : DensityField D}
    (hφ : ∀ᵐ y ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ y ∈ Icc 0 1)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : 0 < filterConv D F (DensityField.const D 1) x) :
    renormFilterConv D F φ x ∈ Icc 0 1 := by
  rw [renormFilterConv_def]
  have hnn : 0 ≤ filterConv D F φ x := filterConv_nonneg D F (hφ.mono fun _ h ↦ h.1) x
  have hle : filterConv D F φ x ≤ filterConv D F (DensityField.const D 1) x := by
    refine filterConv_mono D F ?_ x
    filter_upwards [hφ, DensityField.coeFn_const D 1] with y hy h1
    rw [h1]; exact hy.2
  exact ⟨div_nonneg hnn hx.le, (div_le_one hx).mpr hle⟩

/-- Element-wise discrete renormalized filter from Section 5 (`responsive.tex:612`):
`(F * φ)_k = (∑ i ∈ V k, φ i ∫_{E_i} F(x - c_k) dx) / (∑ i ∈ V k, ∫_{E_i} F(x - c_k) dx)`. -/
def discreteRenormFilter {m : ℕ} (F : FilterKernel d)
    (elem : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (nbrs : Fin m → Finset (Fin m)) (centers : Fin m → EuclideanSpace ℝ (Fin d))
    (φ : Fin m → ℝ) (k : Fin m) : ℝ :=
  (∑ i ∈ nbrs k, φ i * ∫ y in elem i, TauCeti.W1p.value F.kernel (y - centers k)) /
    (∑ i ∈ nbrs k, ∫ y in elem i, TauCeti.W1p.value F.kernel (y - centers k))

theorem discreteRenormFilter_def {m : ℕ} (F : FilterKernel d)
    (elem : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (nbrs : Fin m → Finset (Fin m)) (centers : Fin m → EuclideanSpace ℝ (Fin d))
    (φ : Fin m → ℝ) (k : Fin m) :
    discreteRenormFilter F elem nbrs centers φ k =
      (∑ i ∈ nbrs k, φ i * ∫ y in elem i, TauCeti.W1p.value F.kernel (y - centers k)) /
        (∑ i ∈ nbrs k, ∫ y in elem i, TauCeti.W1p.value F.kernel (y - centers k)) := by rfl

/-- Discrete renormalized filter preserves unit constant element density `φ = 1` when the local
weight sum is positive. -/
theorem discreteRenormFilter_one {m : ℕ} (F : FilterKernel d)
    (elem : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (nbrs : Fin m → Finset (Fin m)) (centers : Fin m → EuclideanSpace ℝ (Fin d))
    (k : Fin m)
    (hden : 0 < ∑ i ∈ nbrs k, ∫ y in elem i, TauCeti.W1p.value F.kernel (y - centers k)) :
    discreteRenormFilter F elem nbrs centers (fun _ ↦ 1) k = 1 := by
  rw [discreteRenormFilter_def F]
  simp only [one_mul, div_self hden.ne']

/-- Discrete renormalized filter maps element densities in `[0, 1]` to `[0, 1]`. -/
theorem discreteRenormFilter_mem_Icc {m : ℕ} (F : FilterKernel d)
    (elem : Fin m → Set (EuclideanSpace ℝ (Fin d)))
    (nbrs : Fin m → Finset (Fin m)) (centers : Fin m → EuclideanSpace ℝ (Fin d))
    (φ : Fin m → ℝ) (k : Fin m)
    (hφ : ∀ i ∈ nbrs k, φ i ∈ Icc 0 1)
    (hden : 0 < ∑ i ∈ nbrs k, ∫ y in elem i, TauCeti.W1p.value F.kernel (y - centers k)) :
    discreteRenormFilter F elem nbrs centers φ k ∈ Icc 0 1 := by
  have hw_nn : ∀ i : Fin m, 0 ≤ ∫ y in elem i, TauCeti.W1p.value F.kernel (y - centers k) := by
    intro i
    refine integral_nonneg_of_ae ?_
    have htr : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        0 ≤ TauCeti.W1p.value F.kernel (y - centers k) :=
      (measurePreserving_sub_right volume (centers k)).quasiMeasurePreserving.ae F.nonneg_ae_univ
    exact ae_restrict_of_ae htr
  rw [discreteRenormFilter_def]
  have hnum_nn : 0 ≤ ∑ i ∈ nbrs k,
      φ i * ∫ y in elem i, TauCeti.W1p.value F.kernel (y - centers k) :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hφ i hi).1 (hw_nn i)
  have hnum_le : ∑ i ∈ nbrs k, φ i * ∫ y in elem i, TauCeti.W1p.value F.kernel (y - centers k) ≤
      ∑ i ∈ nbrs k, ∫ y in elem i, TauCeti.W1p.value F.kernel (y - centers k) :=
    Finset.sum_le_sum fun i hi ↦
      mul_le_of_le_one_left (hw_nn i) (hφ i hi).2
  exact ⟨div_nonneg hnum_nn hden.le, (div_le_one hden).mpr hnum_le⟩

/-! ### 4. Admissible Design Sets: Closedness, Convexity, and Weak Sequential Closedness -/

private lemma isClosed_setOf_ae_mem_Icc (a b : ℝ) :
    IsClosed {φ : DensityField D |
      ∀ᵐ x ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ x ∈ Icc a b} := by
  refine isSeqClosed_iff_isClosed.mp fun u φ hu hlim ↦ ?_
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  filter_upwards [ae_all_iff.mpr fun n ↦ hu (ns n), hns] with x hx hnx
  exact isClosed_Icc.mem_of_tendsto hnx (Eventually.of_forall hx)

private lemma convex_setOf_ae_mem_Icc (a b : ℝ) :
    Convex ℝ {φ : DensityField D |
      ∀ᵐ x ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ x ∈ Icc a b} := by
  intro φ hφ ψ hψ t₁ t₂ ht₁ ht₂ hsum
  change ∀ᵐ x ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
    (t₁ • φ + t₂ • ψ) x ∈ Icc a b
  filter_upwards [Lp.coeFn_add (t₁ • φ) (t₂ • ψ), Lp.coeFn_smul t₁ φ, Lp.coeFn_smul t₂ ψ,
    hφ, hψ] with x hadd hsm1 hsm2 hxφ hxψ
  rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  constructor
  · calc a = t₁ * a + t₂ * a := by linear_combination -a * hsum
      _ ≤ t₁ * φ x + t₂ * ψ x :=
          add_le_add (mul_le_mul_of_nonneg_left hxφ.1 ht₁) (mul_le_mul_of_nonneg_left hxψ.1 ht₂)
  · calc t₁ * φ x + t₂ * ψ x ≤ t₁ * b + t₂ * b :=
          add_le_add (mul_le_mul_of_nonneg_left hxφ.2 ht₁) (mul_le_mul_of_nonneg_left hxψ.2 ht₂)
      _ = b := by linear_combination b * hsum

private lemma continuous_integral_densityField :
    Continuous (fun φ : DensityField D ↦
      ∫ x in (D.dom : Set (EuclideanSpace ℝ (Fin d))), φ x) := by
  have heq : (fun φ : DensityField D ↦ ∫ x in (D.dom : Set _), φ x) =
      fun φ : DensityField D ↦ ⟪DensityField.const D 1, φ⟫_ℝ := by
    ext φ
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [DensityField.coeFn_const D 1] with x h1
    rw [RCLike.inner_apply', conj_trivial, h1, Function.const_apply, one_mul]
  rw [heq]
  exact continuous_const.inner continuous_id

private lemma convex_integral_le (V : ℝ) :
    Convex ℝ {φ : DensityField D |
      ∫ x in (D.dom : Set (EuclideanSpace ℝ (Fin d))), φ x ≤ V} := by
  intro φ hφ ψ hψ a b ha hb hab
  change ∫ x in (D.dom : Set _), (a • φ + b • ψ) x ≤ V
  have hint : ∀ f : DensityField D,
      Integrable f (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))) := fun f ↦
    have _ := D.isFiniteMeasure
    (Lp.memLp f).integrable one_le_two
  have hid : ∫ x in (D.dom : Set _), (a • φ + b • ψ) x =
      a * (∫ x in (D.dom : Set _), φ x) + b * (∫ x in (D.dom : Set _), ψ x) := by
    have hae : (fun x ↦ (a • φ + b • ψ) x) =ᵐ[volume.restrict (D.dom : Set _)]
        fun x ↦ a * φ x + b * ψ x := by
      filter_upwards [Lp.coeFn_add (a • φ) (b • ψ), Lp.coeFn_smul a φ, Lp.coeFn_smul b ψ]
        with x hadd hsm1 hsm2
      rw [hadd, Pi.add_apply, hsm1, hsm2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    rw [integral_congr_ae hae, integral_add ((hint φ).const_mul a) ((hint ψ).const_mul b),
      integral_const_mul, integral_const_mul]
  have hφ' : ∫ x in (D.dom : Set (EuclideanSpace ℝ (Fin d))), φ x ≤ V := hφ
  have hψ' : ∫ x in (D.dom : Set (EuclideanSpace ℝ (Fin d))), ψ x ≤ V := hψ
  rw [hid]
  calc a * (∫ x in (D.dom : Set _), φ x) + b * (∫ x in (D.dom : Set _), ψ x)
      ≤ a * V + b * V :=
        add_le_add (mul_le_mul_of_nonneg_left hφ' ha) (mul_le_mul_of_nonneg_left hψ' hb)
    _ = V := by linear_combination V * hab

/-- Norm bound `‖φ‖ ≤ √D.vol` for `[0, 1]`-valued `L²(Ω)` densities. -/
theorem norm_le_sqrt_vol_of_mem_Icc {φ : DensityField D} {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1)
    (hφ : ∀ᵐ x ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ x ∈ Icc a b) :
    ‖φ‖ ≤ Real.sqrt D.vol := by
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt D.vol_nonneg, ← Lp.integral_norm_sq_eq_norm_sq φ]
  have hint_sq : Integrable (fun x ↦ ‖φ x‖ ^ 2)
      (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.memLp φ).norm.integrable_sq
  have h1 : Integrable (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
      (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))) :=
    have _ := D.isFiniteMeasure
    integrable_const (1 : ℝ)
  have hle : ∫ x in (D.dom : Set (EuclideanSpace ℝ (Fin d))), ‖φ x‖ ^ 2 ≤
      ∫ _ in (D.dom : Set (EuclideanSpace ℝ (Fin d))), (1 : ℝ) := by
    refine integral_mono_ae hint_sq h1 ?_
    filter_upwards [hφ] with x hx
    rw [Real.norm_eq_abs]
    have habs : |φ x| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    nlinarith [sq_nonneg (1 - |φ x|), abs_nonneg (φ x)]
  have hvol : ∫ _ in (D.dom : Set (EuclideanSpace ℝ (Fin d))), (1 : ℝ) = D.vol := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, D.vol_def]
  exact hle.trans_eq hvol

/-- Unregularized binary admissible design set `D` (`responsive.tex:197`). -/
def unregDesignSet (Vr : ℝ) : Set (DensityField D × DensityField D) :=
  {p | (∀ᵐ x ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
      (p.1 x = 0 ∨ p.1 x = 1) ∧ (p.2 x = 0 ∨ p.2 x = 1) ∧ p.1 x + p.2 x = 1) ∧
    ∫ x in (D.dom : Set (EuclideanSpace ℝ (Fin d))), p.2 x ≤ Vr}

@[simp]
theorem mem_unregDesignSet_iff {Vr : ℝ} {p : DensityField D × DensityField D} :
    p ∈ unregDesignSet D Vr ↔
      (∀ᵐ x ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
        (p.1 x = 0 ∨ p.1 x = 1) ∧ (p.2 x = 0 ∨ p.2 x = 1) ∧ p.1 x + p.2 x = 1) ∧
      ∫ x in (D.dom : Set (EuclideanSpace ℝ (Fin d))), p.2 x ≤ Vr := by
  rw [unregDesignSet]; rfl

/-- Regularized admissible design set `D_f` (`responsive.tex:252`). -/
def admissibleDesignSet (Vr : ℝ) : Set (DensityField D) :=
  {φ | (∀ᵐ x ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ x ∈ Icc 0 1) ∧
    ∫ x in (D.dom : Set (EuclideanSpace ℝ (Fin d))), φ x ≤ Vr}

@[simp]
theorem mem_admissibleDesignSet_iff {Vr : ℝ} {φ : DensityField D} :
    φ ∈ admissibleDesignSet D Vr ↔
      (∀ᵐ x ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), φ x ∈ Icc 0 1) ∧
      ∫ x in (D.dom : Set (EuclideanSpace ℝ (Fin d))), φ x ≤ Vr := by
  rw [admissibleDesignSet]; rfl

/-- Norm-closedness of `admissibleDesignSet D Vr`. -/
theorem isClosed_admissibleDesignSet (Vr : ℝ) : IsClosed (admissibleDesignSet D Vr) :=
  (isClosed_setOf_ae_mem_Icc D 0 1).inter
    (isClosed_Iic.preimage (continuous_integral_densityField D))

/-- Convexity of `admissibleDesignSet D Vr`. -/
theorem convex_admissibleDesignSet (Vr : ℝ) : Convex ℝ (admissibleDesignSet D Vr) :=
  (convex_setOf_ae_mem_Icc D 0 1).inter (convex_integral_le D Vr)

/-- Weak sequential closedness of `admissibleDesignSet D Vr` via Mazur's theorem. -/
theorem isWeakSeqClosed_admissibleDesignSet (Vr : ℝ) :
    TauCeti.IsWeakSeqClosed (admissibleDesignSet D Vr) :=
  (isClosed_admissibleDesignSet D Vr).isWeakSeqClosed_of_convex (convex_admissibleDesignSet D Vr)

/-- Uniform `L²` norm bound on `admissibleDesignSet D Vr`. -/
theorem norm_le_of_mem_admissibleDesignSet {Vr : ℝ} {φ : DensityField D}
    (hφ : φ ∈ admissibleDesignSet D Vr) : ‖φ‖ ≤ Real.sqrt D.vol :=
  norm_le_sqrt_vol_of_mem_Icc D (by norm_num) le_rfl hφ.1

/-- Nonemptiness of `admissibleDesignSet D Vr` whenever `0 ≤ Vr`. -/
theorem nonempty_admissibleDesignSet {Vr : ℝ} (hVr : 0 ≤ Vr) :
    (admissibleDesignSet D Vr).Nonempty := by
  refine ⟨0, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_zero ℝ 2
        (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d))))] with x hx
    rw [hx, Pi.zero_apply]
    exact ⟨le_rfl, zero_le_one⟩
  · have hz : ∫ x in (D.dom : Set (EuclideanSpace ℝ (Fin d))), (0 : DensityField D) x = 0 := by
      rw [integral_congr_ae (Lp.coeFn_zero ℝ 2
        (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))))]
      simp only [Pi.zero_apply, integral_zero]
    rwa [hz]

/-- Void/total-material admissible density set `R_f` (`responsive.tex:721`). -/
def admissibleDensitySet (ρMin V₀ : ℝ) : Set (DensityField D) :=
  {ρ | (∀ᵐ x ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), ρ x ∈ Icc ρMin 1) ∧
    ∫ x in (D.dom : Set (EuclideanSpace ℝ (Fin d))), ρ x ≤ V₀}

@[simp]
theorem mem_admissibleDensitySet_iff {ρMin V₀ : ℝ} {ρ : DensityField D} :
    ρ ∈ admissibleDensitySet D ρMin V₀ ↔
      (∀ᵐ x ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), ρ x ∈ Icc ρMin 1) ∧
      ∫ x in (D.dom : Set (EuclideanSpace ℝ (Fin d))), ρ x ≤ V₀ := by
  rw [admissibleDensitySet]; rfl

/-- Norm-closedness of `admissibleDensitySet D ρMin V₀`. -/
theorem isClosed_admissibleDensitySet (ρMin V₀ : ℝ) :
    IsClosed (admissibleDensitySet D ρMin V₀) :=
  (isClosed_setOf_ae_mem_Icc D ρMin 1).inter
    (isClosed_Iic.preimage (continuous_integral_densityField D))

/-- Convexity of `admissibleDensitySet D ρMin V₀`. -/
theorem convex_admissibleDensitySet (ρMin V₀ : ℝ) :
    Convex ℝ (admissibleDensitySet D ρMin V₀) :=
  (convex_setOf_ae_mem_Icc D ρMin 1).inter (convex_integral_le D V₀)

/-- Weak sequential closedness of `admissibleDensitySet D ρMin V₀`. -/
theorem isWeakSeqClosed_admissibleDensitySet (ρMin V₀ : ℝ) :
    TauCeti.IsWeakSeqClosed (admissibleDensitySet D ρMin V₀) :=
  (isClosed_admissibleDensitySet D ρMin V₀).isWeakSeqClosed_of_convex
    (convex_admissibleDensitySet D ρMin V₀)

/-- Uniform `L²` norm bound on `admissibleDensitySet D ρMin V₀` when `0 ≤ ρMin`. -/
theorem norm_le_of_mem_admissibleDensitySet {ρMin V₀ : ℝ} (hρ : 0 ≤ ρMin) {ρ : DensityField D}
    (hmem : ρ ∈ admissibleDensitySet D ρMin V₀) : ‖ρ‖ ≤ Real.sqrt D.vol :=
  norm_le_sqrt_vol_of_mem_Icc D (by linarith) le_rfl hmem.1

/-- Nonemptiness of `admissibleDensitySet D ρMin V₀` when `ρMin ≤ 1` and `ρMin * D.vol ≤ V₀`. -/
theorem nonempty_admissibleDensitySet {ρMin V₀ : ℝ} (h1 : ρMin ≤ 1)
    (hV : ρMin * D.vol ≤ V₀) : (admissibleDensitySet D ρMin V₀).Nonempty := by
  refine ⟨DensityField.const D ρMin, ?_, ?_⟩
  · filter_upwards [DensityField.coeFn_const D ρMin] with x hx
    rw [hx, Function.const_apply]
    exact ⟨le_rfl, h1⟩
  · rw [integral_congr_ae (DensityField.coeFn_const D ρMin)]
    simp only [Function.const_apply, setIntegral_const, smul_eq_mul, Measure.real_def]
    rw [← D.vol_def, mul_comm]
    exact hV

/-! ### 5. Section 6 Joint Void Design Sets and Convex/Filtered Formulations -/

/-- Original bilinear-constraint joint void design set from `eq:RfDf` (`responsive.tex:720-721`). -/
def admissibleVoidPairSet (ρMin Vr V₀ : ℝ) : Set (DensityField D × DensityField D) :=
  {p | p.2 ∈ admissibleDensitySet D ρMin V₀ ∧
    (∀ᵐ x ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), p.1 x ∈ Icc 0 1) ∧
    ∫ x in (D.dom : Set (EuclideanSpace ℝ (Fin d))), p.2 x * p.1 x ≤ Vr}

@[simp]
theorem mem_admissibleVoidPairSet_iff {ρMin Vr V₀ : ℝ} {p : DensityField D × DensityField D} :
    p ∈ admissibleVoidPairSet D ρMin Vr V₀ ↔
      p.2 ∈ admissibleDensitySet D ρMin V₀ ∧
      (∀ᵐ x ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), p.1 x ∈ Icc 0 1) ∧
      ∫ x in (D.dom : Set (EuclideanSpace ℝ (Fin d))), p.2 x * p.1 x ≤ Vr := by
  rw [admissibleVoidPairSet]; rfl

/-- Convex McCormick relaxation of `admissibleVoidPairSet` replacing `ρ φ` by the largest convex
underestimator `max (ρ_min * φ) (ρ + φ - 1)` on `[0, 1] × [ρ_min, 1]`. -/
def admissibleVoidRelaxedSet (ρMin Vr V₀ : ℝ) : Set (DensityField D × DensityField D) :=
  {p | p.2 ∈ admissibleDensitySet D ρMin V₀ ∧
    (∀ᵐ x ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), p.1 x ∈ Icc 0 1) ∧
    ∫ x in (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      max (ρMin * p.1 x) (p.2 x + p.1 x - 1) ≤ Vr}

@[simp]
theorem mem_admissibleVoidRelaxedSet_iff {ρMin Vr V₀ : ℝ}
    {p : DensityField D × DensityField D} :
    p ∈ admissibleVoidRelaxedSet D ρMin Vr V₀ ↔
      p.2 ∈ admissibleDensitySet D ρMin V₀ ∧
      (∀ᵐ x ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), p.1 x ∈ Icc 0 1) ∧
      ∫ x in (D.dom : Set (EuclideanSpace ℝ (Fin d))),
        max (ρMin * p.1 x) (p.2 x + p.1 x - 1) ≤ Vr := by
  rw [admissibleVoidRelaxedSet]; rfl

/-- Every feasible pair in `admissibleVoidPairSet` lies in `admissibleVoidRelaxedSet`. -/
theorem admissibleVoidPairSet_subset_relaxed (ρMin Vr V₀ : ℝ) :
    admissibleVoidPairSet D ρMin Vr V₀ ⊆ admissibleVoidRelaxedSet D ρMin Vr V₀ := by
  intro ⟨φ, ρ⟩ ⟨hρ, hφ, hint⟩
  refine ⟨hρ, hφ, ?_⟩
  have hint_mc : Integrable (fun x ↦ max (ρMin * φ x) (ρ x + φ x - 1))
      (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))) := by
    have _ := D.isFiniteMeasure
    have h1 : Integrable (fun x ↦ ρMin * φ x) (volume.restrict (D.dom : Set _)) :=
      ((Lp.memLp φ).integrable one_le_two).const_mul ρMin
    have h2 : Integrable (fun x ↦ ρ x + φ x - 1) (volume.restrict (D.dom : Set _)) :=
      (((Lp.memLp ρ).integrable one_le_two).add ((Lp.memLp φ).integrable one_le_two)).sub
        (integrable_const 1)
    exact h1.sup h2
  have hint_prod : Integrable (fun x ↦ ρ x * φ x)
      (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))) :=
    (Lp.memLp ρ).integrable_mul (Lp.memLp φ)
  refine (integral_mono_ae hint_mc hint_prod ?_).trans hint
  filter_upwards [hρ.1, hφ] with x hxρ hxφ
  refine max_le (mul_le_mul_of_nonneg_right hxρ.1 hxφ.1) ?_
  nlinarith [hxρ.2, hxφ.2]

private lemma integrable_mccormick (ρMin : ℝ) (p : DensityField D × DensityField D) :
    Integrable (fun x ↦ max (ρMin * p.1 x) (p.2 x + p.1 x - 1))
      (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))) := by
  have _ := D.isFiniteMeasure
  have h1 : Integrable (fun x ↦ ρMin * p.1 x) (volume.restrict (D.dom : Set _)) :=
    ((Lp.memLp p.1).integrable one_le_two).const_mul ρMin
  have h2 : Integrable (fun x ↦ p.2 x + p.1 x - 1) (volume.restrict (D.dom : Set _)) :=
    (((Lp.memLp p.2).integrable one_le_two).add ((Lp.memLp p.1).integrable one_le_two)).sub
      (integrable_const 1)
  exact h1.sup h2

private lemma continuous_mccormick_integral (ρMin : ℝ) :
    Continuous fun p : DensityField D × DensityField D ↦
      ∫ x in (D.dom : Set (EuclideanSpace ℝ (Fin d))),
        max (ρMin * p.1 x) (p.2 x + p.1 x - 1) := by
  refine continuous_iff_continuousAt.mpr fun p ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  let K : ℝ := (|ρMin| + 2) * (Real.sqrt D.vol + 1)
  have hK : 0 < K := by positivity
  refine ⟨ε / K, by positivity, fun q hq ↦ ?_⟩
  have hlip : ∀ x, |max (ρMin * q.1 x) (q.2 x + q.1 x - 1) -
      max (ρMin * p.1 x) (p.2 x + p.1 x - 1)| ≤
      (|ρMin| + 1) * |q.1 x - p.1 x| + |q.2 x - p.2 x| := fun x ↦ by
    have h1 : |max (ρMin * q.1 x) (q.2 x + q.1 x - 1) -
        max (ρMin * p.1 x) (p.2 x + p.1 x - 1)| ≤
        max |ρMin * q.1 x - ρMin * p.1 x|
          |(q.2 x + q.1 x - 1) - (p.2 x + p.1 x - 1)| :=
      abs_max_sub_max_le_max _ _ _ _
    have h2 : |ρMin * q.1 x - ρMin * p.1 x| = |ρMin| * |q.1 x - p.1 x| := by
      rw [← mul_sub, abs_mul]
    have h3 : |(q.2 x + q.1 x - 1) - (p.2 x + p.1 x - 1)| ≤
        |q.2 x - p.2 x| + |q.1 x - p.1 x| := by
      have hid : (q.2 x + q.1 x - 1) - (p.2 x + p.1 x - 1) =
          (q.2 x - p.2 x) + (q.1 x - p.1 x) := by ring
      rw [hid]; exact abs_add_le _ _
    have h4 : max (|ρMin| * |q.1 x - p.1 x|) (|q.2 x - p.2 x| + |q.1 x - p.1 x|) ≤
        (|ρMin| + 1) * |q.1 x - p.1 x| + |q.2 x - p.2 x| := by
      have ha : 0 ≤ |q.1 x - p.1 x| := abs_nonneg _
      have hb : 0 ≤ |q.2 x - p.2 x| := abs_nonneg _
      refine max_le ?_ ?_
      · calc |ρMin| * |q.1 x - p.1 x|
            ≤ (|ρMin| + 1) * |q.1 x - p.1 x| := by nlinarith
          _ ≤ (|ρMin| + 1) * |q.1 x - p.1 x| + |q.2 x - p.2 x| := by linarith
      · have hrm : 0 ≤ |ρMin| * |q.1 x - p.1 x| := mul_nonneg (abs_nonneg _) ha
        linarith
    exact h1.trans ((max_le_max h2.le h3).trans h4)
  have int_abs : ∀ f : DensityField D,
      ∫ x in (D.dom : Set _), |f x| ≤ Real.sqrt D.vol * ‖f‖ := fun f ↦ by
    have _ := D.isFiniteMeasure
    have hpos_mem : MemLp (fun x ↦ |f x|) 2 (volume.restrict (D.dom : Set _)) :=
      (Lp.memLp f).norm
    let fAbs := hpos_mem.toLp (fun x ↦ |f x|)
    have hfAbs_norm : ‖fAbs‖ = ‖f‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [← Lp.integral_norm_sq_eq_norm_sq fAbs, ← Lp.integral_norm_sq_eq_norm_sq f]
      refine integral_congr_ae ?_
      filter_upwards [hpos_mem.coeFn_toLp] with x hx
      rw [Real.norm_eq_abs, hx, abs_abs, Real.norm_eq_abs]
    have hinner : ∫ x in (D.dom : Set _), |f x| = ⟪DensityField.const D 1, fAbs⟫_ℝ := by
      rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [DensityField.coeFn_const D 1, hpos_mem.coeFn_toLp] with x h1x hx
      rw [RCLike.inner_apply', conj_trivial, h1x, Function.const_apply, one_mul, hx]
    have hconst_norm : ‖DensityField.const D 1‖ = Real.sqrt D.vol := by
      refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
      rw [DensityField.norm_sq_const, Real.sq_sqrt D.vol_nonneg, one_pow, one_mul]
    rw [hinner, ← hconst_norm, ← hfAbs_norm]
    exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have hint_q := integrable_mccormick D ρMin q
  have hint_p := integrable_mccormick D ρMin p
  have _ := D.isFiniteMeasure
  have hint_bd : Integrable (fun x ↦ (|ρMin| + 1) * |(q.1 - p.1) x| + |(q.2 - p.2) x|)
      (volume.restrict (D.dom : Set _)) :=
    (((Lp.memLp (q.1 - p.1)).integrable one_le_two).abs.const_mul _).add
      ((Lp.memLp (q.2 - p.2)).integrable one_le_two).abs
  rw [Real.dist_eq]
  calc |(∫ x in (D.dom : Set _), max (ρMin * q.1 x) (q.2 x + q.1 x - 1)) -
        ∫ x in (D.dom : Set _), max (ρMin * p.1 x) (p.2 x + p.1 x - 1)|
      = |∫ x in (D.dom : Set _), (max (ρMin * q.1 x) (q.2 x + q.1 x - 1) -
          max (ρMin * p.1 x) (p.2 x + p.1 x - 1))| := by rw [← integral_sub hint_q hint_p]
    _ = ‖∫ x in (D.dom : Set _), (max (ρMin * q.1 x) (q.2 x + q.1 x - 1) -
          max (ρMin * p.1 x) (p.2 x + p.1 x - 1))‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x in (D.dom : Set _), ‖max (ρMin * q.1 x) (q.2 x + q.1 x - 1) -
          max (ρMin * p.1 x) (p.2 x + p.1 x - 1)‖ := norm_integral_le_integral_norm _
    _ = ∫ x in (D.dom : Set _), |max (ρMin * q.1 x) (q.2 x + q.1 x - 1) -
          max (ρMin * p.1 x) (p.2 x + p.1 x - 1)| := by simp only [Real.norm_eq_abs]
    _ ≤ ∫ x in (D.dom : Set _), ((|ρMin| + 1) * |(q.1 - p.1) x| + |(q.2 - p.2) x|) := by
          refine integral_mono_ae (hint_q.sub hint_p).abs hint_bd ?_
          filter_upwards [Lp.coeFn_sub q.1 p.1, Lp.coeFn_sub q.2 p.2] with x h1 h2
          rw [h1, h2, Pi.sub_apply, Pi.sub_apply]
          exact hlip x
    _ = (|ρMin| + 1) * (∫ x in (D.dom : Set _), |(q.1 - p.1) x|) +
          ∫ x in (D.dom : Set _), |(q.2 - p.2) x| := by
          rw [integral_add (((Lp.memLp (q.1 - p.1)).integrable one_le_two).abs.const_mul _)
            ((Lp.memLp (q.2 - p.2)).integrable one_le_two).abs, integral_const_mul]
    _ ≤ (|ρMin| + 1) * (Real.sqrt D.vol * ‖q.1 - p.1‖) + Real.sqrt D.vol * ‖q.2 - p.2‖ := by
          gcongr
          · exact int_abs (q.1 - p.1)
          · exact int_abs (q.2 - p.2)
    _ ≤ (|ρMin| + 2) * Real.sqrt D.vol * dist q p := by
          have hd1 : ‖q.1 - p.1‖ ≤ dist q p := by
            rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
          have hd2 : ‖q.2 - p.2‖ ≤ dist q p := by
            rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_right _ _
          calc (|ρMin| + 1) * (Real.sqrt D.vol * ‖q.1 - p.1‖) + Real.sqrt D.vol * ‖q.2 - p.2‖
              ≤ (|ρMin| + 1) * (Real.sqrt D.vol * dist q p) + Real.sqrt D.vol * dist q p := by
                  gcongr
            _ = (|ρMin| + 2) * Real.sqrt D.vol * dist q p := by ring
    _ < K * (ε / K) := by
          have hdpos : dist q p < ε / K := hq
          have h1 : (|ρMin| + 2) * Real.sqrt D.vol < K := by
            dsimp only [K]; nlinarith [abs_nonneg ρMin]
          nlinarith [dist_nonneg (x := q) (y := p)]
    _ = ε := mul_div_cancel₀ ε hK.ne'

/-- Norm-closedness of the convex relaxation `admissibleVoidRelaxedSet`. -/
theorem isClosed_admissibleVoidRelaxedSet (ρMin Vr V₀ : ℝ) :
    IsClosed (admissibleVoidRelaxedSet D ρMin Vr V₀) := by
  have h1 : IsClosed {p : DensityField D × DensityField D |
      p.2 ∈ admissibleDensitySet D ρMin V₀} :=
    (isClosed_admissibleDensitySet D ρMin V₀).preimage continuous_snd
  have h2 : IsClosed {p : DensityField D × DensityField D |
      ∀ᵐ x ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), p.1 x ∈ Icc 0 1} :=
    (isClosed_setOf_ae_mem_Icc D 0 1).preimage continuous_fst
  have h3 : IsClosed {p : DensityField D × DensityField D |
      ∫ x in (D.dom : Set (EuclideanSpace ℝ (Fin d))),
        max (ρMin * p.1 x) (p.2 x + p.1 x - 1) ≤ Vr} :=
    isClosed_Iic.preimage (continuous_mccormick_integral D ρMin)
  exact h1.inter (h2.inter h3)

/-- Convexity of the McCormick relaxation `admissibleVoidRelaxedSet`. -/
theorem convex_admissibleVoidRelaxedSet (ρMin Vr V₀ : ℝ) :
    Convex ℝ (admissibleVoidRelaxedSet D ρMin Vr V₀) := by
  have h1 : Convex ℝ {p : DensityField D × DensityField D |
      p.2 ∈ admissibleDensitySet D ρMin V₀} :=
    (convex_admissibleDensitySet D ρMin V₀).linear_preimage (LinearMap.snd ℝ _ _)
  have h2 : Convex ℝ {p : DensityField D × DensityField D |
      ∀ᵐ x ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), p.1 x ∈ Icc 0 1} :=
    (convex_setOf_ae_mem_Icc D 0 1).linear_preimage (LinearMap.fst ℝ _ _)
  have h3 : Convex ℝ {p : DensityField D × DensityField D |
      ∫ x in (D.dom : Set (EuclideanSpace ℝ (Fin d))),
        max (ρMin * p.1 x) (p.2 x + p.1 x - 1) ≤ Vr} := by
    intro p hp q hq a b ha hb hab
    change ∫ x in (D.dom : Set _),
        max (ρMin * (a • p + b • q).1 x) ((a • p + b • q).2 x + (a • p + b • q).1 x - 1) ≤ Vr
    have hpt : ∀ᵐ x ∂(volume.restrict (D.dom : Set _)),
        max (ρMin * (a • p + b • q).1 x) ((a • p + b • q).2 x + (a • p + b • q).1 x - 1) ≤
        a * max (ρMin * p.1 x) (p.2 x + p.1 x - 1) +
          b * max (ρMin * q.1 x) (q.2 x + q.1 x - 1) := by
      filter_upwards [Lp.coeFn_add (a • p.1) (b • q.1), Lp.coeFn_smul a p.1,
        Lp.coeFn_smul b q.1, Lp.coeFn_add (a • p.2) (b • q.2), Lp.coeFn_smul a p.2,
        Lp.coeFn_smul b q.2] with x h1a h1s1 h1s2 h2a h2s1 h2s2
      have hx1 : (a • p + b • q).1 x = a * p.1 x + b * q.1 x := by
        change (a • p.1 + b • q.1) x = _
        rw [h1a, Pi.add_apply, h1s1, h1s2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      have hx2 : (a • p + b • q).2 x = a * p.2 x + b * q.2 x := by
        change (a • p.2 + b • q.2) x = _
        rw [h2a, Pi.add_apply, h2s1, h2s2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
      rw [hx1, hx2]
      refine max_le ?_ ?_
      · have hp1 : ρMin * p.1 x ≤ max (ρMin * p.1 x) (p.2 x + p.1 x - 1) := le_max_left _ _
        have hq1 : ρMin * q.1 x ≤ max (ρMin * q.1 x) (q.2 x + q.1 x - 1) := le_max_left _ _
        nlinarith
      · have hp2 : p.2 x + p.1 x - 1 ≤ max (ρMin * p.1 x) (p.2 x + p.1 x - 1) := le_max_right _ _
        have hq2 : q.2 x + q.1 x - 1 ≤ max (ρMin * q.1 x) (q.2 x + q.1 x - 1) := le_max_right _ _
        nlinarith
    have hint_l := integrable_mccormick D ρMin (a • p + b • q)
    have hint_r := ((integrable_mccormick D ρMin p).const_mul a).add
      ((integrable_mccormick D ρMin q).const_mul b)
    have hp' : ∫ x in (D.dom : Set (EuclideanSpace ℝ (Fin d))),
        max (ρMin * p.1 x) (p.2 x + p.1 x - 1) ≤ Vr := hp
    have hq' : ∫ x in (D.dom : Set (EuclideanSpace ℝ (Fin d))),
        max (ρMin * q.1 x) (q.2 x + q.1 x - 1) ≤ Vr := hq
    calc ∫ x in (D.dom : Set _),
          max (ρMin * (a • p + b • q).1 x) ((a • p + b • q).2 x + (a • p + b • q).1 x - 1)
        ≤ ∫ x in (D.dom : Set _),
            (a * max (ρMin * p.1 x) (p.2 x + p.1 x - 1) +
              b * max (ρMin * q.1 x) (q.2 x + q.1 x - 1)) :=
          integral_mono_ae hint_l hint_r hpt
      _ = a * (∫ x in (D.dom : Set _), max (ρMin * p.1 x) (p.2 x + p.1 x - 1)) +
            b * (∫ x in (D.dom : Set _), max (ρMin * q.1 x) (q.2 x + q.1 x - 1)) := by
          rw [integral_add ((integrable_mccormick D ρMin p).const_mul a)
            ((integrable_mccormick D ρMin q).const_mul b), integral_const_mul,
            integral_const_mul]
      _ ≤ a * Vr + b * Vr :=
          add_le_add (mul_le_mul_of_nonneg_left hp' ha) (mul_le_mul_of_nonneg_left hq' hb)
      _ = Vr := by linear_combination Vr * hab
  exact h1.inter (h2.inter h3)

/-- Weak sequential closedness of `admissibleVoidRelaxedSet` in `L²(Ω)²`. -/
theorem isWeakSeqClosed_admissibleVoidRelaxedSet (ρMin Vr V₀ : ℝ) :
    TauCeti.IsWeakSeqClosed (admissibleVoidRelaxedSet D ρMin Vr V₀) :=
  (isClosed_admissibleVoidRelaxedSet D ρMin Vr V₀).isWeakSeqClosed_of_convex
    (convex_admissibleVoidRelaxedSet D ρMin Vr V₀)

/-- Componentwise weak convergence in `L²(Ω)` implies product weak convergence in `L²(Ω)²`. -/
theorem tendsto_toWeakSpace_prod_of_components {φ : ℕ → DensityField D}
    {ρ : ℕ → DensityField D} {φBar ρBar : DensityField D}
    (hφ : Tendsto (fun k ↦ toWeakSpace ℝ (DensityField D) (φ k)) atTop
      (𝓝 (toWeakSpace ℝ (DensityField D) φBar)))
    (hρ : Tendsto (fun k ↦ toWeakSpace ℝ (DensityField D) (ρ k)) atTop
      (𝓝 (toWeakSpace ℝ (DensityField D) ρBar))) :
    Tendsto (fun k ↦ toWeakSpace ℝ (DensityField D × DensityField D) (φ k, ρ k)) atTop
      (𝓝 (toWeakSpace ℝ (DensityField D × DensityField D) (φBar, ρBar))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro L
  let L₁ : StrongDual ℝ (DensityField D) := L.comp (ContinuousLinearMap.inl ℝ _ _)
  let L₂ : StrongDual ℝ (DensityField D) := L.comp (ContinuousLinearMap.inr ℝ _ _)
  have h1 := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hφ L₁
  have h2 := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hρ L₂
  have hid : ∀ x y : DensityField D, L (x, y) = L₁ x + L₂ y := fun x y ↦ by
    dsimp [L₁, L₂]
    rw [← map_add]
    congr 1
    ext <;> simp
  simpa only [hid] using h1.add h2

/-- Filtered bilinear-constraint void set `{ (φ, ρ) | ρ ∈ R_f, φ ∈ [0, 1], ∫ (F * ρ) φ ≤ V̄_r }`
using the continuous linear filter operator to restore weak sequential closedness. -/
def admissibleVoidFilteredSet (F : FilterKernel d) (ρMin Vr V₀ : ℝ) :
    Set (DensityField D × DensityField D) :=
  {p | p.2 ∈ admissibleDensitySet D ρMin V₀ ∧
    (∀ᵐ x ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), p.1 x ∈ Icc 0 1) ∧
    ∫ x in (D.dom : Set (EuclideanSpace ℝ (Fin d))), filterConv D F p.2 x * p.1 x ≤ Vr}

@[simp]
theorem mem_admissibleVoidFilteredSet_iff {F : FilterKernel d} {ρMin Vr V₀ : ℝ}
    {p : DensityField D × DensityField D} :
    p ∈ admissibleVoidFilteredSet D F ρMin Vr V₀ ↔
      p.2 ∈ admissibleDensitySet D ρMin V₀ ∧
      (∀ᵐ x ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))), p.1 x ∈ Icc 0 1) ∧
      ∫ x in (D.dom : Set (EuclideanSpace ℝ (Fin d))), filterConv D F p.2 x * p.1 x ≤ Vr := by
  rw [admissibleVoidFilteredSet]; rfl

private lemma filterConv_bounded_on_dom (F : FilterKernel d) (ρ : DensityField D) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ (D.dom : Set (EuclideanSpace ℝ (Fin d))),
      |filterConv D F ρ x| ≤ M := by
  have hK : IsCompact (closure (D.dom : Set (EuclideanSpace ℝ (Fin d)))) :=
    isCompact_of_isClosed_isBounded isClosed_closure
      ((isBoundedLipschitzDomain_iff.mp D.hLip).1.closure)
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn
    (continuous_filterConv D F ρ).continuousOn).isBounded.subset_closedBall 0
  refine ⟨max M 0, le_max_right _ _, fun x hx ↦ ?_⟩
  have hm := mem_closedBall_zero_iff.mp (hM (mem_image_of_mem _ (subset_closure hx)))
  rw [Real.norm_eq_abs] at hm
  exact hm.trans (le_max_left _ _)

private lemma integrable_filterConv_mul (F : FilterKernel d) (ρ φ : DensityField D) :
    Integrable (fun x ↦ filterConv D F ρ x * φ x)
      (volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))) := by
  have _ := D.isFiniteMeasure
  obtain ⟨M, _, hM⟩ := filterConv_bounded_on_dom D F ρ
  refine ((Lp.memLp φ).integrable one_le_two).bdd_mul (c := M)
    (continuous_filterConv D F ρ).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem D.dom.isOpen.measurableSet] with x hx
  rw [Real.norm_eq_abs]
  exact hM x hx

/-- Weak sequential closedness of `admissibleVoidFilteredSet` via uniform convergence of
`F * ρ_k → F * ρBar`. -/
theorem isWeakSeqClosed_admissibleVoidFilteredSet (F : FilterKernel d) (ρMin Vr V₀ : ℝ) :
    TauCeti.IsWeakSeqClosed (admissibleVoidFilteredSet D F ρMin Vr V₀) := by
  rw [TauCeti.isWeakSeqClosed_iff]
  refine fun p pBar hp hweak ↦ ?_
  have hweak_fst : Tendsto (fun k ↦ toWeakSpace ℝ (DensityField D) (p k).1) atTop
      (𝓝 (toWeakSpace ℝ (DensityField D) pBar.1)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    exact TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak
      (f.comp (ContinuousLinearMap.fst ℝ _ _))
  have hweak_snd : Tendsto (fun k ↦ toWeakSpace ℝ (DensityField D) (p k).2) atTop
      (𝓝 (toWeakSpace ℝ (DensityField D) pBar.2)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro f
    exact TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak
      (f.comp (ContinuousLinearMap.snd ℝ _ _))
  have hpBar_rho : pBar.2 ∈ admissibleDensitySet D ρMin V₀ :=
    (TauCeti.isWeakSeqClosed_iff.mp (isWeakSeqClosed_admissibleDensitySet D ρMin V₀))
      (fun k ↦ (hp k).1) hweak_snd
  have hpBar_phi : ∀ᵐ x ∂(volume.restrict (D.dom : Set (EuclideanSpace ℝ (Fin d)))),
      pBar.1 x ∈ Icc 0 1 :=
    (TauCeti.isWeakSeqClosed_iff.mp
      ((isClosed_setOf_ae_mem_Icc D 0 1).isWeakSeqClosed_of_convex
        (convex_setOf_ae_mem_Icc D 0 1)))
      (fun k ↦ (hp k).2.1) hweak_fst
  refine ⟨hpBar_rho, hpBar_phi, ?_⟩
  have hunif := tendstoUniformlyOn_filterConv_dom_of_tendsto_toWeakSpace D F hweak_snd
  obtain ⟨M, _, hM⟩ := filterConv_bounded_on_dom D F pBar.2
  have _ := D.isFiniteMeasure
  have hw_mem : MemLp ((D.dom : Set _).indicator (filterConv D F pBar.2)) 2
      (volume.restrict (D.dom : Set _)) := by
    refine MemLp.of_le_mul (c := M) (memLp_const (1 : ℝ)) ?_ ?_
    · exact ((continuous_filterConv D F pBar.2).measurable.indicator
        D.dom.isOpen.measurableSet).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem D.dom.isOpen.measurableSet] with x hx
      rw [indicator_of_mem hx, Real.norm_eq_abs, norm_one, mul_one]
      exact hM x hx
  let wLp := hw_mem.toLp ((D.dom : Set _).indicator (filterConv D F pBar.2))
  have hw_inner : ∀ φ : DensityField D,
      ⟪wLp, φ⟫_ℝ = ∫ x in (D.dom : Set (EuclideanSpace ℝ (Fin d))),
        filterConv D F pBar.2 x * φ x := fun φ ↦ by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw_mem.coeFn_toLp, ae_restrict_mem D.dom.isOpen.measurableSet] with x hwx hdom
    rw [RCLike.inner_apply', conj_trivial, hwx, indicator_of_mem hdom, mul_comm]
  have htend_eval : Tendsto (fun k ↦ ⟪wLp, (p k).1⟫_ℝ) atTop (𝓝 ⟪wLp, pBar.1⟫_ℝ) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hweak_fst (innerSL ℝ wLp)
  rw [← hw_inner pBar.1]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp htend_eval) (ε / 2) (by positivity)
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  have hvol_pos : 0 < D.vol + 1 := by have := D.vol_nonneg; positivity
  let δ : ℝ := ε / (2 * (D.vol + 1))
  have hδ : 0 < δ := by positivity
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hunif δ hδ)
  let k : ℕ := max N₁ N₂
  have h1 : |⟪wLp, pBar.1⟫_ℝ - ⟪wLp, (p k).1⟫_ℝ| < ε / 2 := by
    rw [abs_sub_comm, ← Real.dist_eq]
    exact hN₁ k (le_max_left N₁ N₂)
  have hdiff_le : |⟪wLp, (p k).1⟫_ℝ - ∫ x in (D.dom : Set _),
      filterConv D F (p k).2 x * (p k).1 x| ≤ ε / 2 := by
    rw [hw_inner ((p k).1)]
    have hint1 := integrable_filterConv_mul D F pBar.2 (p k).1
    have hint2 := integrable_filterConv_mul D F (p k).2 (p k).1
    rw [← integral_sub hint1 hint2]
    have hcongr : ∫ x in (D.dom : Set _),
        (filterConv D F pBar.2 x * (p k).1 x - filterConv D F (p k).2 x * (p k).1 x) =
        ∫ x in (D.dom : Set _),
          (filterConv D F pBar.2 x - filterConv D F (p k).2 x) * (p k).1 x :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; ring)
    rw [hcongr]
    have hint_diff : Integrable
        (fun x ↦ (filterConv D F pBar.2 x - filterConv D F (p k).2 x) * (p k).1 x)
        (volume.restrict (D.dom : Set _)) :=
      (hint1.sub hint2).congr (Eventually.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; ring)
    calc |∫ x in (D.dom : Set _),
          (filterConv D F pBar.2 x - filterConv D F (p k).2 x) * (p k).1 x|
        = ‖∫ x in (D.dom : Set _),
            (filterConv D F pBar.2 x - filterConv D F (p k).2 x) * (p k).1 x‖ :=
            (Real.norm_eq_abs _).symm
      _ ≤ ∫ x in (D.dom : Set _),
            ‖(filterConv D F pBar.2 x - filterConv D F (p k).2 x) * (p k).1 x‖ :=
            norm_integral_le_integral_norm _
      _ = ∫ x in (D.dom : Set _),
            |(filterConv D F pBar.2 x - filterConv D F (p k).2 x) * (p k).1 x| := by
            simp only [Real.norm_eq_abs]
      _ ≤ ∫ _ in (D.dom : Set _), δ := by
            refine integral_mono_ae hint_diff.abs (integrable_const δ) ?_
            filter_upwards [ae_restrict_mem D.dom.isOpen.measurableSet, (hp k).2.1] with x hx hphi
            rw [abs_mul]
            have hd : |filterConv D F pBar.2 x - filterConv D F (p k).2 x| ≤ δ := by
              rw [← Real.dist_eq]
              exact (hN₂ k (le_max_right N₁ N₂) x hx).le
            have hp_abs : |(p k).1 x| ≤ 1 :=
              abs_le.mpr ⟨by linarith [hphi.1], hphi.2⟩
            calc |filterConv D F pBar.2 x - filterConv D F (p k).2 x| * |(p k).1 x|
                ≤ δ * 1 := mul_le_mul hd hp_abs (abs_nonneg _) hδ.le
              _ = δ := mul_one δ
      _ = δ * D.vol := by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, D.vol_def, mul_comm]
      _ ≤ δ * (D.vol + 1) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ = ε / 2 := by dsimp [δ]; field_simp [hvol_pos.ne']
  have hk_vr : ∫ x in (D.dom : Set _), filterConv D F (p k).2 x * (p k).1 x ≤ Vr := (hp k).2.2
  linarith [le_abs_self (⟪wLp, pBar.1⟫_ℝ - ⟪wLp, (p k).1⟫_ℝ),
    le_abs_self (⟪wLp, (p k).1⟫_ℝ - ∫ x in (D.dom : Set _),
      filterConv D F (p k).2 x * (p k).1 x)]

/-- Linear-constraint joint void set `{ (φ, ρ) | ρ ∈ R_f, φ ∈ [0, 1], ∫ φ ≤ V̄_r }`
(used in the numerical formulation `responsive.tex:760`). -/
def admissibleVoidLinearSet (ρMin Vr V₀ : ℝ) : Set (DensityField D × DensityField D) :=
  {p | p.2 ∈ admissibleDensitySet D ρMin V₀ ∧ p.1 ∈ admissibleDesignSet D Vr}

@[simp]
theorem mem_admissibleVoidLinearSet_iff {ρMin Vr V₀ : ℝ}
    {p : DensityField D × DensityField D} :
    p ∈ admissibleVoidLinearSet D ρMin Vr V₀ ↔
      p.2 ∈ admissibleDensitySet D ρMin V₀ ∧ p.1 ∈ admissibleDesignSet D Vr := by
  rw [admissibleVoidLinearSet]; rfl

/-- Norm-closedness of `admissibleVoidLinearSet`. -/
theorem isClosed_admissibleVoidLinearSet (ρMin Vr V₀ : ℝ) :
    IsClosed (admissibleVoidLinearSet D ρMin Vr V₀) :=
  ((isClosed_admissibleDensitySet D ρMin V₀).preimage continuous_snd).inter
    ((isClosed_admissibleDesignSet D Vr).preimage continuous_fst)

/-- Convexity of `admissibleVoidLinearSet`. -/
theorem convex_admissibleVoidLinearSet (ρMin Vr V₀ : ℝ) :
    Convex ℝ (admissibleVoidLinearSet D ρMin Vr V₀) :=
  ((convex_admissibleDensitySet D ρMin V₀).linear_preimage (LinearMap.snd ℝ _ _)).inter
    ((convex_admissibleDesignSet D Vr).linear_preimage (LinearMap.fst ℝ _ _))

/-- Weak sequential closedness of `admissibleVoidLinearSet`. -/
theorem isWeakSeqClosed_admissibleVoidLinearSet (ρMin Vr V₀ : ℝ) :
    TauCeti.IsWeakSeqClosed (admissibleVoidLinearSet D ρMin Vr V₀) :=
  (isClosed_admissibleVoidLinearSet D ρMin Vr V₀).isWeakSeqClosed_of_convex
    (convex_admissibleVoidLinearSet D ρMin Vr V₀)

/-- Uniform `L²` norm bound on `admissibleVoidRelaxedSet`. -/
theorem norm_le_of_mem_admissibleVoidRelaxedSet {ρMin Vr V₀ : ℝ} (hρ : 0 ≤ ρMin)
    {p : DensityField D × DensityField D} (hp : p ∈ admissibleVoidRelaxedSet D ρMin Vr V₀) :
    ‖p‖ ≤ Real.sqrt D.vol := by
  rw [Prod.norm_def]
  exact max_le (norm_le_sqrt_vol_of_mem_Icc D (by norm_num) le_rfl hp.2.1)
    (norm_le_of_mem_admissibleDensitySet D hρ hp.1)

/-- Uniform `L²` norm bound on `admissibleVoidFilteredSet`. -/
theorem norm_le_of_mem_admissibleVoidFilteredSet {F : FilterKernel d} {ρMin Vr V₀ : ℝ}
    (hρ : 0 ≤ ρMin) {p : DensityField D × DensityField D}
    (hp : p ∈ admissibleVoidFilteredSet D F ρMin Vr V₀) :
    ‖p‖ ≤ Real.sqrt D.vol := by
  rw [Prod.norm_def]
  exact max_le (norm_le_sqrt_vol_of_mem_Icc D (by norm_num) le_rfl hp.2.1)
    (norm_le_of_mem_admissibleDensitySet D hρ hp.1)

/-- Uniform `L²` norm bound on `admissibleVoidLinearSet`. -/
theorem norm_le_of_mem_admissibleVoidLinearSet {ρMin Vr V₀ : ℝ} (hρ : 0 ≤ ρMin)
    {p : DensityField D × DensityField D} (hp : p ∈ admissibleVoidLinearSet D ρMin Vr V₀) :
    ‖p‖ ≤ Real.sqrt D.vol := by
  rw [Prod.norm_def]
  exact max_le (norm_le_of_mem_admissibleDesignSet D hp.2)
    (norm_le_of_mem_admissibleDensitySet D hρ hp.1)

end DensityAndConvolution

end Papers.arxiv_2107_08895
